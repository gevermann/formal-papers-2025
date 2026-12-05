module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Zhaolin Wang, Yuanwei Liu,
   and Zhiguo Ding, "Capacity Characterization of Pinching-Antenna Systems", arXiv:2506.14298 (v1),
   https://arxiv.org/abs/2506.14298v1. Original paper copyright (c) 2025 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2506_14298.UplinkRateProfile

/-!
# Single-Pinch Uplink Capacity Region and Rate-Profile Solution (`arXiv:2506.14298`)

Characterization of the two-user uplink capacity region $\mathcal{C}_{\mathrm{S}}^{\mathrm{U}}$
for a single-pinch pinching-antenna system ($N = 1$), covering:

1. **Deployment interval reduction (Lemma 2)**: reduction of the single-pinch capacity region from
   $[q_0, q_{\max}]$ to the user projection segment $[x_1, x_2]$ via interval clamping.
2. **Monotonicity and strict monotonicity of single-pinch SIC rates**: weak and strict
   monotonicity/antitonicity of $f_{\bm{\pi}}^{(1)}(x)$ and $f_{\bm{\pi}}^{(2)}(x)$ on
   $[x_1, x_2]$ under both decoding orders $\bm{\pi}^{\mathrm{II}}$ and $\bm{\pi}^{\mathrm{I}}$.
3. **Closed-form rate-profile optimal antenna placement (Theorem 1)**: closed-form solution
   $q_{\bm{\pi}}^{\alpha}$ for both decoding orders $\bm{\pi}^{\mathrm{II}}$ and
   $\bm{\pi}^{\mathrm{I}}$ (guarding $\alpha \in \{0, 1\}$), three-branch characterization,
   uniqueness of the interior crossing point $x_{\alpha}^{\star}$ for $\alpha \in (0, 1)$, and
   exact characterization of $\mathcal{C}_{\mathrm{S}}^{\mathrm{U}}$.

## Main declarations

- `singlePinchBeamformer`, `singlePinchBeamformer_def`, `singlePinchBeamformer_apply`,
  `isFeasibleBeamformer_singlePinchBeamformer_iff`, `normSq_effectiveChannel_singlePinch`,
  `uplinkCapacityRegion_single_eq_convexHull_Icc`,
  `uplinkSpecificCapacityRegion_singlePinch_subset_clamp`,
  `uplinkCapacityRegion_single_eq_convexHull_userIcc` (in `Papers.arxiv_2506_14298`).
- `singlePinchFirstRate`, `singlePinchSecondRate`,
  `continuous_singlePinchBeamformer`, `continuous_singlePinchFirstRate`,
  `continuous_singlePinchSecondRate`,
  `antitoneOn_singlePinchFirstRate_orderII`, `monotoneOn_singlePinchSecondRate_orderII`,
  `monotoneOn_singlePinchFirstRate_orderI`, `antitoneOn_singlePinchSecondRate_orderI`,
  `strictAntiOn_singlePinchFirstRate_orderII`, `strictMonoOn_singlePinchSecondRate_orderII`,
  `strictMonoOn_singlePinchFirstRate_orderI`, `strictAntiOn_singlePinchSecondRate_orderI`.
- `exists_isMaxOn_min_antitone_monotone`, `argmaxMinAntitoneMonotone`,
  `IsSinglePinchRateProfileFeasible`, `IsSinglePinchRateProfileOptimal`,
  `singlePinchOptPosOrderII`, `singlePinchOptPosOrderI`, `singlePinchOptPos`,
  `singlePinchOptPosOrderII_eq_x₁_of_gt`, `singlePinchOptPosOrderII_eq_x₂_of_gt`,
  `singlePinchOptPosOrderII_eq_of_else`,
  `singlePinchOptPosOrderI_eq_x₁_of_gt`, `singlePinchOptPosOrderI_eq_x₂_of_gt`,
  `singlePinchOptPosOrderI_eq_of_else`,
  `singlePinchOptPosOrderII_crossing_unique`, `singlePinchOptPosOrderI_crossing_unique`,
  `eq_singlePinchOptPosOrderII_of_crossing`, `eq_singlePinchOptPosOrderI_of_crossing`,
  `isSinglePinchRateProfileOptimal_singlePinchOptPosOrderII`,
  `isSinglePinchRateProfileOptimal_singlePinchOptPosOrderI`,
  `isSinglePinchRateProfileOptimal_singlePinchOptPos`,
  `uplinkCapacityRegion_single_eq_convexHull_closedForm`.

## Source correspondence

In `Manuscript.tex` (`arXiv:2506.14298v1`):
- Section III-C-1 and Appendices A–B.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_14298

open scoped Topology

/-! ### Single-pinch beamformer and interval reduction -/

/-- Single-pinch beamformer `Fin 1 → ℝ` placing the sole pinching antenna at coordinate `q₁`. -/
def singlePinchBeamformer (q₁ : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ q₁

/-- Definitional unfolding of `singlePinchBeamformer`. -/
lemma singlePinchBeamformer_def (q₁ : ℝ) :
    singlePinchBeamformer q₁ = fun _ ↦ q₁ := rfl

/-- Evaluation of `singlePinchBeamformer` at the unique index `i : Fin 1`. -/
@[simp, grind =] theorem singlePinchBeamformer_apply (q₁ : ℝ) (i : Fin 1) :
    singlePinchBeamformer q₁ i = q₁ := rfl

/-- Feasibility of `singlePinchBeamformer q₁` is equivalent to `q₁ ∈ [c.q₀, c.qₘₐₓ]`. -/
@[grind =] theorem isFeasibleBeamformer_singlePinchBeamformer_iff (c : WaveguideConfig)
    (q₁ : ℝ) :
    IsFeasibleBeamformer c (singlePinchBeamformer q₁) ↔ q₁ ∈ Set.Icc c.q₀ c.qₘₐₓ :=
  isFeasibleBeamformer_fin_one_iff c (singlePinchBeamformer q₁)

/-- Squared effective channel magnitude of `singlePinchBeamformer q₁` when `0 ≤ c.η`. -/
theorem normSq_effectiveChannel_singlePinch (c : WaveguideConfig) (hη : 0 ≤ c.η) (q₁ : ℝ)
    (k : Fin 2) :
    ‖effectiveChannel c (singlePinchBeamformer q₁) k‖ ^ 2 =
      c.η / (c.lateralDistSq k + (c.userX k - q₁) ^ 2) :=
  normSq_effectiveChannel_single hη q₁ k

/-- Exhaustive-search single-pinch uplink capacity region over `q₁ ∈ [c.q₀, c.qₘₐₓ]`. -/
theorem uplinkCapacityRegion_single_eq_convexHull_Icc (c : WaveguideConfig) (P₁ P₂ : ℝ) :
    uplinkCapacityRegion c 1 P₁ P₂ =
      convexHull ℝ
        (⋃ q₁ ∈ Set.Icc c.q₀ c.qₘₐₓ,
          uplinkSpecificCapacityRegion c P₁ P₂ (singlePinchBeamformer q₁)) := by
  rw [uplinkCapacityRegion_def]
  congr 1
  ext r
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc, exists_prop]
  constructor
  · rintro ⟨q, hq, hr⟩
    refine ⟨q 0, (isFeasibleBeamformer_fin_one_iff c q).mp hq, ?_⟩
    have hq_eq : singlePinchBeamformer (q 0) = q := by
      ext i
      rw [Fin.eq_zero i, singlePinchBeamformer_apply]
    rwa [hq_eq]
  · rintro ⟨q₁, hq₁, hr⟩
    exact ⟨singlePinchBeamformer q₁,
      (isFeasibleBeamformer_singlePinchBeamformer_iff c q₁).mpr hq₁, hr⟩

private lemma sq_sub_clamp_le {x₁ x₂ q₁ : ℝ} (hx : x₁ ≤ x₂) :
    (x₁ - max x₁ (min x₂ q₁)) ^ 2 ≤ (x₁ - q₁) ^ 2 ∧
      (x₂ - max x₁ (min x₂ q₁)) ^ 2 ≤ (x₂ - q₁) ^ 2 := by
  rcases lt_trichotomy q₁ x₁ with hlt | rfl | hgt
  · have hmin : min x₂ q₁ = q₁ := min_eq_right (hlt.le.trans hx)
    have hmax : max x₁ q₁ = x₁ := max_eq_left hlt.le
    rw [hmin, hmax]
    exact ⟨by simp [sq_nonneg], by nlinarith⟩
  · simp [min_eq_right hx]
  · rcases le_or_gt q₁ x₂ with hle | hgt2
    · have hmin : min x₂ q₁ = q₁ := min_eq_right hle
      have hmax : max x₁ q₁ = q₁ := max_eq_right hgt.le
      rw [hmin, hmax]
      exact ⟨le_rfl, le_rfl⟩
    · have hmin : min x₂ q₁ = x₂ := min_eq_left hgt2.le
      have hmax : max x₁ x₂ = x₂ := max_eq_right hx
      rw [hmin, hmax]
      exact ⟨by nlinarith, by simp [sq_nonneg]⟩

lemma clamp_mem_userIcc {c : WaveguideConfig} (hc : c.IsAdmissible) (q₁ : ℝ) :
    max c.x₁ (min c.x₂ q₁) ∈ Set.Icc c.x₁ c.x₂ :=
  ⟨le_max_left _ _, max_le hc.x₁_le_x₂ (min_le_left _ _)⟩

lemma normSq_effectiveChannel_singlePinch_le_clamp {c : WaveguideConfig}
    (hc : c.IsAdmissible) (q₁ : ℝ) (k : Fin 2) :
    ‖effectiveChannel c (singlePinchBeamformer q₁) k‖ ^ 2 ≤
      ‖effectiveChannel c (singlePinchBeamformer (max c.x₁ (min c.x₂ q₁))) k‖ ^ 2 := by
  rw [normSq_effectiveChannel_singlePinch c hc.η_pos.le,
    normSq_effectiveChannel_singlePinch c hc.η_pos.le]
  refine div_le_div_of_nonneg_left hc.η_pos.le (hc.lateralDistSq_add_sq_pos k _) ?_
  have hsq := sq_sub_clamp_le (q₁ := q₁) hc.x₁_le_x₂
  fin_cases k
  · change c.lateralDistSq 0 + (c.userX 0 - _) ^ 2 ≤ c.lateralDistSq 0 + (c.userX 0 - q₁) ^ 2
    rw [WaveguideConfig.userX_zero]
    linarith [hsq.1]
  · change c.lateralDistSq 1 + (c.userX 1 - _) ^ 2 ≤ c.lateralDistSq 1 + (c.userX 1 - q₁) ^ 2
    rw [WaveguideConfig.userX_one]
    linarith [hsq.2]

private lemma perUserRate_singlePinch_le_clamp {c : WaveguideConfig} (hc : c.IsAdmissible)
    {Pₖ : ℝ} (hP : 0 ≤ Pₖ) (q₁ : ℝ) (k : Fin 2) :
    perUserRate c Pₖ (singlePinchBeamformer q₁) k ≤
      perUserRate c Pₖ (singlePinchBeamformer (max c.x₁ (min c.x₂ q₁))) k := by
  rw [perUserRate_def, perUserRate_def]
  have hpos : 0 < 1 + Pₖ * ‖effectiveChannel c (singlePinchBeamformer q₁) k‖ ^ 2 / c.σSq := by
    have hnn : 0 ≤ Pₖ * ‖effectiveChannel c (singlePinchBeamformer q₁) k‖ ^ 2 :=
      mul_nonneg hP (sq_nonneg _)
    linarith [div_nonneg hnn hc.σSq_pos.le]
  apply Real.logb_le_logb_of_le (by norm_num) hpos
  have hch := mul_le_mul_of_nonneg_left (normSq_effectiveChannel_singlePinch_le_clamp hc q₁ k) hP
  linarith [div_le_div_of_nonneg_right hch hc.σSq_pos.le]

private lemma sumRateBound_singlePinch_le_clamp {c : WaveguideConfig} (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (q₁ : ℝ) :
    sumRateBound c P₁ P₂ (singlePinchBeamformer q₁) ≤
      sumRateBound c P₁ P₂ (singlePinchBeamformer (max c.x₁ (min c.x₂ q₁))) := by
  rw [sumRateBound_def, sumRateBound_def]
  have hpos : 0 < 1 + (P₁ * ‖effectiveChannel c (singlePinchBeamformer q₁) 0‖ ^ 2 +
      P₂ * ‖effectiveChannel c (singlePinchBeamformer q₁) 1‖ ^ 2) / c.σSq := by
    have hnn : 0 ≤ P₁ * ‖effectiveChannel c (singlePinchBeamformer q₁) 0‖ ^ 2 +
        P₂ * ‖effectiveChannel c (singlePinchBeamformer q₁) 1‖ ^ 2 :=
      add_nonneg (mul_nonneg hP₁ (sq_nonneg _)) (mul_nonneg hP₂ (sq_nonneg _))
    linarith [div_nonneg hnn hc.σSq_pos.le]
  apply Real.logb_le_logb_of_le (by norm_num) hpos
  have h0 := mul_le_mul_of_nonneg_left (normSq_effectiveChannel_singlePinch_le_clamp hc q₁ 0) hP₁
  have h1 := mul_le_mul_of_nonneg_left (normSq_effectiveChannel_singlePinch_le_clamp hc q₁ 1) hP₂
  linarith [div_le_div_of_nonneg_right (add_le_add h0 h1) hc.σSq_pos.le]

/-- Clamping any single-pinch coordinate `q₁` onto `[c.x₁, c.x₂]` enlarges the specific uplink
capacity region when `c` is admissible and `0 ≤ P₁`, `0 ≤ P₂`. -/
theorem uplinkSpecificCapacityRegion_singlePinch_subset_clamp {c : WaveguideConfig}
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (q₁ : ℝ) :
    uplinkSpecificCapacityRegion c P₁ P₂ (singlePinchBeamformer q₁) ⊆
      uplinkSpecificCapacityRegion c P₁ P₂ (singlePinchBeamformer (max c.x₁ (min c.x₂ q₁))) := by
  intro r hr
  rw [mem_uplinkSpecificCapacityRegion_iff] at hr ⊢
  exact ⟨hr.1, hr.2.1,
    hr.2.2.1.trans (perUserRate_singlePinch_le_clamp hc hP₁ q₁ 0),
    hr.2.2.2.1.trans (perUserRate_singlePinch_le_clamp hc hP₂ q₁ 1),
    hr.2.2.2.2.trans (sumRateBound_singlePinch_le_clamp hc hP₁ hP₂ q₁)⟩

/-- For `N = 1`, the uplink capacity region equals the convex hull of the specific capacity
regions over the user-projection interval `q₁ ∈ [c.x₁, c.x₂]`. -/
theorem uplinkCapacityRegion_single_eq_convexHull_userIcc {c : WaveguideConfig}
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    uplinkCapacityRegion c 1 P₁ P₂ =
      convexHull ℝ
        (⋃ q₁ ∈ Set.Icc c.x₁ c.x₂,
          uplinkSpecificCapacityRegion c P₁ P₂ (singlePinchBeamformer q₁)) := by
  rw [uplinkCapacityRegion_single_eq_convexHull_Icc]
  apply Set.Subset.antisymm
  · refine convexHull_mono ?_
    intro r hr
    simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hr ⊢
    rcases hr with ⟨q₁, _, hrq⟩
    exact ⟨max c.x₁ (min c.x₂ q₁), clamp_mem_userIcc hc q₁,
      uplinkSpecificCapacityRegion_singlePinch_subset_clamp hc hP₁ hP₂ q₁ hrq⟩
  · refine convexHull_mono ?_
    intro r hr
    simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hr ⊢
    rcases hr with ⟨q₁, hq₁, hrq⟩
    exact ⟨q₁, ⟨hc.q₀_le_x₁.trans hq₁.1, hq₁.2.trans hc.x₂_le_qₘₐₓ⟩, hrq⟩

/-! ### Single-pinch SIC rates and monotonicity on `[x₁, x₂]` -/

/-- Single-pinch achievable rate $f_{\bm{\pi}}^{(1)}(x)$ of the first decoded user under decoding
order `ord` at antenna position `x`. -/
def singlePinchFirstRate (c : WaveguideConfig) (ord : DecodingOrder) (P₁ P₂ x : ℝ) : ℝ :=
  sicFirstRate c (singlePinchBeamformer x) ord P₁ P₂

/-- Definitional unfolding of `singlePinchFirstRate`. -/
lemma singlePinchFirstRate_def (c : WaveguideConfig) (ord : DecodingOrder) (P₁ P₂ x : ℝ) :
    singlePinchFirstRate c ord P₁ P₂ x =
      sicFirstRate c (singlePinchBeamformer x) ord P₁ P₂ := rfl

/-- Single-pinch achievable rate $f_{\bm{\pi}}^{(2)}(x)$ of the second decoded user under decoding
order `ord` at antenna position `x`. -/
def singlePinchSecondRate (c : WaveguideConfig) (ord : DecodingOrder) (P₁ P₂ x : ℝ) : ℝ :=
  sicSecondRate c (singlePinchBeamformer x) ord P₁ P₂

/-- Definitional unfolding of `singlePinchSecondRate`. -/
lemma singlePinchSecondRate_def (c : WaveguideConfig) (ord : DecodingOrder) (P₁ P₂ x : ℝ) :
    singlePinchSecondRate c ord P₁ P₂ x =
      sicSecondRate c (singlePinchBeamformer x) ord P₁ P₂ := rfl

/-- Continuity of the single-pinch embedding `x ↦ singlePinchBeamformer x`. -/
lemma continuous_singlePinchBeamformer : Continuous singlePinchBeamformer :=
  continuous_pi fun _ ↦ continuous_id

/-- Continuity of `x ↦ singlePinchFirstRate c ord P₁ P₂ x` when `c.IsAdmissible`, `0 ≤ P₁`,
and `0 ≤ P₂`. -/
lemma continuous_singlePinchFirstRate (c : WaveguideConfig) (ord : DecodingOrder)
    {P₁ P₂ : ℝ} (hc : c.IsAdmissible) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    Continuous (singlePinchFirstRate c ord P₁ P₂) :=
  (continuous_sicFirstRate c ord hc.d_pos hc.σSq_pos hP₁ hP₂).comp
    continuous_singlePinchBeamformer

/-- Continuity of `x ↦ singlePinchSecondRate c ord P₁ P₂ x` when `c.IsAdmissible`, `0 ≤ P₁`,
and `0 ≤ P₂`. -/
lemma continuous_singlePinchSecondRate (c : WaveguideConfig) (ord : DecodingOrder)
    {P₁ P₂ : ℝ} (hc : c.IsAdmissible) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    Continuous (singlePinchSecondRate c ord P₁ P₂) :=
  (continuous_sicSecondRate c ord hc.d_pos hc.σSq_pos hP₁ hP₂).comp
    continuous_singlePinchBeamformer

lemma normSq_singlePinch_zero_antitoneOn {c : WaveguideConfig} (hc : c.IsAdmissible) :
    AntitoneOn (fun x ↦ ‖effectiveChannel c (singlePinchBeamformer x) 0‖ ^ 2)
      (Set.Icc c.x₁ c.x₂) := by
  intro x hx y hy hxy
  change ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 ≤
    ‖effectiveChannel c (singlePinchBeamformer x) 0‖ ^ 2
  rw [normSq_effectiveChannel_singlePinch c hc.η_pos.le,
    normSq_effectiveChannel_singlePinch c hc.η_pos.le]
  refine div_le_div_of_nonneg_left hc.η_pos.le (hc.lateralDistSq_add_sq_pos 0 x) ?_
  simp only [WaveguideConfig.userX_zero]
  have hx1 : 0 ≤ x - c.x₁ := sub_nonneg.mpr hx.1
  have hy1 : x - c.x₁ ≤ y - c.x₁ := sub_le_sub_right hxy c.x₁
  nlinarith

lemma normSq_singlePinch_one_monotoneOn {c : WaveguideConfig} (hc : c.IsAdmissible) :
    MonotoneOn (fun x ↦ ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2)
      (Set.Icc c.x₁ c.x₂) := by
  intro x hx y hy hxy
  change ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 ≤
    ‖effectiveChannel c (singlePinchBeamformer y) 1‖ ^ 2
  rw [normSq_effectiveChannel_singlePinch c hc.η_pos.le,
    normSq_effectiveChannel_singlePinch c hc.η_pos.le]
  refine div_le_div_of_nonneg_left hc.η_pos.le (hc.lateralDistSq_add_sq_pos 1 y) ?_
  simp only [WaveguideConfig.userX_one]
  have hy2 : 0 ≤ c.x₂ - y := sub_nonneg.mpr hy.2
  have hx2 : c.x₂ - y ≤ c.x₂ - x := sub_le_sub_left hxy c.x₂
  nlinarith

lemma normSq_singlePinch_zero_strictAntiOn {c : WaveguideConfig} (hc : c.IsAdmissible) :
    StrictAntiOn (fun x ↦ ‖effectiveChannel c (singlePinchBeamformer x) 0‖ ^ 2)
      (Set.Icc c.x₁ c.x₂) := by
  intro x hx y hy hxy
  change ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 <
    ‖effectiveChannel c (singlePinchBeamformer x) 0‖ ^ 2
  rw [normSq_effectiveChannel_singlePinch c hc.η_pos.le,
    normSq_effectiveChannel_singlePinch c hc.η_pos.le]
  refine div_lt_div_of_pos_left hc.η_pos (hc.lateralDistSq_add_sq_pos 0 x) ?_
  simp only [WaveguideConfig.userX_zero]
  have hx1 : 0 ≤ x - c.x₁ := sub_nonneg.mpr hx.1
  have hy1 : x - c.x₁ < y - c.x₁ := sub_lt_sub_right hxy c.x₁
  nlinarith

lemma normSq_singlePinch_one_strictMonoOn {c : WaveguideConfig} (hc : c.IsAdmissible) :
    StrictMonoOn (fun x ↦ ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2)
      (Set.Icc c.x₁ c.x₂) := by
  intro x hx y hy hxy
  change ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 <
    ‖effectiveChannel c (singlePinchBeamformer y) 1‖ ^ 2
  rw [normSq_effectiveChannel_singlePinch c hc.η_pos.le,
    normSq_effectiveChannel_singlePinch c hc.η_pos.le]
  refine div_lt_div_of_pos_left hc.η_pos (hc.lateralDistSq_add_sq_pos 1 y) ?_
  simp only [WaveguideConfig.userX_one]
  have hy2 : 0 ≤ c.x₂ - y := sub_nonneg.mpr hy.2
  have hx2 : c.x₂ - y < c.x₂ - x := sub_lt_sub_left hxy c.x₂
  nlinarith

/-- Under `DecodingOrder.orderII`, `singlePinchFirstRate` is antitone on `[c.x₁, c.x₂]`. -/
theorem antitoneOn_singlePinchFirstRate_orderII {c : WaveguideConfig} (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    AntitoneOn (singlePinchFirstRate c .orderII P₁ P₂) (Set.Icc c.x₁ c.x₂) := by
  intro x hx y hy hxy
  rw [singlePinchFirstRate_def, singlePinchFirstRate_def, sicFirstRate_orderII,
    sicFirstRate_orderII]
  have hnum : P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 ≤
      P₁ * ‖effectiveChannel c (singlePinchBeamformer x) 0‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (normSq_singlePinch_zero_antitoneOn hc hx hy hxy) hP₁
  have hden_le : P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 + c.σSq ≤
      P₂ * ‖effectiveChannel c (singlePinchBeamformer y) 1‖ ^ 2 + c.σSq := by
    have h1 := mul_le_mul_of_nonneg_left (normSq_singlePinch_one_monotoneOn hc hx hy hxy) hP₂
    linarith
  have hden_pos : 0 < P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 + c.σSq := by
    linarith [mul_nonneg hP₂ (sq_nonneg ‖effectiveChannel c (singlePinchBeamformer x) 1‖),
      hc.σSq_pos]
  have hnum_nn : 0 ≤ P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 :=
    mul_nonneg hP₁ (sq_nonneg _)
  have harg_pos : 0 < 1 + (P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2) /
      (P₂ * ‖effectiveChannel c (singlePinchBeamformer y) 1‖ ^ 2 + c.σSq) := by
    have hd : 0 < P₂ * ‖effectiveChannel c (singlePinchBeamformer y) 1‖ ^ 2 + c.σSq :=
      lt_of_lt_of_le hden_pos hden_le
    linarith [div_nonneg hnum_nn hd.le]
  apply Real.logb_le_logb_of_le (by norm_num) harg_pos
  linarith [div_le_div₀ (hnum_nn.trans hnum) hnum hden_pos hden_le]

/-- Under `DecodingOrder.orderII`, `singlePinchSecondRate` is monotone on `[c.x₁, c.x₂]`. -/
theorem monotoneOn_singlePinchSecondRate_orderII {c : WaveguideConfig} (hc : c.IsAdmissible)
    (P₁ : ℝ) {P₂ : ℝ} (hP₂ : 0 ≤ P₂) :
    MonotoneOn (singlePinchSecondRate c .orderII P₁ P₂) (Set.Icc c.x₁ c.x₂) := by
  intro x hx y hy hxy
  rw [singlePinchSecondRate_def, singlePinchSecondRate_def, sicSecondRate_orderII,
    sicSecondRate_orderII]
  have hnum : P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 ≤
      P₂ * ‖effectiveChannel c (singlePinchBeamformer y) 1‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (normSq_singlePinch_one_monotoneOn hc hx hy hxy) hP₂
  have harg_pos : 0 < 1 + (P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2) / c.σSq := by
    have hnn : 0 ≤ P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 :=
      mul_nonneg hP₂ (sq_nonneg _)
    linarith [div_nonneg hnn hc.σSq_pos.le]
  apply Real.logb_le_logb_of_le (by norm_num) harg_pos
  linarith [div_le_div_of_nonneg_right hnum hc.σSq_pos.le]

/-- Under `DecodingOrder.orderI`, `singlePinchFirstRate` is monotone on `[c.x₁, c.x₂]`. -/
theorem monotoneOn_singlePinchFirstRate_orderI {c : WaveguideConfig} (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    MonotoneOn (singlePinchFirstRate c .orderI P₁ P₂) (Set.Icc c.x₁ c.x₂) := by
  intro x hx y hy hxy
  rw [singlePinchFirstRate_def, singlePinchFirstRate_def, sicFirstRate_orderI, sicFirstRate_orderI]
  have hnum : P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 ≤
      P₂ * ‖effectiveChannel c (singlePinchBeamformer y) 1‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (normSq_singlePinch_one_monotoneOn hc hx hy hxy) hP₂
  have hden_le : P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 + c.σSq ≤
      P₁ * ‖effectiveChannel c (singlePinchBeamformer x) 0‖ ^ 2 + c.σSq := by
    have h1 := mul_le_mul_of_nonneg_left (normSq_singlePinch_zero_antitoneOn hc hx hy hxy) hP₁
    linarith
  have hden_pos : 0 < P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 + c.σSq := by
    linarith [mul_nonneg hP₁ (sq_nonneg ‖effectiveChannel c (singlePinchBeamformer y) 0‖),
      hc.σSq_pos]
  have hnum_nn : 0 ≤ P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 :=
    mul_nonneg hP₂ (sq_nonneg _)
  have harg_pos : 0 < 1 + (P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2) /
      (P₁ * ‖effectiveChannel c (singlePinchBeamformer x) 0‖ ^ 2 + c.σSq) := by
    have hd : 0 < P₁ * ‖effectiveChannel c (singlePinchBeamformer x) 0‖ ^ 2 + c.σSq :=
      lt_of_lt_of_le hden_pos hden_le
    linarith [div_nonneg hnum_nn hd.le]
  apply Real.logb_le_logb_of_le (by norm_num) harg_pos
  linarith [div_le_div₀ (hnum_nn.trans hnum) hnum hden_pos hden_le]

/-- Under `DecodingOrder.orderI`, `singlePinchSecondRate` is antitone on `[c.x₁, c.x₂]`. -/
theorem antitoneOn_singlePinchSecondRate_orderI {c : WaveguideConfig} (hc : c.IsAdmissible)
    {P₁ : ℝ} (P₂ : ℝ) (hP₁ : 0 ≤ P₁) :
    AntitoneOn (singlePinchSecondRate c .orderI P₁ P₂) (Set.Icc c.x₁ c.x₂) := by
  intro x hx y hy hxy
  rw [singlePinchSecondRate_def, singlePinchSecondRate_def, sicSecondRate_orderI,
    sicSecondRate_orderI]
  have hnum : P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 ≤
      P₁ * ‖effectiveChannel c (singlePinchBeamformer x) 0‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (normSq_singlePinch_zero_antitoneOn hc hx hy hxy) hP₁
  have harg_pos : 0 < 1 + (P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2) / c.σSq := by
    have hnn : 0 ≤ P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 :=
      mul_nonneg hP₁ (sq_nonneg _)
    linarith [div_nonneg hnn hc.σSq_pos.le]
  apply Real.logb_le_logb_of_le (by norm_num) harg_pos
  linarith [div_le_div_of_nonneg_right hnum hc.σSq_pos.le]

/-- Under `DecodingOrder.orderII`, `singlePinchFirstRate` is strictly antitone on `[c.x₁, c.x₂]`
whenever `0 < P₁` and `0 ≤ P₂`. -/
theorem strictAntiOn_singlePinchFirstRate_orderII {c : WaveguideConfig} (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) :
    StrictAntiOn (singlePinchFirstRate c .orderII P₁ P₂) (Set.Icc c.x₁ c.x₂) := by
  intro x hx y hy hxy
  rw [singlePinchFirstRate_def, singlePinchFirstRate_def, sicFirstRate_orderII,
    sicFirstRate_orderII]
  have hnum : P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 <
      P₁ * ‖effectiveChannel c (singlePinchBeamformer x) 0‖ ^ 2 :=
    mul_lt_mul_of_pos_left (normSq_singlePinch_zero_strictAntiOn hc hx hy hxy) hP₁
  have hden_le : P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 + c.σSq ≤
      P₂ * ‖effectiveChannel c (singlePinchBeamformer y) 1‖ ^ 2 + c.σSq := by
    have h1 := mul_le_mul_of_nonneg_left (normSq_singlePinch_one_monotoneOn hc hx hy hxy.le) hP₂
    linarith
  have hden_x : 0 < P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 + c.σSq := by
    linarith [mul_nonneg hP₂ (sq_nonneg ‖effectiveChannel c (singlePinchBeamformer x) 1‖),
      hc.σSq_pos]
  have hden_y : 0 < P₂ * ‖effectiveChannel c (singlePinchBeamformer y) 1‖ ^ 2 + c.σSq :=
    lt_of_lt_of_le hden_x hden_le
  have hnum_y_nn : 0 ≤ P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 :=
    mul_nonneg hP₁.le (sq_nonneg _)
  have hdiv_le : (P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2) /
      (P₂ * ‖effectiveChannel c (singlePinchBeamformer y) 1‖ ^ 2 + c.σSq) ≤
      (P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2) /
      (P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 + c.σSq) :=
    div_le_div_of_nonneg_left hnum_y_nn hden_x hden_le
  have hdiv_lt : (P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2) /
      (P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 + c.σSq) <
      (P₁ * ‖effectiveChannel c (singlePinchBeamformer x) 0‖ ^ 2) /
      (P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 + c.σSq) :=
    div_lt_div_of_pos_right hnum hden_x
  have harg_pos : 0 < 1 + (P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2) /
      (P₂ * ‖effectiveChannel c (singlePinchBeamformer y) 1‖ ^ 2 + c.σSq) := by
    linarith [div_nonneg hnum_y_nn hden_y.le]
  exact Real.logb_lt_logb (by norm_num) harg_pos (by linarith)

/-- Under `DecodingOrder.orderII`, `singlePinchSecondRate` is strictly monotone on `[c.x₁, c.x₂]`
whenever `0 < P₂`. -/
theorem strictMonoOn_singlePinchSecondRate_orderII {c : WaveguideConfig} (hc : c.IsAdmissible)
    (P₁ : ℝ) {P₂ : ℝ} (hP₂ : 0 < P₂) :
    StrictMonoOn (singlePinchSecondRate c .orderII P₁ P₂) (Set.Icc c.x₁ c.x₂) := by
  intro x hx y hy hxy
  rw [singlePinchSecondRate_def, singlePinchSecondRate_def, sicSecondRate_orderII,
    sicSecondRate_orderII]
  have hnum : P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 <
      P₂ * ‖effectiveChannel c (singlePinchBeamformer y) 1‖ ^ 2 :=
    mul_lt_mul_of_pos_left (normSq_singlePinch_one_strictMonoOn hc hx hy hxy) hP₂
  have harg_pos : 0 < 1 + (P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2) / c.σSq := by
    have hnn : 0 ≤ P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 :=
      mul_nonneg hP₂.le (sq_nonneg _)
    linarith [div_nonneg hnn hc.σSq_pos.le]
  exact Real.logb_lt_logb (by norm_num) harg_pos
    (by linarith [div_lt_div_of_pos_right hnum hc.σSq_pos])

/-- Under `DecodingOrder.orderI`, `singlePinchFirstRate` is strictly monotone on `[c.x₁, c.x₂]`
whenever `0 ≤ P₁` and `0 < P₂`. -/
theorem strictMonoOn_singlePinchFirstRate_orderI {c : WaveguideConfig} (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 < P₂) :
    StrictMonoOn (singlePinchFirstRate c .orderI P₁ P₂) (Set.Icc c.x₁ c.x₂) := by
  intro x hx y hy hxy
  rw [singlePinchFirstRate_def, singlePinchFirstRate_def, sicFirstRate_orderI, sicFirstRate_orderI]
  have hnum : P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 <
      P₂ * ‖effectiveChannel c (singlePinchBeamformer y) 1‖ ^ 2 :=
    mul_lt_mul_of_pos_left (normSq_singlePinch_one_strictMonoOn hc hx hy hxy) hP₂
  have hden_le : P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 + c.σSq ≤
      P₁ * ‖effectiveChannel c (singlePinchBeamformer x) 0‖ ^ 2 + c.σSq := by
    have h1 := mul_le_mul_of_nonneg_left (normSq_singlePinch_zero_antitoneOn hc hx hy hxy.le) hP₁
    linarith
  have hden_y : 0 < P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 + c.σSq := by
    linarith [mul_nonneg hP₁ (sq_nonneg ‖effectiveChannel c (singlePinchBeamformer y) 0‖),
      hc.σSq_pos]
  have hden_x : 0 < P₁ * ‖effectiveChannel c (singlePinchBeamformer x) 0‖ ^ 2 + c.σSq :=
    lt_of_lt_of_le hden_y hden_le
  have hnum_x_nn : 0 ≤ P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2 :=
    mul_nonneg hP₂.le (sq_nonneg _)
  have hdiv_le : (P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2) /
      (P₁ * ‖effectiveChannel c (singlePinchBeamformer x) 0‖ ^ 2 + c.σSq) ≤
      (P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2) /
      (P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 + c.σSq) :=
    div_le_div_of_nonneg_left hnum_x_nn hden_y hden_le
  have hdiv_lt : (P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2) /
      (P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 + c.σSq) <
      (P₂ * ‖effectiveChannel c (singlePinchBeamformer y) 1‖ ^ 2) /
      (P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 + c.σSq) :=
    div_lt_div_of_pos_right hnum hden_y
  have harg_pos : 0 < 1 + (P₂ * ‖effectiveChannel c (singlePinchBeamformer x) 1‖ ^ 2) /
      (P₁ * ‖effectiveChannel c (singlePinchBeamformer x) 0‖ ^ 2 + c.σSq) := by
    linarith [div_nonneg hnum_x_nn hden_x.le]
  exact Real.logb_lt_logb (by norm_num) harg_pos (by linarith)

/-- Under `DecodingOrder.orderI`, `singlePinchSecondRate` is strictly antitone on `[c.x₁, c.x₂]`
whenever `0 < P₁`. -/
theorem strictAntiOn_singlePinchSecondRate_orderI {c : WaveguideConfig} (hc : c.IsAdmissible)
    {P₁ : ℝ} (P₂ : ℝ) (hP₁ : 0 < P₁) :
    StrictAntiOn (singlePinchSecondRate c .orderI P₁ P₂) (Set.Icc c.x₁ c.x₂) := by
  intro x hx y hy hxy
  rw [singlePinchSecondRate_def, singlePinchSecondRate_def, sicSecondRate_orderI,
    sicSecondRate_orderI]
  have hnum : P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 <
      P₁ * ‖effectiveChannel c (singlePinchBeamformer x) 0‖ ^ 2 :=
    mul_lt_mul_of_pos_left (normSq_singlePinch_zero_strictAntiOn hc hx hy hxy) hP₁
  have harg_pos : 0 < 1 + (P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2) / c.σSq := by
    have hnn : 0 ≤ P₁ * ‖effectiveChannel c (singlePinchBeamformer y) 0‖ ^ 2 :=
      mul_nonneg hP₁.le (sq_nonneg _)
    linarith [div_nonneg hnn hc.σSq_pos.le]
  exact Real.logb_lt_logb (by norm_num) harg_pos
    (by linarith [div_lt_div_of_pos_right hnum hc.σSq_pos])

/-! ### General 1D antitone-monotone max-min helper -/

/-- For an antitone continuous function `fDec` and a monotone continuous function `fInc` on a
nonempty closed interval `[a, b]`, there exists a maximizer `xOpt ∈ [a, b]` of
`fun x ↦ min (fDec x) (fInc x)` given by `a` when `fInc a > fDec a`, by `b` when
`fDec b > fInc b`, and by an interior crossing point `fInc xOpt = fDec xOpt` otherwise. -/
theorem exists_isMaxOn_min_antitone_monotone {a b : ℝ} (hab : a ≤ b)
    (fDec fInc : ℝ → ℝ) (hfDec_cont : ContinuousOn fDec (Set.Icc a b))
    (hfInc_cont : ContinuousOn fInc (Set.Icc a b))
    (hfDec : AntitoneOn fDec (Set.Icc a b)) (hfInc : MonotoneOn fInc (Set.Icc a b)) :
    ∃ xOpt ∈ Set.Icc a b,
      (fInc a > fDec a → xOpt = a) ∧
      (fDec b > fInc b → xOpt = b) ∧
      (¬ fInc a > fDec a → ¬ fDec b > fInc b → fInc xOpt = fDec xOpt) ∧
      IsMaxOn (fun x ↦ min (fDec x) (fInc x)) (Set.Icc a b) xOpt := by
  by_cases h1 : fInc a > fDec a
  · refine ⟨a, ⟨le_rfl, hab⟩, fun _ ↦ rfl, fun h2' ↦ absurd h2' (not_lt.mpr
        ((hfDec ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab).trans
          (h1.le.trans (hfInc ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)))),
      fun hn _ ↦ False.elim (hn h1), fun x hx ↦ ?_⟩
    dsimp only
    have hdec : fDec x ≤ fDec a := hfDec ⟨le_rfl, hab⟩ hx hx.1
    have hmin_a : min (fDec a) (fInc a) = fDec a := min_eq_left h1.le
    rw [hmin_a]
    exact (min_le_left _ _).trans hdec
  · by_cases h2 : fDec b > fInc b
    · refine ⟨b, ⟨hab, le_rfl⟩, fun h1' ↦ False.elim (h1 h1'), fun _ ↦ rfl,
        fun _ hn ↦ False.elim (hn h2), fun x hx ↦ ?_⟩
      dsimp only
      have hinc : fInc x ≤ fInc b := hfInc hx ⟨hab, le_rfl⟩ hx.2
      have hmin_b : min (fDec b) (fInc b) = fInc b := min_eq_right h2.le
      rw [hmin_b]
      exact (min_le_right _ _).trans hinc
    · have hga : fInc a - fDec a ≤ 0 := sub_nonpos.mpr (not_lt.mp h1)
      have hgb : 0 ≤ fInc b - fDec b := sub_nonneg.mpr (not_lt.mp h2)
      obtain ⟨xOpt, hxOpt, hroot⟩ :=
        intermediate_value_Icc hab (hfInc_cont.sub hfDec_cont) ⟨hga, hgb⟩
      have heq : fInc xOpt = fDec xOpt := sub_eq_zero.mp hroot
      refine ⟨xOpt, hxOpt, fun h1' ↦ False.elim (h1 h1'), fun h2' ↦ False.elim (h2 h2'),
        fun _ _ ↦ heq, fun x hx ↦ ?_⟩
      dsimp only
      have hmin_star : min (fDec xOpt) (fInc xOpt) = fDec xOpt := min_eq_left heq.ge
      rw [hmin_star]
      rcases le_total x xOpt with hle | hge
      · exact (min_le_right _ _).trans ((hfInc hx hxOpt hle).trans_eq heq)
      · exact (min_le_left _ _).trans (hfDec hxOpt hx hge)

/-- Canonical selector choosing a maximizer of `min (fDec x) (fInc x)` on `[a, b]` from
`exists_isMaxOn_min_antitone_monotone`. -/
noncomputable def argmaxMinAntitoneMonotone {a b : ℝ} (hab : a ≤ b)
    (fDec fInc : ℝ → ℝ) (hfDec_cont : ContinuousOn fDec (Set.Icc a b))
    (hfInc_cont : ContinuousOn fInc (Set.Icc a b))
    (hfDec : AntitoneOn fDec (Set.Icc a b)) (hfInc : MonotoneOn fInc (Set.Icc a b)) : ℝ :=
  (exists_isMaxOn_min_antitone_monotone hab fDec fInc hfDec_cont hfInc_cont hfDec hfInc).choose

/-- Definitional unfolding of `argmaxMinAntitoneMonotone`. -/
lemma argmaxMinAntitoneMonotone_def {a b : ℝ} (hab : a ≤ b)
    (fDec fInc : ℝ → ℝ) (hfDec_cont : ContinuousOn fDec (Set.Icc a b))
    (hfInc_cont : ContinuousOn fInc (Set.Icc a b))
    (hfDec : AntitoneOn fDec (Set.Icc a b)) (hfInc : MonotoneOn fInc (Set.Icc a b)) :
    argmaxMinAntitoneMonotone hab fDec fInc hfDec_cont hfInc_cont hfDec hfInc =
      (exists_isMaxOn_min_antitone_monotone hab fDec fInc
        hfDec_cont hfInc_cont hfDec hfInc).choose := rfl

lemma argmaxMinAntitoneMonotone_spec {a b : ℝ} (hab : a ≤ b)
    (fDec fInc : ℝ → ℝ) (hfDec_cont : ContinuousOn fDec (Set.Icc a b))
    (hfInc_cont : ContinuousOn fInc (Set.Icc a b))
    (hfDec : AntitoneOn fDec (Set.Icc a b)) (hfInc : MonotoneOn fInc (Set.Icc a b)) :
    let xOpt := argmaxMinAntitoneMonotone hab fDec fInc hfDec_cont hfInc_cont hfDec hfInc
    xOpt ∈ Set.Icc a b ∧
      (fInc a > fDec a → xOpt = a) ∧
      (fDec b > fInc b → xOpt = b) ∧
      (¬ fInc a > fDec a → ¬ fDec b > fInc b → fInc xOpt = fDec xOpt) ∧
      IsMaxOn (fun x ↦ min (fDec x) (fInc x)) (Set.Icc a b) xOpt :=
  (exists_isMaxOn_min_antitone_monotone hab fDec fInc hfDec_cont hfInc_cont hfDec hfInc).choose_spec

/-! ### Closed-form single-pinch uplink rate-profile solution (Theorem 1) -/

/-- Feasibility predicate for the single-pinch rate-profile optimization problem on `[c.x₁, c.x₂]`:
$q_1 \in [x_1, x_2]$, $R \ge 0$, $(1 - \alpha) R \le f_{\bm{\pi}}^{(1)}(q_1)$, and
$\alpha R \le f_{\bm{\pi}}^{(2)}(q_1)$. -/
def IsSinglePinchRateProfileFeasible (c : WaveguideConfig) (ord : DecodingOrder)
    (α P₁ P₂ q₁ R : ℝ) : Prop :=
  q₁ ∈ Set.Icc c.x₁ c.x₂ ∧ 0 ≤ R ∧
    (1 - α) * R ≤ singlePinchFirstRate c ord P₁ P₂ q₁ ∧
    α * R ≤ singlePinchSecondRate c ord P₁ P₂ q₁

/-- Definitional unfolding of `IsSinglePinchRateProfileFeasible`. -/
lemma isSinglePinchRateProfileFeasible_def (c : WaveguideConfig) (ord : DecodingOrder)
    (α P₁ P₂ q₁ R : ℝ) :
    IsSinglePinchRateProfileFeasible c ord α P₁ P₂ q₁ R ↔
      q₁ ∈ Set.Icc c.x₁ c.x₂ ∧ 0 ≤ R ∧
        (1 - α) * R ≤ singlePinchFirstRate c ord P₁ P₂ q₁ ∧
        α * R ≤ singlePinchSecondRate c ord P₁ P₂ q₁ := Iff.rfl

/-- Equivalence characterization of `IsSinglePinchRateProfileFeasible`. -/
@[simp, grind =] theorem isSinglePinchRateProfileFeasible_iff (c : WaveguideConfig)
    (ord : DecodingOrder) (α P₁ P₂ q₁ R : ℝ) :
    IsSinglePinchRateProfileFeasible c ord α P₁ P₂ q₁ R ↔
      q₁ ∈ Set.Icc c.x₁ c.x₂ ∧ 0 ≤ R ∧
        (1 - α) * R ≤ singlePinchFirstRate c ord P₁ P₂ q₁ ∧
        α * R ≤ singlePinchSecondRate c ord P₁ P₂ q₁ := Iff.rfl

/-- Optimality predicate for the single-pinch rate-profile optimization problem on `[c.x₁, c.x₂]`.
-/
def IsSinglePinchRateProfileOptimal (c : WaveguideConfig) (ord : DecodingOrder)
    (α P₁ P₂ q₁ R : ℝ) : Prop :=
  IsSinglePinchRateProfileFeasible c ord α P₁ P₂ q₁ R ∧
    ∀ q₁' R' : ℝ, IsSinglePinchRateProfileFeasible c ord α P₁ P₂ q₁' R' → R' ≤ R

/-- Definitional unfolding of `IsSinglePinchRateProfileOptimal`. -/
lemma isSinglePinchRateProfileOptimal_def (c : WaveguideConfig) (ord : DecodingOrder)
    (α P₁ P₂ q₁ R : ℝ) :
    IsSinglePinchRateProfileOptimal c ord α P₁ P₂ q₁ R ↔
      IsSinglePinchRateProfileFeasible c ord α P₁ P₂ q₁ R ∧
        ∀ q₁' R' : ℝ, IsSinglePinchRateProfileFeasible c ord α P₁ P₂ q₁' R' → R' ≤ R :=
  Iff.rfl

/-- Equivalence characterization of `IsSinglePinchRateProfileOptimal`. -/
@[simp, grind =] theorem isSinglePinchRateProfileOptimal_iff (c : WaveguideConfig)
    (ord : DecodingOrder) (α P₁ P₂ q₁ R : ℝ) :
    IsSinglePinchRateProfileOptimal c ord α P₁ P₂ q₁ R ↔
      IsSinglePinchRateProfileFeasible c ord α P₁ P₂ q₁ R ∧
        ∀ q₁' R' : ℝ, IsSinglePinchRateProfileFeasible c ord α P₁ P₂ q₁' R' → R' ≤ R :=
  Iff.rfl

/-- Closed-form optimal antenna position $q_{\bm{\pi}^{\mathrm{II}}}^{\alpha}$ under decoding
order $\bm{\pi}^{\mathrm{II}} = [1, 2]^{\mathsf{T}}$ for `α ∈ [0, 1]`. -/
noncomputable def singlePinchOptPosOrderII (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (α : ℝ) : ℝ :=
  if hα0 : α ≤ 0 then c.x₁
  else if hα1 : 1 ≤ α then c.x₂
  else
    let hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hα0, lt_of_not_ge hα1⟩
    argmaxMinAntitoneMonotone hc.x₁_le_x₂
      (fun x ↦ (1 - α)⁻¹ * singlePinchFirstRate c .orderII P₁ P₂ x)
      (fun x ↦ α⁻¹ * singlePinchSecondRate c .orderII P₁ P₂ x)
      ((continuous_const.mul (continuous_singlePinchFirstRate c .orderII hc hP₁ hP₂)).continuousOn)
      ((continuous_const.mul (continuous_singlePinchSecondRate c .orderII hc hP₁ hP₂)).continuousOn)
      (fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left
        (antitoneOn_singlePinchFirstRate_orderII hc hP₁ hP₂ hx hy hxy)
        (inv_nonneg.mpr (sub_nonneg.mpr hα.2.le)))
      (fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left
        (monotoneOn_singlePinchSecondRate_orderII hc P₁ hP₂ hx hy hxy)
        (inv_nonneg.mpr hα.1.le))

/-- Definitional unfolding of `singlePinchOptPosOrderII`. -/
lemma singlePinchOptPosOrderII_def (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (α : ℝ) :
    singlePinchOptPosOrderII c hc hP₁ hP₂ α =
      if hα0 : α ≤ 0 then c.x₁
      else if hα1 : 1 ≤ α then c.x₂
      else
        let hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hα0, lt_of_not_ge hα1⟩
        argmaxMinAntitoneMonotone hc.x₁_le_x₂
          (fun x ↦ (1 - α)⁻¹ * singlePinchFirstRate c .orderII P₁ P₂ x)
          (fun x ↦ α⁻¹ * singlePinchSecondRate c .orderII P₁ P₂ x)
          ((continuous_const.mul
            (continuous_singlePinchFirstRate c .orderII hc hP₁ hP₂)).continuousOn)
          ((continuous_const.mul
            (continuous_singlePinchSecondRate c .orderII hc hP₁ hP₂)).continuousOn)
          (fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left
            (antitoneOn_singlePinchFirstRate_orderII hc hP₁ hP₂ hx hy hxy)
            (inv_nonneg.mpr (sub_nonneg.mpr hα.2.le)))
          (fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left
            (monotoneOn_singlePinchSecondRate_orderII hc P₁ hP₂ hx hy hxy)
            (inv_nonneg.mpr hα.1.le)) := rfl

/-- Closed-form optimal antenna position $q_{\bm{\pi}^{\mathrm{I}}}^{\alpha}$ under decoding
order $\bm{\pi}^{\mathrm{I}} = [2, 1]^{\mathsf{T}}$ for `α ∈ [0, 1]`. -/
noncomputable def singlePinchOptPosOrderI (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (α : ℝ) : ℝ :=
  if hα0 : α ≤ 0 then c.x₂
  else if hα1 : 1 ≤ α then c.x₁
  else
    let hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hα0, lt_of_not_ge hα1⟩
    argmaxMinAntitoneMonotone hc.x₁_le_x₂
      (fun x ↦ α⁻¹ * singlePinchSecondRate c .orderI P₁ P₂ x)
      (fun x ↦ (1 - α)⁻¹ * singlePinchFirstRate c .orderI P₁ P₂ x)
      ((continuous_const.mul (continuous_singlePinchSecondRate c .orderI hc hP₁ hP₂)).continuousOn)
      ((continuous_const.mul (continuous_singlePinchFirstRate c .orderI hc hP₁ hP₂)).continuousOn)
      (fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left
        (antitoneOn_singlePinchSecondRate_orderI hc P₂ hP₁ hx hy hxy)
        (inv_nonneg.mpr hα.1.le))
      (fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left
        (monotoneOn_singlePinchFirstRate_orderI hc hP₁ hP₂ hx hy hxy)
        (inv_nonneg.mpr (sub_nonneg.mpr hα.2.le)))

/-- Definitional unfolding of `singlePinchOptPosOrderI`. -/
lemma singlePinchOptPosOrderI_def (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (α : ℝ) :
    singlePinchOptPosOrderI c hc hP₁ hP₂ α =
      if hα0 : α ≤ 0 then c.x₂
      else if hα1 : 1 ≤ α then c.x₁
      else
        let hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hα0, lt_of_not_ge hα1⟩
        argmaxMinAntitoneMonotone hc.x₁_le_x₂
          (fun x ↦ α⁻¹ * singlePinchSecondRate c .orderI P₁ P₂ x)
          (fun x ↦ (1 - α)⁻¹ * singlePinchFirstRate c .orderI P₁ P₂ x)
          ((continuous_const.mul
            (continuous_singlePinchSecondRate c .orderI hc hP₁ hP₂)).continuousOn)
          ((continuous_const.mul
            (continuous_singlePinchFirstRate c .orderI hc hP₁ hP₂)).continuousOn)
          (fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left
            (antitoneOn_singlePinchSecondRate_orderI hc P₂ hP₁ hx hy hxy)
            (inv_nonneg.mpr hα.1.le))
          (fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left
            (monotoneOn_singlePinchFirstRate_orderI hc hP₁ hP₂ hx hy hxy)
            (inv_nonneg.mpr (sub_nonneg.mpr hα.2.le))) := rfl

/-- Unified closed-form optimal antenna position $q_{\bm{\pi}}^{\alpha}$ for any decoding order
`ord` and rate-profile factor `α ∈ [0, 1]`. -/
noncomputable def singlePinchOptPos (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ord : DecodingOrder) (α : ℝ) : ℝ :=
  match ord with
  | .orderI => singlePinchOptPosOrderI c hc hP₁ hP₂ α
  | .orderII => singlePinchOptPosOrderII c hc hP₁ hP₂ α

/-- Definitional unfolding of `singlePinchOptPos`. -/
lemma singlePinchOptPos_def (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ord : DecodingOrder) (α : ℝ) :
    singlePinchOptPos c hc hP₁ hP₂ ord α =
      match ord with
      | .orderI => singlePinchOptPosOrderI c hc hP₁ hP₂ α
      | .orderII => singlePinchOptPosOrderII c hc hP₁ hP₂ α := rfl

/-- `singlePinchOptPosOrderII` always lies in `[c.x₁, c.x₂]`. -/
theorem singlePinchOptPosOrderII_mem_Icc (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (α : ℝ) :
    singlePinchOptPosOrderII c hc hP₁ hP₂ α ∈ Set.Icc c.x₁ c.x₂ := by
  dsimp only [singlePinchOptPosOrderII]
  split_ifs
  · exact ⟨le_rfl, hc.x₁_le_x₂⟩
  · exact ⟨hc.x₁_le_x₂, le_rfl⟩
  · exact (argmaxMinAntitoneMonotone_spec _ _ _ _ _ _ _).1

/-- `singlePinchOptPosOrderI` always lies in `[c.x₁, c.x₂]`. -/
theorem singlePinchOptPosOrderI_mem_Icc (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (α : ℝ) :
    singlePinchOptPosOrderI c hc hP₁ hP₂ α ∈ Set.Icc c.x₁ c.x₂ := by
  dsimp only [singlePinchOptPosOrderI]
  split_ifs
  · exact ⟨hc.x₁_le_x₂, le_rfl⟩
  · exact ⟨le_rfl, hc.x₁_le_x₂⟩
  · exact (argmaxMinAntitoneMonotone_spec _ _ _ _ _ _ _).1

/-- `singlePinchOptPos` always lies in `[c.x₁, c.x₂]`. -/
theorem singlePinchOptPos_mem_Icc (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ord : DecodingOrder) (α : ℝ) :
    singlePinchOptPos c hc hP₁ hP₂ ord α ∈ Set.Icc c.x₁ c.x₂ := by
  cases ord
  · exact singlePinchOptPosOrderI_mem_Icc c hc hP₁ hP₂ α
  · exact singlePinchOptPosOrderII_mem_Icc c hc hP₁ hP₂ α

/-- First closed-form branch of `singlePinchOptPosOrderII` for `α ∈ (0, 1)`: when
$\alpha^{-1} f_{\bm{\pi}^{\mathrm{II}}}^{(2)}(x_1) > (1-\alpha)^{-1}
f_{\bm{\pi}^{\mathrm{II}}}^{(1)}(x_1)$, the optimal position is `c.x₁`. -/
theorem singlePinchOptPosOrderII_eq_x₁_of_gt (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hgt : α⁻¹ * singlePinchSecondRate c .orderII P₁ P₂ c.x₁ >
      (1 - α)⁻¹ * singlePinchFirstRate c .orderII P₁ P₂ c.x₁) :
    singlePinchOptPosOrderII c hc hP₁ hP₂ α = c.x₁ := by
  dsimp only [singlePinchOptPosOrderII]
  split_ifs with h0 h1
  · linarith [hα.1]
  · linarith [hα.2]
  · exact (argmaxMinAntitoneMonotone_spec _ _ _ _ _ _ _).2.1 hgt

/-- Second closed-form branch of `singlePinchOptPosOrderII` for `α ∈ (0, 1)`: when
$(1-\alpha)^{-1} f_{\bm{\pi}^{\mathrm{II}}}^{(1)}(x_2) > \alpha^{-1}
f_{\bm{\pi}^{\mathrm{II}}}^{(2)}(x_2)$, the optimal position is `c.x₂`. -/
theorem singlePinchOptPosOrderII_eq_x₂_of_gt (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hgt : (1 - α)⁻¹ * singlePinchFirstRate c .orderII P₁ P₂ c.x₂ >
      α⁻¹ * singlePinchSecondRate c .orderII P₁ P₂ c.x₂) :
    singlePinchOptPosOrderII c hc hP₁ hP₂ α = c.x₂ := by
  dsimp only [singlePinchOptPosOrderII]
  split_ifs with h0 h1'
  · linarith [hα.1]
  · linarith [hα.2]
  · exact (argmaxMinAntitoneMonotone_spec _ _ _ _ _ _ _).2.2.1 hgt

/-- Interior equalization branch of `singlePinchOptPosOrderII` for `α ∈ (0, 1)`: when neither
endpoint branch holds, `singlePinchOptPosOrderII` solves
$\alpha^{-1} f_{\bm{\pi}^{\mathrm{II}}}^{(2)}(x) = (1-\alpha)^{-1}
f_{\bm{\pi}^{\mathrm{II}}}^{(1)}(x)$ on `[c.x₁, c.x₂]`. -/
theorem singlePinchOptPosOrderII_eq_of_else (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : ¬ (α⁻¹ * singlePinchSecondRate c .orderII P₁ P₂ c.x₁ >
      (1 - α)⁻¹ * singlePinchFirstRate c .orderII P₁ P₂ c.x₁))
    (h2 : ¬ ((1 - α)⁻¹ * singlePinchFirstRate c .orderII P₁ P₂ c.x₂ >
      α⁻¹ * singlePinchSecondRate c .orderII P₁ P₂ c.x₂)) :
    α⁻¹ * singlePinchSecondRate c .orderII P₁ P₂ (singlePinchOptPosOrderII c hc hP₁ hP₂ α) =
      (1 - α)⁻¹ * singlePinchFirstRate c .orderII P₁ P₂
        (singlePinchOptPosOrderII c hc hP₁ hP₂ α) := by
  dsimp only [singlePinchOptPosOrderII]
  split_ifs with h0 h1'
  · linarith [hα.1]
  · linarith [hα.2]
  · exact (argmaxMinAntitoneMonotone_spec hc.x₁_le_x₂
      (fun x ↦ (1 - α)⁻¹ * singlePinchFirstRate c .orderII P₁ P₂ x)
      (fun x ↦ α⁻¹ * singlePinchSecondRate c .orderII P₁ P₂ x) _ _ _ _).2.2.2.1 h1 h2

/-- First closed-form branch of `singlePinchOptPosOrderI` for `α ∈ (0, 1)`: when
$(1-\alpha)^{-1} f_{\bm{\pi}^{\mathrm{I}}}^{(1)}(x_1) > \alpha^{-1}
f_{\bm{\pi}^{\mathrm{I}}}^{(2)}(x_1)$, the optimal position is `c.x₁`. -/
theorem singlePinchOptPosOrderI_eq_x₁_of_gt (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hgt : (1 - α)⁻¹ * singlePinchFirstRate c .orderI P₁ P₂ c.x₁ >
      α⁻¹ * singlePinchSecondRate c .orderI P₁ P₂ c.x₁) :
    singlePinchOptPosOrderI c hc hP₁ hP₂ α = c.x₁ := by
  dsimp only [singlePinchOptPosOrderI]
  split_ifs with h0 h1
  · linarith [hα.1]
  · linarith [hα.2]
  · exact (argmaxMinAntitoneMonotone_spec _ _ _ _ _ _ _).2.1 hgt

/-- Second closed-form branch of `singlePinchOptPosOrderI` for `α ∈ (0, 1)`: when
$\alpha^{-1} f_{\bm{\pi}^{\mathrm{I}}}^{(2)}(x_2) > (1-\alpha)^{-1}
f_{\bm{\pi}^{\mathrm{I}}}^{(1)}(x_2)$, the optimal position is `c.x₂`. -/
theorem singlePinchOptPosOrderI_eq_x₂_of_gt (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hgt : α⁻¹ * singlePinchSecondRate c .orderI P₁ P₂ c.x₂ >
      (1 - α)⁻¹ * singlePinchFirstRate c .orderI P₁ P₂ c.x₂) :
    singlePinchOptPosOrderI c hc hP₁ hP₂ α = c.x₂ := by
  dsimp only [singlePinchOptPosOrderI]
  split_ifs with h0 h1'
  · linarith [hα.1]
  · linarith [hα.2]
  · exact (argmaxMinAntitoneMonotone_spec _ _ _ _ _ _ _).2.2.1 hgt

/-- Interior equalization branch of `singlePinchOptPosOrderI` for `α ∈ (0, 1)`: when neither
endpoint branch holds, `singlePinchOptPosOrderI` solves
$(1-\alpha)^{-1} f_{\bm{\pi}^{\mathrm{I}}}^{(1)}(x) = \alpha^{-1}
f_{\bm{\pi}^{\mathrm{I}}}^{(2)}(x)$ on `[c.x₁, c.x₂]`. -/
theorem singlePinchOptPosOrderI_eq_of_else (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : ¬ ((1 - α)⁻¹ * singlePinchFirstRate c .orderI P₁ P₂ c.x₁ >
      α⁻¹ * singlePinchSecondRate c .orderI P₁ P₂ c.x₁))
    (h2 : ¬ (α⁻¹ * singlePinchSecondRate c .orderI P₁ P₂ c.x₂ >
      (1 - α)⁻¹ * singlePinchFirstRate c .orderI P₁ P₂ c.x₂)) :
    (1 - α)⁻¹ * singlePinchFirstRate c .orderI P₁ P₂ (singlePinchOptPosOrderI c hc hP₁ hP₂ α) =
      α⁻¹ * singlePinchSecondRate c .orderI P₁ P₂
        (singlePinchOptPosOrderI c hc hP₁ hP₂ α) := by
  dsimp only [singlePinchOptPosOrderI]
  split_ifs with h0 h1'
  · linarith [hα.1]
  · linarith [hα.2]
  · exact (argmaxMinAntitoneMonotone_spec hc.x₁_le_x₂
      (fun x ↦ α⁻¹ * singlePinchSecondRate c .orderI P₁ P₂ x)
      (fun x ↦ (1 - α)⁻¹ * singlePinchFirstRate c .orderI P₁ P₂ x) _ _ _ _).2.2.2.1 h1 h2

lemma strictAnti_strictMono_crossing_unique {a b x y : ℝ} {fDec fInc : ℝ → ℝ}
    (hfDec : StrictAntiOn fDec (Set.Icc a b)) (hfInc : StrictMonoOn fInc (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (heqx : fInc x = fDec x) (heqy : fInc y = fDec y) : x = y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have := hfInc hx hy hxy; have := hfDec hx hy hxy; linarith
  · rfl
  · have := hfInc hy hx hyx; have := hfDec hy hx hyx; linarith

lemma not_endpoint_gt_of_crossing {a b x : ℝ} {fDec fInc : ℝ → ℝ}
    (hab : a ≤ b) (hfDec : AntitoneOn fDec (Set.Icc a b))
    (hfInc : MonotoneOn fInc (Set.Icc a b)) (hx : x ∈ Set.Icc a b) (heq : fInc x = fDec x) :
    ¬ fInc a > fDec a ∧ ¬ fDec b > fInc b := by
  refine ⟨fun hgt ↦ ?_, fun hgt ↦ ?_⟩
  · have := hfInc ⟨le_rfl, hab⟩ hx hx.1; have := hfDec ⟨le_rfl, hab⟩ hx hx.1; linarith
  · have := hfInc hx ⟨hab, le_rfl⟩ hx.2; have := hfDec hx ⟨hab, le_rfl⟩ hx.2; linarith

/-- Uniqueness of the interior crossing point $x_{\alpha}^{\star} \in [x_1, x_2]$ solving
$\frac{1}{\alpha} f_{\bm{\pi}^{\mathrm{II}}}^{(2)}(x) =
\frac{1}{1 - \alpha} f_{\bm{\pi}^{\mathrm{II}}}^{(1)}(x)$ for $\alpha \in (0, 1)$ and strictly
positive powers `0 < P₁`, `0 < P₂`. -/
theorem singlePinchOptPosOrderII_crossing_unique (c : WaveguideConfig)
    (hc : c.IsAdmissible) {P₁ P₂ α : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hα0 : 0 < α) (hα1 : α < 1) {x y : ℝ}
    (hx : x ∈ Set.Icc c.x₁ c.x₂) (hy : y ∈ Set.Icc c.x₁ c.x₂)
    (heqx : (1 / α) * singlePinchSecondRate c .orderII P₁ P₂ x =
      (1 / (1 - α)) * singlePinchFirstRate c .orderII P₁ P₂ x)
    (heqy : (1 / α) * singlePinchSecondRate c .orderII P₁ P₂ y =
      (1 / (1 - α)) * singlePinchFirstRate c .orderII P₁ P₂ y) :
    x = y :=
  strictAnti_strictMono_crossing_unique
    (fun _ hx' _ hy' hxy ↦ mul_lt_mul_of_pos_left
      (strictAntiOn_singlePinchFirstRate_orderII hc hP₁ hP₂.le hx' hy' hxy)
      (one_div_pos.mpr (sub_pos.mpr hα1)))
    (fun _ hx' _ hy' hxy ↦ mul_lt_mul_of_pos_left
      (strictMonoOn_singlePinchSecondRate_orderII hc P₁ hP₂ hx' hy' hxy)
      (one_div_pos.mpr hα0))
    hx hy heqx heqy

/-- Uniqueness of the interior crossing point in `[c.x₁, c.x₂]` solving
$\frac{1}{1 - \alpha} f_{\bm{\pi}^{\mathrm{I}}}^{(1)}(x) =
\frac{1}{\alpha} f_{\bm{\pi}^{\mathrm{I}}}^{(2)}(x)$ for $\alpha \in (0, 1)$ and strictly
positive powers `0 < P₁`, `0 < P₂`. -/
theorem singlePinchOptPosOrderI_crossing_unique (c : WaveguideConfig)
    (hc : c.IsAdmissible) {P₁ P₂ α : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hα0 : 0 < α) (hα1 : α < 1) {x y : ℝ}
    (hx : x ∈ Set.Icc c.x₁ c.x₂) (hy : y ∈ Set.Icc c.x₁ c.x₂)
    (heqx : (1 / (1 - α)) * singlePinchFirstRate c .orderI P₁ P₂ x =
      (1 / α) * singlePinchSecondRate c .orderI P₁ P₂ x)
    (heqy : (1 / (1 - α)) * singlePinchFirstRate c .orderI P₁ P₂ y =
      (1 / α) * singlePinchSecondRate c .orderI P₁ P₂ y) :
    x = y :=
  strictAnti_strictMono_crossing_unique
    (fun _ hx' _ hy' hxy ↦ mul_lt_mul_of_pos_left
      (strictAntiOn_singlePinchSecondRate_orderI hc P₂ hP₁ hx' hy' hxy)
      (one_div_pos.mpr hα0))
    (fun _ hx' _ hy' hxy ↦ mul_lt_mul_of_pos_left
      (strictMonoOn_singlePinchFirstRate_orderI hc hP₁.le hP₂ hx' hy' hxy)
      (one_div_pos.mpr (sub_pos.mpr hα1)))
    hx hy heqx heqy

/-- Any crossing point `x ∈ [c.x₁, c.x₂]` under `DecodingOrder.orderII` with `0 < P₁`, `0 < P₂`,
and `α ∈ (0, 1)` coincides with `singlePinchOptPosOrderII`. -/
theorem eq_singlePinchOptPosOrderII_of_crossing (c : WaveguideConfig)
    (hc : c.IsAdmissible) {P₁ P₂ α : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Set.Icc c.x₁ c.x₂)
    (heq : (1 / α) * singlePinchSecondRate c .orderII P₁ P₂ x =
      (1 / (1 - α)) * singlePinchFirstRate c .orderII P₁ P₂ x) :
    x = singlePinchOptPosOrderII c hc hP₁.le hP₂.le α := by
  have hend := not_endpoint_gt_of_crossing hc.x₁_le_x₂
    (fun _ hx' _ hy' hxy ↦ mul_le_mul_of_nonneg_left
      (antitoneOn_singlePinchFirstRate_orderII hc hP₁.le hP₂.le hx' hy' hxy)
      (inv_nonneg.mpr (sub_nonneg.mpr hα.2.le)))
    (fun _ hx' _ hy' hxy ↦ mul_le_mul_of_nonneg_left
      (monotoneOn_singlePinchSecondRate_orderII hc P₁ hP₂.le hx' hy' hxy)
      (inv_nonneg.mpr hα.1.le))
    hx (by simpa only [one_div] using heq)
  have hopt_eq := singlePinchOptPosOrderII_eq_of_else c hc hP₁.le hP₂.le hα hend.1 hend.2
  simp only [← one_div] at hopt_eq
  exact singlePinchOptPosOrderII_crossing_unique c hc hP₁ hP₂ hα.1 hα.2 hx
    (singlePinchOptPosOrderII_mem_Icc c hc hP₁.le hP₂.le α) heq hopt_eq

/-- Any crossing point `x ∈ [c.x₁, c.x₂]` under `DecodingOrder.orderI` with `0 < P₁`, `0 < P₂`,
and `α ∈ (0, 1)` coincides with `singlePinchOptPosOrderI`. -/
theorem eq_singlePinchOptPosOrderI_of_crossing (c : WaveguideConfig)
    (hc : c.IsAdmissible) {P₁ P₂ α : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Set.Icc c.x₁ c.x₂)
    (heq : (1 / (1 - α)) * singlePinchFirstRate c .orderI P₁ P₂ x =
      (1 / α) * singlePinchSecondRate c .orderI P₁ P₂ x) :
    x = singlePinchOptPosOrderI c hc hP₁.le hP₂.le α := by
  have hend := not_endpoint_gt_of_crossing hc.x₁_le_x₂
    (fun _ hx' _ hy' hxy ↦ mul_le_mul_of_nonneg_left
      (antitoneOn_singlePinchSecondRate_orderI hc P₂ hP₁.le hx' hy' hxy)
      (inv_nonneg.mpr hα.1.le))
    (fun _ hx' _ hy' hxy ↦ mul_le_mul_of_nonneg_left
      (monotoneOn_singlePinchFirstRate_orderI hc hP₁.le hP₂.le hx' hy' hxy)
      (inv_nonneg.mpr (sub_nonneg.mpr hα.2.le)))
    hx (by simpa only [one_div] using heq)
  have hopt_eq := singlePinchOptPosOrderI_eq_of_else c hc hP₁.le hP₂.le hα hend.1 hend.2
  simp only [← one_div] at hopt_eq
  exact singlePinchOptPosOrderI_crossing_unique c hc hP₁ hP₂ hα.1 hα.2 hx
    (singlePinchOptPosOrderI_mem_Icc c hc hP₁.le hP₂.le α) heq hopt_eq

private lemma isSinglePinchRateProfileOptimal_of_isMaxOn {c : WaveguideConfig}
    (hc : c.IsAdmissible) (ord : DecodingOrder) {α P₁ P₂ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {qOpt : ℝ} (hqOpt : qOpt ∈ Set.Icc c.x₁ c.x₂)
    (hα0 : α = 0 → ∀ x ∈ Set.Icc c.x₁ c.x₂,
      singlePinchFirstRate c ord P₁ P₂ x ≤ singlePinchFirstRate c ord P₁ P₂ qOpt)
    (hα1 : α = 1 → ∀ x ∈ Set.Icc c.x₁ c.x₂,
      singlePinchSecondRate c ord P₁ P₂ x ≤ singlePinchSecondRate c ord P₁ P₂ qOpt)
    (hIoo : α ∈ Set.Ioo (0 : ℝ) 1 →
      IsMaxOn (fun x ↦ min ((1 - α)⁻¹ * singlePinchFirstRate c ord P₁ P₂ x)
        (α⁻¹ * singlePinchSecondRate c ord P₁ P₂ x)) (Set.Icc c.x₁ c.x₂) qOpt) :
    ∃ ROpt : ℝ, IsSinglePinchRateProfileOptimal c ord α P₁ P₂ qOpt ROpt := by
  rcases hα.1.eq_or_lt with rfl | h0
  · refine ⟨singlePinchFirstRate c ord P₁ P₂ qOpt, ?_, ?_⟩
    · rw [isSinglePinchRateProfileFeasible_iff]
      have h1nn : 0 ≤ singlePinchFirstRate c ord P₁ P₂ qOpt := by
        rw [singlePinchFirstRate_def]; exact sicFirstRate_nonneg c _ ord hP₁ hP₂ hc.σSq_pos
      have h2nn : 0 ≤ singlePinchSecondRate c ord P₁ P₂ qOpt := by
        rw [singlePinchSecondRate_def]; exact sicSecondRate_nonneg c _ ord hP₁ hP₂ hc.σSq_pos
      exact ⟨hqOpt, h1nn, by linarith, by simpa using h2nn⟩
    · intro q' R' hfeas'
      rw [isSinglePinchRateProfileFeasible_iff] at hfeas'
      have h1 : R' ≤ singlePinchFirstRate c ord P₁ P₂ q' := by linarith [hfeas'.2.2.1]
      exact h1.trans (hα0 rfl q' hfeas'.1)
  · rcases hα.2.eq_or_lt with rfl | h1
    · refine ⟨singlePinchSecondRate c ord P₁ P₂ qOpt, ?_, ?_⟩
      · rw [isSinglePinchRateProfileFeasible_iff]
        have h1nn : 0 ≤ singlePinchFirstRate c ord P₁ P₂ qOpt := by
          rw [singlePinchFirstRate_def]; exact sicFirstRate_nonneg c _ ord hP₁ hP₂ hc.σSq_pos
        have h2nn : 0 ≤ singlePinchSecondRate c ord P₁ P₂ qOpt := by
          rw [singlePinchSecondRate_def]; exact sicSecondRate_nonneg c _ ord hP₁ hP₂ hc.σSq_pos
        exact ⟨hqOpt, h2nn, by simpa using h1nn, by linarith⟩
      · intro q' R' hfeas'
        rw [isSinglePinchRateProfileFeasible_iff] at hfeas'
        have h2 : R' ≤ singlePinchSecondRate c ord P₁ P₂ q' := by linarith [hfeas'.2.2.2]
        exact h2.trans (hα1 rfl q' hfeas'.1)
    · have hαIoo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
      have h1α : 0 < 1 - α := sub_pos.mpr h1
      set ROpt := min ((1 - α)⁻¹ * singlePinchFirstRate c ord P₁ P₂ qOpt)
        (α⁻¹ * singlePinchSecondRate c ord P₁ P₂ qOpt)
      have hROpt_nn : 0 ≤ ROpt := le_min
        (mul_nonneg (inv_nonneg.mpr h1α.le) (sicFirstRate_nonneg c _ ord hP₁ hP₂ hc.σSq_pos))
        (mul_nonneg (inv_nonneg.mpr h0.le) (sicSecondRate_nonneg c _ ord hP₁ hP₂ hc.σSq_pos))
      refine ⟨ROpt, ?_, ?_⟩
      · rw [isSinglePinchRateProfileFeasible_iff, ← le_inv_mul_iff₀ h1α, ← le_inv_mul_iff₀ h0]
        exact ⟨hqOpt, hROpt_nn, min_le_left _ _, min_le_right _ _⟩
      · intro q' R' hfeas'
        rw [isSinglePinchRateProfileFeasible_iff, ← le_inv_mul_iff₀ h1α, ← le_inv_mul_iff₀ h0]
          at hfeas'
        exact (le_min hfeas'.2.2.1 hfeas'.2.2.2).trans (hIoo hαIoo hfeas'.1)

/-- Optimality of `singlePinchOptPosOrderII` for the single-pinch rate-profile problem under
decoding order $\bm{\pi}^{\mathrm{II}}$ across all `α ∈ [0, 1]`. -/
theorem isSinglePinchRateProfileOptimal_singlePinchOptPosOrderII (c : WaveguideConfig)
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ROpt : ℝ, IsSinglePinchRateProfileOptimal c .orderII α P₁ P₂
      (singlePinchOptPosOrderII c hc hP₁ hP₂ α) ROpt := by
  refine isSinglePinchRateProfileOptimal_of_isMaxOn hc .orderII hα hP₁ hP₂
    (singlePinchOptPosOrderII_mem_Icc c hc hP₁ hP₂ α) ?_ ?_ ?_
  · rintro rfl x hx
    have heq : singlePinchOptPosOrderII c hc hP₁ hP₂ 0 = c.x₁ := by
      dsimp only [singlePinchOptPosOrderII]
      split_ifs with h0 h1
      · rfl
      · norm_num at h1
      · exact False.elim (h0 le_rfl)
    rw [heq]
    exact antitoneOn_singlePinchFirstRate_orderII hc hP₁ hP₂ ⟨le_rfl, hc.x₁_le_x₂⟩ hx hx.1
  · rintro rfl x hx
    have heq : singlePinchOptPosOrderII c hc hP₁ hP₂ 1 = c.x₂ := by
      dsimp only [singlePinchOptPosOrderII]
      split_ifs with h0 h1
      · norm_num at h0
      · rfl
      · exact False.elim (h1 le_rfl)
    rw [heq]
    exact monotoneOn_singlePinchSecondRate_orderII hc P₁ hP₂ hx ⟨hc.x₁_le_x₂, le_rfl⟩ hx.2
  · intro hαIoo
    dsimp only [singlePinchOptPosOrderII]
    split_ifs with h0 h1
    · linarith [hαIoo.1]
    · linarith [hαIoo.2]
    · exact (argmaxMinAntitoneMonotone_spec _ _ _ _ _ _ _).2.2.2.2

/-- Optimality of `singlePinchOptPosOrderI` for the single-pinch rate-profile problem under
decoding order $\bm{\pi}^{\mathrm{I}}$ across all `α ∈ [0, 1]`. -/
theorem isSinglePinchRateProfileOptimal_singlePinchOptPosOrderI (c : WaveguideConfig)
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ROpt : ℝ, IsSinglePinchRateProfileOptimal c .orderI α P₁ P₂
      (singlePinchOptPosOrderI c hc hP₁ hP₂ α) ROpt := by
  refine isSinglePinchRateProfileOptimal_of_isMaxOn hc .orderI hα hP₁ hP₂
    (singlePinchOptPosOrderI_mem_Icc c hc hP₁ hP₂ α) ?_ ?_ ?_
  · rintro rfl x hx
    have heq : singlePinchOptPosOrderI c hc hP₁ hP₂ 0 = c.x₂ := by
      dsimp only [singlePinchOptPosOrderI]
      split_ifs with h0 h1
      · rfl
      · norm_num at h1
      · exact False.elim (h0 le_rfl)
    rw [heq]
    exact monotoneOn_singlePinchFirstRate_orderI hc hP₁ hP₂ hx ⟨hc.x₁_le_x₂, le_rfl⟩ hx.2
  · rintro rfl x hx
    have heq : singlePinchOptPosOrderI c hc hP₁ hP₂ 1 = c.x₁ := by
      dsimp only [singlePinchOptPosOrderI]
      split_ifs with h0 h1
      · norm_num at h0
      · rfl
      · exact False.elim (h1 le_rfl)
    rw [heq]
    exact antitoneOn_singlePinchSecondRate_orderI hc P₂ hP₁ ⟨le_rfl, hc.x₁_le_x₂⟩ hx hx.1
  · intro hαIoo
    dsimp only [singlePinchOptPosOrderI]
    split_ifs with h0 h1
    · linarith [hαIoo.1]
    · linarith [hαIoo.2]
    · have hmax := (argmaxMinAntitoneMonotone_spec hc.x₁_le_x₂
        (fun x ↦ α⁻¹ * singlePinchSecondRate c .orderI P₁ P₂ x)
        (fun x ↦ (1 - α)⁻¹ * singlePinchFirstRate c .orderI P₁ P₂ x)
        ((continuous_const.mul
          (continuous_singlePinchSecondRate c .orderI hc hP₁ hP₂)).continuousOn)
        ((continuous_const.mul
          (continuous_singlePinchFirstRate c .orderI hc hP₁ hP₂)).continuousOn)
        (fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left
          (antitoneOn_singlePinchSecondRate_orderI hc P₂ hP₁ hx hy hxy)
          (inv_nonneg.mpr hαIoo.1.le))
        (fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left
          (monotoneOn_singlePinchFirstRate_orderI hc hP₁ hP₂ hx hy hxy)
          (inv_nonneg.mpr (sub_nonneg.mpr hαIoo.2.le)))).2.2.2.2
      intro x hx
      simpa only [min_comm] using hmax hx

/-- Unified optimality theorem for `singlePinchOptPos` across both decoding orders and all
`α ∈ [0, 1]`. -/
theorem isSinglePinchRateProfileOptimal_singlePinchOptPos (c : WaveguideConfig)
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ord : DecodingOrder)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ROpt : ℝ, IsSinglePinchRateProfileOptimal c ord α P₁ P₂
      (singlePinchOptPos c hc hP₁ hP₂ ord α) ROpt := by
  cases ord
  · exact isSinglePinchRateProfileOptimal_singlePinchOptPosOrderI c hc hP₁ hP₂ hα
  · exact isSinglePinchRateProfileOptimal_singlePinchOptPosOrderII c hc hP₁ hP₂ hα

/-- Closed-form rate-profile characterization of the single-pinch uplink capacity region
$\mathcal{C}_{\mathrm{S}}^{\mathrm{U}}$. -/
theorem uplinkCapacityRegion_single_eq_convexHull_closedForm (c : WaveguideConfig)
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    uplinkCapacityRegion c 1 P₁ P₂ =
      convexHull ℝ
        (⋃ ord : DecodingOrder, ⋃ α ∈ Set.Icc (0 : ℝ) 1,
          cornerBox c P₁ P₂ ord
            (singlePinchBeamformer (singlePinchOptPos c hc hP₁ hP₂ ord α))) := by
  rw [uplinkCapacityRegion_single_eq_convexHull_userIcc hc hP₁ hP₂]
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro r hr
    simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hr
    rcases hr with ⟨q₁, hq₁, hrq⟩
    rw [uplinkSpecificCapacityRegion_eq_convexHull_cornerBox c hP₁ hP₂ hc.σSq_pos] at hrq
    refine convexHull_min ?_ (convex_convexHull ℝ _) hrq
    have hbox : ∀ ord : DecodingOrder,
        cornerBox c P₁ P₂ ord (singlePinchBeamformer q₁) ⊆
          ⋃ ord' : DecodingOrder, ⋃ α ∈ Set.Icc (0 : ℝ) 1,
            cornerBox c P₁ P₂ ord'
              (singlePinchBeamformer (singlePinchOptPos c hc hP₁ hP₂ ord' α)) := by
      intro ord p hp
      rw [mem_cornerBox_iff] at hp
      simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop]
      by_cases hsum0 : p.1 + p.2 = 0
      · have hp1 : p.1 = 0 := by linarith [hp.1.1, hp.2.1]
        have hp2 : p.2 = 0 := by linarith [hp.1.1, hp.2.1]
        refine ⟨ord, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        rw [mem_cornerBox_iff, hp1, hp2]
        exact ⟨⟨le_rfl, sicUserRate_nonneg c _ ord hP₁ hP₂ hc.σSq_pos 0⟩,
          ⟨le_rfl, sicUserRate_nonneg c _ ord hP₁ hP₂ hc.σSq_pos 1⟩⟩
      · have hsum_pos : 0 < p.1 + p.2 :=
          lt_of_le_of_ne (add_nonneg hp.1.1 hp.2.1) (Ne.symm hsum0)
        let pFirst : ℝ := if ord.firstUser = 0 then p.1 else p.2
        let pSecond : ℝ := if ord.secondUser = 0 then p.1 else p.2
        have hpFirst_nn : 0 ≤ pFirst := by
          dsimp [pFirst]; split_ifs <;> [exact hp.1.1; exact hp.2.1]
        have hpSecond_nn : 0 ≤ pSecond := by
          dsimp [pSecond]; split_ifs <;> [exact hp.1.1; exact hp.2.1]
        have hR_eq : pFirst + pSecond = p.1 + p.2 := by
          cases ord <;> simp [pFirst, pSecond, add_comm]
        let R : ℝ := p.1 + p.2
        let α : ℝ := pSecond / R
        have hα0 : 0 ≤ α := div_nonneg hpSecond_nn hsum_pos.le
        have hα1 : α ≤ 1 := (div_le_one hsum_pos).mpr (by linarith [hR_eq, hpFirst_nn])
        have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0, hα1⟩
        have hαR : α * R = pSecond := by
          dsimp [α, R]; field_simp [hsum_pos.ne']
        have h1αR : (1 - α) * R = pFirst := by
          have hsub : (1 - α) * R = R - α * R := by ring
          rw [hsub, hαR]; dsimp [R]; linarith [hR_eq]
        have hpFirst_le : pFirst ≤ singlePinchFirstRate c ord P₁ P₂ q₁ := by
          rw [singlePinchFirstRate_def]
          cases ord
          · simpa [pFirst, sicUserRate_orderI_one] using hp.2.2
          · simpa [pFirst, sicUserRate_orderII_zero] using hp.1.2
        have hpSecond_le : pSecond ≤ singlePinchSecondRate c ord P₁ P₂ q₁ := by
          rw [singlePinchSecondRate_def]
          cases ord
          · simpa [pSecond, sicUserRate_orderI_zero] using hp.1.2
          · simpa [pSecond, sicUserRate_orderII_one] using hp.2.2
        have hfeas : IsSinglePinchRateProfileFeasible c ord α P₁ P₂ q₁ R := by
          rw [isSinglePinchRateProfileFeasible_iff]
          exact ⟨hq₁, hsum_pos.le, h1αR.symm ▸ hpFirst_le, hαR.symm ▸ hpSecond_le⟩
        rcases isSinglePinchRateProfileOptimal_singlePinchOptPos c hc hP₁ hP₂ ord hα_mem with
          ⟨ROpt, hopt_feas, hopt_max⟩
        have hR_le : R ≤ ROpt := hopt_max q₁ R hfeas
        rw [isSinglePinchRateProfileFeasible_iff] at hopt_feas
        have hopt_first : pFirst ≤
            singlePinchFirstRate c ord P₁ P₂ (singlePinchOptPos c hc hP₁ hP₂ ord α) := by
          have h1 : (1 - α) * R ≤ (1 - α) * ROpt :=
            mul_le_mul_of_nonneg_left hR_le (sub_nonneg.mpr hα1)
          linarith [h1αR, hopt_feas.2.2.1]
        have hopt_second : pSecond ≤
            singlePinchSecondRate c ord P₁ P₂ (singlePinchOptPos c hc hP₁ hP₂ ord α) := by
          have h2 : α * R ≤ α * ROpt := mul_le_mul_of_nonneg_left hR_le hα0
          linarith [hαR, hopt_feas.2.2.2]
        refine ⟨ord, α, hα_mem, ?_⟩
        rw [mem_cornerBox_iff]
        rw [singlePinchFirstRate_def] at hopt_first
        rw [singlePinchSecondRate_def] at hopt_second
        cases ord
        · rw [sicUserRate_orderI_zero, sicUserRate_orderI_one]
          simp only [pFirst, pSecond, DecodingOrder.firstUser_orderI,
            DecodingOrder.secondUser_orderI, Fin.isValue, one_ne_zero, ↓reduceIte]
            at hopt_first hopt_second
          exact ⟨⟨hp.1.1, hopt_second⟩, ⟨hp.2.1, hopt_first⟩⟩
        · rw [sicUserRate_orderII_zero, sicUserRate_orderII_one]
          simp only [pFirst, pSecond, DecodingOrder.firstUser_orderII,
            DecodingOrder.secondUser_orderII, Fin.isValue, one_ne_zero, ↓reduceIte]
            at hopt_first hopt_second
          exact ⟨⟨hp.1.1, hopt_first⟩, ⟨hp.2.1, hopt_second⟩⟩
    exact Set.union_subset ((hbox .orderI).trans (subset_convexHull ℝ _))
      ((hbox .orderII).trans (subset_convexHull ℝ _))
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro r hr
    simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hr
    rcases hr with ⟨ord, α, _, hrbox⟩
    have hq_mem := singlePinchOptPos_mem_Icc c hc hP₁ hP₂ ord α
    have hsub := cornerBox_subset_uplinkSpecificCapacityRegion c hP₁ hP₂ hc.σSq_pos ord
      (singlePinchBeamformer (singlePinchOptPos c hc hP₁ hP₂ ord α)) hrbox
    exact subset_convexHull ℝ _ (Set.mem_biUnion hq_mem hsub)

end Papers.arxiv_2506_14298

end
