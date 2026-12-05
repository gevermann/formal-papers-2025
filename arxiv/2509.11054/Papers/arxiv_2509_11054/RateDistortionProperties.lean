module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Y. Chen, "Rate-Distortion Limits for
   Multimodal Retrieval: Theory, Optimal Codes, and Finite-Sample Guarantees", arXiv:2509.11054
   (v1), https://arxiv.org/abs/2509.11054v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2509_11054.Defs

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Properties of the Multimodal Retrieval Rate-Distortion Function and Ranking Fano Converse

Formalization under standard Lean axioms of the core properties of the retrieval rate-distortion
function $R(D)$, the repaired ranking Fano converse inequality, modality-skew identities,
deterministic
contrastive codebook bounds, and unimodal/balanced reductions.

## Main declarations

- `Papers.arxiv_2509_11054.retrievalRateDistortion_nonneg`,
  `Papers.arxiv_2509_11054.retrievalRateDistortion_anti`,
  `Papers.arxiv_2509_11054.convexOn_retrievalRateDistortion`,
  `Papers.arxiv_2509_11054.retrievalRateDistortion_eq_zero_of_const_perm`,
  `Papers.arxiv_2509_11054.retrievalRateDistortion_le_shannonEntropy`,
  `Papers.arxiv_2509_11054.retrievalRateDistortion_eq_zero_of_unif_perm`: nonnegativity,
  monotonicity, time-sharing convexity, $H(X)$ upper bound, and zero-rate regimes of $R(D)$.
- `Papers.arxiv_2509_11054.topOneHitProb`,
  `Papers.arxiv_2509_11054.expected_rankingDistortion_ge_half_one_sub_top1`,
  `Papers.arxiv_2509_11054.fano_ranking_converse_error_bound`,
  `Papers.arxiv_2509_11054.fano_ranking_converse_bound`,
  `Papers.arxiv_2509_11054.repairedRankingFanoBound_le_retrievalRateDistortion`: top-$1$ ranking
  error relation and repaired Fano converse via data processing.
- `Papers.arxiv_2509_11054.entropyImbalance_nonneg`,
  `Papers.arxiv_2509_11054.entropyImbalance_eq_zero_of_balanced`,
  `Papers.arxiv_2509_11054.modalitySkewCoeff_mul_entropyImbalance_eq_zero_of_balanced`,
  `Papers.arxiv_2509_11054.crossModalRedundancy_eq_zero_of_iIndepFun`,
  `Papers.arxiv_2509_11054.modalitySkewCoeff_of_iIndepFun`,
  `Papers.arxiv_2509_11054.redundancyRatio_eq_one_of_identical_two`,
  `Papers.arxiv_2509_11054.unimodal_skew_terms_eq_zero`,
  `Papers.arxiv_2509_11054.unimodal_repaired_converse`,
  `Papers.arxiv_2509_11054.balanced_repaired_converse`: modality imbalance, independence,
  full-redundancy skew identities, and unimodal/balanced reductions.
- `Papers.arxiv_2509_11054.deterministic_encoder_rate_le_log_card`,
  `Papers.arxiv_2509_11054.repairedRankingFanoBound_le_log_card_of_deterministic`: codebook
  cardinality bounds for deterministic contrastive encoders.

## Source correspondence

Corresponds to `sec/1_intro.tex`.

## Formalization notes

See `Papers/arxiv_2509_11054/README.md` (`## Formalization Notes`) for why the unguarded
$R_{\mathrm{rank}}(D)$ bound in `\label{eq:basic-converse}` is replaced here by
`repairedRankingFanoBound` and why `modalitySkewCoeff` is guarded by $M \ge 2$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2509_11054

/-! ### Monotonicity, nonnegativity, and time-sharing convexity of $R(D)$ -/

section RateDistortionProperties

variable {𝒳 : Type*} {N : ℕ}

private lemma bddBelow_retrievalRateSet [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P] (D : ℝ) :
    BddBelow {r : ℝ | ∃ (k : ℕ) (f : 𝒳 → PMF (Fin (k + 1))) (g : Fin (k + 1) → Equiv.Perm (Fin N)),
      retrievalExpectedDistortion P f g ≤ D ∧ r = retrievalEncoderMutualInfo P f} := by
  refine ⟨0, ?_⟩
  rintro r ⟨k, f, g, _, rfl⟩
  rw [retrievalEncoderMutualInfo_def]
  exact channelMutualInfoNat_nonneg _ _

/-- Every feasible encoder-decoder pair upper-bounds `retrievalRateDistortion P D`. -/
theorem retrievalRateDistortion_le_of_feasible [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {D : ℝ} {k : ℕ} {f : 𝒳 → PMF (Fin (k + 1))} {g : Fin (k + 1) → Equiv.Perm (Fin N)}
    (hfg : retrievalExpectedDistortion P f g ≤ D) :
    retrievalRateDistortion P D ≤ retrievalEncoderMutualInfo P f := by
  rw [retrievalRateDistortion_def]
  exact csInf_le (bddBelow_retrievalRateSet P D) ⟨k, f, g, hfg, rfl⟩

/-- Nonnegativity of `retrievalRateDistortion P D` on feasible distortion levels. -/
theorem retrievalRateDistortion_nonneg [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {D : ℝ} (hD : IsRetrievalDistortionFeasible P D) :
    0 ≤ retrievalRateDistortion P D := by
  rw [retrievalRateDistortion_def]
  rcases hD with ⟨k, f, g, _, hfg⟩
  refine le_csInf ⟨retrievalEncoderMutualInfo P f, k, f, g, hfg, rfl⟩ ?_
  rintro r ⟨k', f', g', _, rfl⟩
  rw [retrievalEncoderMutualInfo_def]
  exact channelMutualInfoNat_nonneg _ _

/-- Antitonicity (nonincreasing monotonicity) of `retrievalRateDistortion P` in `D`. -/
theorem retrievalRateDistortion_anti [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {D₁ D₂ : ℝ} (h₁ : IsRetrievalDistortionFeasible P D₁) (hD : D₁ ≤ D₂) :
    retrievalRateDistortion P D₂ ≤ retrievalRateDistortion P D₁ := by
  rw [retrievalRateDistortion_def, retrievalRateDistortion_def]
  rcases h₁ with ⟨k, f, g, _, hfg⟩
  refine csInf_le_csInf (bddBelow_retrievalRateSet P D₂)
    ⟨retrievalEncoderMutualInfo P f, k, f, g, hfg, rfl⟩ ?_
  rintro r ⟨k', f', g', hfg', rfl⟩
  exact ⟨k', f', g', hfg'.trans hD, rfl⟩

private def timeShareEquiv (k₁ k₂ : ℕ) :
    Fin (k₁ + 1) ⊕ Fin (k₂ + 1) ≃ Fin (k₁ + k₂ + 2) :=
  finSumFinEquiv.trans (finCongr (by omega))

private def timeShareEncoder {k₁ k₂ : ℕ} {a b : ℝ≥0} (hab : a + b = 1)
    (f₁ : 𝒳 → PMF (Fin (k₁ + 1))) (f₂ : 𝒳 → PMF (Fin (k₂ + 1)))
    (x : 𝒳) : PMF (Fin (k₁ + k₂ + 2)) :=
  (((f₁ x).map Sum.inl).mix hab ((f₂ x).map Sum.inr)).map (timeShareEquiv k₁ k₂)

private def timeShareDecoder {k₁ k₂ : ℕ}
    (g₁ : Fin (k₁ + 1) → Equiv.Perm (Fin N)) (g₂ : Fin (k₂ + 1) → Equiv.Perm (Fin N))
    (c : Fin (k₁ + k₂ + 2)) : Equiv.Perm (Fin N) :=
  Sum.elim g₁ g₂ ((timeShareEquiv k₁ k₂).symm c)

private lemma timeShareEncoder_apply_inl {k₁ k₂ : ℕ} {a b : ℝ≥0} (hab : a + b = 1)
    (f₁ : 𝒳 → PMF (Fin (k₁ + 1))) (f₂ : 𝒳 → PMF (Fin (k₂ + 1)))
    (x : 𝒳) (c₁ : Fin (k₁ + 1)) :
    (timeShareEncoder hab f₁ f₂ x (timeShareEquiv k₁ k₂ (Sum.inl c₁))).toReal =
      (a : ℝ) * (f₁ x c₁).toReal := by
  rw [timeShareEncoder, PMF.map_apply, tsum_eq_single (Sum.inl c₁)]
  · simp [PMF.mix_apply, ENNReal.toReal_mul]
  · intro s hs
    simp [(timeShareEquiv k₁ k₂).injective.ne hs.symm]

private lemma timeShareEncoder_apply_inr {k₁ k₂ : ℕ} {a b : ℝ≥0} (hab : a + b = 1)
    (f₁ : 𝒳 → PMF (Fin (k₁ + 1))) (f₂ : 𝒳 → PMF (Fin (k₂ + 1)))
    (x : 𝒳) (c₂ : Fin (k₂ + 1)) :
    (timeShareEncoder hab f₁ f₂ x (timeShareEquiv k₁ k₂ (Sum.inr c₂))).toReal =
      (b : ℝ) * (f₂ x c₂).toReal := by
  rw [timeShareEncoder, PMF.map_apply, tsum_eq_single (Sum.inr c₂)]
  · simp [PMF.mix_apply, ENNReal.toReal_mul]
  · intro s hs
    simp [(timeShareEquiv k₁ k₂).injective.ne hs.symm]

private lemma retrievalExpectedDistortion_timeShare [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsFiniteMeasure P]
    {k₁ k₂ : ℕ} {a b : ℝ≥0} (hab : a + b = 1)
    (f₁ : 𝒳 → PMF (Fin (k₁ + 1))) (f₂ : 𝒳 → PMF (Fin (k₂ + 1)))
    (g₁ : Fin (k₁ + 1) → Equiv.Perm (Fin N)) (g₂ : Fin (k₂ + 1) → Equiv.Perm (Fin N)) :
    retrievalExpectedDistortion P (timeShareEncoder hab f₁ f₂) (timeShareDecoder g₁ g₂) =
      (a : ℝ) * retrievalExpectedDistortion P f₁ g₁ +
        (b : ℝ) * retrievalExpectedDistortion P f₂ g₂ := by
  let _ := Fintype.ofFinite 𝒳
  rw [retrievalExpectedDistortion_def, retrievalExpectedDistortion_def,
    retrievalExpectedDistortion_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (Integrable.of_finite.const_mul _) (Integrable.of_finite.const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [← (timeShareEquiv k₁ k₂).sum_comp, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [timeShareEncoder_apply_inl, timeShareDecoder, Equiv.symm_apply_apply, Sum.elim_inl]
    ring
  · refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    rw [timeShareEncoder_apply_inr, timeShareDecoder, Equiv.symm_apply_apply, Sum.elim_inr]
    ring

private lemma retrievalEncoderMutualInfo_timeShare [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {k₁ k₂ : ℕ} {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (f₁ : 𝒳 → PMF (Fin (k₁ + 1))) (f₂ : 𝒳 → PMF (Fin (k₂ + 1))) :
    retrievalEncoderMutualInfo P (timeShareEncoder hab f₁ f₂) =
      (a : ℝ) * retrievalEncoderMutualInfo P f₁ +
        (b : ℝ) * retrievalEncoderMutualInfo P f₂ := by
  rw [retrievalEncoderMutualInfo_def, retrievalEncoderMutualInfo_def,
    retrievalEncoderMutualInfo_def, channelMutualInfoNat_def, channelMutualInfoNat_def,
    channelMutualInfoNat_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  set p := P.fst.toPMF
  set f := timeShareEncoder hab f₁ f₂
  have hout_inl : ∀ c₁ : Fin (k₁ + 1),
      (channelOutputPMF p f (timeShareEquiv k₁ k₂ (Sum.inl c₁))).toReal =
        (a : ℝ) * (channelOutputPMF p f₁ c₁).toReal := fun c₁ ↦ by
    rw [toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [timeShareEncoder_apply_inl]
    ring
  have hout_inr : ∀ c₂ : Fin (k₂ + 1),
      (channelOutputPMF p f (timeShareEquiv k₁ k₂ (Sum.inr c₂))).toReal =
        (b : ℝ) * (channelOutputPMF p f₂ c₂).toReal := fun c₂ ↦ by
    rw [toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [timeShareEncoder_apply_inr]
    ring
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← (timeShareEquiv k₁ k₂).sum_comp, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [timeShareEncoder_apply_inl, hout_inl,
      mul_div_mul_left _ _ (NNReal.coe_pos.2 ha).ne']
    ring
  · refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    rw [timeShareEncoder_apply_inr, hout_inr,
      mul_div_mul_left _ _ (NNReal.coe_pos.2 hb).ne']
    ring

/-- Convex combinations of feasible distortion levels are feasible via time-sharing. -/
theorem isRetrievalDistortionFeasible_mix [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsFiniteMeasure P]
    {D₁ D₂ a b : ℝ} (h₁ : IsRetrievalDistortionFeasible P D₁)
    (h₂ : IsRetrievalDistortionFeasible P D₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsRetrievalDistortionFeasible P (a * D₁ + b * D₂) := by
  rcases h₁ with ⟨k₁, f₁, g₁, _, hfg₁⟩
  rcases h₂ with ⟨k₂, f₂, g₂, _, hfg₂⟩
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := Subtype.ext hab
  refine ⟨k₁ + k₂ + 1, timeShareEncoder hab' f₁ f₂, timeShareDecoder g₁ g₂,
    fun _ ↦ Measurable.of_discrete, ?_⟩
  rw [retrievalExpectedDistortion_timeShare]
  exact add_le_add (mul_le_mul_of_nonneg_left hfg₁ ha) (mul_le_mul_of_nonneg_left hfg₂ hb)

/-- The set of feasible target distortion levels is convex. -/
theorem convex_retrievalFeasibleDistortions [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsFiniteMeasure P] :
    Convex ℝ (retrievalFeasibleDistortions P) := by
  rintro D₁ h₁ D₂ h₂ a b ha hb hab
  exact isRetrievalDistortionFeasible_mix P h₁ h₂ ha hb hab

/-- Mixture convexity inequality $R(a D_1 + b D_2) \le a R(D_1) + b R(D_2)$ for `a + b = 1`. -/
theorem retrievalRateDistortion_mix_le [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {D₁ D₂ a b : ℝ} (h₁ : IsRetrievalDistortionFeasible P D₁)
    (h₂ : IsRetrievalDistortionFeasible P D₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    retrievalRateDistortion P (a * D₁ + b * D₂) ≤
      a * retrievalRateDistortion P D₁ + b * retrievalRateDistortion P D₂ := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := Subtype.ext hab
  have ha'_pos : 0 < a' := NNReal.coe_pos.1 ha_pos
  have hb'_pos : 0 < b' := NNReal.coe_pos.1 hb_pos
  have hpair : ∀ (k₁ : ℕ) (f₁ : 𝒳 → PMF (Fin (k₁ + 1))) (g₁ : Fin (k₁ + 1) → Equiv.Perm (Fin N))
      (k₂ : ℕ) (f₂ : 𝒳 → PMF (Fin (k₂ + 1))) (g₂ : Fin (k₂ + 1) → Equiv.Perm (Fin N)),
      retrievalExpectedDistortion P f₁ g₁ ≤ D₁ →
      retrievalExpectedDistortion P f₂ g₂ ≤ D₂ →
      retrievalRateDistortion P (a * D₁ + b * D₂) ≤
        a * retrievalEncoderMutualInfo P f₁ + b * retrievalEncoderMutualInfo P f₂ := by
    intro k₁ f₁ g₁ k₂ f₂ g₂ hfg₁ hfg₂
    have hfeas : retrievalExpectedDistortion P (timeShareEncoder hab' f₁ f₂)
        (timeShareDecoder g₁ g₂) ≤ a * D₁ + b * D₂ := by
      rw [retrievalExpectedDistortion_timeShare]
      exact add_le_add (mul_le_mul_of_nonneg_left hfg₁ ha) (mul_le_mul_of_nonneg_left hfg₂ hb)
    exact (retrievalRateDistortion_le_of_feasible P hfeas).trans_eq
      (retrievalEncoderMutualInfo_timeShare P ha'_pos hb'_pos hab' f₁ f₂)
  have hstep1 : ∀ (k₂ : ℕ) (f₂ : 𝒳 → PMF (Fin (k₂ + 1))) (g₂ : Fin (k₂ + 1) → Equiv.Perm (Fin N)),
      retrievalExpectedDistortion P f₂ g₂ ≤ D₂ →
      retrievalRateDistortion P (a * D₁ + b * D₂) ≤
        a * retrievalRateDistortion P D₁ + b * retrievalEncoderMutualInfo P f₂ := by
    intro k₂ f₂ g₂ hfg₂
    have hdiv :
        (retrievalRateDistortion P (a * D₁ + b * D₂) - b * retrievalEncoderMutualInfo P f₂) / a ≤
          retrievalRateDistortion P D₁ := by
      conv_rhs => rw [retrievalRateDistortion_def]
      rcases h₁ with ⟨k₀, f₀, g₀, _, hfg₀⟩
      refine le_csInf ⟨retrievalEncoderMutualInfo P f₀, k₀, f₀, g₀, hfg₀, rfl⟩ ?_
      rintro r ⟨k₁, f₁, g₁, hfg₁, rfl⟩
      rw [div_le_iff₀ ha_pos]
      have hp := hpair k₁ f₁ g₁ k₂ f₂ g₂ hfg₁ hfg₂
      linarith [show retrievalEncoderMutualInfo P f₁ * a = a * retrievalEncoderMutualInfo P f₁
        from mul_comm _ _]
    rw [div_le_iff₀ ha_pos] at hdiv
    linarith [show retrievalRateDistortion P D₁ * a = a * retrievalRateDistortion P D₁
      from mul_comm _ _]
  have hstep2 :
      (retrievalRateDistortion P (a * D₁ + b * D₂) - a * retrievalRateDistortion P D₁) / b ≤
        retrievalRateDistortion P D₂ := by
    conv_rhs => rw [retrievalRateDistortion_def]
    rcases h₂ with ⟨k₀, f₀, g₀, _, hfg₀⟩
    refine le_csInf ⟨retrievalEncoderMutualInfo P f₀, k₀, f₀, g₀, hfg₀, rfl⟩ ?_
    rintro r ⟨k₂, f₂, g₂, hfg₂, rfl⟩
    rw [div_le_iff₀ hb_pos]
    have hp := hstep1 k₂ f₂ g₂ hfg₂
    linarith [show retrievalEncoderMutualInfo P f₂ * b = b * retrievalEncoderMutualInfo P f₂
      from mul_comm _ _]
  rw [div_le_iff₀ hb_pos] at hstep2
  linarith [show retrievalRateDistortion P D₂ * b = b * retrievalRateDistortion P D₂
    from mul_comm _ _]

/-- **Lemma 3.1**: `retrievalRateDistortion P` is convex on its
feasible distortion domain `retrievalFeasibleDistortions P`. -/
theorem convexOn_retrievalRateDistortion [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P] :
    ConvexOn ℝ (retrievalFeasibleDistortions P) (retrievalRateDistortion P) :=
  ⟨convex_retrievalFeasibleDistortions P,
    fun _ h₁ _ h₂ _ _ ha hb hab ↦ retrievalRateDistortion_mix_le P h₁ h₂ ha hb hab⟩

/-- When a single constant permutation achieves expected distortion at most `D`,
`retrievalRateDistortion P D = 0`. -/
theorem retrievalRateDistortion_eq_zero_of_const_perm [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {D : ℝ} (hconst : ∃ π₀ : Equiv.Perm (Fin N),
      ∫ z : 𝒳 × Fin N, rankingDistortion π₀ z.2 ∂P ≤ D) :
    retrievalRateDistortion P D = 0 := by
  rcases hconst with ⟨π₀, hπ₀⟩
  let _ : Subsingleton (Fin (0 + 1)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
  let f₀ : 𝒳 → PMF (Fin (0 + 1)) := fun _ ↦ PMF.pure 0
  let g₀ : Fin (0 + 1) → Equiv.Perm (Fin N) := fun _ ↦ π₀
  have hfeas : retrievalExpectedDistortion P f₀ g₀ ≤ D := by
    rw [retrievalExpectedDistortion_def]
    simpa [f₀, g₀] using hπ₀
  have hle : retrievalRateDistortion P D ≤ 0 := by
    refine (retrievalRateDistortion_le_of_feasible P hfeas).trans_eq ?_
    rw [retrievalEncoderMutualInfo_def]
    exact channelMutualInfoNat_eq_zero_of_subsingleton_right _ _
  have hm : ∀ c : Fin (0 + 1), Measurable (fun x ↦ (f₀ x c).toReal) :=
    fun _ ↦ by dsimp only [f₀]; exact measurable_const
  exact le_antisymm hle (retrievalRateDistortion_nonneg P ⟨0, f₀, g₀, hm, hfeas⟩)

/-- Upper bound $R(D) \le R_{\max} = H(X)$ on feasible distortion levels. -/
theorem retrievalRateDistortion_le_shannonEntropy [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {D : ℝ} (hfeas : IsRetrievalDistortionFeasible P D) :
    retrievalRateDistortion P D ≤ shannonEntropyRVReal Prod.fst P := by
  rcases hfeas with ⟨k, f, g, _, hfg⟩
  calc retrievalRateDistortion P D
      ≤ retrievalEncoderMutualInfo P f := retrievalRateDistortion_le_of_feasible P hfg
    _ = channelMutualInfoNat P.fst.toPMF f := retrievalEncoderMutualInfo_def P f
    _ ≤ shannonEntropyReal P.fst.toPMF.toMeasure :=
        channelMutualInfoNat_le_shannonEntropyReal P.fst.toPMF f
    _ = shannonEntropyRVReal Prod.fst P := by
        rw [P.fst.toPMF_toMeasure, shannonEntropyRVReal_def]
        rfl

/-- Zero-rate regime under uniform random permutation decoding: if
the expected ranking distortion averaged uniformly over $\mathfrak{S}_N$ is at most `D`, then
some constant permutation achieves distortion at most `D` and hence $R(D) = 0$. -/
theorem retrievalRateDistortion_eq_zero_of_unif_perm [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {D : ℝ} (hunif : (∑ π : Equiv.Perm (Fin N),
      ∫ z : 𝒳 × Fin N, rankingDistortion π z.2 ∂P) /
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≤ D) :
    retrievalRateDistortion P D = 0 := by
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin N))).Nonempty := ⟨1, Finset.mem_univ _⟩
  have hcard : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨1⟩
  have hsum : ∑ π : Equiv.Perm (Fin N), ∫ z : 𝒳 × Fin N, rankingDistortion π z.2 ∂P ≤
      ∑ _π : Equiv.Perm (Fin N), D := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact (div_le_iff₀ hcard).mp hunif
  obtain ⟨π₀, -, hπ₀⟩ := Finset.exists_le_of_sum_le hne hsum
  exact retrievalRateDistortion_eq_zero_of_const_perm P ⟨π₀, hπ₀⟩

end RateDistortionProperties

/-! ### Repaired ranking Fano converse inequality -/

section RankingFanoConverse

variable {𝒳 : Type*} {N : ℕ}

/-- Top-$1$ ranking hit probability $p_{\mathrm{top}\text{-}1} = \Pr[(g(C))(Y) = 0]$ under joint
query-document law `P`, encoder `f`, and decoder `g`. -/
def topOneHitProb [Fintype 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    {C : Type*} [Fintype C] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    (f : 𝒳 → PMF C) (g : C → Equiv.Perm (Fin N)) : ℝ :=
  ∑ x : 𝒳, ∑ y : Fin N, ∑ c : C,
    (P.toPMF (x, y)).toReal * (f x c).toReal * if (g c y : ℕ) = 0 then 1 else 0

/-- Definitional unfolding of `topOneHitProb`. -/
lemma topOneHitProb_def [Fintype 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    {C : Type*} [Fintype C] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    (f : 𝒳 → PMF C) (g : C → Equiv.Perm (Fin N)) :
    topOneHitProb P f g =
      ∑ x : 𝒳, ∑ y : Fin N, ∑ c : C,
        (P.toPMF (x, y)).toReal * (f x c).toReal * if (g c y : ℕ) = 0 then 1 else 0 := by
  rw [topOneHitProb]

private lemma integral_fintype_eq_sum_toPMF {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] (ϕ : α → ℝ) :
    ∫ a : α, ϕ a ∂μ = ∑ a : α, (μ.toPMF a).toReal * ϕ a := by
  rw [integral_fintype Integrable.of_finite]
  simp [Measure.real, Measure.toPMF_apply, smul_eq_mul]

private lemma sum_joint_weights_eq_one [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {C : Type*} [Fintype C]
    (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P] (f : 𝒳 → PMF C) :
    ∑ x : 𝒳, ∑ y : Fin N, ∑ c : C, (P.toPMF (x, y)).toReal * (f x c).toReal = 1 := by
  have h1 : ∀ (x : 𝒳) (y : Fin N),
      ∑ c : C, (P.toPMF (x, y)).toReal * (f x c).toReal = (P.toPMF (x, y)).toReal := fun x y ↦ by
    rw [← Finset.mul_sum, (f x).sum_toReal_eq_one, mul_one]
  simp_rw [h1]
  rw [← Fintype.sum_prod_type (f := fun z : 𝒳 × Fin N ↦ (P.toPMF z).toReal)]
  exact P.toPMF.sum_toReal_eq_one

/-- Top-$1$ ranking error $1 - p_{\mathrm{top}\text{-}1}$ is at most twice the expected
reciprocal-rank distortion: $1 - \Pr[(g(C))(Y) = 0] \le 2\,\mathbb{E}[d((X, Y), g(C))]$. -/
theorem expected_rankingDistortion_ge_half_one_sub_top1 [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {C : Type*} [Fintype C]
    (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    (f : 𝒳 → PMF C) (g : C → Equiv.Perm (Fin N)) :
    1 - topOneHitProb P f g ≤ 2 * retrievalExpectedDistortion P f g := by
  have hdist : 2 * retrievalExpectedDistortion P f g =
      ∑ x : 𝒳, ∑ y : Fin N, ∑ c : C,
        (P.toPMF (x, y)).toReal * (f x c).toReal * (2 * rankingDistortion (g c) y) := by
    rw [retrievalExpectedDistortion_def, integral_fintype_eq_sum_toPMF,
      Fintype.sum_prod_type (f := fun z : 𝒳 × Fin N ↦
        (P.toPMF z).toReal * ∑ c : C, (f z.1 c).toReal * rankingDistortion (g c) z.2),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  have herr : 1 - topOneHitProb P f g =
      ∑ x : 𝒳, ∑ y : Fin N, ∑ c : C,
        (P.toPMF (x, y)).toReal * (f x c).toReal *
          (1 - if (g c y : ℕ) = 0 then (1 : ℝ) else 0) := by
    calc 1 - topOneHitProb P f g
        = (∑ x : 𝒳, ∑ y : Fin N, ∑ c : C, (P.toPMF (x, y)).toReal * (f x c).toReal) -
            topOneHitProb P f g := by rw [sum_joint_weights_eq_one P f]
      _ = _ := by
          rw [topOneHitProb_def, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
  rw [herr, hdist]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  by_cases h0 : (g c y : ℕ) = 0
  · simp only [h0, ↓reduceIte, sub_self]
    exact mul_nonneg (by norm_num) (rankingDistortion_nonneg (g c) y)
  · simp only [h0, ↓reduceIte, sub_zero]
    linarith [half_le_rankingDistortion_of_ne_zero h0]

private def jointXCYPMF [Finite 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {k : ℕ} (f : 𝒳 → PMF (Fin (k + 1))) :
    PMF ((𝒳 × Fin N) × Fin (k + 1)) :=
  channelJointPMF P.toPMF (fun z : 𝒳 × Fin N ↦ f z.1)

private lemma fst_toPMF_apply [Finite 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P] (x : 𝒳) :
    P.fst.toPMF x = ∑ y : Fin N, P.toPMF (x, y) := by
  let _ := Fintype.ofFinite 𝒳
  rw [Measure.toPMF_apply, Measure.fst_apply (measurableSet_singleton x)]
  conv_lhs => rw [← P.toPMF_toMeasure]
  rw [PMF.toMeasure_apply P.toPMF (measurable_fst (measurableSet_singleton x)), tsum_fintype,
    Fintype.sum_prod_type, Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [hx']
  · intro hx
    exact False.elim (hx (Finset.mem_univ x))

private lemma map_fst_snd_jointXCYPMF [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {k : ℕ} (f : 𝒳 → PMF (Fin (k + 1))) :
    (jointXCYPMF P f).map (fun ω ↦ (ω.1.1, ω.2)) = channelJointPMF P.fst.toPMF f := by
  let _ := Fintype.ofFinite 𝒳
  ext ⟨x, c⟩
  rw [PMF.map_apply, tsum_fintype, channelJointPMF_apply, fst_toPMF_apply, Finset.sum_mul,
    Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c]
  · simp only [Prod.mk.injEq, and_true]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [jointXCYPMF, channelJointPMF_apply]
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [hx'.symm]
    · intro hx
      exact False.elim (hx (Finset.mem_univ x))
  · intro c' _ hc'
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    simp [hc'.symm]
  · intro hc
    exact False.elim (hc (Finset.mem_univ c))

private lemma qaryEntropy_eq_mul_log_add_binEntropy {q : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Real.qaryEntropy q p = p * Real.log ((q : ℝ) - 1) + Real.binEntropy p := by
  let g : ℝ → ℝ := fun t ↦ t * Real.log ((q : ℝ) - 1) + Real.binEntropy t
  have hf_diff : DifferentiableOn ℝ (Real.qaryEntropy q) (Set.Ioo 0 1) := fun t ht ↦
    (Real.differentiableAt_qaryEntropy ht.1.ne' ht.2.ne).differentiableWithinAt
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo 0 1) := by
    intro t ht
    have hd : DifferentiableAt ℝ g t :=
      ((differentiableAt_id.mul (differentiableAt_const _)).add
        (Real.differentiableAt_binEntropy ht.1.ne' ht.2.ne))
    exact hd.differentiableWithinAt
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_eq_add_of_fderiv_eq isPreconnected_Ioo hf_diff hg_diff
    fun t ht ↦ by
      have hf' := Real.hasDerivAt_qaryEntropy (q := q) ht.1.ne' ht.2.ne
      have hg1 : HasDerivAt (fun u : ℝ ↦ u * Real.log ((q : ℝ) - 1))
          (1 * Real.log ((q : ℝ) - 1)) t := (hasDerivAt_id t).mul_const _
      have hg2 : HasDerivAt g (1 * Real.log ((q : ℝ) - 1) + (Real.log (1 - t) - Real.log t)) t :=
        hg1.add (Real.hasDerivAt_binEntropy ht.1.ne' ht.2.ne)
      have hg' : HasDerivAt g (Real.log ((q : ℝ) - 1) + Real.log (1 - t) - Real.log t) t := by
        convert hg2 using 1
        ring
      rw [hf'.hasFDerivAt.fderiv, hg'.hasFDerivAt.fderiv]
  have hcont_g : Continuous g := by fun_prop
  have hclos : (Set.Icc (0 : ℝ) 1).EqOn (Real.qaryEntropy q) (fun t ↦ g t + c) := by
    rw [← closure_Ioo zero_ne_one]
    exact hc.closure Real.qaryEntropy_continuous (hcont_g.add continuous_const)
  have hc0 : c = 0 := by
    have h0 := hclos (Set.left_mem_Icc.2 zero_le_one)
    simp [g] at h0
    exact h0.symm
  simpa [g, hc0] using hclos hp

/-- **Fano ranking converse in terms of top-$1$ error probability**: for $N \ge 2$ and any
randomised encoder `f` and permutation decoder `g`, with top-$1$ error
$p_e = 1 - p_{\mathrm{top}\text{-}1}$, $H(Y) - h(p_e) - p_e \log(N - 1) \le I(X; C)$. -/
theorem fano_ranking_converse_error_bound (hN : 2 ≤ N) [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {k : ℕ} (f : 𝒳 → PMF (Fin (k + 1))) (g : Fin (k + 1) → Equiv.Perm (Fin N)) :
    let pe := 1 - topOneHitProb P f g
    shannonEntropyRVReal Prod.snd P - Real.binEntropy pe - pe * Real.log ((N : ℝ) - 1) ≤
      retrievalEncoderMutualInfo P f := by
  intro pe
  set μ : Measure ((𝒳 × Fin N) × Fin (k + 1)) := (jointXCYPMF P f).toMeasure
  let rvX : (𝒳 × Fin N) × Fin (k + 1) → 𝒳 := fun ω ↦ ω.1.1
  let rvY : (𝒳 × Fin N) × Fin (k + 1) → Fin N := fun ω ↦ ω.1.2
  let rvC : (𝒳 × Fin N) × Fin (k + 1) → Fin (k + 1) := fun ω ↦ ω.2
  have hX : Measurable rvX := Measurable.of_discrete
  have hY : Measurable rvY := Measurable.of_discrete
  have hC : Measurable rvC := Measurable.of_discrete
  have h_fst : μ.map Prod.fst = P := by
    rw [PMF.toMeasure_map _ _ measurable_fst, jointXCYPMF, map_fst_channelJointPMF,
      P.toPMF_toMeasure]
  have h_HY : shannonEntropyRVReal rvY μ = shannonEntropyRVReal Prod.snd P := by
    rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
      show rvY = Prod.snd ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_snd measurable_fst, h_fst]
  have h_IXC : (mutualInfoRV rvX rvC μ).toReal = retrievalEncoderMutualInfo P f := by
    rw [mutualInfoRV_def, PMF.toMeasure_map _ _ (hX.prodMk hC), map_fst_snd_jointXCYPMF,
      toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat, retrievalEncoderMutualInfo_def]
  have h_markov : condMutualInfoRVReal rvC rvY rvX μ = 0 := by
    rw [condMutualInfoRVReal_eq_zero_iff hC.aemeasurable hY.aemeasurable hX.aemeasurable]
    intro c y x
    have h1 : μ.real (rvC ⁻¹' {c} ∩ (rvY ⁻¹' {y} ∩ rvX ⁻¹' {x})) =
        (P.toPMF (x, y)).toReal * (f x c).toReal := by
      have hset : rvC ⁻¹' {c} ∩ (rvY ⁻¹' {y} ∩ rvX ⁻¹' {x}) = {((x, y), c)} := by
        ext ⟨⟨x', y'⟩, c'⟩
        simp only [rvX, rvY, rvC, mem_inter_iff, mem_preimage, mem_singleton_iff, Prod.mk.injEq]
        tauto
      rw [hset, Measure.real, ← Measure.toPMF_apply, PMF.toMeasure_toPMF, jointXCYPMF,
        channelJointPMF_apply, ENNReal.toReal_mul]
    have h2 : μ.real (rvX ⁻¹' {x}) = (P.fst.toPMF x).toReal := by
      have h2_enn : μ (rvX ⁻¹' {x}) = P.fst.toPMF x := by
        have hset : rvX ⁻¹' {x} = Prod.fst ⁻¹' (Prod.fst ⁻¹' {x}) := rfl
        rw [hset, ← Measure.map_apply measurable_fst
          (measurable_fst (measurableSet_singleton x)), h_fst,
          ← Measure.fst_apply (measurableSet_singleton x), Measure.toPMF_apply]
      rw [Measure.real, h2_enn]
    have h3 : μ.real (rvC ⁻¹' {c} ∩ rvX ⁻¹' {x}) = (P.fst.toPMF x).toReal * (f x c).toReal := by
      have hmap : μ.map (fun ω ↦ (rvX ω, rvC ω)) = (channelJointPMF P.fst.toPMF f).toMeasure := by
        rw [PMF.toMeasure_map _ _ (hX.prodMk hC), map_fst_snd_jointXCYPMF]
      have hset : rvC ⁻¹' {c} ∩ rvX ⁻¹' {x} = (fun ω ↦ (rvX ω, rvC ω)) ⁻¹' {(x, c)} := by
        ext ω
        simp [rvX, rvC, and_comm]
      rw [hset, Measure.real, ← Measure.map_apply (hX.prodMk hC) (measurableSet_singleton _),
        hmap, ← Measure.toPMF_apply, PMF.toMeasure_toPMF, channelJointPMF_apply, ENNReal.toReal_mul]
    have h4 : μ.real (rvY ⁻¹' {y} ∩ rvX ⁻¹' {x}) = (P.toPMF (x, y)).toReal := by
      have hset : rvY ⁻¹' {y} ∩ rvX ⁻¹' {x} = Prod.fst ⁻¹' {(x, y)} := by
        ext ⟨⟨x', y'⟩, c'⟩
        simp [rvX, rvY, and_comm]
      rw [hset, Measure.real, ← Measure.map_apply measurable_fst (measurableSet_singleton _),
        h_fst, ← Measure.toPMF_apply]
    rw [h1, h2, h3, h4]
    ring
  have h_dpi : (mutualInfoRV rvY rvC μ).toReal ≤ (mutualInfoRV rvX rvC μ).toReal := by
    have hce : condEntropyRVReal rvC rvX μ ≤ condEntropyRVReal rvC rvY μ := by
      have hsub := condMutualInfoRVReal_eq_cond_sub (P := μ)
        hC.aemeasurable hY.aemeasurable hX.aemeasurable
      rw [h_markov] at hsub
      have hswap : condEntropyRVReal rvC (fun ω ↦ (rvY ω, rvX ω)) μ =
          condEntropyRVReal rvC (fun ω ↦ (rvX ω, rvY ω)) μ :=
        condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm
          hC.aemeasurable (hX.prodMk hY).aemeasurable
      linarith [condEntropyRVReal_prod_right_le (P := μ)
        hC.aemeasurable hX.aemeasurable hY.aemeasurable]
    rw [mutualInfoRV_comm hY.aemeasurable hC.aemeasurable,
      mutualInfoRV_comm hX.aemeasurable hC.aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hC.aemeasurable hY.aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hC.aemeasurable hX.aemeasurable]
    linarith
  let gHat : Fin (k + 1) → Fin N := fun c ↦ (g c).symm ⟨0, by omega⟩
  have hpe_eq : μ.real {ω | gHat (rvC ω) ≠ rvY ω} = pe := by
    have hiff : ∀ (y : Fin N) (c : Fin (k + 1)),
        (gHat c ≠ y) ↔ (g c y : ℕ) ≠ 0 := fun y c ↦ by
      simp only [gHat, ne_eq, Equiv.symm_apply_eq, Fin.ext_iff]
      exact ne_comm
    rw [Measure.real,
      PMF.toMeasure_apply (jointXCYPMF P f)
        (MeasurableSet.of_discrete (s := {ω | gHat (rvC ω) ≠ rvY ω})),
      tsum_fintype,
      ENNReal.toReal_sum fun ω _ ↦ ne_top_of_le_ne_top ((jointXCYPMF P f).apply_ne_top ω)
        (Set.indicator_le_self _ _ ω),
      Fintype.sum_prod_type (f := fun z : (𝒳 × Fin N) × Fin (k + 1) ↦
        ({ω | gHat (rvC ω) ≠ rvY ω}.indicator (jointXCYPMF P f) z).toReal),
      Fintype.sum_prod_type]
    have hsum1 : ∑ x : 𝒳, ∑ y : Fin N, ∑ c : Fin (k + 1),
        ({ω | gHat (rvC ω) ≠ rvY ω}.indicator (jointXCYPMF P f) ((x, y), c)).toReal =
        ∑ x : 𝒳, ∑ y : Fin N, ∑ c : Fin (k + 1),
          (P.toPMF (x, y)).toReal * (f x c).toReal *
            (1 - if (g c y : ℕ) = 0 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
        Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases h0 : (g c y : ℕ) = 0
      · have hnot : ¬ (gHat c ≠ y) := fun h ↦ ((hiff y c).1 h) h0
        simp [rvY, rvC, h0, hnot]
      · have hyes : gHat c ≠ y := (hiff y c).2 h0
        simp [rvY, rvC, h0, hyes, jointXCYPMF, channelJointPMF_apply, ENNReal.toReal_mul]
    rw [hsum1]
    calc (∑ x : 𝒳, ∑ y : Fin N, ∑ c : Fin (k + 1),
            (P.toPMF (x, y)).toReal * (f x c).toReal *
              (1 - if (g c y : ℕ) = 0 then (1 : ℝ) else 0))
        = (∑ x : 𝒳, ∑ y : Fin N, ∑ c : Fin (k + 1),
            (P.toPMF (x, y)).toReal * (f x c).toReal) - topOneHitProb P f g := by
          rw [topOneHitProb_def, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
      _ = pe := by rw [sum_joint_weights_eq_one P f]
  have hfano := condEntropyRVReal_le_binEntropy_add_mul_log (P := μ) (by simpa using hN)
    hY.aemeasurable hC.aemeasurable (Measurable.of_discrete (f := gHat))
  rw [hpe_eq, Fintype.card_fin] at hfano
  have hmiY := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := μ)
    hY.aemeasurable hC.aemeasurable
  linarith

/-- **Repaired ranking Fano converse**: when $N \ge 2$,
$2D \le 1 - 1/N$, and $\mathbb{E}[d((X, Y), g(C))] \le D$,
$H(Y) - h(2D) - 2D\log(N - 1) \le I(X; C)$. -/
theorem fano_ranking_converse_bound (hN : 2 ≤ N) [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {k : ℕ} (f : 𝒳 → PMF (Fin (k + 1))) (g : Fin (k + 1) → Equiv.Perm (Fin N))
    {D : ℝ} (hDist : retrievalExpectedDistortion P f g ≤ D)
    (hD : 2 * D ≤ 1 - 1 / (N : ℝ)) :
    repairedRankingFanoBound N (shannonEntropyRVReal Prod.snd P) D ≤
      retrievalEncoderMutualInfo P f := by
  set pe := 1 - topOneHitProb P f g
  have hpe_le_2D : pe ≤ 2 * D :=
    (expected_rankingDistortion_ge_half_one_sub_top1 P f g).trans
      (mul_le_mul_of_nonneg_left hDist (by norm_num))
  have htop_le_one : topOneHitProb P f g ≤ 1 := by
    calc topOneHitProb P f g
        ≤ ∑ x : 𝒳, ∑ y : Fin N, ∑ c : Fin (k + 1),
            (P.toPMF (x, y)).toReal * (f x c).toReal := by
          rw [topOneHitProb_def]
          refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
            Finset.sum_le_sum fun c _ ↦ ?_
          have hmul : (if (g c y : ℕ) = 0 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
          have hnn : 0 ≤ (P.toPMF (x, y)).toReal * (f x c).toReal :=
            mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          simpa using mul_le_mul_of_nonneg_left hmul hnn
      _ = 1 := sum_joint_weights_eq_one P f
  have hpe_nonneg : 0 ≤ pe := sub_nonneg.2 htop_le_one
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hupper : 1 - 1 / (N : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith
  have hmono := (Real.qaryEntropy_strictMonoOn hN).monotoneOn
    ⟨hpe_nonneg, hpe_le_2D.trans hD⟩ ⟨hpe_nonneg.trans hpe_le_2D, hD⟩ hpe_le_2D
  rw [qaryEntropy_eq_mul_log_add_binEntropy ⟨hpe_nonneg, (hpe_le_2D.trans hD).trans hupper⟩,
    qaryEntropy_eq_mul_log_add_binEntropy ⟨hpe_nonneg.trans hpe_le_2D, hD.trans hupper⟩] at hmono
  have herr_bound := fano_ranking_converse_error_bound hN P f g
  rw [repairedRankingFanoBound_def]
  linarith

/-- Rate-distortion form of the repaired ranking Fano converse:
$H(Y) - h(2D) - 2D\log(N - 1) \le R(D)$ for $N \ge 2$ and $2D \le 1 - 1/N$. -/
theorem repairedRankingFanoBound_le_retrievalRateDistortion (hN : 2 ≤ N)
    [Fintype 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {D : ℝ} (hfeas : IsRetrievalDistortionFeasible P D)
    (hD : 2 * D ≤ 1 - 1 / (N : ℝ)) :
    repairedRankingFanoBound N (shannonEntropyRVReal Prod.snd P) D ≤
      retrievalRateDistortion P D := by
  rw [retrievalRateDistortion_def]
  rcases hfeas with ⟨k₀, f₀, g₀, _, hfg₀⟩
  refine le_csInf ⟨retrievalEncoderMutualInfo P f₀, k₀, f₀, g₀, hfg₀, rfl⟩ ?_
  rintro r ⟨k, f, g, hfg, rfl⟩
  exact fano_ranking_converse_bound hN P f g hfg hD

end RankingFanoConverse

/-! ### Modality skew, independence, full redundancy, and contrastive bounds -/

section SkewAndCorollaries

/-- Marginal entropy imbalance $\Delta H = \sum_{m=1}^M |H_m - \overline{H}|$ is nonnegative. -/
theorem entropyImbalance_nonneg {M : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)]
    (PX : Measure (∀ m, 𝒳 m)) :
    0 ≤ entropyImbalance PX := by
  rw [entropyImbalance_def]
  exact Finset.sum_nonneg fun m _ ↦ abs_nonneg _

/-- When all modalities have equal marginal entropy $H_m = \overline{H}$, both $\Delta H = 0$
and the skew penalty $\kappa \Delta H = 0$ vanish. -/
theorem entropyImbalance_eq_zero_of_balanced {M : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)]
    (PX : Measure (∀ m, 𝒳 m))
    (hbal : ∀ m : Fin M, modalityMarginalEntropy PX m = balancedEntropy PX) :
    entropyImbalance PX = 0 := by
  rw [entropyImbalance_def]
  exact Finset.sum_eq_zero fun m _ ↦ by simp [hbal m]

/-- Under balanced marginal entropies for $M \ge 2$ modalities with strictly positive total marginal
entropy $\sum_{m=1}^M H_m > 0$, both $M - 1 > 0$ and $\sum_{m=1}^M H_m > 0$ (certifying
non-degenerate division in `modalitySkewCoeff` and `redundancyRatio`) and the skew penalty
$\kappa \Delta H$ vanishes. -/
theorem modalitySkewCoeff_mul_entropyImbalance_eq_zero_of_balanced {M : ℕ} (hM : 2 ≤ M)
    {𝒳 : Fin M → Type*} [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)]
    (PX : Measure (∀ m, 𝒳 m))
    (hbal : ∀ m : Fin M, modalityMarginalEntropy PX m = balancedEntropy PX)
    (hpos : 0 < ∑ m : Fin M, modalityMarginalEntropy PX m) :
    0 < (M : ℝ) - 1 ∧ 0 < ∑ m : Fin M, modalityMarginalEntropy PX m ∧
      modalitySkewCoeff PX * entropyImbalance PX = 0 := by
  have hM' : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  refine ⟨by linarith, hpos, ?_⟩
  rw [entropyImbalance_eq_zero_of_balanced PX hbal, mul_zero]

/-- When all $M$ query modalities are mutually independent (`ProbabilityTheory.iIndepFun`),
the cross-modal redundancy $I_{\mathrm{cross}}$ vanishes. -/
theorem crossModalRedundancy_eq_zero_of_iIndepFun {M : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)]
    (PX : Measure (∀ m, 𝒳 m)) [IsProbabilityMeasure PX]
    (hindep : ProbabilityTheory.iIndepFun (fun m (x : ∀ j, 𝒳 j) ↦ x m) PX) :
    crossModalRedundancy PX = 0 := by
  rw [crossModalRedundancy_def]
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun m' _ ↦ ?_
  split_ifs with hm
  · have hpair := hindep.indepFun hm
    have hmi := (mutualInfoRV_eq_zero_iff_indepFun
      (measurable_pi_apply m).aemeasurable (measurable_pi_apply m').aemeasurable).2 hpair
    rw [hmi, ENNReal.toReal_zero]
  · rfl

/-- When all $M$ query modalities are mutually independent and total marginal entropy
$\sum_{m=1}^M H_m$ is strictly positive, the denominator is nonzero and the redundancy ratio
$\varrho$ is zero. -/
theorem redundancyRatio_eq_zero_of_iIndepFun {M : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)] [∀ m, MeasurableSingletonClass (𝒳 m)]
    (PX : Measure (∀ m, 𝒳 m)) [IsProbabilityMeasure PX]
    (hindep : ProbabilityTheory.iIndepFun (fun m (x : ∀ j, 𝒳 j) ↦ x m) PX)
    (hpos : 0 < ∑ m : Fin M, modalityMarginalEntropy PX m) :
    (∑ m : Fin M, modalityMarginalEntropy PX m) ≠ 0 ∧ redundancyRatio PX = 0 := by
  refine ⟨hpos.ne', ?_⟩
  have hcross : crossModalRedundancy PX = 0 := by
    rw [crossModalRedundancy_def]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun m' _ ↦ ?_
    split_ifs with hm
    · have hm1 : AEMeasurable (fun x : ∀ j, 𝒳 j ↦ x m) PX :=
        (measurable_pi_apply m).aemeasurable
      have hm2 : AEMeasurable (fun x : ∀ j, 𝒳 j ↦ x m') PX :=
        (measurable_pi_apply m').aemeasurable
      rw [toReal_mutualInfoRV_eq_add_sub_joint hm1 hm2,
        (shannonEntropyRVReal_prod_eq_add_iff hm1 hm2).2 (hindep.indepFun hm), sub_self]
    · rfl
  rw [redundancyRatio_def, hcross, zero_div]

/-- Under mutual independence of $M \ge 2$ modalities with strictly positive total marginal
entropy $\sum_{m=1}^M H_m > 0$, the denominator in $\varrho$ is nonzero, $\kappa = 1 / (M - 1)$,
and $\kappa \in [0, 1]$. -/
theorem modalitySkewCoeff_of_iIndepFun {M : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)] [∀ m, MeasurableSingletonClass (𝒳 m)]
    (PX : Measure (∀ m, 𝒳 m)) [IsProbabilityMeasure PX]
    (hindep : ProbabilityTheory.iIndepFun (fun m (x : ∀ j, 𝒳 j) ↦ x m) PX)
    (hM : 2 ≤ M)
    (hpos : 0 < ∑ m : Fin M, modalityMarginalEntropy PX m) :
    (∑ m : Fin M, modalityMarginalEntropy PX m) ≠ 0 ∧
      modalitySkewCoeff PX = 1 / ((M : ℝ) - 1) ∧ modalitySkewCoeff PX ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hne, hρ⟩ := redundancyRatio_eq_zero_of_iIndepFun PX hindep hpos
  have hκ : modalitySkewCoeff PX = 1 / ((M : ℝ) - 1) := by
    rw [modalitySkewCoeff_def, hρ, sub_zero]
  have hM' : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  refine ⟨hne, hκ, ?_, ?_⟩
  · rw [hκ]
    positivity
  · rw [hκ, div_le_one hM1]
    linarith

private lemma map_singleton_eq_sum {Ω β : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [MeasurableSpace β] [MeasurableSingletonClass β]
    [DecidableEq β] (μ : Measure Ω) [IsProbabilityMeasure μ] {φ : Ω → β} (hφ : Measurable φ)
    (b : β) :
    (μ.map φ) {b} = ∑ x : Ω, if φ x = b then μ {x} else 0 := by
  rw [Measure.map_apply hφ (measurableSet_singleton b)]
  conv_lhs => rw [← μ.toPMF_toMeasure]
  rw [PMF.toMeasure_apply μ.toPMF (hφ (measurableSet_singleton b)), tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxb : φ x = b <;> simp [hxb, Measure.toPMF_apply]

/-- For $M = 2$ identical non-degenerate modalities concentrated on the diagonal $X_0 = X_1$,
$I_{\mathrm{cross}} = 2 H_0$, $\varrho = 1$, and $\kappa = 0$. -/
theorem redundancyRatio_eq_one_of_identical_two {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (PX : Measure (∀ _ : Fin 2, α)) [IsProbabilityMeasure PX]
    (hdiag : ∀ x : ∀ _ : Fin 2, α, x 0 ≠ x 1 → PX {x} = 0)
    (hpos : 0 < modalityMarginalEntropy PX 0) :
    crossModalRedundancy PX = 2 * modalityMarginalEntropy PX 0 ∧
      redundancyRatio PX = 1 ∧ modalitySkewCoeff PX = 0 := by
  classical
  have hmap01 : PX.map (fun x : ∀ _ : Fin 2, α ↦ x 1) =
      PX.map (fun x : ∀ _ : Fin 2, α ↦ x 0) := by
    refine Measure.ext_of_singleton fun a ↦ ?_
    rw [map_singleton_eq_sum PX (measurable_pi_apply 1),
      map_singleton_eq_sum PX (measurable_pi_apply 0)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h01 : x 0 = x 1
    · simp [h01]
    · simp [hdiag x h01]
  have hH1 : modalityMarginalEntropy PX 1 = modalityMarginalEntropy PX 0 := by
    rw [modalityMarginalEntropy_def, modalityMarginalEntropy_def, shannonEntropyRVReal_def,
      shannonEntropyRVReal_def, hmap01]
  let diagEmb : α → α × α := fun a ↦ (a, a)
  have hdiag_inj : Function.Injective diagEmb := fun _ _ h ↦ (Prod.mk.inj h).1
  have hmap_joint : PX.map (fun x : ∀ _ : Fin 2, α ↦ (x 0, x 1)) =
      (PX.map (fun x : ∀ _ : Fin 2, α ↦ x 0)).map diagEmb := by
    refine Measure.ext_of_singleton fun p ↦ ?_
    rw [map_singleton_eq_sum PX Measurable.of_discrete,
      map_singleton_eq_sum (PX.map (fun x : ∀ _ : Fin 2, α ↦ x 0)) Measurable.of_discrete]
    simp_rw [map_singleton_eq_sum PX (measurable_pi_apply 0)]
    have hpush : ∀ a : α,
        (if diagEmb a = p then ∑ x : ∀ _ : Fin 2, α, if x 0 = a then PX {x} else 0 else 0) =
          ∑ x : ∀ _ : Fin 2, α, if diagEmb a = p then (if x 0 = a then PX {x} else 0) else 0 :=
      fun a ↦ by split_ifs <;> simp
    have hswap : ∀ x : ∀ _ : Fin 2, α,
        (∑ a : α, if diagEmb a = p then (if x 0 = a then PX {x} else 0) else 0) =
          if diagEmb (x 0) = p then PX {x} else 0 := fun x ↦ by
      rw [Finset.sum_eq_single (x 0)]
      · simp
      · intro a _ ha
        simp [ha.symm]
      · intro hx
        exact False.elim (hx (Finset.mem_univ (x 0)))
    simp_rw [hpush]
    rw [Finset.sum_comm]
    simp_rw [hswap]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h01 : x 0 = x 1
    · simp [diagEmb, h01]
    · simp [hdiag x h01]
  have hHjoint : shannonEntropyRVReal (fun x : ∀ _ : Fin 2, α ↦ (x 0, x 1)) PX =
      modalityMarginalEntropy PX 0 := by
    rw [shannonEntropyRVReal_def, hmap_joint, modalityMarginalEntropy_def, shannonEntropyRVReal_def]
    have hpmf : ((PX.map (fun x : ∀ _ : Fin 2, α ↦ x 0)).map diagEmb).toPMF =
        (PX.map (fun x : ∀ _ : Fin 2, α ↦ x 0)).toPMF.map diagEmb := by
      ext p
      rw [Measure.toPMF_apply, map_singleton_eq_sum _ Measurable.of_discrete,
        PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [Measure.toPMF_apply, eq_comm]
    have h1 : shannonEntropyReal ((PX.map (fun x : ∀ _ : Fin 2, α ↦ x 0)).map diagEmb) =
        pmfShannonEntropyReal
          (((PX.map (fun x : ∀ _ : Fin 2, α ↦ x 0)).map diagEmb).toPMF) := by
      rw [← shannonEntropyReal_toMeasure, Measure.toPMF_toMeasure]
    have h2 : shannonEntropyReal (PX.map (fun x : ∀ _ : Fin 2, α ↦ x 0)) =
        pmfShannonEntropyReal ((PX.map (fun x : ∀ _ : Fin 2, α ↦ x 0)).toPMF) := by
      rw [← shannonEntropyReal_toMeasure, Measure.toPMF_toMeasure]
    rw [h1, h2, hpmf, pmfShannonEntropyReal_map_of_injective _ hdiag_inj]
  have hmi01 : (mutualInfoRV (fun x : ∀ _ : Fin 2, α ↦ x 0)
      (fun x : ∀ _ : Fin 2, α ↦ x 1) PX).toReal = modalityMarginalEntropy PX 0 := by
    rw [toReal_mutualInfoRV_eq_add_sub_joint (measurable_pi_apply 0).aemeasurable
      (measurable_pi_apply 1).aemeasurable, hHjoint]
    rw [← modalityMarginalEntropy_def, ← modalityMarginalEntropy_def]
    linarith
  have hicross : crossModalRedundancy PX = 2 * modalityMarginalEntropy PX 0 := by
    rw [crossModalRedundancy_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, zero_add, add_zero,
      Fin.isValue, one_ne_zero, zero_ne_one]
    rw [mutualInfoRV_comm (measurable_pi_apply 1).aemeasurable (measurable_pi_apply 0).aemeasurable,
      hmi01]
    ring
  have hsumH : ∑ m : Fin 2, modalityMarginalEntropy PX m = 2 * modalityMarginalEntropy PX 0 := by
    rw [Fin.sum_univ_two, hH1]
    ring
  have hrho : redundancyRatio PX = 1 := by
    rw [redundancyRatio_def, hicross, hsumH, div_self (by linarith)]
  refine ⟨hicross, hrho, ?_⟩
  rw [modalitySkewCoeff_def, hrho]
  norm_num

/-- Unimodal reduction ($M = 1$): cross-modal redundancy and entropy imbalance vanish. -/
theorem unimodal_skew_terms_eq_zero {𝒳 : Fin 1 → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)]
    (PX : Measure (∀ m, 𝒳 m)) :
    crossModalRedundancy PX = 0 ∧ entropyImbalance PX = 0 := by
  refine ⟨?_, ?_⟩
  · rw [crossModalRedundancy_def]
    simp [Fin.eq_zero]
  · rw [entropyImbalance_def, balancedEntropy_def]
    simp

/-- Unimodal converse reduction: for $M = 1$ modality and $N \ge 2$
documents with $2D \le 1 - 1/N$, cross-modal redundancy and entropy imbalance vanish and the
repaired ranking Fano bound lower-bounds $R(D)$. -/
theorem unimodal_repaired_converse {N : ℕ} {𝒳 : Fin 1 → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)] [∀ m, MeasurableSingletonClass (𝒳 m)]
    (P : Measure ((∀ m, 𝒳 m) × Fin N)) [IsProbabilityMeasure P] (hN : 2 ≤ N)
    {D : ℝ} (hfeas : IsRetrievalDistortionFeasible P D) (hD : 2 * D ≤ 1 - 1 / (N : ℝ)) :
    crossModalRedundancy P.fst = 0 ∧ entropyImbalance P.fst = 0 ∧
      repairedRankingFanoBound N (shannonEntropyRVReal Prod.snd P) D ≤
        retrievalRateDistortion P D := by
  have ⟨hcross, himb⟩ := unimodal_skew_terms_eq_zero P.fst
  exact ⟨hcross, himb, repairedRankingFanoBound_le_retrievalRateDistortion hN P hfeas hD⟩

/-- Balanced converse reduction: for $M \ge 2$ modalities with equal
marginal entropies $H_m = \overline{H}$, strictly positive total marginal entropy
$\sum_{m=1}^M H_m > 0$, and $N \ge 2$ documents with $2D \le 1 - 1/N$, $\Delta H = 0$,
$\kappa \Delta H = 0$, and the repaired ranking Fano bound lower-bounds $R(D)$. -/
theorem balanced_repaired_converse {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)] [∀ m, MeasurableSingletonClass (𝒳 m)]
    (P : Measure ((∀ m, 𝒳 m) × Fin N)) [IsProbabilityMeasure P]
    (hbal : ∀ m : Fin M, modalityMarginalEntropy P.fst m = balancedEntropy P.fst)
    (hpos : 0 < ∑ m : Fin M, modalityMarginalEntropy P.fst m)
    {D : ℝ} (hfeas : IsRetrievalDistortionFeasible P D) (hD : 2 * D ≤ 1 - 1 / (N : ℝ)) :
    entropyImbalance P.fst = 0 ∧ modalitySkewCoeff P.fst * entropyImbalance P.fst = 0 ∧
      repairedRankingFanoBound N (shannonEntropyRVReal Prod.snd P) D ≤
        retrievalRateDistortion P D :=
  ⟨entropyImbalance_eq_zero_of_balanced P.fst hbal,
    (modalitySkewCoeff_mul_entropyImbalance_eq_zero_of_balanced hM P.fst hbal hpos).2.2,
    repairedRankingFanoBound_le_retrievalRateDistortion hN P hfeas hD⟩

variable {𝒳 : Type*} {N : ℕ}

/-- Any encoder into a codebook of size $k + 1$ has mutual information at most $\log(k + 1)$. -/
theorem retrievalEncoderMutualInfo_le_log_card [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {k : ℕ} (f : 𝒳 → PMF (Fin (k + 1))) :
    retrievalEncoderMutualInfo P f ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
  rw [retrievalEncoderMutualInfo_def]
  simpa using channelMutualInfoNat_le_log_card_right P.fst.toPMF f

/-- For a deterministic encoder `enc : 𝒳 → Fin (k + 1)`, $I(X; C) = H(C)$. -/
theorem deterministic_encoder_rate_eq_entropy [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {k : ℕ} (enc : 𝒳 → Fin (k + 1)) :
    retrievalEncoderMutualInfo P (fun x ↦ PMF.pure (enc x)) =
      pmfShannonEntropyReal (P.fst.toPMF.map enc) := by
  rw [retrievalEncoderMutualInfo_def, channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
    channelOutputPMF_def]
  have hzero : ∑ x : 𝒳, (P.fst.toPMF x).toReal *
      pmfShannonEntropyReal (PMF.pure (enc x)) = 0 := by
    simp [pmfShannonEntropyReal_pure]
  rw [hzero, sub_zero]
  rfl

/-- A deterministic encoder into a codebook of size $k + 1$ has rate at most $\log(k + 1)$. -/
theorem deterministic_encoder_rate_le_log_card [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {k : ℕ} (enc : 𝒳 → Fin (k + 1)) :
    retrievalEncoderMutualInfo P (fun x ↦ PMF.pure (enc x)) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
  retrievalEncoderMutualInfo_le_log_card P (fun x ↦ PMF.pure (enc x))

/-- Repaired codebook cardinality bound: any deterministic encoder
into `Fin (k + 1)` and decoder `g` achieving expected distortion $\le D$ with $2D \le 1 - 1/N$
satisfies $H(Y) - h(2D) - 2D\log(N - 1) \le \log(k + 1)$. -/
theorem repairedRankingFanoBound_le_log_card_of_deterministic (hN : 2 ≤ N)
    [Finite 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {k : ℕ} (enc : 𝒳 → Fin (k + 1)) (g : Fin (k + 1) → Equiv.Perm (Fin N))
    {D : ℝ} (hDist : retrievalExpectedDistortion P (fun x ↦ PMF.pure (enc x)) g ≤ D)
    (hD : 2 * D ≤ 1 - 1 / (N : ℝ)) :
    repairedRankingFanoBound N (shannonEntropyRVReal Prod.snd P) D ≤
      Real.log ((k + 1 : ℕ) : ℝ) := by
  let _ := Fintype.ofFinite 𝒳
  exact (fano_ranking_converse_bound hN P (fun x ↦ PMF.pure (enc x)) g hDist hD).trans
    (deterministic_encoder_rate_le_log_card P enc)

end SkewAndCorollaries

end Papers.arxiv_2509_11054

end
