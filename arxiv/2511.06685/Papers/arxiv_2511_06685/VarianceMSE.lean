module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Jia, Peter Frazier, Nathan Kallus,
   Christina Lee Yu, "Experimentation Under Non-stationary Interference", arXiv:2511.06685 (v1),
   https://arxiv.org/abs/2511.06685. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2511_06685.Covariance

/-!
# Variance and Mean Squared Error Bounds via Average Cluster Degree

Formalization of the variance bound in terms of average cluster degree, the
logarithmic-horizon variance corollaries, the cluster-degree exposure probability lower bounds, the
mean squared error decomposition and bounds, and the no-interference sanity
check for Su Jia, Peter Frazier, Nathan Kallus, and Christina Lee Yu, *"Experimentation Under
Non-stationary Interference"* (`arXiv:2511.06685v1`).

## Main declarations

* `Papers.arxiv_2511_06685.variance_htEstimator_le_of_avgClusterDegree`: variance upper bound in
  terms of `avgClusterDegree` (`\label{coro:avg_CD}`, with exact leading constant `1`).
* `Papers.arxiv_2511_06685.variance_htEstimator_le_of_log_le`,
  `Papers.arxiv_2511_06685.variance_htEstimator_le_logHorizon`,
  `Papers.arxiv_2511_06685.variance_htEstimator_le_of_eq_two_mul_log`: logarithmic-horizon
  variance corollaries for `r ≤ ℓ` and `2 * tMix * Real.log (N * T) ≤ r` (and the exact choice
  `ℓ = r = 2 * tMix * Real.log (N * T)`).
* `Papers.arxiv_2511_06685.touchedTimeBlocks`,
  `Papers.arxiv_2511_06685.exposureProb_verticalDesign_ge_two_pow_neg_sum`,
  `Papers.arxiv_2511_06685.card_touchedTimeBlocks_le_two_of_le`,
  `Papers.arxiv_2511_06685.exposureProb_verticalDesign_ge_of_le`: cluster-degree lower bounds on
  vertical exposure probabilities.
* `Papers.arxiv_2511_06685.htMSE`, `Papers.arxiv_2511_06685.htMSE_eq_bias_sq_add_variance`,
  `Papers.arxiv_2511_06685.htMSE_le_of_avgClusterDegree`,
  `Papers.arxiv_2511_06685.htMSE_le_of_log_le`,
  `Papers.arxiv_2511_06685.htMSE_le_logHorizon`,
  `Papers.arxiv_2511_06685.htMSE_le_of_eq_two_mul_log`: MSE bias--variance decomposition and main
  MSE bounds.
* `Papers.arxiv_2511_06685.avgClusterDegree_eq_one_of_bot`,
  `Papers.arxiv_2511_06685.maxClusterDegree_eq_one_of_bot`,
  `Papers.arxiv_2511_06685.htMSE_le_of_noInterference`: no-interference sanity checks.

## Source correspondence

* `_main.tex` (`arXiv:2511.06685v1`):
  - Section 4.2, Theorem `\label{coro:avg_CD}` (lines 512--518):
    `variance_htEstimator_le_of_avgClusterDegree`.
  - Section 4.2, logarithmic-horizon variance corollary (lines 565--568):
    `variance_htEstimator_le_of_eq_two_mul_log`, `variance_htEstimator_le_of_log_le`,
    `variance_htEstimator_le_logHorizon`.
  - Section 4.3, Proposition *"Lower Bound for the Exposure Probability"* and `r = ℓ` bound
    (lines 574--586): `exposureProb_verticalDesign_ge_two_pow_neg_sum`,
    `card_touchedTimeBlocks_le_two_of_le`, `exposureProb_verticalDesign_ge_of_le`.
  - Section 4.3, Theorem `\label{thm:mse}` (lines 589--593):
    `htMSE_le_of_eq_two_mul_log`, `htMSE_le_of_avgClusterDegree`, `htMSE_le_of_log_le`,
    `htMSE_le_logHorizon`.
  - Section 4.3, no-interference remark (lines 595--603):
    `avgClusterDegree_eq_one_of_bot`, `maxClusterDegree_eq_one_of_bot`,
    `htMSE_le_of_noInterference`.

## Formalization Notes

None (Theorem `\label{coro:avg_CD}` holds as stated with exact constant `1` by combining the sharp
vertical-design close-by covariance bound `(1 + σ²) / (p * p')` with the non-close-by decay
bound `(1 / (p * p')) * exp(-r / tMix)` across all ordered space-time pairs).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2511_06685

/-! ### Section 1: Variance Decomposition and Average Cluster Degree -/

section VarianceBounds

variable {N T : ℕ} {S : Type*} [MeasurableSpace S]

private lemma variance_htEstimator_eq (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D]
    (r : ℕ) :
    Var[htEstimator M D r; M.jointMeasure f D] =
      (1 / ((N : ℝ) * (T : ℝ))) ^ 2 *
        ∑ p : Fin N × Fin T, ∑ q : Fin N × Fin T,
          cov[htTerm M D r p.1 p.2, htTerm M D r q.1 q.2; M.jointMeasure f D] := by
  have hfun : htEstimator M D r =
      (1 / ((N : ℝ) * (T : ℝ))) • ∑ p : Fin N × Fin T, htTerm M D r p.1 p.2 := by
    ext ω
    simp [htEstimator_apply, Fintype.sum_prod_type, Finset.sum_apply, smul_eq_mul]
  rw [hfun, variance_smul]
  congr 1
  exact variance_sum (μ := M.jointMeasure f D)
    (X := fun p : Fin N × Fin T ↦ htTerm M D r p.1 p.2)
    (fun p ↦ memLp_two_htTerm M f D r p.1 p.2)

private lemma sum_cigRel_card_eq_avgClusterDegree {ℓ : ℕ} (V : VerticalDesign N T ℓ)
    (G : Fin T → SimpleGraph (Fin N)) (hN : 0 < N) (hT : 0 < T) :
    ∑ i : Fin N, ∑ i' : Fin N,
        (Set.ncard {k : Fin (T / ℓ) | cigRel V G k i i'} : ℝ) =
      (N : ℝ) * ((T : ℝ) / (ℓ : ℝ)) * avgClusterDegree V G := by
  classical
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr V.blockLen_pos
  have hdiv_pos : 0 < T / ℓ := Nat.div_pos (Nat.le_of_dvd hT V.blockLen_dvd) V.blockLen_pos
  have hdiv_cast : ((T / ℓ : ℕ) : ℝ) = (T : ℝ) / (ℓ : ℝ) := by
    rw [Nat.cast_div V.blockLen_dvd hℓ_pos.ne']
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hdiv_ne : ((T / ℓ : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hdiv_pos).ne'
  have hncard (i i' : Fin N) :
      (Set.ncard {k : Fin (T / ℓ) | cigRel V G k i i'} : ℝ) =
        (#(univ.filter fun k : Fin (T / ℓ) ↦ cigRel V G k i i') : ℝ) := by
    rw [← Set.ncard_coe_finset]
    congr 2; ext k; simp
  have hswap :
      (∑ i : Fin N, ∑ i' : Fin N,
          (#(univ.filter fun k : Fin (T / ℓ) ↦ cigRel V G k i i') : ℝ)) =
        ∑ i : Fin N, ∑ k : Fin (T / ℓ), (clusterDegree V G k i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ∀ i' : Fin N,
        (#(univ.filter fun k : Fin (T / ℓ) ↦ cigRel V G k i i') : ℝ) =
          ∑ k : Fin (T / ℓ), if cigRel V G k i i' then (1 : ℝ) else 0 := fun i' ↦ by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> norm_num
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hset : ({i' : Fin N | cigRel V G k i i'} : Set (Fin N)) =
        ↑(univ.filter fun i' : Fin N ↦ cigRel V G k i i') := by ext i'; simp
    rw [clusterDegree_def, hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ by split_ifs <;> norm_num
  simp_rw [hncard]
  rw [hswap, avgClusterDegree_def, ← hdiv_cast]
  field_simp [hN_ne, hdiv_ne]

private lemma card_filter_Ico_fin_le {T ℓ r : ℕ} (k : ℕ) :
    #(univ.filter fun t : Fin T ↦ k * ℓ ≤ t.val ∧ t.val < (k + 1) * ℓ + r) ≤ ℓ + r := by
  let S := univ.filter fun t : Fin T ↦ k * ℓ ≤ t.val ∧ t.val < (k + 1) * ℓ + r
  have hcard : S.card = (S.image Fin.val).card :=
    (Finset.card_image_of_injective S Fin.val_injective).symm
  have hsub : S.image Fin.val ⊆ Finset.Ico (k * ℓ) ((k + 1) * ℓ + r) := by
    intro n hn
    rcases mem_image.mp hn with ⟨t, ht, rfl⟩
    exact mem_Ico.mpr (mem_filter.mp ht).2
  have hle := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico (k * ℓ) ((k + 1) * ℓ + r))
  have hsub_eq : (k + 1) * ℓ + r - k * ℓ = ℓ + r := by rw [Nat.add_mul, one_mul]; omega
  rw [hcard]
  exact hle.trans_eq hsub_eq

/-- **Variance bound using average cluster degree**:
if `0 < pMin ≤ exposureProb M.graph V.design r i t true` for all `i` and `t`, then
`Var[htEstimator M V.design r; M.jointMeasure f V.design] ≤`
`((1 + σ²) / pMin²) * ((1 / (N * T)) * ((ℓ + r)² / ℓ) * avgClusterDegree + exp(-r / tMix))`. -/
theorem variance_htEstimator_le_of_avgClusterDegree {ℓ : ℕ} (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (V : VerticalDesign N T ℓ)
    {tMix : ℝ} (hm : M.IsRapidMixing tMix) (r : ℕ) {pMin : ℝ}
    (hpMin_pos : 0 < pMin) (hpMin : ∀ i t, pMin ≤ exposureProb M.graph V.design r i t true) :
    Var[htEstimator M V.design r; M.jointMeasure f V.design] ≤
      ((1 + M.noiseVarBound) / pMin ^ 2) *
        ((1 / ((N : ℝ) * (T : ℝ))) * (((ℓ + r : ℕ) : ℝ) ^ 2 / (ℓ : ℝ)) *
          avgClusterDegree V M.graph + Real.exp (-(r : ℝ) / tMix)) := by
  classical
  have h1_le : (1 : ℝ) ≤ 1 + M.noiseVarBound := by linarith [M.noiseVarBound_nonneg]
  have hnn_sig : 0 ≤ 1 + M.noiseVarBound := by linarith
  rcases eq_or_ne N 0 with rfl | hN_ne
  · have hvar0 : Var[htEstimator M V.design r; M.jointMeasure f V.design] = 0 := by
      rw [variance_htEstimator_eq]; simp
    rw [hvar0]
    exact mul_nonneg (div_nonneg hnn_sig (sq_nonneg pMin))
      (add_nonneg (by simp) (Real.exp_pos _).le)
  rcases eq_or_ne T 0 with rfl | hT_ne
  · have hvar0 : Var[htEstimator M V.design r; M.jointMeasure f V.design] = 0 := by
      rw [variance_htEstimator_eq]; simp
    rw [hvar0]
    exact mul_nonneg (div_nonneg hnn_sig (sq_nonneg pMin))
      (add_nonneg (by simp) (Real.exp_pos _).le)
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN_ne
  have hT_pos : 0 < T := Nat.pos_of_ne_zero hT_ne
  let P := M.jointMeasure f V.design
  let closeBy (i i' : Fin N) (t t' : Fin T) : Prop :=
    ∃ k : Fin (T / ℓ), cigRel V M.graph k i i' ∧
      k.val * ℓ ≤ min t.val t'.val ∧ max t.val t'.val < (k.val + 1) * ℓ + r
  let C : ℝ := (1 + M.noiseVarBound) / pMin ^ 2
  have hC_nn : 0 ≤ C := div_nonneg hnn_sig (sq_nonneg pMin)
  have hpp_ge (i i' : Fin N) (t t' : Fin T) :
      pMin ^ 2 ≤ exposureProb M.graph V.design r i t true *
        exposureProb M.graph V.design r i' t' true := by
    rw [sq]
    exact mul_le_mul (hpMin i t) (hpMin i' t') hpMin_pos.le
      (exposureProb_nonneg _ _ _ _ _ _)
  have hcov_close (i i' : Fin N) (t t' : Fin T) :
      cov[htTerm M V.design r i t, htTerm M V.design r i' t'; P] ≤ C := by
    refine (le_abs_self _).trans
      ((abs_covariance_htTerm_verticalDesign_le M f V r i i' t t').trans ?_)
    exact div_le_div_of_nonneg_left hnn_sig (sq_pos_of_pos hpMin_pos) (hpp_ge i i' t t')
  have hcov_far (i i' : Fin N) (t t' : Fin T) (hnc : ¬ closeBy i i' t t') :
      cov[htTerm M V.design r i t, htTerm M V.design r i' t'; P] ≤
        C * Real.exp (-(r : ℝ) / tMix) := by
    rcases le_total t'.val t.val with hle | hle
    · have hnot : ∀ k : Fin (T / ℓ), cigRel V M.graph k i i' →
          ¬ (k.val * ℓ ≤ t'.val ∧ t.val < (k.val + 1) * ℓ + r) := fun k hk ⟨h1, h2⟩ ↦
        hnc ⟨k, hk, le_min (hle.trans' h1) h1, max_lt h2 (hle.trans_lt h2)⟩
      have hbd := abs_covariance_htTerm_le_of_not_closeBy M f V hm r hnot
      have hinv : (1 : ℝ) /
          (exposureProb M.graph V.design r i t true *
            exposureProb M.graph V.design r i' t' true) ≤ C := by
        refine (div_le_div_of_nonneg_right h1_le
          (mul_pos (V.exposureProb_pos M.graph r i t true)
            (V.exposureProb_pos M.graph r i' t' true)).le).trans ?_
        exact div_le_div_of_nonneg_left hnn_sig (sq_pos_of_pos hpMin_pos) (hpp_ge i i' t t')
      exact (le_abs_self _).trans (hbd.trans (mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le))
    · have hnot : ∀ k : Fin (T / ℓ), cigRel V M.graph k i' i →
          ¬ (k.val * ℓ ≤ t.val ∧ t'.val < (k.val + 1) * ℓ + r) := fun k hk ⟨h1, h2⟩ ↦
        hnc ⟨k, cigRel_symm hk, le_min h1 (h1.trans hle), max_lt (hle.trans_lt h2) h2⟩
      have hbd := abs_covariance_htTerm_le_of_not_closeBy M f V hm r hnot
      have hinv : (1 : ℝ) /
          (exposureProb M.graph V.design r i' t' true *
            exposureProb M.graph V.design r i t true) ≤ C := by
        refine (div_le_div_of_nonneg_right h1_le
          (mul_pos (V.exposureProb_pos M.graph r i' t' true)
            (V.exposureProb_pos M.graph r i t true)).le).trans ?_
        exact div_le_div_of_nonneg_left hnn_sig (sq_pos_of_pos hpMin_pos) (hpp_ge i' i t' t)
      rw [covariance_comm]
      exact (le_abs_self _).trans (hbd.trans (mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le))
  have hpair_le (i i' : Fin N) (t t' : Fin T) :
      cov[htTerm M V.design r i t, htTerm M V.design r i' t'; P] ≤
        (if closeBy i i' t t' then C else 0) + C * Real.exp (-(r : ℝ) / tMix) := by
    split_ifs with hc
    · exact (hcov_close i i' t t').trans
        (le_add_of_nonneg_right (mul_nonneg hC_nn (Real.exp_pos _).le))
    · rw [zero_add]
      exact hcov_far i i' t t' hc
  have hsum_le :
      (∑ p : Fin N × Fin T, ∑ q : Fin N × Fin T,
          cov[htTerm M V.design r p.1 p.2, htTerm M V.design r q.1 q.2; P]) ≤
        (∑ i : Fin N, ∑ i' : Fin N,
          ∑ t : Fin T, ∑ t' : Fin T, if closeBy i i' t t' then C else 0) +
          ((N : ℝ) * T) ^ 2 * (C * Real.exp (-(r : ℝ) / tMix)) := by
    have hsplit :
        (∑ p : Fin N × Fin T, ∑ q : Fin N × Fin T,
            cov[htTerm M V.design r p.1 p.2, htTerm M V.design r q.1 q.2; P]) ≤
          ∑ p : Fin N × Fin T, ∑ q : Fin N × Fin T,
            ((if closeBy p.1 q.1 p.2 q.2 then C else 0) + C * Real.exp (-(r : ℝ) / tMix)) :=
      Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hpair_le p.1 q.1 p.2 q.2
    refine hsplit.trans_eq ?_
    simp_rw [Finset.sum_add_distrib]
    have hconst_sum :
        (∑ _p : Fin N × Fin T, ∑ _q : Fin N × Fin T, C * Real.exp (-(r : ℝ) / tMix)) =
          ((N : ℝ) * T) ^ 2 * (C * Real.exp (-(r : ℝ) / tMix)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      ring
    rw [hconst_sum]
    congr 1
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_comm
  have hclose_card (i i' : Fin N) :
      (∑ t : Fin T, ∑ t' : Fin T, if closeBy i i' t t' then C else 0) ≤
        (Set.ncard {k : Fin (T / ℓ) | cigRel V M.graph k i i'} : ℝ) *
          (((ℓ + r : ℕ) : ℝ) ^ 2 * C) := by
    let K := univ.filter fun k : Fin (T / ℓ) ↦ cigRel V M.graph k i i'
    let B (k : Fin (T / ℓ)) : Finset (Fin T) :=
      univ.filter fun t : Fin T ↦ k.val * ℓ ≤ t.val ∧ t.val < (k.val + 1) * ℓ + r
    let S := (univ : Finset (Fin T × Fin T)).filter fun p ↦ closeBy i i' p.1 p.2
    have hsum_eq :
        (∑ t : Fin T, ∑ t' : Fin T, if closeBy i i' t t' then C else 0) = (S.card : ℝ) * C := by
      rw [← Fintype.sum_prod_type', Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
    have hsub : S ⊆ K.biUnion fun k ↦ B k ×ˢ B k := by
      intro ⟨t, t'⟩ hp
      rcases (mem_filter.mp hp).2 with ⟨k, hk, hmin, hmax⟩
      refine mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, hk⟩, mem_product.mpr ⟨?_, ?_⟩⟩
      · exact mem_filter.mpr ⟨mem_univ t, hmin.trans (min_le_left _ _),
          (le_max_left _ _).trans_lt hmax⟩
      · exact mem_filter.mpr ⟨mem_univ t', hmin.trans (min_le_right _ _),
          (le_max_right _ _).trans_lt hmax⟩
    have hcard_le : S.card ≤ K.card * (ℓ + r) ^ 2 := by
      calc S.card
        _ ≤ (K.biUnion fun k ↦ B k ×ˢ B k).card := Finset.card_le_card hsub
        _ ≤ ∑ k ∈ K, (B k ×ˢ B k).card := Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ K, (ℓ + r) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            rw [Finset.card_product, sq]
            exact Nat.mul_le_mul (card_filter_Ico_fin_le k.val) (card_filter_Ico_fin_le k.val)
        _ = K.card * (ℓ + r) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
    have hK_eq : (K.card : ℝ) = (Set.ncard {k : Fin (T / ℓ) | cigRel V M.graph k i i'} : ℝ) := by
      rw [← Set.ncard_coe_finset]
      congr 2; ext k; simp [K]
    rw [hsum_eq, ← hK_eq]
    have hcast : (S.card : ℝ) ≤ (K.card : ℝ) * ((ℓ + r : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hcard_le
    calc (S.card : ℝ) * C
      _ ≤ ((K.card : ℝ) * ((ℓ + r : ℕ) : ℝ) ^ 2) * C := mul_le_mul_of_nonneg_right hcast hC_nn
      _ = (K.card : ℝ) * (((ℓ + r : ℕ) : ℝ) ^ 2 * C) := by ring
  have hclose_total :
      (∑ i : Fin N, ∑ i' : Fin N,
          ∑ t : Fin T, ∑ t' : Fin T, if closeBy i i' t t' then C else 0) ≤
        ((N : ℝ) * ((T : ℝ) / (ℓ : ℝ)) * avgClusterDegree V M.graph) *
          (((ℓ + r : ℕ) : ℝ) ^ 2 * C) := by
    calc (∑ i : Fin N, ∑ i' : Fin N,
          ∑ t : Fin T, ∑ t' : Fin T, if closeBy i i' t t' then C else 0)
      _ ≤ ∑ i : Fin N, ∑ i' : Fin N,
            (Set.ncard {k : Fin (T / ℓ) | cigRel V M.graph k i i'} : ℝ) *
              (((ℓ + r : ℕ) : ℝ) ^ 2 * C) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun i' _ ↦ hclose_card i i'
      _ = (∑ i : Fin N, ∑ i' : Fin N,
            (Set.ncard {k : Fin (T / ℓ) | cigRel V M.graph k i i'} : ℝ)) *
              (((ℓ + r : ℕ) : ℝ) ^ 2 * C) := by
          simp_rw [← Finset.sum_mul]
      _ = ((N : ℝ) * ((T : ℝ) / (ℓ : ℝ)) * avgClusterDegree V M.graph) *
            (((ℓ + r : ℕ) : ℝ) ^ 2 * C) := by
          rw [sum_cigRel_card_eq_avgClusterDegree V M.graph hN_pos hT_pos]
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hT_real : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hℓ_real : (0 : ℝ) < ℓ := Nat.cast_pos.mpr V.blockLen_pos
  have htotal_le :
      (∑ p : Fin N × Fin T, ∑ q : Fin N × Fin T,
          cov[htTerm M V.design r p.1 p.2, htTerm M V.design r q.1 q.2; P]) ≤
        ((N : ℝ) * ((T : ℝ) / (ℓ : ℝ)) * avgClusterDegree V M.graph) *
          (((ℓ + r : ℕ) : ℝ) ^ 2 * C) +
          ((N : ℝ) * T) ^ 2 * (C * Real.exp (-(r : ℝ) / tMix)) :=
    hsum_le.trans (add_le_add hclose_total le_rfl)
  rw [variance_htEstimator_eq]
  calc (1 / ((N : ℝ) * (T : ℝ))) ^ 2 *
        ∑ p : Fin N × Fin T, ∑ q : Fin N × Fin T,
          cov[htTerm M V.design r p.1 p.2, htTerm M V.design r q.1 q.2; P]
    _ ≤ (1 / ((N : ℝ) * (T : ℝ))) ^ 2 *
          (((N : ℝ) * ((T : ℝ) / (ℓ : ℝ)) * avgClusterDegree V M.graph) *
            (((ℓ + r : ℕ) : ℝ) ^ 2 * C) +
            ((N : ℝ) * T) ^ 2 * (C * Real.exp (-(r : ℝ) / tMix))) :=
        mul_le_mul_of_nonneg_left htotal_le (sq_nonneg _)
    _ = C * ((1 / ((N : ℝ) * (T : ℝ))) * (((ℓ + r : ℕ) : ℝ) ^ 2 / (ℓ : ℝ)) *
          avgClusterDegree V M.graph + Real.exp (-(r : ℝ) / tMix)) := by
        field_simp [hN_real.ne', hT_real.ne', hℓ_real.ne']

private lemma one_le_avgClusterDegree {ℓ : ℕ} (V : VerticalDesign N T ℓ)
    (G : Fin T → SimpleGraph (Fin N)) (hN : 0 < N) (hT : 0 < T) :
    1 ≤ avgClusterDegree V G := by
  have hdiv_pos : 0 < T / ℓ := Nat.div_pos (Nat.le_of_dvd hT V.blockLen_dvd) V.blockLen_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiv_real : (0 : ℝ) < (T / ℓ : ℕ) := Nat.cast_pos.mpr hdiv_pos
  rw [avgClusterDegree_def]
  have hsum : (N : ℝ) * (T / ℓ : ℕ) ≤
      ∑ i : Fin N, ∑ k : Fin (T / ℓ), (clusterDegree V G k i : ℝ) := by
    calc (N : ℝ) * (T / ℓ : ℕ)
      _ = ∑ _i : Fin N, ∑ _k : Fin (T / ℓ), (1 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin N, ∑ k : Fin (T / ℓ), (clusterDegree V G k i : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ by
            exact_mod_cast one_le_clusterDegree V G k i
  calc (1 : ℝ)
    _ = (1 / ((N : ℝ) * (T / ℓ : ℕ))) * ((N : ℝ) * (T / ℓ : ℕ)) := by
        field_simp [hN_pos.ne', hdiv_real.ne']
    _ ≤ (1 / ((N : ℝ) * (T / ℓ : ℕ))) *
          ∑ i : Fin N, ∑ k : Fin (T / ℓ), (clusterDegree V G k i : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

private lemma exp_neg_div_le_inv_mul_of_log_le {N T r : ℕ} {tMix : ℝ}
    (hN : 0 < N) (hT : 0 < T) (htMix : 0 < tMix)
    (hlog : 2 * tMix * Real.log ((N : ℝ) * (T : ℝ)) ≤ (r : ℝ)) :
    Real.exp (-(r : ℝ) / tMix) ≤ 1 / ((N : ℝ) * (T : ℝ)) := by
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT_ge : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hNT_ge : (1 : ℝ) ≤ (N : ℝ) * T := by nlinarith
  have hNT_pos : (0 : ℝ) < (N : ℝ) * T := by linarith
  have hdiv : 2 * Real.log ((N : ℝ) * T) ≤ (r : ℝ) / tMix := by
    rw [le_div_iff₀ htMix]
    linarith
  have hneg : -(r : ℝ) / tMix ≤ (-2 : ℝ) * Real.log ((N : ℝ) * T) := by
    rw [neg_div]
    linarith
  have hexp_rpow : Real.exp (-(r : ℝ) / tMix) ≤ ((N : ℝ) * T) ^ (-2 : ℝ) := by
    refine (Real.exp_le_exp.mpr hneg).trans_eq ?_
    rw [mul_comm (-2 : ℝ), ← Real.rpow_def_of_pos hNT_pos]
  have hrpow_eq : ((N : ℝ) * T) ^ (-2 : ℝ) = 1 / ((N : ℝ) * T) ^ 2 := by
    rw [Real.rpow_neg hNT_pos.le, one_div]; norm_cast
  have hsq_ge : (N : ℝ) * T ≤ ((N : ℝ) * T) ^ 2 := by nlinarith
  exact hexp_rpow.trans (hrpow_eq ▸ one_div_le_one_div_of_le hNT_pos hsq_ge)

/-- **Logarithmic-horizon variance bound** (in terms of block length `ℓ`):
when `0 < N`, `0 < T`, `r ≤ ℓ`, and `2 * tMix * log (N * T) ≤ r`,
`Var[htEstimator M V.design r; M.jointMeasure f V.design] ≤`
`5 * ((1 + σ²) / pMin²) * (ℓ / (N * T)) * avgClusterDegree`. -/
theorem variance_htEstimator_le_of_log_le {ℓ : ℕ} (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (V : VerticalDesign N T ℓ)
    {tMix : ℝ} (hm : M.IsRapidMixing tMix) (r : ℕ) (hr : r ≤ ℓ)
    (hN : 0 < N) (hT : 0 < T) (hlog : 2 * tMix * Real.log ((N : ℝ) * (T : ℝ)) ≤ (r : ℝ))
    {pMin : ℝ} (hpMin_pos : 0 < pMin)
    (hpMin : ∀ i t, pMin ≤ exposureProb M.graph V.design r i t true) :
    Var[htEstimator M V.design r; M.jointMeasure f V.design] ≤
      5 * ((1 + M.noiseVarBound) / pMin ^ 2) *
        ((ℓ : ℝ) / ((N : ℝ) * (T : ℝ))) * avgClusterDegree V M.graph := by
  have hbase := variance_htEstimator_le_of_avgClusterDegree M f V hm r hpMin_pos hpMin
  have htMix : 0 < tMix := (M.isRapidMixing_iff.mp hm).1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr V.blockLen_pos
  have hℓ_ge : (1 : ℝ) ≤ ℓ := by exact_mod_cast V.blockLen_pos
  have hCD_ge : 1 ≤ avgClusterDegree V M.graph := one_le_avgClusterDegree V M.graph hN hT
  have hC_nn : 0 ≤ (1 + M.noiseVarBound) / pMin ^ 2 :=
    div_nonneg (by linarith [M.noiseVarBound_nonneg]) (sq_nonneg pMin)
  have hlen : ((ℓ + r : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ≤ 4 * (ℓ : ℝ) := by
    have hsum : ((ℓ + r : ℕ) : ℝ) ≤ 2 * (ℓ : ℝ) := by exact_mod_cast (by omega : ℓ + r ≤ 2 * ℓ)
    have hsq : ((ℓ + r : ℕ) : ℝ) ^ 2 ≤ (2 * (ℓ : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum 2
    rw [div_le_iff₀ hℓ_pos]
    linarith
  have hexp : Real.exp (-(r : ℝ) / tMix) ≤
      ((ℓ : ℝ) / ((N : ℝ) * T)) * avgClusterDegree V M.graph := by
    have h1 := exp_neg_div_le_inv_mul_of_log_le hN hT htMix hlog
    have h2 : 1 / ((N : ℝ) * T) ≤ (ℓ : ℝ) / ((N : ℝ) * T) :=
      div_le_div_of_nonneg_right hℓ_ge (by positivity)
    exact h1.trans (h2.trans (le_mul_of_one_le_right (by positivity) hCD_ge))
  have h1 : (1 / ((N : ℝ) * T)) * (((ℓ + r : ℕ) : ℝ) ^ 2 / (ℓ : ℝ)) *
      avgClusterDegree V M.graph ≤
      4 * ((ℓ : ℝ) / ((N : ℝ) * T)) * avgClusterDegree V M.graph := by
    have hCD_nn : 0 ≤ avgClusterDegree V M.graph := by linarith
    calc (1 / ((N : ℝ) * T)) * (((ℓ + r : ℕ) : ℝ) ^ 2 / (ℓ : ℝ)) * avgClusterDegree V M.graph
      _ ≤ (1 / ((N : ℝ) * T)) * (4 * (ℓ : ℝ)) * avgClusterDegree V M.graph :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by positivity)) hCD_nn
      _ = 4 * ((ℓ : ℝ) / ((N : ℝ) * T)) * avgClusterDegree V M.graph := by ring
  calc Var[htEstimator M V.design r; M.jointMeasure f V.design]
    _ ≤ ((1 + M.noiseVarBound) / pMin ^ 2) *
          ((1 / ((N : ℝ) * T)) * (((ℓ + r : ℕ) : ℝ) ^ 2 / (ℓ : ℝ)) *
            avgClusterDegree V M.graph + Real.exp (-(r : ℝ) / tMix)) := hbase
    _ ≤ ((1 + M.noiseVarBound) / pMin ^ 2) *
          (4 * ((ℓ : ℝ) / ((N : ℝ) * T)) * avgClusterDegree V M.graph +
            ((ℓ : ℝ) / ((N : ℝ) * T)) * avgClusterDegree V M.graph) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 hexp) hC_nn
    _ = 5 * ((1 + M.noiseVarBound) / pMin ^ 2) *
          ((ℓ : ℝ) / ((N : ℝ) * T)) * avgClusterDegree V M.graph := by ring

/-- **Logarithmic-horizon variance bound**:
when `0 < N`, `0 < T`, `r ≤ ℓ`, `2 * tMix * log (N * T) ≤ r`, and
`ℓ ≤ c * (tMix * log (N * T))`,
`Var[htEstimator M V.design r; M.jointMeasure f V.design] ≤`
`(5 * c) * ((1 + σ²) / pMin²) * (tMix * log (N * T) / (N * T)) * avgClusterDegree`. -/
theorem variance_htEstimator_le_logHorizon {ℓ : ℕ} (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (V : VerticalDesign N T ℓ)
    {tMix c : ℝ} (hm : M.IsRapidMixing tMix) (r : ℕ) (hr : r ≤ ℓ)
    (hN : 0 < N) (hT : 0 < T) (hlog : 2 * tMix * Real.log ((N : ℝ) * (T : ℝ)) ≤ (r : ℝ))
    (hℓ_le : (ℓ : ℝ) ≤ c * (tMix * Real.log ((N : ℝ) * (T : ℝ))))
    {pMin : ℝ} (hpMin_pos : 0 < pMin)
    (hpMin : ∀ i t, pMin ≤ exposureProb M.graph V.design r i t true) :
    Var[htEstimator M V.design r; M.jointMeasure f V.design] ≤
      (5 * c) * ((1 + M.noiseVarBound) / pMin ^ 2) *
        ((tMix * Real.log ((N : ℝ) * (T : ℝ))) / ((N : ℝ) * (T : ℝ))) *
        avgClusterDegree V M.graph := by
  have hbase := variance_htEstimator_le_of_log_le M f V hm r hr hN hT hlog hpMin_pos hpMin
  have hC_nn : 0 ≤ (1 + M.noiseVarBound) / pMin ^ 2 :=
    div_nonneg (by linarith [M.noiseVarBound_nonneg]) (sq_nonneg pMin)
  have hCD_nn : 0 ≤ avgClusterDegree V M.graph := by
    linarith [one_le_avgClusterDegree V M.graph hN hT]
  have hNT_pos : (0 : ℝ) < (N : ℝ) * T := mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hT)
  have hdiv : (ℓ : ℝ) / ((N : ℝ) * T) ≤
      (c * (tMix * Real.log ((N : ℝ) * T))) / ((N : ℝ) * T) :=
    div_le_div_of_nonneg_right hℓ_le hNT_pos.le
  calc Var[htEstimator M V.design r; M.jointMeasure f V.design]
    _ ≤ 5 * ((1 + M.noiseVarBound) / pMin ^ 2) *
          ((ℓ : ℝ) / ((N : ℝ) * T)) * avgClusterDegree V M.graph := hbase
    _ ≤ 5 * ((1 + M.noiseVarBound) / pMin ^ 2) *
          ((c * (tMix * Real.log ((N : ℝ) * T))) / ((N : ℝ) * T)) *
          avgClusterDegree V M.graph :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiv (by positivity)) hCD_nn
    _ = (5 * c) * ((1 + M.noiseVarBound) / pMin ^ 2) *
          ((tMix * Real.log ((N : ℝ) * T)) / ((N : ℝ) * T)) *
          avgClusterDegree V M.graph := by ring

/-- **Exact `ℓ = r = 2 * tMix * log (N * T)` variance bound**:
when `ℓ = r` and `(r : ℝ) = 2 * tMix * Real.log (N * T)`,
`Var[htEstimator M V.design r; M.jointMeasure f V.design] ≤`
`10 * ((1 + σ²) / pMin²) * (tMix * log (N * T) / (N * T)) * avgClusterDegree`. -/
theorem variance_htEstimator_le_of_eq_two_mul_log {ℓ : ℕ} (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (V : VerticalDesign N T ℓ)
    {tMix : ℝ} (hm : M.IsRapidMixing tMix) (r : ℕ) (hℓ : ℓ = r)
    (hr : (r : ℝ) = 2 * tMix * Real.log ((N : ℝ) * (T : ℝ)))
    {pMin : ℝ} (hpMin_pos : 0 < pMin)
    (hpMin : ∀ i t, pMin ≤ exposureProb M.graph V.design r i t true) :
    Var[htEstimator M V.design r; M.jointMeasure f V.design] ≤
      10 * ((1 + M.noiseVarBound) / pMin ^ 2) *
        ((tMix * Real.log ((N : ℝ) * (T : ℝ))) / ((N : ℝ) * (T : ℝ))) *
        avgClusterDegree V M.graph := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (hℓ ▸ V.blockLen_pos)
  have hN : 0 < N := by
    by_contra hN0
    obtain rfl : N = 0 := Nat.eq_zero_of_not_pos hN0
    exact hr_pos.ne' (by simpa using hr)
  have hT : 0 < T := by
    by_contra hT0
    obtain rfl : T = 0 := Nat.eq_zero_of_not_pos hT0
    exact hr_pos.ne' (by simpa using hr)
  have h := variance_htEstimator_le_logHorizon (c := 2) M f V hm r hℓ.symm.le hN hT hr.symm.le
    (by rw [hℓ, hr]; linarith) hpMin_pos hpMin
  linarith

end VarianceBounds

/-! ### Section 2: Cluster-Degree Lower Bounds on Exposure Probability -/

section ExposureLowerBounds

variable {N T ℓ : ℕ}

/-- Time blocks `k : Fin (T / ℓ)` intersecting the truncated time window `timeWindow r t`. -/
def touchedTimeBlocks (V : VerticalDesign N T ℓ) (r : ℕ) (t : Fin T) : Finset (Fin (T / ℓ)) := by
  classical exact univ.filter fun k : Fin (T / ℓ) ↦ (V.timeBlock k ∩ timeWindow r t).Nonempty

@[simp, grind =] theorem mem_touchedTimeBlocks_iff {V : VerticalDesign N T ℓ} {r : ℕ}
    {t : Fin T} {k : Fin (T / ℓ)} :
    k ∈ touchedTimeBlocks V r t ↔ (V.timeBlock k ∩ timeWindow r t).Nonempty := by
  classical simp [touchedTimeBlocks]

theorem touchedTimeBlocks_def (V : VerticalDesign N T ℓ) (r : ℕ) (t : Fin T) :
    (touchedTimeBlocks V r t : Set (Fin (T / ℓ))) =
      {k | (V.timeBlock k ∩ timeWindow r t).Nonempty} := by
  ext k
  simp

/-- **Lower bound for the exposure probability** in terms of cluster degrees:
`p_{ita}^r ≥ 2^{- ∑_{k : [t_{k-1}, t_k) ∩ [t - r, t] ≠ ∅} CD_k(i)}`. -/
theorem exposureProb_verticalDesign_ge_two_pow_neg_sum (V : VerticalDesign N T ℓ)
    (G : Fin T → SimpleGraph (Fin N)) (r : ℕ) (i : Fin N) (t : Fin T) (a : Bool) :
    (1 / 2 : ℝ) ^ (∑ k ∈ touchedTimeBlocks V r t, clusterDegree V G k i) ≤
      exposureProb G V.design r i t a := by
  classical
  rw [V.exposureProb_eq_half_pow]
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  change (stClusters V G r i t).card ≤ ∑ k ∈ touchedTimeBlocks V r t, clusterDegree V G k i
  let slice (k : Fin (T / ℓ)) : Finset V.Cluster :=
    (stClusters V G r i t).filter fun c ↦ c.1 = k
  have hsub_tot : stClusters V G r i t ⊆ (touchedTimeBlocks V r t).biUnion slice := by
    intro c hc
    rcases mem_stClusters_iff.mp hc with ⟨⟨j, τ⟩, hjτ, rfl⟩
    have hτ_win : τ ∈ timeWindow r t := by
      rw [mem_stNeighborhood_iff] at hjτ
      exact mem_timeWindow_iff.mpr ⟨hjτ.1, hjτ.2.1⟩
    have hτ_blk : τ ∈ V.timeBlock (V.timeBlockIndex τ) := V.mem_timeBlock_timeBlockIndex τ
    refine mem_biUnion.mpr ⟨V.timeBlockIndex τ, mem_touchedTimeBlocks_iff.mpr ⟨τ,
      mem_inter.mpr ⟨hτ_blk, hτ_win⟩⟩, mem_filter.mpr ⟨hc, rfl⟩⟩
  have hslice_le (k : Fin (T / ℓ)) : (slice k).card ≤ clusterDegree V G k i := by
    let D_k : Finset (Fin N) := univ.filter fun j' ↦ cigRel V G k i j'
    let mapFn : Fin N → V.Cluster :=
      fun j' ↦ ⟨k, ⟨V.spatialBlockOf k j', V.spatialBlockOf_mem_parts k j'⟩⟩
    have hsub_k : slice k ⊆ D_k.image mapFn := by
      intro c hc
      rw [mem_filter] at hc
      rcases mem_stClusters_iff.mp hc.1 with ⟨⟨j, τ⟩, hjτ, hjτc⟩
      have hj_nb : j ∈ neighborhood G τ i := (mem_stNeighborhood_iff.mp hjτ).2.2
      have hk_eq : V.timeBlockIndex τ = k := by
        have hfst := congrArg Sigma.fst hjτc
        rw [V.clusterOf_def] at hfst
        exact hfst.trans hc.2
      have hτk : τ ∈ V.timeBlock k := V.mem_timeBlock_iff.mpr hk_eq
      have hrel : cigRel V G k i j := by
        refine ⟨V.spatialBlockOf k j, V.spatialBlockOf_mem_parts k j, ?_, ?_⟩
        · exact ⟨τ, hτk, j, hj_nb, V.mem_spatialBlockOf_self k j⟩
        · exact ⟨V.blockStart k, V.blockStart_mem_timeBlock k, j,
            mem_neighborhood_self G _ j, V.mem_spatialBlockOf_self k j⟩
      have hcl_eq : mapFn j = V.clusterOf j τ := by
        have hgen : ∀ k' : Fin (T / ℓ), k' = k →
            (⟨k, ⟨V.spatialBlockOf k j, V.spatialBlockOf_mem_parts k j⟩⟩ : V.Cluster) =
              ⟨k', ⟨V.spatialBlockOf k' j, V.spatialBlockOf_mem_parts k' j⟩⟩ := by
          rintro k' rfl; rfl
        rw [V.clusterOf_def]
        exact hgen (V.timeBlockIndex τ) hk_eq
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hrel⟩, hcl_eq.trans hjτc⟩
    exact (Finset.card_le_card hsub_k).trans (Finset.card_image_le.trans (le_of_eq rfl))
  calc (stClusters V G r i t).card
    _ ≤ ((touchedTimeBlocks V r t).biUnion slice).card := Finset.card_le_card hsub_tot
    _ ≤ ∑ k ∈ touchedTimeBlocks V r t, (slice k).card := Finset.card_biUnion_le
    _ ≤ ∑ k ∈ touchedTimeBlocks V r t, clusterDegree V G k i :=
        Finset.sum_le_sum fun k _ ↦ hslice_le k

/-- Whenever `r ≤ ℓ`, at most two time blocks intersect `timeWindow r t`. -/
theorem card_touchedTimeBlocks_le_two_of_le (V : VerticalDesign N T ℓ) {r : ℕ} (hr : r ≤ ℓ)
    (t : Fin T) : (touchedTimeBlocks V r t).card ≤ 2 := by
  classical
  let k₀ : ℕ := (t.val - r) / ℓ
  have hsub : (touchedTimeBlocks V r t).image Fin.val ⊆ Finset.Icc k₀ (k₀ + 1) := by
    intro n hn
    rcases mem_image.mp hn with ⟨k, hk, rfl⟩
    rcases mem_touchedTimeBlocks_iff.mp hk with ⟨τ, hτ⟩
    rw [mem_inter, V.mem_timeBlock_iff_Ico, mem_timeWindow_iff] at hτ
    have hτ_k : k.val = τ.val / ℓ := by
      have hmem := V.mem_timeBlock_iff.mp (V.mem_timeBlock_iff_Ico.mpr hτ.1)
      simpa [V.val_timeBlockIndex] using (congrArg Fin.val hmem).symm
    have hlo : k₀ ≤ k.val := by rw [hτ_k]; exact Nat.div_le_div_right hτ.2.1
    have hhi : k.val ≤ k₀ + 1 := by
      have hτ_le : τ.val ≤ (t.val - r) + ℓ := by omega
      have hdiv : τ.val / ℓ ≤ ((t.val - r) + ℓ) / ℓ := Nat.div_le_div_right hτ_le
      rw [Nat.add_div_right _ V.blockLen_pos] at hdiv
      omega
    exact mem_Icc.mpr ⟨hlo, hhi⟩
  have hcard : (touchedTimeBlocks V r t).card = ((touchedTimeBlocks V r t).image Fin.val).card :=
    (Finset.card_image_of_injective _ Fin.val_injective).symm
  rw [hcard]
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

/-- **Uniform exposure probability lower bound for `r ≤ ℓ`**:
`p_{ita}^r ≥ 2^{-2 * maxClusterDegree V G}`. -/
theorem exposureProb_verticalDesign_ge_of_le (V : VerticalDesign N T ℓ)
    (G : Fin T → SimpleGraph (Fin N)) {r : ℕ} (hr : r ≤ ℓ) (i : Fin N) (t : Fin T) (a : Bool) :
    (1 / 2 : ℝ) ^ (2 * maxClusterDegree V G) ≤ exposureProb G V.design r i t a := by
  have hsum_le :
      ∑ k ∈ touchedTimeBlocks V r t, clusterDegree V G k i ≤ 2 * maxClusterDegree V G := by
    calc ∑ k ∈ touchedTimeBlocks V r t, clusterDegree V G k i
      _ ≤ ∑ _k ∈ touchedTimeBlocks V r t, maxClusterDegree V G :=
          Finset.sum_le_sum fun k _ ↦ clusterDegree_le_maxClusterDegree V G k i
      _ = (touchedTimeBlocks V r t).card * maxClusterDegree V G := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * maxClusterDegree V G :=
          Nat.mul_le_mul_right _ (card_touchedTimeBlocks_le_two_of_le V hr t)
  have hpow : (1 / 2 : ℝ) ^ (2 * maxClusterDegree V G) ≤
      (1 / 2 : ℝ) ^ (∑ k ∈ touchedTimeBlocks V r t, clusterDegree V G k i) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hsum_le
  exact hpow.trans (exposureProb_verticalDesign_ge_two_pow_neg_sum V G r i t a)

end ExposureLowerBounds

/-! ### Section 3: Mean Squared Error and Non-Degenerate Witnesses -/

section MSEAndSanityChecks

variable {N T : ℕ} {S : Type*} [MeasurableSpace S]

/-- **Mean squared error** of the truncated Horvitz--Thompson estimator around `M.ate f`:
$\mathrm{MSE}(\widehat{\Delta}^r) = \mathbb{E}[(\widehat{\Delta}^r - \mathrm{ATE}(f))^2]$. -/
def htMSE (M : InterferenceModel N T S) (f : Measure S) (D : Measure (TreatmentMatrix N T))
    (r : ℕ) : ℝ :=
  ∫ ω, (htEstimator M D r ω - M.ate f) ^ 2 ∂(M.jointMeasure f D)

theorem htMSE_def (M : InterferenceModel N T S) (f : Measure S) (D : Measure (TreatmentMatrix N T))
    (r : ℕ) :
    htMSE M f D r = ∫ ω, (htEstimator M D r ω - M.ate f) ^ 2 ∂(M.jointMeasure f D) := rfl

/-- **Bias--variance decomposition**:
`htMSE M f D r = (E[htEstimator M D r] - M.ate f)^2 + Var[htEstimator M D r; M.jointMeasure f D]`.
-/
theorem htMSE_eq_bias_sq_add_variance (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D]
    (r : ℕ) :
    htMSE M f D r =
      (∫ ω, htEstimator M D r ω ∂(M.jointMeasure f D) - M.ate f) ^ 2 +
        Var[htEstimator M D r; M.jointMeasure f D] := by
  let P := M.jointMeasure f D
  let X := htEstimator M D r
  let μ := ∫ ω, X ω ∂P
  let θ := M.ate f
  let f1 : SampleSpace N T S → ℝ := fun ω ↦ (X ω - μ) ^ 2
  let f2 : SampleSpace N T S → ℝ := fun ω ↦ 2 * (μ - θ) * (X ω - μ)
  let f3 : SampleSpace N T S → ℝ := fun _ ↦ (μ - θ) ^ 2
  have hX_lp : MemLp X 2 P := memLp_two_htEstimator M f D r
  have hX_int : Integrable X P := hX_lp.integrable one_le_two
  have hXc_lp : MemLp (fun ω ↦ X ω - μ) 2 P := hX_lp.sub (memLp_const μ)
  have h1_int : Integrable f1 P := hXc_lp.integrable_sq
  have h2_int : Integrable f2 P := ((hX_int.sub (integrable_const μ)).const_mul (2 * (μ - θ)))
  have h3_int : Integrable f3 P := integrable_const _
  have hcross : ∫ ω, f2 ω ∂P = 0 := by
    dsimp only [f2]
    rw [integral_const_mul, integral_sub hX_int (integrable_const μ), integral_const,
      probReal_univ, one_smul]
    ring
  have hexp : (fun ω ↦ (X ω - θ) ^ 2) = fun ω ↦ (f1 ω + f2 ω) + f3 ω := by
    ext ω; dsimp only [f1, f2, f3]; ring
  have hadd12 : ∫ ω, f1 ω + f2 ω ∂P = ∫ ω, f1 ω ∂P + ∫ ω, f2 ω ∂P :=
    integral_add h1_int h2_int
  have hadd123 : ∫ ω, (f1 ω + f2 ω) + f3 ω ∂P = ∫ ω, f1 ω + f2 ω ∂P + ∫ ω, f3 ω ∂P :=
    integral_add (f := fun ω ↦ f1 ω + f2 ω) (g := f3) (h1_int.add h2_int) h3_int
  change ∫ ω, (X ω - θ) ^ 2 ∂P = (μ - θ) ^ 2 + Var[X; P]
  rw [hexp, hadd123, hadd12, hcross, add_zero]
  have hf1_eq : ∫ ω, f1 ω ∂P = Var[X; P] :=
    (variance_eq_integral hX_lp.aemeasurable).symm
  have hf3_eq : ∫ ω, f3 ω ∂P = (μ - θ) ^ 2 := by
    dsimp only [f3]; rw [integral_const, probReal_univ, one_smul]
  rw [hf1_eq, hf3_eq]
  ring

private lemma inv_half_pow_two_sq_eq (m : ℕ) :
    (1 : ℝ) / ((1 / 2 : ℝ) ^ (2 * m)) ^ 2 = (2 : ℝ) ^ (4 * m) := by
  have h : (1 / 2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ (2 * m))⁻¹ := by rw [one_div, inv_pow]
  rw [h, inv_pow, ← pow_mul, one_div, inv_inv, show 2 * m * 2 = 4 * m by ring]

/-- **General vertical-design MSE bound** (valid for all `r ≤ ℓ` without a log-horizon restriction):
`htMSE M f V.design r ≤ 4 * exp(-2 * r / tMix) + (1 + σ²) * 2^{4 CD_max} * ...`. -/
theorem htMSE_le_of_avgClusterDegree {ℓ : ℕ} (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (V : VerticalDesign N T ℓ)
    {tMix : ℝ} (hm : M.IsRapidMixing tMix) (r : ℕ) (hr : r ≤ ℓ) :
    htMSE M f V.design r ≤
      4 * Real.exp (-2 * (r : ℝ) / tMix) +
        (1 + M.noiseVarBound) * (2 : ℝ) ^ (4 * maxClusterDegree V M.graph) *
          ((1 / ((N : ℝ) * (T : ℝ))) * (((ℓ + r : ℕ) : ℝ) ^ 2 / (ℓ : ℝ)) *
            avgClusterDegree V M.graph + Real.exp (-(r : ℝ) / tMix)) := by
  rw [htMSE_eq_bias_sq_add_variance]
  have hbias_abs := abs_integral_htEstimator_verticalDesign_sub_ate_le M f V hm r
  have hbias_sq :
      (∫ ω, htEstimator M V.design r ω ∂(M.jointMeasure f V.design) - M.ate f) ^ 2 ≤
        4 * Real.exp (-2 * (r : ℝ) / tMix) := by
    rw [← sq_abs]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hbias_abs 2
    refine hsq.trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num; ring_nf
  let pMin : ℝ := (1 / 2 : ℝ) ^ (2 * maxClusterDegree V M.graph)
  have hpMin_pos : 0 < pMin := by positivity
  have hpMin : ∀ i t, pMin ≤ exposureProb M.graph V.design r i t true := fun i t ↦
    exposureProb_verticalDesign_ge_of_le V M.graph hr i t true
  have hvar := variance_htEstimator_le_of_avgClusterDegree M f V hm r hpMin_pos hpMin
  have hinv : (1 + M.noiseVarBound) / pMin ^ 2 =
      (1 + M.noiseVarBound) * (2 : ℝ) ^ (4 * maxClusterDegree V M.graph) := by
    dsimp [pMin]
    rw [div_eq_mul_one_div, inv_half_pow_two_sq_eq]
  rw [hinv] at hvar
  exact add_le_add hbias_sq hvar

/-- **Logarithmic-horizon MSE bound** (in terms of block length `ℓ`):
when `0 < N`, `0 < T`, `r ≤ ℓ`, and `2 * tMix * log (N * T) ≤ r`,
`htMSE M f V.design r ≤ 9 * (1 + σ²) * 2^{4 CD_max} * (ℓ / (N * T)) * avgClusterDegree`. -/
theorem htMSE_le_of_log_le {ℓ : ℕ} (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (V : VerticalDesign N T ℓ)
    {tMix : ℝ} (hm : M.IsRapidMixing tMix) (r : ℕ) (hr : r ≤ ℓ)
    (hN : 0 < N) (hT : 0 < T) (hlog : 2 * tMix * Real.log ((N : ℝ) * (T : ℝ)) ≤ (r : ℝ)) :
    htMSE M f V.design r ≤
      9 * (1 + M.noiseVarBound) * (2 : ℝ) ^ (4 * maxClusterDegree V M.graph) *
        ((ℓ : ℝ) / ((N : ℝ) * (T : ℝ))) * avgClusterDegree V M.graph := by
  rw [htMSE_eq_bias_sq_add_variance]
  have htMix : 0 < tMix := (M.isRapidMixing_iff.mp hm).1
  have hbias_abs := abs_integral_htEstimator_verticalDesign_sub_ate_le M f V hm r
  have hexp_1 : Real.exp (-(r : ℝ) / tMix) ≤ 1 / ((N : ℝ) * T) :=
    exp_neg_div_le_inv_mul_of_log_le hN hT htMix hlog
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT_ge : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hNT_ge : (1 : ℝ) ≤ (N : ℝ) * T := by nlinarith
  have hexp_2 : Real.exp (-2 * (r : ℝ) / tMix) ≤ 1 / ((N : ℝ) * T) := by
    have hsq : Real.exp (-2 * (r : ℝ) / tMix) = (Real.exp (-(r : ℝ) / tMix)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hinv_le1 : 1 / ((N : ℝ) * T) ≤ 1 := div_le_one_of_le₀ hNT_ge (by positivity)
    rw [hsq]
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hexp_1 2
    calc (Real.exp (-(r : ℝ) / tMix)) ^ 2
      _ ≤ (1 / ((N : ℝ) * T)) ^ 2 := hpow
      _ = (1 / ((N : ℝ) * T)) * (1 / ((N : ℝ) * T)) := sq _
      _ ≤ (1 / ((N : ℝ) * T)) * 1 := mul_le_mul_of_nonneg_left hinv_le1 (by positivity)
      _ = 1 / ((N : ℝ) * T) := mul_one _
  have hℓ_ge : (1 : ℝ) ≤ ℓ := by exact_mod_cast V.blockLen_pos
  have hCD_ge : 1 ≤ avgClusterDegree V M.graph := one_le_avgClusterDegree V M.graph hN hT
  have hsig_ge : 1 ≤ 1 + M.noiseVarBound := by linarith [M.noiseVarBound_nonneg]
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * maxClusterDegree V M.graph) :=
    one_le_pow₀ (by norm_num)
  have hbias_sq :
      (∫ ω, htEstimator M V.design r ω ∂(M.jointMeasure f V.design) - M.ate f) ^ 2 ≤
        4 * (1 + M.noiseVarBound) * (2 : ℝ) ^ (4 * maxClusterDegree V M.graph) *
          ((ℓ : ℝ) / ((N : ℝ) * T)) * avgClusterDegree V M.graph := by
    rw [← sq_abs]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hbias_abs 2
    have h4 : (2 * Real.exp (-(r : ℝ) / tMix)) ^ 2 = 4 * Real.exp (-2 * (r : ℝ) / tMix) := by
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
    have hNT_pos : (0 : ℝ) < (N : ℝ) * T := mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hT)
    have hinv_le_ell : 1 / ((N : ℝ) * T) ≤ (ℓ : ℝ) / ((N : ℝ) * T) :=
      div_le_div_of_nonneg_right hℓ_ge hNT_pos.le
    have hscale : 1 / ((N : ℝ) * T) ≤
        (1 + M.noiseVarBound) * (2 : ℝ) ^ (4 * maxClusterDegree V M.graph) *
          ((ℓ : ℝ) / ((N : ℝ) * T)) * avgClusterDegree V M.graph := by
      calc 1 / ((N : ℝ) * T)
        _ ≤ (ℓ : ℝ) / ((N : ℝ) * T) := hinv_le_ell
        _ = 1 * 1 * ((ℓ : ℝ) / ((N : ℝ) * T)) * 1 := by ring
        _ ≤ (1 + M.noiseVarBound) * (2 : ℝ) ^ (4 * maxClusterDegree V M.graph) *
              ((ℓ : ℝ) / ((N : ℝ) * T)) * avgClusterDegree V M.graph := by
            refine mul_le_mul (mul_le_mul (mul_le_mul hsig_ge hpow_ge (by norm_num) (by linarith))
              le_rfl (by positivity) (by positivity)) hCD_ge (by norm_num) (by positivity)
    calc |∫ ω, htEstimator M V.design r ω ∂(M.jointMeasure f V.design) - M.ate f| ^ 2
      _ ≤ 4 * Real.exp (-2 * (r : ℝ) / tMix) := hsq.trans_eq h4
      _ ≤ 4 * (1 / ((N : ℝ) * T)) := mul_le_mul_of_nonneg_left hexp_2 (by norm_num)
      _ ≤ 4 * ((1 + M.noiseVarBound) * (2 : ℝ) ^ (4 * maxClusterDegree V M.graph) *
            ((ℓ : ℝ) / ((N : ℝ) * T)) * avgClusterDegree V M.graph) :=
          mul_le_mul_of_nonneg_left hscale (by norm_num)
      _ = _ := by ring
  let pMin : ℝ := (1 / 2 : ℝ) ^ (2 * maxClusterDegree V M.graph)
  have hpMin_pos : 0 < pMin := by positivity
  have hpMin : ∀ i t, pMin ≤ exposureProb M.graph V.design r i t true := fun i t ↦
    exposureProb_verticalDesign_ge_of_le V M.graph hr i t true
  have hvar := variance_htEstimator_le_of_log_le M f V hm r hr hN hT hlog hpMin_pos hpMin
  have hinv : (1 + M.noiseVarBound) / pMin ^ 2 =
      (1 + M.noiseVarBound) * (2 : ℝ) ^ (4 * maxClusterDegree V M.graph) := by
    dsimp [pMin]
    rw [div_eq_mul_one_div, inv_half_pow_two_sq_eq]
  rw [hinv] at hvar
  linarith

/-- **Bounding MSE using average cluster degree**:
when `0 < N`, `0 < T`, `r ≤ ℓ`, `2 * tMix * log (N * T) ≤ r`, and `ℓ ≤ c * (tMix * log (N * T))`,
`htMSE M f V.design r ≤`
`(9 * c) * (1 + σ²) * (tMix * log (N * T) / (N * T)) * 2^{4 CD_max} * avgClusterDegree`. -/
theorem htMSE_le_logHorizon {ℓ : ℕ} (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (V : VerticalDesign N T ℓ)
    {tMix c : ℝ} (hm : M.IsRapidMixing tMix) (r : ℕ) (hr : r ≤ ℓ)
    (hN : 0 < N) (hT : 0 < T) (hlog : 2 * tMix * Real.log ((N : ℝ) * (T : ℝ)) ≤ (r : ℝ))
    (hℓ_le : (ℓ : ℝ) ≤ c * (tMix * Real.log ((N : ℝ) * (T : ℝ)))) :
    htMSE M f V.design r ≤
      (9 * c) * (1 + M.noiseVarBound) *
        ((tMix * Real.log ((N : ℝ) * (T : ℝ))) / ((N : ℝ) * (T : ℝ))) *
        (2 : ℝ) ^ (4 * maxClusterDegree V M.graph) * avgClusterDegree V M.graph := by
  have hbase := htMSE_le_of_log_le M f V hm r hr hN hT hlog
  have hsig_nn : 0 ≤ 1 + M.noiseVarBound := by linarith [M.noiseVarBound_nonneg]
  have hCD_nn : 0 ≤ avgClusterDegree V M.graph := by
    linarith [one_le_avgClusterDegree V M.graph hN hT]
  have hNT_pos : (0 : ℝ) < (N : ℝ) * T := mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hT)
  have hdiv : (ℓ : ℝ) / ((N : ℝ) * T) ≤
      (c * (tMix * Real.log ((N : ℝ) * T))) / ((N : ℝ) * T) :=
    div_le_div_of_nonneg_right hℓ_le hNT_pos.le
  calc htMSE M f V.design r
    _ ≤ 9 * (1 + M.noiseVarBound) * (2 : ℝ) ^ (4 * maxClusterDegree V M.graph) *
          ((ℓ : ℝ) / ((N : ℝ) * T)) * avgClusterDegree V M.graph := hbase
    _ ≤ 9 * (1 + M.noiseVarBound) * (2 : ℝ) ^ (4 * maxClusterDegree V M.graph) *
          ((c * (tMix * Real.log ((N : ℝ) * T))) / ((N : ℝ) * T)) *
          avgClusterDegree V M.graph :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiv (by positivity)) hCD_nn
    _ = (9 * c) * (1 + M.noiseVarBound) *
          ((tMix * Real.log ((N : ℝ) * T)) / ((N : ℝ) * T)) *
          (2 : ℝ) ^ (4 * maxClusterDegree V M.graph) * avgClusterDegree V M.graph := by ring

/-- **Exact `ℓ = r = 2 * tMix * log (N * T)` MSE bound**:
when `ℓ = r` and `(r : ℝ) = 2 * tMix * Real.log (N * T)`,
`htMSE M f V.design r ≤`
`18 * (1 + σ²) * (tMix * log (N * T) / (N * T)) * 2^{4 CD_max} * avgClusterDegree`. -/
theorem htMSE_le_of_eq_two_mul_log {ℓ : ℕ} (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (V : VerticalDesign N T ℓ)
    {tMix : ℝ} (hm : M.IsRapidMixing tMix) (r : ℕ) (hℓ : ℓ = r)
    (hr : (r : ℝ) = 2 * tMix * Real.log ((N : ℝ) * (T : ℝ))) :
    htMSE M f V.design r ≤
      18 * (1 + M.noiseVarBound) *
        ((tMix * Real.log ((N : ℝ) * (T : ℝ))) / ((N : ℝ) * (T : ℝ))) *
        (2 : ℝ) ^ (4 * maxClusterDegree V M.graph) * avgClusterDegree V M.graph := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (hℓ ▸ V.blockLen_pos)
  have hN : 0 < N := by
    by_contra hN0
    obtain rfl : N = 0 := Nat.eq_zero_of_not_pos hN0
    exact hr_pos.ne' (by simpa using hr)
  have hT : 0 < T := by
    by_contra hT0
    obtain rfl : T = 0 := Nat.eq_zero_of_not_pos hT0
    exact hr_pos.ne' (by simpa using hr)
  have h := htMSE_le_logHorizon (c := 2) M f V hm r hℓ.symm.le hN hT hr.symm.le
    (by rw [hℓ, hr]; linarith)
  linarith

/-- Under no spatial interference (`∀ t, G t = ⊥`) and singleton clusters
(`∀ k, V.partition k = ⊥`), `avgClusterDegree V G = 1` whenever `0 < N` and `0 < T`. -/
theorem avgClusterDegree_eq_one_of_bot {ℓ : ℕ} (V : VerticalDesign N T ℓ)
    (G : Fin T → SimpleGraph (Fin N)) (hN : 0 < N) (hT : 0 < T)
    (hG : ∀ t : Fin T, G t = ⊥) (hP : ∀ k : Fin (T / ℓ), V.partition k = ⊥) :
    avgClusterDegree V G = 1 := by
  have hdiv_pos : 0 < T / ℓ := Nat.div_pos (Nat.le_of_dvd hT V.blockLen_dvd) V.blockLen_pos
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hdiv_ne : ((T / ℓ : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hdiv_pos).ne'
  have hcd (i : Fin N) (k : Fin (T / ℓ)) : clusterDegree V G k i = 1 :=
    clusterDegree_eq_one_of_bot V G k (fun τ _ ↦ hG τ) (hP k) i
  rw [avgClusterDegree_def]
  simp only [hcd, Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  field_simp [hN_ne, hdiv_ne]

/-- Under no spatial interference (`∀ t, G t = ⊥`) and singleton clusters
(`∀ k, V.partition k = ⊥`), `maxClusterDegree V G = 1` whenever `0 < N` and `0 < T`. -/
theorem maxClusterDegree_eq_one_of_bot {ℓ : ℕ} (V : VerticalDesign N T ℓ)
    (G : Fin T → SimpleGraph (Fin N)) (hN : 0 < N) (hT : 0 < T)
    (hG : ∀ t : Fin T, G t = ⊥) (hP : ∀ k : Fin (T / ℓ), V.partition k = ⊥) :
    maxClusterDegree V G = 1 := by
  have hdiv_pos : 0 < T / ℓ := Nat.div_pos (Nat.le_of_dvd hT V.blockLen_dvd) V.blockLen_pos
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nonempty (Fin (T / ℓ)) := ⟨⟨0, hdiv_pos⟩⟩
  rw [maxClusterDegree_def]
  refine le_antisymm (Finset.sup_le fun p _ ↦ ?_) ?_
  · rw [clusterDegree_eq_one_of_bot V G p.2 (fun τ _ ↦ hG τ) (hP p.2) p.1]
  · calc (1 : ℕ) = clusterDegree V G ⟨0, hdiv_pos⟩ ⟨0, hN⟩ :=
          (clusterDegree_eq_one_of_bot V G _ (fun τ _ ↦ hG τ) (hP _) _).symm
      _ ≤ univ.sup fun p : Fin N × Fin (T / ℓ) ↦ clusterDegree V G p.2 p.1 :=
          Finset.le_sup (f := fun p : Fin N × Fin (T / ℓ) ↦ clusterDegree V G p.2 p.1)
            (mem_univ ((⟨0, hN⟩, ⟨0, hdiv_pos⟩) : Fin N × Fin (T / ℓ)))

/-- **No-interference sanity check**:
under no interference and unit-level clustering, `htMSE ≤ 144 * (1 + σ²) * (ℓ / (N * T))`. -/
theorem htMSE_le_of_noInterference {ℓ : ℕ} (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (V : VerticalDesign N T ℓ)
    {tMix : ℝ} (hm : M.IsRapidMixing tMix) (r : ℕ) (hr : r ≤ ℓ)
    (hN : 0 < N) (hT : 0 < T) (hlog : 2 * tMix * Real.log ((N : ℝ) * (T : ℝ)) ≤ (r : ℝ))
    (hG : ∀ t : Fin T, M.graph t = ⊥) (hP : ∀ k : Fin (T / ℓ), V.partition k = ⊥) :
    htMSE M f V.design r ≤ 144 * (1 + M.noiseVarBound) * ((ℓ : ℝ) / ((N : ℝ) * (T : ℝ))) := by
  have h := htMSE_le_of_log_le M f V hm r hr hN hT hlog
  rw [avgClusterDegree_eq_one_of_bot V M.graph hN hT hG hP,
    maxClusterDegree_eq_one_of_bot V M.graph hN hT hG hP] at h
  norm_num at h ⊢
  linarith

end MSEAndSanityChecks

end Papers.arxiv_2511_06685

end
end
