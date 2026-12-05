module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Dubey, Mrinal Kanti Roychowdhury,
   Saurabh Verma, "Quantization dimension for a generalized inhomogeneous bi-Lipschitz iterated
   function system", arXiv:2503.11105 (v2), https://arxiv.org/abs/2503.11105v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11105.Defs

/-!
# Preliminaries on Quantization Dimensions, Iteration Formulas, and Maximal Antichains

This module formalizes the foundational lemmas, remarks, and propositions from Sections 1, 2,
and 3 of Shivam Dubey, Mrinal Kanti Roychowdhury, and Saurabh Verma,
*"Quantization dimension for a generalized inhomogeneous bi-Lipschitz iterated function system"*
(`arXiv:2503.11105v2`):

* Remark 1.1 (`\label{rem24}`, lines 230–232): If the $\kappa$-dimensional lower and upper
  quantization coefficients of order $r$ are finite and positive, then the quantization dimension
  of $\mu$ of order $r$ exists and equals $\kappa$.
* Proposition 2.2 (`\label{prop01}`, lines 328–335): Asymptotic characterization of the upper
  and lower quantization dimensions $\overline{D}_r(\mu)$ and $\underline{D}_r(\mu)$ via the
  sequences $n (V_{n,r}(\mu))^{t / r}$, together with the bridge inequalities used in Section 3.
* Section 2 iteration formulas (line 323): $n$-step iterated decompositions of the inhomogeneous
  attractor $K$ and the condensation measure $\mu$.
* Lemma 2.5 (lines 352–355) and Lemma 3.3 (lines 394–397): Decomposition of the inhomogeneous
  attractor $K$ along an arbitrary finite maximal antichain $\Gamma \subseteq \Sigma^*$.
* Condensation Strong Separation Condition (SSC) properties and measure evaluations (Section 3,
  lines 411–423): Disjointness of cylinders, exact measure evaluations $\mu(f_\omega(K)) = p_\omega$
  and $\mu(f_\omega(S)) = p_\omega p_0 \nu(S)$ for measurable $S \subseteq C$, and comparison of
  quantization errors $p_0 V_{n,r}(\nu) \le V_{n,r}(\mu)$.

## Main declarations

* `Papers.arxiv_2503_11105.hasQuantizationDim_of_eventually_quantizationCoeffSeq_bounds`
* `Papers.arxiv_2503_11105.hasQuantizationDim_of_lower_upperQuantizationCoeff_pos`
* `Papers.arxiv_2503_11105.zero_le_lowerQuantizationDim_of_eventually_lt_one`
* `Papers.arxiv_2503_11105.zero_le_upperQuantizationDim_of_eventually_lt_one`
* `Papers.arxiv_2503_11105.tendsto_quantizationError_rpow_zero_of_upperQuantizationDim_lt`
* `Papers.arxiv_2503_11105.frequently_gt_of_lt_upperQuantizationDim`
* `Papers.arxiv_2503_11105.limsup_quantizationError_rpow_eq_top_of_lt_upperQuantizationDim`
* `Papers.arxiv_2503_11105.tendsto_quantizationError_rpow_atTop_of_lt_lowerQuantizationDim`
* `Papers.arxiv_2503_11105.frequently_lt_of_lowerQuantizationDim_lt`
* `Papers.arxiv_2503_11105.liminf_quantizationError_rpow_eq_zero_of_lowerQuantizationDim_lt`
* `Papers.arxiv_2503_11105.upperQuantizationDim_le_of_eventually_bdd`
* `Papers.arxiv_2503_11105.le_lowerQuantizationDim_of_eventually_pos_lower_bound`
* `Papers.arxiv_2503_11105.inhomogeneousAttractor_iterate_eq`
* `Papers.arxiv_2503_11105.condensationMeasure_iterate_eq`
* `Papers.arxiv_2503_11105.inhomogeneousAttractor_antichain_decomp`
* `Papers.arxiv_2503_11105.SatisfiesCondensationSSC.disjoint_wordMap_image_of_incomparable`
* `Papers.arxiv_2503_11105.SatisfiesCondensationSSC.disjoint_wordMap_image_C_of_lt`
* `Papers.arxiv_2503_11105.condensationMeasure_wordMap_image_K`
* `Papers.arxiv_2503_11105.condensationMeasure_wordMap_image_sub_C`
* `Papers.arxiv_2503_11105.quantizationError_condensation_ge`
* `Papers.arxiv_2503_11105.exists_quantizationError_le_rpow_neg_of_isCompact`
-/

public section

namespace Papers.arxiv_2503_11105

open MeasureTheory Filter Topology Set Metric Dynamics

variable {X : Type*} {ι : Type*}

/-! ### 1. Remark 1.1: Quantization Dimension from Finite Positive Quantization Coefficients -/

private lemma tendsto_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_const_div_log_nat_zero (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / Real.log (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_log_nat_atTop

/-- Remark 1.1 (`\label{rem24}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:235–237`), eventual
bounds formulation: If $r > 0$, $\kappa > 0$, and $n^{r/\kappa} V_{n,r}(\mu)$ is eventually bounded
between two positive constants $0 < c_1 \le c_2$, then the quantization dimension of $\mu$ of order
$r$ exists and equals $\kappa$. -/
theorem hasQuantizationDim_of_eventually_quantizationCoeffSeq_bounds
    [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r κ c₁ c₂ : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hc₁ : 0 < c₁)
    (h_ev : ∀ᶠ n in atTop, c₁ ≤ quantizationCoeffSeq μ r κ n ∧
      quantizationCoeffSeq μ r κ n ≤ c₂) :
    HasQuantizationDim μ r κ := by
  rw [hasQuantizationDim_iff_tendsto]
  have h_log_atTop : Tendsto (fun n : ℕ ↦ (r / κ) * Real.log (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (div_pos hr hκ) tendsto_log_nat_atTop
  have h_ev_pos : ∀ᶠ n : ℕ in atTop,
      1 < n ∧ 0 < (r / κ) * Real.log (n : ℝ) - Real.log c₂ := by
    refine (eventually_gt_atTop 1).and ?_
    exact (tendsto_atTop.mp h_log_atTop (Real.log c₂ + 1)).mono fun n hn ↦ by linarith
  let L : ℕ → ℝ := fun n ↦
    r / (r / κ - Real.log c₁ / Real.log (n : ℝ))
  let U : ℕ → ℝ := fun n ↦
    r / (r / κ - Real.log c₂ / Real.log (n : ℝ))
  have hL_tendsto : Tendsto L atTop (𝓝 κ) := by
    have h1 : Tendsto (fun n : ℕ ↦ r / κ - Real.log c₁ / Real.log (n : ℝ)) atTop (𝓝 (r / κ)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_log_nat_zero (Real.log c₁))
    have h2 : Tendsto L atTop (𝓝 (r / (r / κ))) :=
      (tendsto_const_nhds (x := r)).div h1 (ne_of_gt (div_pos hr hκ))
    have h_eq : r / (r / κ) = κ := by
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ κ hr.ne']
    simpa [h_eq] using h2
  have hU_tendsto : Tendsto U atTop (𝓝 κ) := by
    have h1 : Tendsto (fun n : ℕ ↦ r / κ - Real.log c₂ / Real.log (n : ℝ)) atTop (𝓝 (r / κ)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_log_nat_zero (Real.log c₂))
    have h2 : Tendsto U atTop (𝓝 (r / (r / κ))) :=
      (tendsto_const_nhds (x := r)).div h1 (ne_of_gt (div_pos hr hκ))
    have h_eq : r / (r / κ) = κ := by
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ κ hr.ne']
    simpa [h_eq] using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_tendsto hU_tendsto ?_ ?_
  · filter_upwards [h_ev, h_ev_pos] with n ⟨h_lo, h_hi⟩ ⟨hn1, h_denom_pos⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h_log_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have h_rpow_pos : 0 < (n : ℝ) ^ (r / κ) := Real.rpow_pos_of_pos hn_pos (r / κ)
    rw [quantizationCoeffSeq_apply] at h_lo h_hi
    have hV_pos : 0 < quantizationError μ r n :=
      pos_of_mul_pos_right (hc₁.trans_le h_lo) h_rpow_pos.le
    have h_log_lo : Real.log c₁ ≤ Real.log ((n : ℝ) ^ (r / κ) * quantizationError μ r n) :=
      Real.log_le_log hc₁ h_lo
    rw [Real.log_mul h_rpow_pos.ne' hV_pos.ne', Real.log_rpow hn_pos] at h_log_lo
    have h_neg_log_le : -Real.log (quantizationError μ r n) ≤
        (r / κ) * Real.log (n : ℝ) - Real.log c₁ := by linarith
    have h_log_hi : Real.log ((n : ℝ) ^ (r / κ) * quantizationError μ r n) ≤ Real.log c₂ :=
      Real.log_le_log (mul_pos h_rpow_pos hV_pos) h_hi
    rw [Real.log_mul h_rpow_pos.ne' hV_pos.ne', Real.log_rpow hn_pos] at h_log_hi
    have h_neg_log_ge : (r / κ) * Real.log (n : ℝ) - Real.log c₂ ≤
        -Real.log (quantizationError μ r n) := by linarith
    have h_neg_log_pos : 0 < -Real.log (quantizationError μ r n) :=
      h_denom_pos.trans_le h_neg_log_ge
    dsimp [L]
    rw [quantizationDimRatio_apply]
    have h_rewrite :
        r / (r / κ - Real.log c₁ / Real.log (n : ℝ)) =
          (r * Real.log (n : ℝ)) / ((r / κ) * Real.log (n : ℝ) - Real.log c₁) := by
      have h_sub : (r / κ - Real.log c₁ / Real.log (n : ℝ)) * Real.log (n : ℝ) =
          (r / κ) * Real.log (n : ℝ) - Real.log c₁ := by
        rw [sub_mul, div_mul_cancel₀ _ h_log_n_pos.ne']
      rw [← h_sub, mul_div_mul_right _ _ h_log_n_pos.ne']
    rw [h_rewrite]
    exact div_le_div_of_nonneg_left (mul_pos hr h_log_n_pos).le h_neg_log_pos h_neg_log_le
  · filter_upwards [h_ev, h_ev_pos] with n ⟨h_lo, h_hi⟩ ⟨hn1, h_denom_pos⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h_log_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have h_rpow_pos : 0 < (n : ℝ) ^ (r / κ) := Real.rpow_pos_of_pos hn_pos (r / κ)
    rw [quantizationCoeffSeq_apply] at h_lo h_hi
    have hV_pos : 0 < quantizationError μ r n :=
      pos_of_mul_pos_right (hc₁.trans_le h_lo) h_rpow_pos.le
    have h_log_hi : Real.log ((n : ℝ) ^ (r / κ) * quantizationError μ r n) ≤ Real.log c₂ :=
      Real.log_le_log (mul_pos h_rpow_pos hV_pos) h_hi
    rw [Real.log_mul h_rpow_pos.ne' hV_pos.ne', Real.log_rpow hn_pos] at h_log_hi
    have h_neg_log_ge : (r / κ) * Real.log (n : ℝ) - Real.log c₂ ≤
        -Real.log (quantizationError μ r n) := by linarith
    dsimp [U]
    rw [quantizationDimRatio_apply]
    have h_rewrite :
        r / (r / κ - Real.log c₂ / Real.log (n : ℝ)) =
          (r * Real.log (n : ℝ)) / ((r / κ) * Real.log (n : ℝ) - Real.log c₂) := by
      have h_sub : (r / κ - Real.log c₂ / Real.log (n : ℝ)) * Real.log (n : ℝ) =
          (r / κ) * Real.log (n : ℝ) - Real.log c₂ := by
        rw [sub_mul, div_mul_cancel₀ _ h_log_n_pos.ne']
      rw [← h_sub, mul_div_mul_right _ _ h_log_n_pos.ne']
    rw [h_rewrite]
    exact div_le_div_of_nonneg_left (mul_pos hr h_log_n_pos).le h_denom_pos h_neg_log_ge

/-- Remark 1.1 (`\label{rem24}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:235–237`), lower/upper
quantization coefficient formulation: If $r > 0$, $\kappa > 0$, the $\kappa$-dimensional lower
quantization coefficient of order $r$ is strictly positive, and the $\kappa$-dimensional upper
quantization coefficient is finite (`< ⊤`), then `HasQuantizationDim μ r κ`. -/
theorem hasQuantizationDim_of_lower_upperQuantizationCoeff_pos
    [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (h_pos : 0 < lowerQuantizationCoeff μ r κ)
    (h_fin : upperQuantizationCoeff μ r κ < ⊤) :
    HasQuantizationDim μ r κ := by
  obtain ⟨c₁, hc₁_pos_ereal, hc₁_lt⟩ := EReal.exists_between_coe_real h_pos
  have hc₁ : 0 < c₁ := by
    rw [← EReal.coe_zero] at hc₁_pos_ereal
    exact EReal.coe_lt_coe_iff.mp hc₁_pos_ereal
  have hc₁_liminf : (c₁ : EReal) <
      Filter.liminf (fun n : ℕ ↦ (quantizationCoeffSeq μ r κ n : EReal)) atTop := by
    rwa [← lowerQuantizationCoeff_def]
  have h_ev_lo : ∀ᶠ n in atTop, c₁ < quantizationCoeffSeq μ r κ n :=
    (eventually_lt_of_lt_liminf hc₁_liminf).mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
  have h_max_lt : max (0 : EReal) (upperQuantizationCoeff μ r κ) < ⊤ :=
    max_lt (by rw [← EReal.coe_zero]; exact EReal.coe_lt_top 0) h_fin
  obtain ⟨c₂, hc₂_gt, _⟩ := EReal.exists_between_coe_real h_max_lt
  have hc₂_limsup :
      Filter.limsup (fun n : ℕ ↦ (quantizationCoeffSeq μ r κ n : EReal)) atTop < (c₂ : EReal) := by
    rw [← upperQuantizationCoeff_def]
    exact (le_max_right _ _).trans_lt hc₂_gt
  have h_ev_hi : ∀ᶠ n in atTop, quantizationCoeffSeq μ r κ n < c₂ :=
    (eventually_lt_of_limsup_lt hc₂_limsup).mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
  refine hasQuantizationDim_of_eventually_quantizationCoeffSeq_bounds
    (c₂ := c₂) hr hκ hc₁ ?_
  filter_upwards [h_ev_lo, h_ev_hi] with n h1 h2
  exact ⟨h1.le, h2.le⟩

/-! ### 2. Proposition 2.2: Asymptotic Characterization of Quantization Dimensions -/

private lemma quantizationError_rpow_le_of_quantizationDimRatio_le
    [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r d t : ℝ} {n : ℕ}
    (hr : 0 < r) (hd : 0 < d) (ht : 0 ≤ t) (hn : 1 ≤ n)
    (hV_pos : 0 < quantizationError μ r n) (hV_lt : quantizationError μ r n < 1)
    (hratio : quantizationDimRatio μ r n ≤ d) :
    (n : ℝ) * (quantizationError μ r n) ^ (t / r) ≤ (n : ℝ) ^ (1 - t / d) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h_log_n_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge_one
  have h_neg_log_V_pos : 0 < -Real.log (quantizationError μ r n) :=
    neg_pos.mpr (Real.log_neg hV_pos hV_lt)
  rw [quantizationDimRatio_apply, div_le_iff₀ h_neg_log_V_pos] at hratio
  have h_log_V_le : Real.log (quantizationError μ r n) ≤ -(r / d) * Real.log (n : ℝ) := by
    have h1 : (r / d) * Real.log (n : ℝ) ≤ -Real.log (quantizationError μ r n) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      linarith
    linarith
  have h_rpow_le : (quantizationError μ r n) ^ (t / r) ≤ (n : ℝ) ^ (-(t / d)) := by
    rw [Real.rpow_def_of_pos hV_pos, Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    have h_mul := mul_le_mul_of_nonneg_right h_log_V_le (div_nonneg ht hr.le)
    have h_eq : -(r / d) * Real.log (n : ℝ) * (t / r) = Real.log (n : ℝ) * -(t / d) := by
      calc
        -(r / d) * Real.log (n : ℝ) * (t / r)
          = Real.log (n : ℝ) * (-(t / d) * (r / r)) := by ring
        _ = Real.log (n : ℝ) * -(t / d) := by rw [div_self hr.ne', mul_one]
    linarith
  calc
    (n : ℝ) * (quantizationError μ r n) ^ (t / r)
      ≤ (n : ℝ) * (n : ℝ) ^ (-(t / d)) := mul_le_mul_of_nonneg_left h_rpow_le hn_pos.le
    _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(t / d)) := by rw [Real.rpow_one]
    _ = (n : ℝ) ^ (1 - t / d) := by
      rw [← Real.rpow_add hn_pos]
      ring_nf

private lemma le_quantizationError_rpow_of_le_quantizationDimRatio
    [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r d t : ℝ} {n : ℕ}
    (hr : 0 < r) (hd : 0 < d) (ht : 0 ≤ t) (hn : 1 ≤ n)
    (hV_pos : 0 < quantizationError μ r n) (hV_lt : quantizationError μ r n < 1)
    (hratio : d ≤ quantizationDimRatio μ r n) :
    (n : ℝ) ^ (1 - t / d) ≤ (n : ℝ) * (quantizationError μ r n) ^ (t / r) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h_neg_log_V_pos : 0 < -Real.log (quantizationError μ r n) :=
    neg_pos.mpr (Real.log_neg hV_pos hV_lt)
  rw [quantizationDimRatio_apply, le_div_iff₀ h_neg_log_V_pos] at hratio
  have h_log_V_ge : -(r / d) * Real.log (n : ℝ) ≤ Real.log (quantizationError μ r n) := by
    have h1 : -Real.log (quantizationError μ r n) ≤ (r / d) * Real.log (n : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      linarith
    linarith
  have h_rpow_ge : (n : ℝ) ^ (-(t / d)) ≤ (quantizationError μ r n) ^ (t / r) := by
    rw [Real.rpow_def_of_pos hV_pos, Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    have h_mul := mul_le_mul_of_nonneg_right h_log_V_ge (div_nonneg ht hr.le)
    have h_eq : -(r / d) * Real.log (n : ℝ) * (t / r) = Real.log (n : ℝ) * -(t / d) := by
      calc
        -(r / d) * Real.log (n : ℝ) * (t / r)
          = Real.log (n : ℝ) * (-(t / d) * (r / r)) := by ring
        _ = Real.log (n : ℝ) * -(t / d) := by rw [div_self hr.ne', mul_one]
    linarith
  calc
    (n : ℝ) ^ (1 - t / d)
      = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(t / d)) := by
      rw [← Real.rpow_add hn_pos]
      ring_nf
    _ = (n : ℝ) * (n : ℝ) ^ (-(t / d)) := by rw [Real.rpow_one]
    _ ≤ (n : ℝ) * (quantizationError μ r n) ^ (t / r) :=
      mul_le_mul_of_nonneg_left h_rpow_ge hn_pos.le

/-- If eventually $0 < V_{n,r}(\mu) < 1$ and $r > 0$, then the lower quantization dimension is
nonnegative: $0 \le \underline{D}_r(\mu)$ in `EReal`. -/
theorem zero_le_lowerQuantizationDim_of_eventually_lt_one
    [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r : ℝ} (hr : 0 < r)
    (hV : ∀ᶠ n in atTop, 0 < quantizationError μ r n ∧ quantizationError μ r n < 1) :
    (0 : EReal) ≤ lowerQuantizationDim μ r := by
  rw [lowerQuantizationDim_def]
  refine Filter.le_liminf_of_le (h := ?_)
  filter_upwards [eventually_ge_atTop 1, hV] with n hn ⟨hV_pos, hV_lt⟩
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff, quantizationDimRatio_apply]
  have h_log_n : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have h_neg_log_V : 0 < -Real.log (quantizationError μ r n) :=
    neg_pos.mpr (Real.log_neg hV_pos hV_lt)
  exact div_nonneg (mul_nonneg hr.le h_log_n) h_neg_log_V.le

/-- If eventually $0 < V_{n,r}(\mu) < 1$ and $r > 0$, then the upper quantization dimension is
nonnegative: $0 \le \overline{D}_r(\mu)$ in `EReal`. -/
theorem zero_le_upperQuantizationDim_of_eventually_lt_one
    [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r : ℝ} (hr : 0 < r)
    (hV : ∀ᶠ n in atTop, 0 < quantizationError μ r n ∧ quantizationError μ r n < 1) :
    (0 : EReal) ≤ upperQuantizationDim μ r :=
  (zero_le_lowerQuantizationDim_of_eventually_lt_one hr hV).trans
    (lowerQuantizationDim_le_upperQuantizationDim μ r)

/-- Proposition 2.2(1), second assertion (`\label{prop01}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:336–337`): If eventually $0 < V_{n,r}(\mu) < 1$ and
$\overline{D}_r(\mu) < t_2$, then $\lim_{n \to \infty} n (V_{n,r}(\mu))^{t_2 / r} = 0$. -/
theorem tendsto_quantizationError_rpow_zero_of_upperQuantizationDim_lt
    [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r t₂ : ℝ} (hr : 0 < r)
    (hV : ∀ᶠ n in atTop, 0 < quantizationError μ r n ∧ quantizationError μ r n < 1)
    (ht₂ : upperQuantizationDim μ r < (t₂ : EReal)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (quantizationError μ r n) ^ (t₂ / r)) atTop (𝓝 0) := by
  have hD_nonneg : (0 : EReal) ≤ upperQuantizationDim μ r :=
    zero_le_upperQuantizationDim_of_eventually_lt_one hr hV
  have hmax_lt : max (0 : EReal) (upperQuantizationDim μ r) < (t₂ : EReal) :=
    max_lt (hD_nonneg.trans_lt ht₂) ht₂
  obtain ⟨d, hd_lo, hd_lt_ereal⟩ := EReal.exists_between_coe_real hmax_lt
  have hd_pos : 0 < d := by
    rw [← EReal.coe_lt_coe_iff, EReal.coe_zero]
    exact (le_max_left _ _).trans_lt hd_lo
  have hd_lt : d < t₂ := EReal.coe_lt_coe_iff.mp hd_lt_ereal
  have ht₂_nonneg : 0 ≤ t₂ := (hd_pos.trans hd_lt).le
  have h_lt_limsup :
      Filter.limsup (fun n : ℕ ↦ (quantizationDimRatio μ r n : EReal)) atTop < (d : EReal) := by
    rw [← upperQuantizationDim_def]
    exact (le_max_right _ _).trans_lt hd_lo
  have h_ev_ratio : ∀ᶠ n in atTop, quantizationDimRatio μ r n < d :=
    (eventually_lt_of_limsup_lt h_lt_limsup).mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
  have h_exp_pos : 0 < t₂ / d - 1 := by
    have : 1 < t₂ / d := (one_lt_div hd_pos).mpr hd_lt
    linarith
  have h_upper_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - t₂ / d)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(t₂ / d - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop h_exp_pos).comp tendsto_natCast_atTop_atTop
    exact h1.congr fun n ↦ by congr 1; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_zero ?_ ?_
  · exact Eventually.of_forall fun n ↦
      mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (quantizationError_nonneg μ r n) _)
  · filter_upwards [eventually_ge_atTop 1, hV, h_ev_ratio] with n hn ⟨hV_pos, hV_lt⟩ hratio
    exact quantizationError_rpow_le_of_quantizationDimRatio_le hr hd_pos ht₂_nonneg hn
      hV_pos hV_lt hratio.le

/-- Proposition 2.2(1), first assertion (`\label{prop01}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:336–337`): If $0 \le t_1 < \overline{D}_r(\mu)$
(including $\overline{D}_r(\mu) = \infty$), then
$\limsup_{n \to \infty} n (V_{n,r}(\mu))^{t_1 / r} = \infty$, expressed on `ℝ` as `∃ᶠ n in atTop, M
< (n : ℝ) * (quantizationError μ r n) ^ (t₁ / r)` for every $M : \mathbb{R}$. -/
theorem frequently_gt_of_lt_upperQuantizationDim
    [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r t₁ : ℝ} (hr : 0 < r)
    (hV : ∀ᶠ n in atTop, 0 < quantizationError μ r n ∧ quantizationError μ r n < 1)
    (ht₁_nonneg : 0 ≤ t₁) (ht₁ : (t₁ : EReal) < upperQuantizationDim μ r) (M : ℝ) :
    ∃ᶠ n : ℕ in atTop, M < (n : ℝ) * (quantizationError μ r n) ^ (t₁ / r) := by
  obtain ⟨d, hd_gt_ereal, hd_lt⟩ := EReal.exists_between_coe_real ht₁
  have hd_gt : t₁ < d := EReal.coe_lt_coe_iff.mp hd_gt_ereal
  have hd_pos : 0 < d := ht₁_nonneg.trans_lt hd_gt
  have h_lt_limsup :
      (d : EReal) < Filter.limsup (fun n : ℕ ↦ (quantizationDimRatio μ r n : EReal)) atTop := by
    rwa [← upperQuantizationDim_def]
  have h_freq_ratio : ∃ᶠ n in atTop, d < quantizationDimRatio μ r n :=
    (frequently_lt_of_lt_limsup (h := h_lt_limsup)).mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
  have h_exp_pos : 0 < 1 - t₁ / d := by
    have : t₁ / d < 1 := (div_lt_one hd_pos).mpr hd_gt
    linarith
  have h_lower_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - t₁ / d)) atTop atTop :=
    (tendsto_rpow_atTop h_exp_pos).comp tendsto_natCast_atTop_atTop
  have h_ev_gt_M : ∀ᶠ n : ℕ in atTop, M < (n : ℝ) ^ (1 - t₁ / d) :=
    (tendsto_atTop.mp h_lower_atTop (M + 1)).mono fun n hn ↦ by linarith
  refine (h_freq_ratio.and_eventually ((eventually_ge_atTop 1).and (hV.and h_ev_gt_M))).mono ?_
  rintro n ⟨hratio, hn, ⟨hV_pos, hV_lt⟩, hM⟩
  exact hM.trans_le (le_quantizationError_rpow_of_le_quantizationDimRatio hr hd_pos ht₁_nonneg
    hn hV_pos hV_lt hratio.le)

/-- Proposition 2.2(1), `EReal` limsup formulation (`\label{prop01}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:336–337`): If $0 \le t_1 < \overline{D}_r(\mu)$
(including $\overline{D}_r(\mu) = \infty$), then
$\limsup_{n \to \infty} n (V_{n,r}(\mu))^{t_1 / r} = +\infty$ in `EReal`. -/
theorem limsup_quantizationError_rpow_eq_top_of_lt_upperQuantizationDim
    [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r t₁ : ℝ} (hr : 0 < r)
    (hV : ∀ᶠ n in atTop, 0 < quantizationError μ r n ∧ quantizationError μ r n < 1)
    (ht₁_nonneg : 0 ≤ t₁) (ht₁ : (t₁ : EReal) < upperQuantizationDim μ r) :
    Filter.limsup (fun n : ℕ ↦ (((n : ℝ) * (quantizationError μ r n) ^ (t₁ / r) : ℝ) : EReal))
      atTop = ⊤ := by
  by_contra! h_ne
  have h_lt :
      Filter.limsup (fun n : ℕ ↦ (((n : ℝ) * (quantizationError μ r n) ^ (t₁ / r) : ℝ) : EReal))
        atTop < ⊤ := lt_top_iff_ne_top.mpr h_ne
  obtain ⟨M, hM_gt, _⟩ := EReal.exists_between_coe_real h_lt
  have h_ev := eventually_lt_of_limsup_lt hM_gt
  have h_freq := frequently_gt_of_lt_upperQuantizationDim hr hV ht₁_nonneg ht₁ M
  obtain ⟨n, h1, h2⟩ := (h_freq.and_eventually h_ev).exists
  exact lt_asymm h1 (EReal.coe_lt_coe_iff.mp h2)

/-- Proposition 2.2(2), second assertion (`\label{prop01}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:338–339`): If $0 \le t_1 < \underline{D}_r(\mu)$
(including $\underline{D}_r(\mu) = \infty$), then
$\lim_{n \to \infty} n (V_{n,r}(\mu))^{t_1 / r} = \infty$. -/
theorem tendsto_quantizationError_rpow_atTop_of_lt_lowerQuantizationDim
    [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r t₁ : ℝ} (hr : 0 < r)
    (hV : ∀ᶠ n in atTop, 0 < quantizationError μ r n ∧ quantizationError μ r n < 1)
    (ht₁_nonneg : 0 ≤ t₁) (ht₁ : (t₁ : EReal) < lowerQuantizationDim μ r) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (quantizationError μ r n) ^ (t₁ / r)) atTop atTop := by
  obtain ⟨d, hd_gt_ereal, hd_lt⟩ := EReal.exists_between_coe_real ht₁
  have hd_gt : t₁ < d := EReal.coe_lt_coe_iff.mp hd_gt_ereal
  have hd_pos : 0 < d := ht₁_nonneg.trans_lt hd_gt
  have h_lt_liminf :
      (d : EReal) < Filter.liminf (fun n : ℕ ↦ (quantizationDimRatio μ r n : EReal)) atTop := by
    rwa [← lowerQuantizationDim_def]
  have h_ev_ratio : ∀ᶠ n in atTop, d < quantizationDimRatio μ r n :=
    (eventually_lt_of_lt_liminf h_lt_liminf).mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
  have h_exp_pos : 0 < 1 - t₁ / d := by
    have : t₁ / d < 1 := (div_lt_one hd_pos).mpr hd_gt
    linarith
  have h_lower_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - t₁ / d)) atTop atTop :=
    (tendsto_rpow_atTop h_exp_pos).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ h_lower_atTop
  filter_upwards [eventually_ge_atTop 1, hV, h_ev_ratio] with n hn ⟨hV_pos, hV_lt⟩ hratio
  exact le_quantizationError_rpow_of_le_quantizationDimRatio hr hd_pos ht₁_nonneg hn
    hV_pos hV_lt hratio.le

/-- Proposition 2.2(2), first assertion (`\label{prop01}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:338–339`): If eventually $0 < V_{n,r}(\mu) < 1$ and
$\underline{D}_r(\mu) < t_2$, then $\liminf_{n \to \infty} n (V_{n,r}(\mu))^{t_2 / r} = 0$,
expressed on `ℝ` as `∃ᶠ n in atTop, (n : ℝ) * (quantizationError μ r n) ^ (t₂ / r) < ε` for every
$\varepsilon > 0$. -/
theorem frequently_lt_of_lowerQuantizationDim_lt
    [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r t₂ ε : ℝ} (hr : 0 < r)
    (hV : ∀ᶠ n in atTop, 0 < quantizationError μ r n ∧ quantizationError μ r n < 1)
    (ht₂ : lowerQuantizationDim μ r < (t₂ : EReal)) (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, (n : ℝ) * (quantizationError μ r n) ^ (t₂ / r) < ε := by
  have hD_nonneg : (0 : EReal) ≤ lowerQuantizationDim μ r :=
    zero_le_lowerQuantizationDim_of_eventually_lt_one hr hV
  have hmax_lt : max (0 : EReal) (lowerQuantizationDim μ r) < (t₂ : EReal) :=
    max_lt (hD_nonneg.trans_lt ht₂) ht₂
  obtain ⟨d, hd_lo, hd_lt_ereal⟩ := EReal.exists_between_coe_real hmax_lt
  have hd_pos : 0 < d := by
    rw [← EReal.coe_lt_coe_iff, EReal.coe_zero]
    exact (le_max_left _ _).trans_lt hd_lo
  have hd_lt : d < t₂ := EReal.coe_lt_coe_iff.mp hd_lt_ereal
  have ht₂_nonneg : 0 ≤ t₂ := (hd_pos.trans hd_lt).le
  have h_liminf_lt :
      Filter.liminf (fun n : ℕ ↦ (quantizationDimRatio μ r n : EReal)) atTop < (d : EReal) := by
    rw [← lowerQuantizationDim_def]
    exact (le_max_right _ _).trans_lt hd_lo
  have h_freq_ratio : ∃ᶠ n in atTop, quantizationDimRatio μ r n < d :=
    (frequently_lt_of_liminf_lt (h := h_liminf_lt)).mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
  have h_exp_pos : 0 < t₂ / d - 1 := by
    have : 1 < t₂ / d := (one_lt_div hd_pos).mpr hd_lt
    linarith
  have h_upper_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - t₂ / d)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(t₂ / d - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop h_exp_pos).comp tendsto_natCast_atTop_atTop
    exact h1.congr fun n ↦ by congr 1; ring
  have h_ev_lt_ε : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 - t₂ / d) < ε :=
    h_upper_zero.eventually (gt_mem_nhds hε)
  refine (h_freq_ratio.and_eventually ((eventually_ge_atTop 1).and (hV.and h_ev_lt_ε))).mono ?_
  rintro n ⟨hratio, hn, ⟨hV_pos, hV_lt⟩, hlt_ε⟩
  exact (quantizationError_rpow_le_of_quantizationDimRatio_le hr hd_pos ht₂_nonneg hn
    hV_pos hV_lt hratio.le).trans_lt hlt_ε

/-- Proposition 2.2(2), `EReal` liminf formulation (`\label{prop01}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:338–339`): If eventually $0 < V_{n,r}(\mu) < 1$ and
$\underline{D}_r(\mu) < t_2$, then
$\liminf_{n \to \infty} n (V_{n,r}(\mu))^{t_2 / r} = 0$ in `EReal`. -/
theorem liminf_quantizationError_rpow_eq_zero_of_lowerQuantizationDim_lt
    [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r t₂ : ℝ} (hr : 0 < r)
    (hV : ∀ᶠ n in atTop, 0 < quantizationError μ r n ∧ quantizationError μ r n < 1)
    (ht₂ : lowerQuantizationDim μ r < (t₂ : EReal)) :
    Filter.liminf (fun n : ℕ ↦ (((n : ℝ) * (quantizationError μ r n) ^ (t₂ / r) : ℝ) : EReal))
      atTop = 0 := by
  refine le_antisymm ?_ ?_
  · by_contra! h_pos
    obtain ⟨ε, hε_lo, hε_hi⟩ := EReal.exists_between_coe_real h_pos
    have hε_pos : 0 < ε := by
      rw [← EReal.coe_lt_coe_iff, EReal.coe_zero]
      exact hε_lo
    have h_ev := eventually_lt_of_lt_liminf hε_hi
    have h_freq := frequently_lt_of_lowerQuantizationDim_lt hr hV ht₂ hε_pos
    obtain ⟨n, h1, h2⟩ := (h_freq.and_eventually h_ev).exists
    exact lt_asymm h1 (EReal.coe_lt_coe_iff.mp h2)
  · refine Filter.le_liminf_of_le (h := Eventually.of_forall fun n ↦ ?_)
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (quantizationError_nonneg μ r n) _)

/-- Bridge Corollary 1 to Proposition 2.2 (Section 3,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:466–470`): If $0 < r$, $0 \le M$, eventually $0 <
V_{n,r}(\mu) < 1$, and for every $s > M$ there exists $C_s$ such that eventually $n
(V_{n,r}(\mu))^{s / r} \le C_s$, then $\overline{D}_r(\mu) \le M$ in `EReal`. -/
theorem upperQuantizationDim_le_of_eventually_bdd
    [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hV : ∀ᶠ n in atTop, 0 < quantizationError μ r n ∧ quantizationError μ r n < 1)
    (hbdd : ∀ s > M, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (quantizationError μ r n) ^ (s / r) ≤ C) :
    upperQuantizationDim μ r ≤ (M : EReal) := by
  by_contra! h_gt
  obtain ⟨t, ht_gt_ereal, ht_lt⟩ := EReal.exists_between_coe_real h_gt
  have ht_gt : M < t := EReal.coe_lt_coe_iff.mp ht_gt_ereal
  let s := (M + t) / 2
  have hs_gt : M < s := by dsimp [s]; linarith
  have hs_lt : s < t := by dsimp [s]; linarith
  have hs_pos : 0 < s := hM.trans_lt hs_gt
  have ht_pos : 0 < t := hs_pos.trans hs_lt
  obtain ⟨C, hC⟩ := hbdd s hs_gt
  have h_diff_pos : 0 < r / s - r / t := sub_pos.mpr (div_lt_div_of_pos_left hr hs_pos hs_lt)
  have h_diff_atTop : Tendsto (fun n : ℕ ↦ (r / s - r / t) * Real.log (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop h_diff_pos tendsto_log_nat_atTop
  have h_ev_large : ∀ᶠ n : ℕ in atTop,
      (r / s) * Real.log (max C 1) ≤ (r / s - r / t) * Real.log (n : ℝ) :=
    tendsto_atTop.mp h_diff_atTop ((r / s) * Real.log (max C 1))
  have h_ev_ratio_le : ∀ᶠ n : ℕ in atTop, quantizationDimRatio μ r n ≤ t := by
    filter_upwards [eventually_ge_atTop 1, hV, hC, h_ev_large] with n
      hn ⟨hV_pos, hV_lt⟩ hCn h_large
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hV_rpow_pos : 0 < (quantizationError μ r n) ^ (s / r) :=
      Real.rpow_pos_of_pos hV_pos (s / r)
    have hCn' : (n : ℝ) * (quantizationError μ r n) ^ (s / r) ≤ max C 1 :=
      hCn.trans (le_max_left C 1)
    have h_log_le :
        Real.log ((n : ℝ) * (quantizationError μ r n) ^ (s / r)) ≤ Real.log (max C 1) :=
      Real.log_le_log (mul_pos hn_pos hV_rpow_pos) hCn'
    rw [Real.log_mul hn_pos.ne' hV_rpow_pos.ne', Real.log_rpow hV_pos] at h_log_le
    have h1 : Real.log (n : ℝ) - Real.log (max C 1) ≤
        (s / r) * (-Real.log (quantizationError μ r n)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hr hs_pos).le
    have h3 : (r / s) * ((s / r) * -Real.log (quantizationError μ r n)) =
        -Real.log (quantizationError μ r n) := by
      calc
        (r / s) * ((s / r) * -Real.log (quantizationError μ r n))
          = ((r / s) * (s / r)) * -Real.log (quantizationError μ r n) := by ring
        _ = 1 * -Real.log (quantizationError μ r n) := by
          rw [div_mul_div_comm, mul_comm r s, div_self (mul_ne_zero hs_pos.ne' hr.ne')]
        _ = -Real.log (quantizationError μ r n) := one_mul _
    have h_neg_log_ge : (r / t) * Real.log (n : ℝ) ≤ -Real.log (quantizationError μ r n) := by
      linarith
    have h_neg_log_pos : 0 < -Real.log (quantizationError μ r n) :=
      neg_pos.mpr (Real.log_neg hV_pos hV_lt)
    rw [quantizationDimRatio_apply, div_le_iff₀ h_neg_log_pos]
    have h4 := mul_le_mul_of_nonneg_left h_neg_log_ge ht_pos.le
    have h5 : t * ((r / t) * Real.log (n : ℝ)) = r * Real.log (n : ℝ) := by
      rw [← mul_assoc, mul_div_cancel₀ r ht_pos.ne']
    linarith
  have h_le_t : upperQuantizationDim μ r ≤ (t : EReal) := by
    rw [upperQuantizationDim_def]
    exact Filter.limsup_le_of_le (h := h_ev_ratio_le.mono fun n hn ↦ EReal.coe_le_coe hn)
  exact ht_lt.not_ge h_le_t

/-- Bridge Corollary 2 to Proposition 2.2 (Section 3,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:384–390`): If $0 < r$, $0 < d$, eventually $0 <
V_{n,r}(\mu) < 1$, and for every $s \in (0, d)$ there exists $c_s > 0$ such that eventually $c_s \le
n (V_{n,r}(\mu))^{s / r}$, then $d \le \underline{D}_r(\mu)$ in `EReal`. -/
theorem le_lowerQuantizationDim_of_eventually_pos_lower_bound
    [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hV : ∀ᶠ n in atTop, 0 < quantizationError μ r n ∧ quantizationError μ r n < 1)
    (hlo : ∀ s, 0 < s → s < d → ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c ≤ (n : ℝ) * (quantizationError μ r n) ^ (s / r)) :
    (d : EReal) ≤ lowerQuantizationDim μ r := by
  by_contra! h_lt
  have hmax_lt : max ((d / 2 : ℝ) : EReal) (lowerQuantizationDim μ r) < (d : EReal) :=
    max_lt (EReal.coe_lt_coe_iff.mpr (half_lt_self hd)) h_lt
  obtain ⟨t, ht_lo, ht_lt_ereal⟩ := EReal.exists_between_coe_real hmax_lt
  have ht_pos : 0 < t :=
    (half_pos hd).trans (EReal.coe_lt_coe_iff.mp ((le_max_left _ _).trans_lt ht_lo))
  have ht_gt : lowerQuantizationDim μ r < (t : EReal) := (le_max_right _ _).trans_lt ht_lo
  have ht_lt : t < d := EReal.coe_lt_coe_iff.mp ht_lt_ereal
  let s := (t + d) / 2
  have hs_gt : t < s := by dsimp [s]; linarith
  have hs_lt : s < d := by dsimp [s]; linarith
  have hs_pos : 0 < s := ht_pos.trans hs_gt
  obtain ⟨c, hc_pos, hc⟩ := hlo s hs_pos hs_lt
  have h_diff_pos : 0 < r / t - r / s :=
    sub_pos.mpr (div_lt_div_of_pos_left hr ht_pos hs_gt)
  have h_diff_atTop : Tendsto (fun n : ℕ ↦ (r / t - r / s) * Real.log (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop h_diff_pos tendsto_log_nat_atTop
  have h_ev_large : ∀ᶠ n : ℕ in atTop,
      -(r / s) * Real.log c ≤ (r / t - r / s) * Real.log (n : ℝ) :=
    tendsto_atTop.mp h_diff_atTop (-(r / s) * Real.log c)
  have h_ev_ratio_ge : ∀ᶠ n : ℕ in atTop, t ≤ quantizationDimRatio μ r n := by
    filter_upwards [eventually_ge_atTop 1, hV, hc, h_ev_large] with n
      hn ⟨hV_pos, hV_lt⟩ hcn h_large
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hV_rpow_pos : 0 < (quantizationError μ r n) ^ (s / r) :=
      Real.rpow_pos_of_pos hV_pos (s / r)
    have h_log_ge :
        Real.log c ≤ Real.log ((n : ℝ) * (quantizationError μ r n) ^ (s / r)) :=
      Real.log_le_log hc_pos hcn
    rw [Real.log_mul hn_pos.ne' hV_rpow_pos.ne', Real.log_rpow hV_pos] at h_log_ge
    have h1 : (s / r) * (-Real.log (quantizationError μ r n)) ≤
        Real.log (n : ℝ) - Real.log c := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hr hs_pos).le
    have h3 : (r / s) * ((s / r) * -Real.log (quantizationError μ r n)) =
        -Real.log (quantizationError μ r n) := by
      calc
        (r / s) * ((s / r) * -Real.log (quantizationError μ r n))
          = ((r / s) * (s / r)) * -Real.log (quantizationError μ r n) := by ring
        _ = 1 * -Real.log (quantizationError μ r n) := by
          rw [div_mul_div_comm, mul_comm r s, div_self (mul_ne_zero hs_pos.ne' hr.ne')]
        _ = -Real.log (quantizationError μ r n) := one_mul _
    have h_neg_log_le : -Real.log (quantizationError μ r n) ≤ (r / t) * Real.log (n : ℝ) := by
      linarith
    have h_neg_log_pos : 0 < -Real.log (quantizationError μ r n) :=
      neg_pos.mpr (Real.log_neg hV_pos hV_lt)
    rw [quantizationDimRatio_apply, le_div_iff₀ h_neg_log_pos]
    have h4 := mul_le_mul_of_nonneg_left h_neg_log_le ht_pos.le
    have h5 : t * ((r / t) * Real.log (n : ℝ)) = r * Real.log (n : ℝ) := by
      rw [← mul_assoc, mul_div_cancel₀ r ht_pos.ne']
    linarith
  have h_ge_t : (t : EReal) ≤ lowerQuantizationDim μ r := by
    rw [lowerQuantizationDim_def]
    exact Filter.le_liminf_of_le (h := h_ev_ratio_ge.mono fun n hn ↦ EReal.coe_le_coe hn)
  exact ht_gt.not_ge h_ge_t

/-! ### 3. Section 2 Iteration Equations for Inhomogeneous Attractors and Condensation Measures -/

/-- Section 2 iteration formula for the inhomogeneous attractor
(`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:329`): For any $n \in \mathbb{N}$, $K =
(\bigcup_{\omega \in \Sigma^n} f_\omega(K)) \cup (\bigcup_{m < n} \bigcup_{\omega \in \Sigma^m}
f_\omega(C))$. -/
theorem inhomogeneousAttractor_iterate_eq [TopologicalSpace X]
    {f : ι → X → X} {C K : Set X} (hK : IsInhomogeneousAttractor f C K) (n : ℕ) :
    K = (⋃ ω ∈ wordsOfLength ι n, wordMap f ω '' K) ∪
      (⋃ m < n, ⋃ ω ∈ wordsOfLength ι m, wordMap f ω '' C) := by
  induction n with
  | zero =>
    simp [wordsOfLength_zero]
  | succ n ih =>
    have h_step :
        (⋃ ω ∈ wordsOfLength ι n, wordMap f ω '' K) =
          (⋃ ω ∈ wordsOfLength ι (n + 1), wordMap f ω '' K) ∪
            (⋃ ω ∈ wordsOfLength ι n, wordMap f ω '' C) := by
      calc
        (⋃ ω ∈ wordsOfLength ι n, wordMap f ω '' K)
          = ⋃ ω ∈ wordsOfLength ι n, wordMap f ω '' ((⋃ i : ι, f i '' K) ∪ C) := by
            simp only [hK.invariant_eq]
        _ = (⋃ ω ∈ wordsOfLength ι n, ⋃ i : ι, wordMap f ω '' (f i '' K)) ∪
              (⋃ ω ∈ wordsOfLength ι n, wordMap f ω '' C) := by
            simp only [image_union, iUnion_union_distrib, image_iUnion]
        _ = (⋃ ω ∈ wordsOfLength ι (n + 1), wordMap f ω '' K) ∪
              (⋃ ω ∈ wordsOfLength ι n, wordMap f ω '' C) := by
            congr 1
            ext x
            simp only [mem_iUnion, mem_wordsOfLength_iff]
            constructor
            · rintro ⟨ω, hlen, i, hx⟩
              refine ⟨ω ++ [i], ?_, ?_⟩
              · rw [List.length_append, hlen, List.length_singleton]
              · simpa [wordMap_append, image_comp] using hx
            · rintro ⟨τ, hlen, hx⟩
              have hne : τ ≠ [] := by
                intro hnil
                rw [hnil, List.length_nil] at hlen
                omega
              refine ⟨τ.dropLast, ?_, τ.getLast hne, ?_⟩
              · rw [List.length_dropLast, hlen, Nat.add_sub_cancel]
              · have h_app := List.dropLast_append_getLast hne
                rw [← h_app, wordMap_append, wordMap_singleton, image_comp] at hx
                exact hx
    have h_lt_succ :
        (⋃ m < n + 1, ⋃ ω ∈ wordsOfLength ι m, wordMap f ω '' C) =
          (⋃ ω ∈ wordsOfLength ι n, wordMap f ω '' C) ∪
            (⋃ m < n, ⋃ ω ∈ wordsOfLength ι m, wordMap f ω '' C) := by
      ext x
      simp only [mem_union, mem_iUnion, Nat.lt_succ_iff, le_iff_eq_or_lt]
      constructor
      · rintro ⟨m, rfl | hlt, ω, hω, hx⟩
        · exact Or.inl ⟨ω, hω, hx⟩
        · exact Or.inr ⟨m, hlt, ω, hω, hx⟩
      · rintro (⟨ω, hω, hx⟩ | ⟨m, hlt, ω, hω, hx⟩)
        · exact ⟨n, Or.inl rfl, ω, hω, hx⟩
        · exact ⟨m, Or.inr hlt, ω, hω, hx⟩
    conv_lhs => rw [ih]
    rw [h_step, h_lt_succ, union_assoc]

private lemma sum_wordsOfLengthFinset_succ [Fintype ι] {M : Type*} [AddCommMonoid M]
    (n : ℕ) (F : Word ι → M) :
    ∑ ω ∈ wordsOfLengthFinset ι (n + 1), F ω =
      ∑ ω ∈ wordsOfLengthFinset ι n, ∑ i : ι, F (ω ++ [i]) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (p : Word ι × ι) _ ↦ p.1 ++ [p.2]) ?_ ?_ ?_ ?_
  · rintro ⟨ω, i⟩ hmem
    rw [Finset.mem_product] at hmem
    rw [mem_wordsOfLengthFinset_iff] at hmem ⊢
    rw [List.length_append, hmem.1, List.length_singleton]
  · rintro ⟨ω₁, i₁⟩ _ ⟨ω₂, i₂⟩ _ h_eq
    have h1 : ω₁ = ω₂ := by
      simpa [List.dropLast_append_of_ne_nil] using congrArg List.dropLast h_eq
    subst h1
    have h2 : i₁ = i₂ := by
      simpa using congrArg (List.drop ω₁.length) h_eq
    simp [h2]
  · intro τ hτ
    rw [mem_wordsOfLengthFinset_iff] at hτ
    have hne : τ ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hτ
      omega
    refine ⟨(τ.dropLast, τ.getLast hne), ?_, List.dropLast_append_getLast hne⟩
    rw [Finset.mem_product, mem_wordsOfLengthFinset_iff, List.length_dropLast, hτ]
    exact ⟨Nat.add_sub_cancel n 1, Finset.mem_univ _⟩
  · rintro ⟨ω, i⟩ _
    rfl

private lemma measure_finset_sum_apply [MeasurableSpace X] {α : Type*}
    (s : Finset α) (m : α → Measure X) (A : Set X) :
    (∑ a ∈ s, m a) A = ∑ a ∈ s, m a A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Section 2 iteration formula for the condensation measure
(`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:329`): For any $n \in \mathbb{N}$, $\mu = \sum_{\omega
\in \Sigma^n} p_\omega (\mu \circ f_\omega^{-1}) + p_0 \sum_{m=0}^{n-1} \sum_{\omega \in \Sigma^m}
p_\omega (\nu \circ f_\omega^{-1})$. -/
theorem condensationMeasure_iterate_eq [MeasurableSpace X] [Fintype ι]
    {f : ι → X → X} {p₀ : ℝ} {p : ι → ℝ} {ν μ : Measure X}
    (hf : ∀ i : ι, Measurable (f i)) (hp : IsCondensationWeights p₀ p)
    (hμ : IsCondensationMeasure f p₀ p ν μ) (n : ℕ) :
    μ = (∑ ω ∈ wordsOfLengthFinset ι n,
          ENNReal.ofReal (wordProd p ω) • μ.map (wordMap f ω)) +
        ENNReal.ofReal p₀ • ∑ m ∈ Finset.range n, ∑ ω ∈ wordsOfLengthFinset ι m,
          ENNReal.ofReal (wordProd p ω) • ν.map (wordMap f ω) := by
  have h_word_meas : ∀ ω : Word ι, Measurable (wordMap f ω) := fun ω ↦ by
    induction ω with
    | nil => exact measurable_id
    | cons i ω ih => exact (hf i).comp ih
  induction n with
  | zero =>
    simp [wordsOfLengthFinset_zero]
  | succ n ih =>
    have h_step :
        (∑ ω ∈ wordsOfLengthFinset ι n,
            ENNReal.ofReal (wordProd p ω) • μ.map (wordMap f ω)) =
          (∑ ω ∈ wordsOfLengthFinset ι (n + 1),
            ENNReal.ofReal (wordProd p ω) • μ.map (wordMap f ω)) +
          ENNReal.ofReal p₀ • ∑ ω ∈ wordsOfLengthFinset ι n,
            ENNReal.ofReal (wordProd p ω) • ν.map (wordMap f ω) := by
      have h_expand :
          ∀ ω ∈ wordsOfLengthFinset ι n,
            ENNReal.ofReal (wordProd p ω) • μ.map (wordMap f ω) =
              (∑ i : ι, ENNReal.ofReal (wordProd p (ω ++ [i])) •
                μ.map (wordMap f (ω ++ [i]))) +
              ENNReal.ofReal p₀ •
                (ENNReal.ofReal (wordProd p ω) • ν.map (wordMap f ω)) := by
        intro ω _
        ext S hS
        have h_wmeas := h_word_meas ω
        have hμ_eq := (isCondensationMeasure_iff.mp hμ).2
        conv_lhs => rw [hμ_eq]
        simp only [add_apply, smul_apply, measure_finset_sum_apply,
          smul_eq_mul, Measure.map_apply h_wmeas hS]
        rw [mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h_app_meas := h_word_meas (ω ++ [i])
          rw [Measure.map_apply (hf i) (h_wmeas hS),
            Measure.map_apply h_app_meas hS,
            wordMap_append, wordMap_singleton, preimage_comp,
            wordProd_append, wordProd_singleton,
            ENNReal.ofReal_mul (wordProd_nonneg hp.p_nonneg ω),
            mul_assoc]
        · rw [← mul_assoc, mul_comm (ENNReal.ofReal (wordProd p ω)), mul_assoc]
      calc
        (∑ ω ∈ wordsOfLengthFinset ι n,
            ENNReal.ofReal (wordProd p ω) • μ.map (wordMap f ω))
          = ∑ ω ∈ wordsOfLengthFinset ι n,
              ((∑ i : ι, ENNReal.ofReal (wordProd p (ω ++ [i])) •
                  μ.map (wordMap f (ω ++ [i]))) +
                ENNReal.ofReal p₀ •
                  (ENNReal.ofReal (wordProd p ω) • ν.map (wordMap f ω))) :=
            Finset.sum_congr rfl h_expand
        _ = (∑ ω ∈ wordsOfLengthFinset ι n, ∑ i : ι,
              ENNReal.ofReal (wordProd p (ω ++ [i])) • μ.map (wordMap f (ω ++ [i]))) +
            ENNReal.ofReal p₀ • ∑ ω ∈ wordsOfLengthFinset ι n,
              ENNReal.ofReal (wordProd p ω) • ν.map (wordMap f ω) := by
            rw [Finset.sum_add_distrib, ← Finset.smul_sum]
        _ = (∑ ω ∈ wordsOfLengthFinset ι (n + 1),
              ENNReal.ofReal (wordProd p ω) • μ.map (wordMap f ω)) +
            ENNReal.ofReal p₀ • ∑ ω ∈ wordsOfLengthFinset ι n,
              ENNReal.ofReal (wordProd p ω) • ν.map (wordMap f ω) := by
            rw [sum_wordsOfLengthFinset_succ]
    conv_lhs => rw [ih]
    rw [h_step, Finset.sum_range_succ, smul_add, add_assoc,
      add_comm (ENNReal.ofReal p₀ • ∑ ω ∈ wordsOfLengthFinset ι n, _)]

/-! ### 4. Lemma 2.5 and Lemma 3.3: Finite Maximal Antichain Decomposition of $K$ -/

private def strictPrefixesOf (Γ : Finset (Word ι)) : Set (Word ι) :=
  {τ : Word ι | ∃ σ ∈ Γ, τ <+: σ ∧ τ.length < σ.length}

private lemma strictPrefixesOf_eq_antichainStem_union [Nonempty ι]
    {Γ : Finset (Word ι)} (hΓ : IsFiniteMaxAntichain Γ) :
    strictPrefixesOf Γ =
      antichainStem Γ ∪ (⋃ n < minAntichainLen Γ, wordsOfLength ι n) := by
  ext τ
  simp only [strictPrefixesOf, mem_ofPred, mem_union, mem_antichainStem_iff,
    mem_iUnion, mem_wordsOfLength_iff]
  constructor
  · rintro ⟨σ, hσ, hpref, hlt⟩
    by_cases hlen : minAntichainLen Γ ≤ τ.length
    · exact Or.inl ⟨hlen, σ, hσ, hpref, hlt⟩
    · exact Or.inr ⟨τ.length, lt_of_not_ge hlen, rfl⟩
  · rintro (⟨_, σ, hσ, hpref, hlt⟩ | ⟨n, hn, rfl⟩)
    · exact ⟨σ, hσ, hpref, hlt⟩
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      obtain ⟨σ, hσ, hseq⟩ := hΓ.exists_prefix (seqAppendWord τ (fun _ ↦ i₀))
      have h_min : minAntichainLen Γ ≤ σ.length := minAntichainLen_le hσ
      have hlt : τ.length < σ.length := hn.trans_le h_min
      refine ⟨σ, hσ, ?_, hlt⟩
      have h_take : wordTruncate σ τ.length = τ := by
        calc
          wordTruncate σ τ.length
            = wordTruncate (seqRestrict (seqAppendWord τ (fun _ ↦ i₀)) σ.length) τ.length := by
              rw [hseq]
          _ = seqRestrict (seqAppendWord τ (fun _ ↦ i₀)) τ.length :=
              wordTruncate_seqRestrict hlt.le
          _ = τ := seqRestrict_seqAppendWord τ _
      rw [wordTruncate_def] at h_take
      exact h_take ▸ List.take_prefix τ.length σ

private lemma isFiniteMaxAntichain_trichotomy [Nonempty ι]
    {Γ : Finset (Word ι)} (hΓ : IsFiniteMaxAntichain Γ) (τ : Word ι) :
    τ ∈ strictPrefixesOf Γ ∨ τ ∈ Γ ∨ ∃ ω ∈ Γ, ω <+: τ ∧ ω.length < τ.length := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨ω, hω, hseq⟩ := hΓ.exists_prefix (seqAppendWord τ (fun _ ↦ i₀))
  rcases lt_trichotomy τ.length ω.length with hlt | heq | hgt
  · left
    refine ⟨ω, hω, ?_, hlt⟩
    have h_take : wordTruncate ω τ.length = τ := by
      calc
        wordTruncate ω τ.length
          = wordTruncate (seqRestrict (seqAppendWord τ (fun _ ↦ i₀)) ω.length) τ.length := by
            rw [hseq]
        _ = seqRestrict (seqAppendWord τ (fun _ ↦ i₀)) τ.length :=
            wordTruncate_seqRestrict hlt.le
        _ = τ := seqRestrict_seqAppendWord τ _
    rw [wordTruncate_def] at h_take
    exact h_take ▸ List.take_prefix τ.length ω
  · right; left
    have h_eq : ω = τ := by
      calc
        ω = seqRestrict (seqAppendWord τ (fun _ ↦ i₀)) ω.length := hseq.symm
        _ = seqRestrict (seqAppendWord τ (fun _ ↦ i₀)) τ.length := by rw [heq]
        _ = τ := seqRestrict_seqAppendWord τ _
    exact h_eq ▸ hω
  · right; right
    refine ⟨ω, hω, ?_, hgt⟩
    have h_take : wordTruncate τ ω.length = ω := by
      calc
        wordTruncate τ ω.length
          = wordTruncate (seqRestrict (seqAppendWord τ (fun _ ↦ i₀)) τ.length) ω.length := by
            rw [seqRestrict_seqAppendWord]
        _ = seqRestrict (seqAppendWord τ (fun _ ↦ i₀)) ω.length :=
            wordTruncate_seqRestrict hgt.le
        _ = ω := hseq
    rw [wordTruncate_def] at h_take
    exact h_take ▸ List.take_prefix ω.length τ

private lemma wordMap_image_K_subset_of_mem_strictPrefixesOf [TopologicalSpace X]
    {f : ι → X → X} {C K : Set X} (hK : IsInhomogeneousAttractor f C K)
    {Γ : Finset (Word ι)} (hΓ : IsFiniteMaxAntichain Γ) :
    ∀ k : ℕ, ∀ τ : Word ι, maxAntichainLen Γ - τ.length ≤ k →
      (τ ∈ strictPrefixesOf Γ ∨ τ ∈ Γ) →
      wordMap f τ '' K ⊆
        (⋃ ω ∈ Γ, wordMap f ω '' K) ∪
          (⋃ u ∈ strictPrefixesOf Γ, wordMap f u '' C) := by
  intro k
  induction k with
  | zero =>
    intro τ hle hmem
    rcases hmem with ⟨σ, hσ, _, hlt⟩ | hτΓ
    · have hσ_max : σ.length ≤ maxAntichainLen Γ := le_maxAntichainLen hσ
      omega
    · refine Subset.trans ?_ subset_union_left
      intro x hx
      exact mem_iUnion₂.mpr ⟨τ, hτΓ, hx⟩
  | succ k ih =>
    intro τ hle hmem
    rcases hmem with hstrict | hτΓ
    · have h_decomp :
          wordMap f τ '' K =
            (⋃ i : ι, wordMap f (τ ++ [i]) '' K) ∪ wordMap f τ '' C := by
        conv_lhs => rw [← hK.invariant_eq]
        rw [image_union, image_iUnion]
        congr 1
        refine iUnion_congr fun i ↦ ?_
        rw [wordMap_append, wordMap_singleton, image_comp]
      rw [h_decomp]
      refine union_subset ?_ ?_
      · refine iUnion_subset fun i ↦ ?_
        have h_len : (τ ++ [i]).length = τ.length + 1 := by simp
        obtain ⟨σ₀, hσ₀, _, hlt₀⟩ := hstrict
        have hσ₀_max : σ₀.length ≤ maxAntichainLen Γ := le_maxAntichainLen hσ₀
        have h_k : maxAntichainLen Γ - (τ ++ [i]).length ≤ k := by omega
        have : Nonempty ι := ⟨i⟩
        rcases isFiniteMaxAntichain_trichotomy hΓ (τ ++ [i]) with h1 | h2 | ⟨ω, hω, hpref, hlt⟩
        · exact ih (τ ++ [i]) h_k (Or.inl h1)
        · exact ih (τ ++ [i]) h_k (Or.inr h2)
        · exfalso
          have hω_le : ω.length ≤ τ.length := by omega
          have h_ω_pref_τ : ω <+: τ := by
            have h_take := List.prefix_iff_eq_take.mp hpref
            rw [List.take_append_of_le_length hω_le] at h_take
            exact List.prefix_iff_eq_take.mpr h_take
          have h_ω_pref_σ₀ : ω <+: σ₀ := h_ω_pref_τ.trans ‹τ <+: σ₀›
          have h_ne : ω ≠ σ₀ := by
            intro h_eq
            subst h_eq
            omega
          exact (wordsIncomparable_iff.mp (hΓ.incomparable hω hσ₀ h_ne)).1 h_ω_pref_σ₀
      · refine Subset.trans ?_ subset_union_right
        intro x hx
        exact mem_iUnion₂.mpr ⟨τ, hstrict, hx⟩
    · refine Subset.trans ?_ subset_union_left
      intro x hx
      exact mem_iUnion₂.mpr ⟨τ, hτΓ, hx⟩

/-- Lemma 2.5 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:358–361`) and Lemma 3.3 (406–409):
For any finite maximal antichain $\Gamma \subseteq \Sigma^*$, the inhomogeneous attractor $K$
decomposes as
$K = (\bigcup_{\omega \in \Gamma} f_\omega(K)) \cup
(\bigcup_{\omega \in \Delta_\Gamma^*} f_\omega(C)) \cup
(\bigcup_{n < m_\Gamma} \bigcup_{\omega \in \Sigma^n} f_\omega(C))$. -/
theorem inhomogeneousAttractor_antichain_decomp [TopologicalSpace X] [Nonempty ι]
    {f : ι → X → X} {C K : Set X} (hK : IsInhomogeneousAttractor f C K)
    {Γ : Finset (Word ι)} (hΓ : IsFiniteMaxAntichain Γ) :
    K = (⋃ ω ∈ Γ, wordMap f ω '' K) ∪
      (⋃ ω ∈ antichainStem Γ, wordMap f ω '' C) ∪
      (⋃ n < minAntichainLen Γ, ⋃ ω ∈ wordsOfLength ι n, wordMap f ω '' C) := by
  have h_rhs_eq :
      (⋃ ω ∈ Γ, wordMap f ω '' K) ∪
        (⋃ ω ∈ antichainStem Γ, wordMap f ω '' C) ∪
        (⋃ n < minAntichainLen Γ, ⋃ ω ∈ wordsOfLength ι n, wordMap f ω '' C) =
      (⋃ ω ∈ Γ, wordMap f ω '' K) ∪
        (⋃ u ∈ strictPrefixesOf Γ, wordMap f u '' C) := by
    rw [union_assoc]
    congr 1
    rw [strictPrefixesOf_eq_antichainStem_union hΓ, biUnion_union]
    congr 1
    ext x
    simp [mem_iUnion]
  rw [h_rhs_eq]
  refine Subset.antisymm ?_ ?_
  · have h_nil_mem : [] ∈ strictPrefixesOf Γ ∨ [] ∈ Γ := by
      rcases isFiniteMaxAntichain_trichotomy hΓ [] with h1 | h2 | ⟨ω, _, _, hlt⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hlt
    have h_sub := wordMap_image_K_subset_of_mem_strictPrefixesOf hK hΓ
      (maxAntichainLen Γ) [] (by simp) h_nil_mem
    simpa [wordMap_nil] using h_sub
  · refine union_subset ?_ ?_
    · exact iUnion₂_subset fun ω _ ↦ hK.wordMap_image_subset_K ω
    · exact iUnion₂_subset fun u _ ↦ hK.wordMap_image_C_subset_K u

/-! ### 5. Condensation Strong Separation Condition and Measure Evaluations -/

/-- Under the Condensation Strong Separation Condition (`SatisfiesCondensationSSC`),
if $\omega, \tau \in \Sigma^*$ are incomparable words, then $f_\omega(K)$ and $f_\tau(K)$
are disjoint (Section 3, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:423–427`). -/
theorem SatisfiesCondensationSSC.disjoint_wordMap_image_of_incomparable
    [MetricSpace X] {f : ι → X → X} {a b : ι → ℝ} {C K : Set X}
    (hssc : SatisfiesCondensationSSC f C K) (hf : IsBiLipschitzIFS f a b)
    {ω τ : Word ι} (hinc : WordsIncomparable ω τ) :
    Disjoint (wordMap f ω '' K) (wordMap f τ '' K) := by
  induction ω generalizing τ with
  | nil =>
    exact False.elim ((wordsIncomparable_iff.mp hinc).1 List.nil_prefix)
  | cons i ω ih =>
    cases τ with
    | nil =>
      exact False.elim ((wordsIncomparable_iff.mp hinc).2 List.nil_prefix)
    | cons j τ =>
      rw [wordMap_cons, wordMap_cons, image_comp, image_comp]
      by_cases hij : i = j
      · subst hij
        have hinc' : WordsIncomparable ω τ := by
          rw [wordsIncomparable_iff] at hinc ⊢
          exact ⟨fun h ↦ hinc.1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩),
            fun h ↦ hinc.2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)⟩
        exact Disjoint.image (ih hinc') (hf.injective i).injOn
          (subset_univ _) (subset_univ _)
      · exact (hssc.pairwise_disjoint hij).mono
          (image_mono (hssc.toIsInhomogeneousAttractor.wordMap_image_subset_K ω))
          (image_mono (hssc.toIsInhomogeneousAttractor.wordMap_image_subset_K τ))

/-- Under the Condensation Strong Separation Condition (`SatisfiesCondensationSSC`), for any words
$\sigma, \omega \in \Sigma^*$ with $|\sigma| < |\omega|$, the sets $f_\sigma(C)$ and $f_\omega(K)$
are disjoint (Section 3, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:425–427`). -/
theorem SatisfiesCondensationSSC.disjoint_wordMap_image_C_of_lt
    [MetricSpace X] {f : ι → X → X} {a b : ι → ℝ} {C K : Set X}
    (hssc : SatisfiesCondensationSSC f C K) (hf : IsBiLipschitzIFS f a b)
    {σ ω : Word ι} (hlt : σ.length < ω.length) :
    Disjoint (wordMap f σ '' C) (wordMap f ω '' K) := by
  induction σ generalizing ω with
  | nil =>
    cases ω with
    | nil => simp at hlt
    | cons j ω =>
      rw [wordMap_nil, image_id, wordMap_cons, image_comp]
      exact (hssc.disjoint_condensation j).symm.mono_right
        (image_mono (hssc.toIsInhomogeneousAttractor.wordMap_image_subset_K ω))
  | cons i σ ih =>
    cases ω with
    | nil => simp at hlt
    | cons j ω =>
      rw [wordMap_cons, wordMap_cons, image_comp, image_comp]
      by_cases hij : i = j
      · subst hij
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hlt
        exact Disjoint.image (ih hlt) (hf.injective i).injOn
          (subset_univ _) (subset_univ _)
      · exact (hssc.pairwise_disjoint hij).mono
          (image_mono (hssc.toIsInhomogeneousAttractor.wordMap_image_C_subset_K σ))
          (image_mono (hssc.toIsInhomogeneousAttractor.wordMap_image_subset_K ω))

private lemma preimage_wordMap_image_eq_empty_of_disjoint
    {f : ι → X → X} {A B : Set X} {σ ω : Word ι}
    (hdisj : Disjoint (wordMap f σ '' A) (wordMap f ω '' B)) :
    wordMap f σ ⁻¹' (wordMap f ω '' B) ∩ A = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨hx_pre, hxA⟩
  exact hdisj.le_bot ⟨⟨x, hxA, rfl⟩, hx_pre⟩

private lemma measure_eq_zero_of_inter_eq_empty [MeasurableSpace X]
    {μ : Measure X} {K S : Set X} (hμK : μ Kᶜ = 0) (h_empty : S ∩ K = ∅) :
    μ S = 0 := by
  have hsub : S ⊆ Kᶜ := fun x hxS hxK ↦ by
    have : x ∈ (∅ : Set X) := h_empty ▸ ⟨hxS, hxK⟩
    exact this
  exact measure_mono_null hsub hμK

/-- Exact condensation measure evaluation on cylinder images $f_\omega(K)$ under the Condensation
Strong Separation Condition (Section 3, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:423–427`): For
every finite word $\omega \in \Sigma^*$, $\mu(f_\omega(K)) = p_\omega$. -/
theorem condensationMeasure_wordMap_image_K_ennreal
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype ι]
    {f : ι → X → X} {a b : ι → ℝ} {p₀ : ℝ} {p : ι → ℝ} {C K : Set X} {ν μ : Measure X}
    (hssc : SatisfiesCondensationSSC f C K) (hf : IsBiLipschitzIFS f a b)
    (hp : IsCondensationWeights p₀ p) (hμ : IsCondensationMeasure f p₀ p ν μ)
    (hμK : μ Kᶜ = 0) (hνC : ν Cᶜ = 0) (ω : Word ι) :
    μ (wordMap f ω '' K) = ENNReal.ofReal (wordProd p ω) := by
  have h_wcont : ∀ u : Word ι, Continuous (wordMap f u) :=
    fun u ↦ continuous_wordMap hf.continuous u
  have h_wmeas : ∀ u : Word ι, Measurable (wordMap f u) :=
    fun u ↦ (h_wcont u).measurable
  have h_winj : ∀ u : Word ι, Function.Injective (wordMap f u) :=
    fun u ↦ injective_wordMap hf.injective u
  have h_img_meas : MeasurableSet (wordMap f ω '' K) :=
    (hssc.toIsInhomogeneousAttractor.isCompact_K.image (h_wcont ω)).isClosed.measurableSet
  have : IsProbabilityMeasure μ := (isCondensationMeasure_iff.mp hμ).1
  have hμK_one : μ K = 1 :=
    (prob_compl_eq_zero_iff hssc.isCompact_K.isClosed.measurableSet).mp hμK
  conv_lhs => rw [condensationMeasure_iterate_eq hf.measurable hp hμ ω.length]
  simp only [add_apply, smul_apply, measure_finset_sum_apply, smul_eq_mul]
  have h_second_zero :
      (∑ m ∈ Finset.range ω.length, ∑ σ ∈ wordsOfLengthFinset ι m,
        ENNReal.ofReal (wordProd p σ) * (ν.map (wordMap f σ)) (wordMap f ω '' K)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun σ hσ ↦ ?_
    rw [Finset.mem_range] at hm
    rw [mem_wordsOfLengthFinset_iff] at hσ
    rw [Measure.map_apply (h_wmeas σ) h_img_meas]
    have h_disj := hssc.disjoint_wordMap_image_C_of_lt hf (hσ.symm ▸ hm)
    have h_zero : ν (wordMap f σ ⁻¹' (wordMap f ω '' K)) = 0 :=
      measure_eq_zero_of_inter_eq_empty hνC
        (preimage_wordMap_image_eq_empty_of_disjoint h_disj)
    simp [h_zero]
  rw [h_second_zero, mul_zero, add_zero]
  have h_mem : ω ∈ wordsOfLengthFinset ι ω.length :=
    mem_wordsOfLengthFinset_iff.mpr rfl
  rw [Finset.sum_eq_single ω]
  · rw [Measure.map_apply (h_wmeas ω) h_img_meas,
      preimage_image_eq K (h_winj ω), hμK_one, mul_one]
  · intro σ hσ hne
    rw [mem_wordsOfLengthFinset_iff] at hσ
    rw [Measure.map_apply (h_wmeas σ) h_img_meas]
    have h_inc : WordsIncomparable σ ω := by
      rw [wordsIncomparable_iff]
      refine ⟨fun hpref ↦ hne (List.prefix_iff_eq_take.mp hpref |>.trans ?_),
        fun hpref ↦ hne (List.prefix_iff_eq_take.mp hpref |>.trans ?_).symm⟩
      · rw [hσ, List.take_length]
      · rw [← hσ, List.take_length]
    have h_disj := hssc.disjoint_wordMap_image_of_incomparable hf h_inc
    have h_zero : μ (wordMap f σ ⁻¹' (wordMap f ω '' K)) = 0 :=
      measure_eq_zero_of_inter_eq_empty hμK
        (preimage_wordMap_image_eq_empty_of_disjoint h_disj)
    simp [h_zero]
  · intro h_not_mem
    exact False.elim (h_not_mem h_mem)

/-- Real-valued condensation measure evaluation $\mu(f_\omega(K)) = p_\omega$
(Section 3, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:427`). -/
theorem condensationMeasure_wordMap_image_K
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype ι]
    {f : ι → X → X} {a b : ι → ℝ} {p₀ : ℝ} {p : ι → ℝ} {C K : Set X} {ν μ : Measure X}
    (hssc : SatisfiesCondensationSSC f C K) (hf : IsBiLipschitzIFS f a b)
    (hp : IsCondensationWeights p₀ p) (hμ : IsCondensationMeasure f p₀ p ν μ)
    (hμK : μ Kᶜ = 0) (hνC : ν Cᶜ = 0) (ω : Word ι) :
    μ.real (wordMap f ω '' K) = wordProd p ω := by
  rw [Measure.real, condensationMeasure_wordMap_image_K_ennreal hssc hf hp hμ hμK hνC ω,
    ENNReal.toReal_ofReal (wordProd_nonneg hp.p_nonneg ω)]

/-- Exact condensation measure evaluation on images $f_\omega(S)$ of measurable subsets
$S \subseteq C$ under the Condensation Strong Separation Condition
(Section 3, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:429–435`):
For every $\omega \in \Sigma^*$ and measurable $S \subseteq C$ such that $f_\omega(S)$ is
measurable, $\mu(f_\omega(S)) = p_\omega p_0 \nu(S)$. -/
theorem condensationMeasure_wordMap_image_sub_C_ennreal
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype ι]
    {f : ι → X → X} {a b : ι → ℝ} {p₀ : ℝ} {p : ι → ℝ} {C K : Set X} {ν μ : Measure X}
    (hssc : SatisfiesCondensationSSC f C K) (hf : IsBiLipschitzIFS f a b)
    (hp : IsCondensationWeights p₀ p) (hμ : IsCondensationMeasure f p₀ p ν μ)
    (hμK : μ Kᶜ = 0) (hνC : ν Cᶜ = 0) (ω : Word ι)
    {S : Set X} (hS_sub : S ⊆ C) (hS_img_meas : MeasurableSet (wordMap f ω '' S)) :
    μ (wordMap f ω '' S) =
      ENNReal.ofReal (wordProd p ω) * ENNReal.ofReal p₀ * ν S := by
  have h_wcont : ∀ u : Word ι, Continuous (wordMap f u) :=
    fun u ↦ continuous_wordMap hf.continuous u
  have h_wmeas : ∀ u : Word ι, Measurable (wordMap f u) :=
    fun u ↦ (h_wcont u).measurable
  have h_winj : ∀ u : Word ι, Function.Injective (wordMap f u) :=
    fun u ↦ injective_wordMap hf.injective u
  conv_lhs => rw [condensationMeasure_iterate_eq hf.measurable hp hμ (ω.length + 1)]
  simp only [add_apply, smul_apply, measure_finset_sum_apply, smul_eq_mul]
  have h_first_zero :
      (∑ σ ∈ wordsOfLengthFinset ι (ω.length + 1),
        ENNReal.ofReal (wordProd p σ) * (μ.map (wordMap f σ)) (wordMap f ω '' S)) = 0 := by
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    rw [mem_wordsOfLengthFinset_iff] at hσ
    rw [Measure.map_apply (h_wmeas σ) hS_img_meas]
    have hlt : ω.length < σ.length := by omega
    have h_disj : Disjoint (wordMap f σ '' K) (wordMap f ω '' S) :=
      (hssc.disjoint_wordMap_image_C_of_lt hf hlt).symm.mono_right (image_mono hS_sub)
    have h_zero : μ (wordMap f σ ⁻¹' (wordMap f ω '' S)) = 0 :=
      measure_eq_zero_of_inter_eq_empty hμK
        (preimage_wordMap_image_eq_empty_of_disjoint h_disj)
    simp [h_zero]
  rw [h_first_zero, zero_add, Finset.sum_range_succ]
  have h_earlier_zero :
      (∑ m ∈ Finset.range ω.length, ∑ σ ∈ wordsOfLengthFinset ι m,
        ENNReal.ofReal (wordProd p σ) * (ν.map (wordMap f σ)) (wordMap f ω '' S)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun σ hσ ↦ ?_
    rw [Finset.mem_range] at hm
    rw [mem_wordsOfLengthFinset_iff] at hσ
    rw [Measure.map_apply (h_wmeas σ) hS_img_meas]
    have hlt : σ.length < ω.length := hσ.symm ▸ hm
    have h_disj : Disjoint (wordMap f σ '' C) (wordMap f ω '' S) :=
      (hssc.disjoint_wordMap_image_C_of_lt hf hlt).mono_right
        (image_mono (hS_sub.trans hssc.toIsInhomogeneousAttractor.subset_C))
    have h_zero : ν (wordMap f σ ⁻¹' (wordMap f ω '' S)) = 0 :=
      measure_eq_zero_of_inter_eq_empty hνC
        (preimage_wordMap_image_eq_empty_of_disjoint h_disj)
    simp [h_zero]
  rw [h_earlier_zero, zero_add]
  have h_mem : ω ∈ wordsOfLengthFinset ι ω.length :=
    mem_wordsOfLengthFinset_iff.mpr rfl
  rw [Finset.sum_eq_single ω]
  · rw [Measure.map_apply (h_wmeas ω) hS_img_meas,
      preimage_image_eq S (h_winj ω)]
    ring
  · intro σ hσ hne
    rw [mem_wordsOfLengthFinset_iff] at hσ
    rw [Measure.map_apply (h_wmeas σ) hS_img_meas]
    have h_inc : WordsIncomparable σ ω := by
      rw [wordsIncomparable_iff]
      refine ⟨fun hpref ↦ hne (List.prefix_iff_eq_take.mp hpref |>.trans ?_),
        fun hpref ↦ hne (List.prefix_iff_eq_take.mp hpref |>.trans ?_).symm⟩
      · rw [hσ, List.take_length]
      · rw [← hσ, List.take_length]
    have h_disj : Disjoint (wordMap f σ '' C) (wordMap f ω '' S) :=
      (hssc.disjoint_wordMap_image_of_incomparable hf h_inc).mono
        (image_mono hssc.toIsInhomogeneousAttractor.subset_C)
        (image_mono (hS_sub.trans hssc.toIsInhomogeneousAttractor.subset_C))
    have h_zero : ν (wordMap f σ ⁻¹' (wordMap f ω '' S)) = 0 :=
      measure_eq_zero_of_inter_eq_empty hνC
        (preimage_wordMap_image_eq_empty_of_disjoint h_disj)
    simp [h_zero]
  · intro h_not_mem
    exact False.elim (h_not_mem h_mem)

/-- Real-valued condensation measure evaluation $\mu(f_\omega(S)) = p_\omega p_0 \nu(S)$
for any subset $S \subseteq C$ with measurable image $f_\omega(S)$
(Section 3, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:435`). -/
theorem condensationMeasure_wordMap_image_sub_C
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype ι]
    {f : ι → X → X} {a b : ι → ℝ} {p₀ : ℝ} {p : ι → ℝ} {C K : Set X} {ν μ : Measure X}
    (hssc : SatisfiesCondensationSSC f C K) (hf : IsBiLipschitzIFS f a b)
    (hp : IsCondensationWeights p₀ p) (hμ : IsCondensationMeasure f p₀ p ν μ)
    (hμK : μ Kᶜ = 0) (hνC : ν Cᶜ = 0) (ω : Word ι)
    {S : Set X} (hS_sub : S ⊆ C) (hS_img_meas : MeasurableSet (wordMap f ω '' S)) :
    μ.real (wordMap f ω '' S) = wordProd p ω * p₀ * ν.real S := by
  rw [Measure.real, Measure.real,
    condensationMeasure_wordMap_image_sub_C_ennreal hssc hf hp hμ hμK hνC ω hS_sub hS_img_meas,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (wordProd_nonneg hp.p_nonneg ω),
    ENNReal.toReal_ofReal hp.p₀_nonneg]

/-- Real-valued condensation measure evaluation $\mu(f_\omega(S)) = p_\omega p_0 \nu(S)$
for any compact subset $S \subseteq C$ (such as $S = g_\tau(C)$ in Lemma 3.4,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:429–435`). -/
theorem condensationMeasure_wordMap_image_of_isCompact_sub_C
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype ι]
    {f : ι → X → X} {a b : ι → ℝ} {p₀ : ℝ} {p : ι → ℝ} {C K : Set X} {ν μ : Measure X}
    (hssc : SatisfiesCondensationSSC f C K) (hf : IsBiLipschitzIFS f a b)
    (hp : IsCondensationWeights p₀ p) (hμ : IsCondensationMeasure f p₀ p ν μ)
    (hμK : μ Kᶜ = 0) (hνC : ν Cᶜ = 0) (ω : Word ι)
    {S : Set X} (hS_sub : S ⊆ C) (hS_compact : IsCompact S) :
    μ.real (wordMap f ω '' S) = wordProd p ω * p₀ * ν.real S :=
  condensationMeasure_wordMap_image_sub_C hssc hf hp hμ hμK hνC ω hS_sub
    (hS_compact.image (continuous_wordMap hf.continuous ω)).isClosed.measurableSet

/-- Lower bound comparing the quantization error of the condensation measure $\mu$ to that of
the condensation component $\nu$ (used in Remark 3.2):
Since $\mu \ge p_0 \nu$, we have $p_0 V_{n,r}(\nu) \le V_{n,r}(\mu)$ for every $n \ge 1$. -/
theorem quantizationError_condensation_ge
    [PseudoMetricSpace X] [MeasurableSpace X] [Nonempty X] [Fintype ι]
    {f : ι → X → X} {p₀ : ℝ} {p : ι → ℝ} {ν μ : Measure X}
    (hp : IsCondensationWeights p₀ p) (hμ : IsCondensationMeasure f p₀ p ν μ)
    (r : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hint : ∀ A : Finset X, A.Nonempty → A.card ≤ n →
      Integrable (fun x ↦ (Metric.infDist x (A : Set X)) ^ r) μ) :
    p₀ * quantizationError ν r n ≤ quantizationError μ r n := by
  rw [le_quantizationError_iff hn]
  intro A hA hcard
  have h_le_meas : ENNReal.ofReal p₀ • ν ≤ μ := by
    have hμ_eq := (isCondensationMeasure_iff.mp hμ).2
    intro S
    conv_rhs => rw [hμ_eq]
    rw [add_apply]
    exact le_add_left le_rfl
  have h_dist_le : p₀ * quantizationDistortion ν r (A : Set X) ≤
      quantizationDistortion μ r (A : Set X) := by
    rw [quantizationDistortion_def, quantizationDistortion_def]
    have h_smul : p₀ * ∫ x, (Metric.infDist x (A : Set X)) ^ r ∂ν =
        ∫ x, (Metric.infDist x (A : Set X)) ^ r ∂(ENNReal.ofReal p₀ • ν) := by
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hp.p₀_nonneg]
    rw [h_smul]
    exact integral_mono_measure h_le_meas
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg Metric.infDist_nonneg r)
      (hint A hA hcard)
  calc
    p₀ * quantizationError ν r n
      ≤ p₀ * quantizationDistortion ν r (A : Set X) :=
        mul_le_mul_of_nonneg_left (quantizationError_le_of_finset ν r hA hcard) hp.p₀_nonneg
    _ ≤ quantizationDistortion μ r (A : Set X) := h_dist_le

/-! ### 6. Finite-Dimensional Upper Bounds on Quantization Error and Upper Dimension -/

/-- Finite-dimensional quantization error upper bound for any compactly supported Borel probability
measure $\mu$ on a finite-dimensional real inner product space $E$: for every $r > 0$, there exists
$C > 0$ such that $V_{n,r}(\mu) \le C \, n^{-r / \max(1, \dim_{\mathbb{R}} E)}$ for all
$n \ge 1$. -/
theorem exists_quantizationError_le_rpow_neg_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} {μ : Measure E} [IsProbabilityMeasure μ] {r : ℝ}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hμK : μ Kᶜ = 0) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      quantizationError μ r n ≤ C * (n : ℝ) ^ (-r / (max 1 (Module.finrank ℝ E) : ℝ)) := by
  classical
  set d : ℕ := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  by_cases hd : d = 0
  · refine ⟨1, zero_lt_one, fun n hn ↦ ?_⟩
    obtain ⟨x₀, _⟩ := hK_ne
    have h_sub : ∀ x : E, x = x₀ := fun x ↦ b.repr.injective (by
      ext i
      exact False.elim (Nat.not_lt_zero i.1 (hd ▸ i.2)))
    have h_dist_zero : quantizationDistortion μ r (({x₀} : Finset E) : Set E) = 0 := by
      rw [quantizationDistortion_def]
      simp [h_sub, Real.zero_rpow hr.ne']
    calc
      quantizationError μ r n
        ≤ quantizationDistortion μ r (({x₀} : Finset E) : Set E) :=
          quantizationError_le_of_finset μ r (Finset.singleton_nonempty x₀) (by simpa using hn)
      _ = 0 := h_dist_zero
      _ ≤ 1 * (n : ℝ) ^ (-r / (max 1 (Module.finrank ℝ E) : ℝ)) := by positivity
  · have hd_pos_nat : 0 < d := Nat.pos_of_ne_zero hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos_nat
    have hmax_eq : (max 1 (Module.finrank ℝ E) : ℝ) = (d : ℝ) := max_eq_right hd_ge_one
    obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hK_comp.isBounded
    set R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    have hK_coord : ∀ x ∈ K, ∀ i : Fin d, |b.repr x i| ≤ R := by
      intro x hx i
      calc
        |b.repr x i| = ‖b.repr x i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖b.repr x‖ := PiLp.norm_apply_le (b.repr x) i
        _ = ‖x‖ := b.repr.norm_map x
        _ ≤ R₀ := hR₀ x hx
        _ ≤ R := le_max_left R₀ 1
    set C : ℝ := (2 * Real.sqrt (d : ℝ) * R) ^ r
    have h_base_pos : 0 < 2 * Real.sqrt (d : ℝ) * R := by positivity
    refine ⟨C, Real.rpow_pos_of_pos h_base_pos r, fun n hn ↦ ?_⟩
    rw [hmax_eq]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    set m : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    have h_nroot_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
      Real.one_le_rpow hn_ge_one (by positivity)
    have hm_ge_one : 1 ≤ m := Nat.le_floor (by simpa using h_nroot_ge_one)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm_le_root : (m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
      Nat.floor_le (by positivity)
    have hm_pow_le : m ^ d ≤ n := by
      have h1 : ((m : ℝ) ^ d) ≤ ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_root d
      have h2 : ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hd_pos.ne',
          Real.rpow_one]
      have h3 : ((m ^ d : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [Nat.cast_pow]
        exact h1.trans_eq h2
      exact Nat.cast_le.mp h3
    have h_root_le_2m : (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ 2 * (m : ℝ) := by
      have hlt : (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_one
      linarith
    have h_inv_m_le : (1 : ℝ) / (m : ℝ) ≤ 2 * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
      have h_neg : (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) = ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ := by
        rw [neg_div, Real.rpow_neg hn_pos.le]
      rw [h_neg, ← div_eq_mul_inv, div_le_div_iff₀ hm_pos (Real.rpow_pos_of_pos hn_pos _)]
      simpa [mul_comm] using h_root_le_2m
    let c : (Fin d → Fin m) → E := fun k ↦
      b.repr.symm (WithLp.toLp 2 fun i : Fin d ↦ -R + (2 * (k i : ℝ) + 1) * R / (m : ℝ))
    let A : Finset E := Finset.univ.image c
    have hA_ne : A.Nonempty := by
      have hk0 : Nonempty (Fin d → Fin m) := ⟨fun _ ↦ ⟨0, hm_ge_one⟩⟩
      exact Finset.univ_nonempty.image c
    have hA_card : A.card ≤ n := by
      calc
        A.card ≤ (Finset.univ : Finset (Fin d → Fin m)).card := Finset.card_image_le
        _ = Fintype.card (Fin d → Fin m) := Finset.card_univ
        _ = m ^ d := by simp
        _ ≤ n := hm_pow_le
    have h_pt_bound : ∀ x ∈ K,
        Metric.infDist x (A : Set E) ≤ Real.sqrt (d : ℝ) * R / (m : ℝ) := by
      intro x hx
      let t : Fin d → ℝ := fun i ↦ (b.repr x i + R) * (m : ℝ) / (2 * R)
      let k : Fin d → Fin m := fun i ↦
        ⟨min (m - 1) (Nat.floor (t i)), lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hm_ge_one
          zero_lt_one)⟩
      have hcoord : ∀ i : Fin d, |b.repr x i - b.repr (c k) i| ≤ R / (m : ℝ) := by
        intro i
        have hx_abs := abs_le.mp (hK_coord x hx i)
        have ht0 : 0 ≤ t i := by
          dsimp [t]
          exact div_nonneg (mul_nonneg (by linarith) hm_pos.le) (by positivity)
        have htm : t i ≤ (m : ℝ) := by
          dsimp [t]
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have hk_le_t : (k i : ℝ) ≤ t i := by
          have h1 : (k i : ℕ) ≤ Nat.floor (t i) := min_le_right _ _
          exact (Nat.cast_le.mpr h1).trans (Nat.floor_le ht0)
        have ht_le_k1 : t i ≤ (k i : ℝ) + 1 := by
          by_cases hfl : Nat.floor (t i) ≤ m - 1
          · have hk_eq : (k i : ℕ) = Nat.floor (t i) := min_eq_right hfl
            have hlt : t i < (Nat.floor (t i) : ℝ) + 1 := Nat.lt_floor_add_one (t i)
            rw [hk_eq]
            exact hlt.le
          · have hk_eq : (k i : ℕ) = m - 1 := min_eq_left (Nat.le_of_not_ge hfl)
            rw [hk_eq, Nat.cast_sub hm_ge_one, Nat.cast_one, sub_add_cancel]
            exact htm
        have hck_i : b.repr (c k) i = -R + (2 * (k i : ℝ) + 1) * R / (m : ℝ) := by
          simp [c]
        have hdiff : b.repr x i - b.repr (c k) i = (2 * (t i - (k i : ℝ)) - 1) * (R / (m : ℝ)) := by
          rw [hck_i]
          dsimp [t]
          field_simp [hR_pos.ne', hm_pos.ne']
          ring
        rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg hR_pos.le hm_pos.le)]
        have habs_le : |2 * (t i - (k i : ℝ)) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        calc
          |2 * (t i - (k i : ℝ)) - 1| * (R / (m : ℝ))
            ≤ 1 * (R / (m : ℝ)) :=
              mul_le_mul_of_nonneg_right habs_le (div_nonneg hR_pos.le hm_pos.le)
          _ = R / (m : ℝ) := one_mul _
      have hdist_ck : dist x (c k) ≤ Real.sqrt (d : ℝ) * R / (m : ℝ) := by
        have hsq : dist x (c k) ^ 2 ≤ (Real.sqrt (d : ℝ) * R / (m : ℝ)) ^ 2 := by
          have hnorm_eq : dist x (c k) = ‖b.repr x - b.repr (c k)‖ := by
            rw [dist_eq_norm, ← b.repr.norm_map, map_sub]
          rw [hnorm_eq, EuclideanSpace.norm_eq,
            Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
          calc
            ∑ i : Fin d, ‖(b.repr x - b.repr (c k)) i‖ ^ 2
              = ∑ i : Fin d, |b.repr x i - b.repr (c k) i| ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp [Real.norm_eq_abs]
            _ ≤ ∑ _i : Fin d, (R / (m : ℝ)) ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
            _ = (d : ℝ) * (R / (m : ℝ)) ^ 2 := by simp
            _ = (Real.sqrt (d : ℝ) * R / (m : ℝ)) ^ 2 := by
                rw [mul_div_assoc, mul_pow, Real.sq_sqrt hd_pos.le]
        have h_rhs_nonneg : 0 ≤ Real.sqrt (d : ℝ) * R / (m : ℝ) := by positivity
        nlinarith [sq_nonneg (dist x (c k) - Real.sqrt (d : ℝ) * R / (m : ℝ)),
          dist_nonneg (x := x) (y := c k)]
      have hck_mem : c k ∈ (A : Set E) := Finset.mem_coe.mpr (Finset.mem_image_of_mem c
        (Finset.mem_univ k))
      exact (Metric.infDist_le_dist_of_mem hck_mem).trans hdist_ck
    set M : ℝ := C * (n : ℝ) ^ (-r / (d : ℝ))
    have h_rpow_bound : ∀ x ∈ K, (Metric.infDist x (A : Set E)) ^ r ≤ M := by
      intro x hx
      have h_dist_le : Metric.infDist x (A : Set E) ≤
          (2 * Real.sqrt (d : ℝ) * R) * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
        calc
          Metric.infDist x (A : Set E)
            ≤ Real.sqrt (d : ℝ) * R / (m : ℝ) := h_pt_bound x hx
          _ = (Real.sqrt (d : ℝ) * R) * ((1 : ℝ) / (m : ℝ)) := by ring
          _ ≤ (Real.sqrt (d : ℝ) * R) * (2 * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) :=
              mul_le_mul_of_nonneg_left h_inv_m_le (by positivity)
          _ = (2 * Real.sqrt (d : ℝ) * R) * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by ring
      calc
        (Metric.infDist x (A : Set E)) ^ r
          ≤ ((2 * Real.sqrt (d : ℝ) * R) * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) ^ r :=
            Real.rpow_le_rpow Metric.infDist_nonneg h_dist_le hr.le
        _ = (2 * Real.sqrt (d : ℝ) * R) ^ r * ((n : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) ^ r :=
            Real.mul_rpow h_base_pos.le (Real.rpow_nonneg hn_pos.le _)
        _ = C * (n : ℝ) ^ (-r / (d : ℝ)) := by
            rw [← Real.rpow_mul hn_pos.le]
            congr 2
            ring
    have h_ae_mem : ∀ᵐ x ∂μ, x ∈ K := ae_iff.mpr hμK
    have h_ae_le : ∀ᵐ x ∂μ, (Metric.infDist x (A : Set E)) ^ r ≤ M :=
      h_ae_mem.mono h_rpow_bound
    have h_cont : Continuous (fun x : E ↦ (Metric.infDist x (A : Set E)) ^ r) :=
      (Metric.continuous_infDist_pt (A : Set E)).rpow_const fun _ ↦ Or.inr hr.le
    have h_int : Integrable (fun x : E ↦ (Metric.infDist x (A : Set E)) ^ r) μ := by
      refine Integrable.of_bound h_cont.aestronglyMeasurable M ?_
      filter_upwards [h_ae_le] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg Metric.infDist_nonneg r)]
      exact hx
    have h_dist_le : quantizationDistortion μ r (A : Set E) ≤ M := by
      rw [quantizationDistortion_def]
      calc
        ∫ x, (Metric.infDist x (A : Set E)) ^ r ∂μ
          ≤ ∫ _x, M ∂μ := integral_mono_ae h_int (integrable_const M) h_ae_le
        _ = M := by simp
    exact (quantizationError_le_of_finset μ r hA_ne hA_card).trans h_dist_le

end Papers.arxiv_2503_11105
