module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Dallas, "Anderson Acceleration For
   Perturbed Newton Methods", arXiv:2508.12513, https://arxiv.org/abs/2508.12513, DOI:
   https://doi.org/10.3934/acse.2025024. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12513.TwoRegularPNM

/-!
# Step Bounds and Parameter Calibration for 2-Regular Safeguarded AApNM

Provides the internal geometric projection lemmas, parameter-selection calibration, pointwise
starlike-sector estimates, unaccelerated initial step, and depth-1 safeguarded algebraic setup
used in `Papers/arxiv_2508_12513/LinearConvergence.lean` to prove `Theorem \ref{thm:main}` of
Matt Dallas, *Anderson Acceleration For Perturbed Newton Methods* (`arXiv:2508.12513`).

## Main declarations

- `nullSpace_proj_eq_inner_smul`, `seven_eighths_norm_lt_inner_starProjection`,
  `mem_starlikeDomain_of_inner_pos_of_range_lt`: 1D null-space projection geometry on
  `starlikeDomain`.
- `linearConvergence_params`, `linearConv_pointwise_bounds`, `linearConv_step0`,
  `linearConv_step_aa_setup`: explicit radius/cone parameter selection and per-step decomposition
  bounds for `theorem_main_linear_convergence_within`.

## Source correspondence

- Section 4.1 (`Theorem \ref{thm:main}`, lines 276–284) and `[DaPo23, Theorem 6.1]`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_12513

open FixedPoint
open scoped InnerProductSpace

section LinearStepEstimates

variable {n : ℕ}

/-- On a 1D subspace `N` spanned by a unit vector `vStar`, the orthogonal projection onto `N`
equals `⟪vStar, N.starProjection u⟫ • vStar`. -/
theorem nullSpace_proj_eq_inner_smul
    {N : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hfin : Module.finrank ℝ N = 1) {vStar : EuclideanSpace ℝ (Fin n)}
    (hv : vStar ∈ N) (hv1 : ‖vStar‖ = 1) (u : EuclideanSpace ℝ (Fin n)) :
    N.starProjection u = ⟪vStar, N.starProjection u⟫_ℝ • vStar ∧
    ‖N.starProjection u‖ = |⟪vStar, N.starProjection u⟫_ℝ| := by
  have hv_ne : (⟨vStar, hv⟩ : N) ≠ 0 := by
    intro h0; simp [Subtype.ext_iff] at h0; simp [h0] at hv1
  have hspan : Submodule.span ℝ ({(⟨vStar, hv⟩ : N)} : Set N) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv_ne, hfin])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ Submodule.mem_top : ⟨N.starProjection u, N.starProjection_apply_mem u⟩ ∈ _)
  have hcu : c • vStar = N.starProjection u := congrArg Subtype.val hc
  have hc_eq : ⟪vStar, N.starProjection u⟫_ℝ = c := by
    rw [← hcu, real_inner_smul_right, real_inner_self_eq_norm_sq, hv1]; ring
  have hproj_eq : N.starProjection u = ⟪vStar, N.starProjection u⟫_ℝ • vStar := by
    rw [hc_eq, hcu]
  refine ⟨hproj_eq, ?_⟩
  conv_lhs => rw [hproj_eq]
  rw [norm_smul, Real.norm_eq_abs, hv1, mul_one]

/-- Inside `starlikeDomain xStar vStar ε δ` with `δ ≤ 1 / 8`, the null-space inner product
`⟪vStar, N.starProjection (x - xStar)⟫` exceeds `(7 / 8) * ‖x - xStar‖`. -/
theorem seven_eighths_norm_lt_inner_starProjection
    {N : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {xStar vStar x : EuclideanSpace ℝ (Fin n)} {ε δ : ℝ}
    (hv : vStar ∈ N) (hv1 : ‖vStar‖ = 1) (hδ : δ ≤ 1 / 8)
    (hx : x ∈ starlikeDomain xStar vStar ε δ) :
    (7 / 8 : ℝ) * ‖x - xStar‖ < ⟪vStar, N.starProjection (x - xStar)⟫_ℝ := by
  set e := x - xStar
  have hsec : ‖e - ‖e‖ • vStar‖ < δ * ‖e‖ :=
    TwoRegularity.norm_sub_norm_smul_lt_of_mem_starlikeSector hx
  have hPNv : N.starProjection vStar = vStar := Submodule.starProjection_eq_self_iff.mpr hv
  have hproj_diff : N.starProjection (e - ‖e‖ • vStar) = N.starProjection e - ‖e‖ • vStar := by
    rw [map_sub, map_smul, hPNv]
  have hnorm_diff : ‖N.starProjection e - ‖e‖ • vStar‖ < δ * ‖e‖ := by
    rw [← hproj_diff]
    exact (N.norm_starProjection_apply_le _).trans_lt hsec
  have hinner_diff : |⟪vStar, N.starProjection e⟫_ℝ - ‖e‖| < δ * ‖e‖ := by
    have heq : ⟪vStar, N.starProjection e⟫_ℝ - ‖e‖ =
        ⟪vStar, N.starProjection e - ‖e‖ • vStar⟫_ℝ := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv1]; ring
    rw [heq]
    calc |⟪vStar, N.starProjection e - ‖e‖ • vStar⟫_ℝ|
        ≤ ‖vStar‖ * ‖N.starProjection e - ‖e‖ • vStar‖ := abs_real_inner_le_norm _ _
      _ = ‖N.starProjection e - ‖e‖ • vStar‖ := by rw [hv1, one_mul]
      _ < δ * ‖e‖ := hnorm_diff
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx.1)
  have h1 : (1 - δ) * ‖e‖ < ⟪vStar, N.starProjection e⟫_ℝ := by
    linarith [(abs_lt.mp hinner_diff).1]
  have h2 : (7 / 8 : ℝ) * ‖e‖ ≤ (1 - δ) * ‖e‖ := by nlinarith
  linarith

/-- Criterion for membership in `starlikeDomain xStar vStar ε δ` via positive null-space inner
product and small range projection `‖R.starProjection e'‖ < (δ / 2) * ‖N.starProjection e'‖`. -/
theorem mem_starlikeDomain_of_inner_pos_of_range_lt
    {R N : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hPR_add_PN : R.starProjection + N.starProjection =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    {xStar vStar x' : EuclideanSpace ℝ (Fin n)} {ε δ : ℝ}
    (hfin : Module.finrank ℝ N = 1) (hv : vStar ∈ N) (hv1 : ‖vStar‖ = 1)
    (hε : ‖x' - xStar‖ < ε)
    (hpos : 0 < ⟪vStar, N.starProjection (x' - xStar)⟫_ℝ)
    (hRlt : ‖R.starProjection (x' - xStar)‖ < (δ / 2) * ‖N.starProjection (x' - xStar)‖) :
    x' ∈ starlikeDomain xStar vStar ε δ := by
  set e' := x' - xStar
  obtain ⟨hPN_eq, hPN_norm⟩ := nullSpace_proj_eq_inner_smul hfin hv hv1 e'
  have hPN_norm_eq : ‖N.starProjection e'‖ = ⟪vStar, N.starProjection e'⟫_ℝ := by
    rw [hPN_norm, abs_of_pos hpos]
  have hPN_smul : N.starProjection e' = ‖N.starProjection e'‖ • vStar := by
    rw [hPN_norm_eq]; exact hPN_eq
  have hsplit : R.starProjection e' + N.starProjection e' = e' := by
    have h := DFunLike.congr_fun hPR_add_PN e'
    simpa only [add_apply, ContinuousLinearMap.id_apply] using h
  have he_sub_PN : e' - N.starProjection e' = R.starProjection e' :=
    sub_eq_of_eq_add hsplit.symm
  have he_ne : e' ≠ 0 := by
    intro h0; simp [h0] at hpos
  have he_pos : 0 < ‖e'‖ := norm_pos_iff.mpr he_ne
  have habs_norm : |‖N.starProjection e'‖ - ‖e'‖| ≤ ‖R.starProjection e'‖ := by
    rw [← he_sub_PN, ← norm_neg (e' - N.starProjection e'), neg_sub]
    exact abs_norm_sub_norm_le _ _
  have hcone_num : ‖e' - ‖e'‖ • vStar‖ < δ * ‖e'‖ := by
    have hdecomp : e' - ‖e'‖ • vStar =
        (e' - N.starProjection e') + (‖N.starProjection e'‖ - ‖e'‖) • vStar := by
      rw [sub_smul, ← hPN_smul]; abel
    have htri : ‖e' - ‖e'‖ • vStar‖ ≤ ‖R.starProjection e'‖ + |‖N.starProjection e'‖ - ‖e'‖| := by
      rw [hdecomp]
      calc ‖(e' - N.starProjection e') + (‖N.starProjection e'‖ - ‖e'‖) • vStar‖
          ≤ ‖e' - N.starProjection e'‖ + ‖(‖N.starProjection e'‖ - ‖e'‖) • vStar‖ := norm_add_le _ _
        _ = ‖R.starProjection e'‖ + |‖N.starProjection e'‖ - ‖e'‖| := by
            rw [he_sub_PN, norm_smul, Real.norm_eq_abs, hv1, mul_one]
    have hPN_le : ‖N.starProjection e'‖ ≤ ‖e'‖ := N.norm_starProjection_apply_le e'
    have hδ_pos : 0 < δ := by
      have : 0 < (δ / 2) * ‖N.starProjection e'‖ := (norm_nonneg _).trans_lt hRlt
      have hPN_pos : 0 < ‖N.starProjection e'‖ := by linarith
      nlinarith
    have h2R : 2 * ‖R.starProjection e'‖ < δ * ‖N.starProjection e'‖ := by linarith
    calc ‖e' - ‖e'‖ • vStar‖ ≤ ‖R.starProjection e'‖ + |‖N.starProjection e'‖ - ‖e'‖| := htri
      _ ≤ 2 * ‖R.starProjection e'‖ := by linarith
      _ < δ * ‖N.starProjection e'‖ := h2R
      _ ≤ δ * ‖e'‖ := mul_le_mul_of_nonneg_left hPN_le hδ_pos.le
  rw [mem_starlikeDomain_iff]
  refine ⟨sub_ne_zero.mp he_ne, hε, ?_⟩
  have hunit : ‖e'‖⁻¹ • e' - vStar = ‖e'‖⁻¹ • (e' - ‖e'‖ • vStar) := by
    conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ he_pos.ne', one_smul]
  rw [hunit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he_pos)]
  calc ‖e'‖⁻¹ * ‖e' - ‖e'‖ • vStar‖ < ‖e'‖⁻¹ * (δ * ‖e'‖) :=
        mul_lt_mul_of_pos_left hcone_num (inv_pos.mpr he_pos)
    _ = δ := by field_simp [he_pos.ne']

/-- Parameter calibration selecting `(ε, δ)` inside `(ε₀, δ₀)` and derived constants
`M_B, M_w, r', c_cone, C', C, D_norm, D_gain` for `theorem_main_linear_convergence_within`. -/
theorem linearConvergence_params
    {ε₀ δ₀ K_B K_C r : ℝ} (hε₀ : 0 < ε₀) (hδ₀ : 0 < δ₀) (hKB : 0 < K_B) (hKC : 0 < K_C)
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ ε > 0, ∃ δ > 0, ∃ M_B M_w r' c_cone C' C D_norm D_gain : ℝ,
      M_B = 2 * K_B ∧
      M_w = 2 * (K_B + K_C + 1) ∧
      c_cone = (1 - r') / 4 ∧
      C' = (1 / (1 - r) + 9 / (4 * (1 - r))) * K_C ∧
      C = ((1 + r) / (1 - r)) * K_C ∧
      D_norm = (1 / (1 - r) + r' / (1 - r')) * M_B ∧
      D_gain = ((1 + r) / (1 - r)) * (M_w + (2 / (1 - r) + 6 * r / (1 - r)) * M_B) ∧
      r' < 1 ∧ r < r' ∧ 0 < c_cone ∧ 0 < C' ∧ 0 < C ∧
      δ ≤ 1 / 8 ∧ δ ≤ 1 / 4 ∧ ε ≤ ε₀ ∧ δ ≤ δ₀ ∧
      M_w * (δ + ε) ≤ 1 / 16 ∧
      D_norm * (δ + ε) ≤ c_cone ∧
      D_gain * (δ + ε) ≤ 1 / 16 ∧
      r * ((1 / 2 + M_w * (δ + ε)) / (1 / 2 - M_w * (δ + ε))) ≤ r' ∧
      4 * C' * ε < (δ / 2) * c_cone ∧
      K_C * ε < (δ / 2) * ((7 / 16 : ℝ) * (7 / 8 : ℝ)) := by
  let M_B := 2 * K_B
  let M_w := 2 * (K_B + K_C + 1)
  let r' := (1 + r) / 2
  let c_cone := (1 - r') / 4
  let C' := (1 / (1 - r) + 9 / (4 * (1 - r))) * K_C
  let C := ((1 + r) / (1 - r)) * K_C
  let D_norm := (1 / (1 - r) + r' / (1 - r')) * M_B
  let D_gain := ((1 + r) / (1 - r)) * (M_w + (2 / (1 - r) + 6 * r / (1 - r)) * M_B)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hr'_lt : r' < 1 := by dsimp only [r']; linarith
  have hr'_gt : r < r' := by dsimp only [r']; linarith
  have h1mr' : 0 < 1 - r' := sub_pos.mpr hr'_lt
  have hc_cone : 0 < c_cone := by dsimp only [c_cone]; linarith
  have hC'_pos : 0 < C' := by dsimp only [C']; positivity
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hM_w : 0 < M_w := by dsimp only [M_w]; positivity
  have hD_norm : 0 ≤ D_norm := by dsimp only [D_norm]; positivity
  have hD_gain : 0 ≤ D_gain := by dsimp only [D_gain]; positivity
  let D_tot := max (max (16 * M_w) (D_norm / c_cone)) (max (16 * D_gain) 1)
  have hD_tot : 0 < D_tot := by positivity
  let b_r := (r' - r) / (8 * (r + 1) * M_w + 1)
  have hb_r : 0 < b_r := by positivity
  let δ := min δ₀ (min (1 / 8 : ℝ) (min b_r (1 / (2 * D_tot))))
  have hδ : 0 < δ := by positivity
  have hδ_le_eighth : δ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_quarter : δ ≤ 1 / 4 := hδ_le_eighth.trans (by norm_num)
  let ε := min ε₀ (min ((δ * c_cone) / (16 * C' + 1))
    (min ((δ * (1 / 4 : ℝ)) / (4 * K_C + 1)) (min b_r (1 / (2 * D_tot)))))
  have hε : 0 < ε := by positivity
  have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_D : δ ≤ 1 / (2 * D_tot) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_D : ε ≤ 1 / (2 * D_tot) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hδε_D : D_tot * (δ + ε) ≤ 1 := by
    have h1 : δ + ε ≤ 1 / D_tot := by
      have h2 : 1 / (2 * D_tot) + 1 / (2 * D_tot) = 1 / D_tot := by
        field_simp [hD_tot.ne']; ring
      linarith
    calc D_tot * (δ + ε) ≤ D_tot * (1 / D_tot) := mul_le_mul_of_nonneg_left h1 hD_tot.le
      _ = 1 := mul_one_div_cancel hD_tot.ne'
  have hMw_δε : M_w * (δ + ε) ≤ 1 / 16 := by
    have h1 : 16 * M_w ≤ D_tot := (le_max_left _ _).trans (le_max_left _ _)
    have h2 : (16 * M_w) * (δ + ε) ≤ D_tot * (δ + ε) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have hDnorm_δε : D_norm * (δ + ε) ≤ c_cone := by
    have h1 : D_norm / c_cone ≤ D_tot := (le_max_right _ _).trans (le_max_left _ _)
    have h2 : (D_norm / c_cone) * (δ + ε) ≤ D_tot * (δ + ε) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (D_norm / c_cone) * (δ + ε) ≤ 1 := h2.trans hδε_D
    calc D_norm * (δ + ε) = ((D_norm / c_cone) * (δ + ε)) * c_cone := by
          field_simp [hc_cone.ne']
      _ ≤ 1 * c_cone := mul_le_mul_of_nonneg_right h3 hc_cone.le
      _ = c_cone := one_mul _
  have hDgain_δε : D_gain * (δ + ε) ≤ 1 / 16 := by
    have h1 : 16 * D_gain ≤ D_tot := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : (16 * D_gain) * (δ + ε) ≤ D_tot * (δ + ε) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have hMw_ratio : r * ((1 / 2 + M_w * (δ + ε)) / (1 / 2 - M_w * (δ + ε))) ≤ r' := by
    have hδ_r : δ ≤ b_r :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hε_r : ε ≤ b_r :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    have hden_b : 0 < 8 * (r + 1) * M_w + 1 := by positivity
    have hb_mul : b_r * (8 * (r + 1) * M_w + 1) = r' - r := div_mul_cancel₀ _ hden_b.ne'
    have hsum_mul : (δ + ε) * (8 * (r + 1) * M_w + 1) ≤ 2 * (r' - r) := by
      have : (δ + ε) * (8 * (r + 1) * M_w + 1) ≤ (b_r + b_r) * (8 * (r + 1) * M_w + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hden_b.le
      linarith
    have h1 : 2 * ((δ + ε) * (2 * (r + r') * M_w)) ≤ 2 * (r' - r) := by
      have h2 : 2 * (2 * (r + r') * M_w) ≤ 8 * (r + 1) * M_w + 1 := by
        have hrr' : 2 * (r + r') ≤ 4 * (r + 1) := by dsimp only [r']; linarith
        have hm := mul_le_mul_of_nonneg_right hrr' hM_w.le
        linarith
      calc 2 * ((δ + ε) * (2 * (r + r') * M_w))
          = (δ + ε) * (2 * (2 * (r + r') * M_w)) := by ring
        _ ≤ (δ + ε) * (8 * (r + 1) * M_w + 1) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ 2 * (r' - r) := hsum_mul
    have hden : 0 < 1 / 2 - M_w * (δ + ε) := by linarith
    rw [mul_div_assoc', div_le_iff₀ hden]
    have h1' : 2 * (r * (M_w * (δ + ε)) + r' * (M_w * (δ + ε))) ≤ r' - r := by
      linarith [h1, show (δ + ε) * (2 * (r + r') * M_w) =
        2 * (r * (M_w * (δ + ε)) + r' * (M_w * (δ + ε))) by ring]
    linarith [h1']
  have hC'_ε : 4 * C' * ε < (δ / 2) * c_cone := by
    have h1 : ε ≤ (δ * c_cone) / (16 * C' + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have hden : 0 < 16 * C' + 1 := by positivity
    have h2 : ε * (16 * C' + 1) ≤ δ * c_cone := (le_div_iff₀ hden).mp h1
    have h3 : 4 * C' * ε < (1 / 4 : ℝ) * (δ * c_cone) := by linarith [hε]
    have h4 : 0 < δ * c_cone := mul_pos hδ hc_cone
    linarith
  have hKC_ε : K_C * ε < (δ / 2) * ((7 / 16 : ℝ) * (7 / 8 : ℝ)) := by
    have h1 : ε ≤ (δ * (1 / 4 : ℝ)) / (4 * K_C + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hden : 0 < 4 * K_C + 1 := by positivity
    have h2 : ε * (4 * K_C + 1) ≤ δ * (1 / 4 : ℝ) := (le_div_iff₀ hden).mp h1
    linarith [hε, hδ]
  exact ⟨ε, hε, δ, hδ, M_B, M_w, r', c_cone, C', C, D_norm, D_gain,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hr'_lt, hr'_gt, hc_cone, hC'_pos, hC_pos,
    hδ_le_eighth, hδ_le_quarter, hε_le_ε₀, hδ_le_δ₀,
    hMw_δε, hDnorm_δε, hDgain_δε, hMw_ratio, hC'_ε, hKC_ε⟩

/-- Pointwise pNM residual and decomposition estimates on `starlikeDomain xStar vStar ε δ`. -/
theorem linearConv_pointwise_bounds
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar vStar : EuclideanSpace ℝ (Fin n)}
    {Ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hassump : PaperTwoRegularAssumptions f xStar vStar Ω ω)
    (hRN' : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ)
    {ε₀ δ₀ K_B K_C ε δ M_B M_w : ℝ}
    (hε_le : ε ≤ ε₀) (hδ_le : δ ≤ δ₀) (hδ_le_eighth : δ ≤ 1 / 8)
    (hMB_def : M_B = 2 * K_B) (hMw_def : M_w = 2 * (K_B + K_C + 1))
    (hMw_δε : M_w * (δ + ε) ≤ 1 / 16) (hKB : 0 < K_B) (hKC : 0 < K_C)
    (hDecomp : ∀ x ∈ starlikeDomain xStar vStar ε₀ δ₀,
      let ex := errorVec xStar x
      let wx := pnmUpdateStep f (Ω x) (ω x) x
      let R := rangeSpace f xStar
      let N := nullSpace f xStar
      let B := N.starProjection (x + wx - xStar) - (1 / 2 : ℝ) • N.starProjection ex
      let C := R.starProjection (x + wx - xStar)
      (fderiv ℝ f x + Ω x).IsInvertible ∧
      R.starProjection B = 0 ∧
      N.starProjection C = 0 ∧
      ‖B‖ ≤ K_B * (‖R.starProjection ex‖ + ‖ex‖ ^ 2) ∧
      ‖C‖ ≤ K_C * ‖ex‖ ^ 2 ∧
      x + wx - xStar = (1 / 2 : ℝ) • N.starProjection ex + B + C ∧
      wx = -(1 / 2 : ℝ) • N.starProjection ex + (B - R.starProjection ex) + C)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ starlikeDomain xStar vStar ε δ) :
    let ex := errorVec xStar x
    let wx := pnmUpdateStep f (Ω x) (ω x) x
    let R := rangeSpace f xStar
    let N := nullSpace f xStar
    let Bx := N.starProjection (x + wx - xStar) - (1 / 2 : ℝ) • N.starProjection ex
    let Cx := R.starProjection (x + wx - xStar)
    (fderiv ℝ f x + Ω x).IsInvertible ∧
    R.starProjection Bx = 0 ∧
    N.starProjection Cx = 0 ∧
    ‖Bx‖ ≤ M_B * (δ + ε) * ⟪vStar, N.starProjection ex⟫_ℝ ∧
    ‖Cx‖ ≤ K_C * ‖ex‖ ^ 2 ∧
    ex + wx = (1 / 2 : ℝ) • N.starProjection ex + Bx + Cx ∧
    wx = -(1 / 2 : ℝ) • N.starProjection ex + (Bx - R.starProjection ex) + Cx ∧
    (3 / 8 : ℝ) * ‖ex‖ ≤ ‖wx‖ ∧
    ‖wx‖ ≤ (9 / 16 : ℝ) * ‖ex‖ ∧
    (1 / 2 - M_w * (δ + ε)) * ⟪vStar, N.starProjection ex⟫_ℝ ≤ ‖wx‖ ∧
    ‖wx‖ ≤ (1 / 2 + M_w * (δ + ε)) * ⟪vStar, N.starProjection ex⟫_ℝ ∧
    ‖Bx‖ + ‖R.starProjection ex‖ + ‖Cx‖ ≤ M_w * (δ + ε) * ⟪vStar, N.starProjection ex⟫_ℝ := by
  set R := rangeSpace f xStar
  set N := nullSpace f xStar
  have hx₀' : x ∈ starlikeDomain xStar vStar ε₀ δ₀ :=
    TwoRegularity.starlikeSector_mono hε_le hδ_le hx
  obtain ⟨hinv, hPR_B, hPN_C, hB_bd, hC_bd, hexp1, hexp2⟩ := hDecomp x hx₀'
  set ex := errorVec xStar x
  set wx := pnmUpdateStep f (Ω x) (ω x) x
  set Bx := N.starProjection (x + wx - xStar) - (1 / 2 : ℝ) • N.starProjection ex
  set Cx := R.starProjection (x + wx - xStar)
  have hex_add : ex + wx = x + wx - xStar := by dsimp only [ex]; rw [errorVec_def]; abel
  have hexp1' : ex + wx = (1 / 2 : ℝ) • N.starProjection ex + Bx + Cx := by
    rw [hex_add]; exact hexp1
  have hPR_lt : ‖R.starProjection ex‖ < δ * ‖ex‖ := by
    simpa only [ex, errorVec_def, R, rangeSpace_def] using
      TwoRegularity.norm_starProjection_range_lt_of_mem_starlikeSector
        hRN' hassump.dir_mem_nullSpace hx
  have he_lt_ε : ‖ex‖ < ε := hx.2.1
  have he_sq : ‖ex‖ ^ 2 ≤ ε * ‖ex‖ := by
    rw [sq]; exact mul_le_mul_of_nonneg_right he_lt_ε.le (norm_nonneg _)
  have hinner_gt : (7 / 8 : ℝ) * ‖ex‖ < ⟪vStar, N.starProjection ex⟫_ℝ :=
    seven_eighths_norm_lt_inner_starProjection
      hassump.dir_mem_nullSpace hassump.dir_norm hδ_le_eighth hx
  have he_le_inner : ‖ex‖ ≤ 2 * ⟪vStar, N.starProjection ex⟫_ℝ := by linarith [norm_nonneg ex]
  obtain ⟨_, hPN_norm⟩ := nullSpace_proj_eq_inner_smul
    hassump.finrank_nullSpace hassump.dir_mem_nullSpace hassump.dir_norm ex
  have hPN_eq_inner : ‖N.starProjection ex‖ = ⟪vStar, N.starProjection ex⟫_ℝ := by
    rw [hPN_norm, abs_of_pos (by linarith [norm_nonneg ex])]
  have hδ_pos : 0 < δ :=
    pos_of_mul_pos_left ((norm_nonneg _).trans_lt hPR_lt) (norm_nonneg _)
  have hε_pos : 0 < ε := (norm_nonneg _).trans_lt he_lt_ε
  have hB_inner : ‖Bx‖ ≤ M_B * (δ + ε) * ⟪vStar, N.starProjection ex⟫_ℝ := by
    calc ‖Bx‖ ≤ K_B * (‖R.starProjection ex‖ + ‖ex‖ ^ 2) := hB_bd
      _ ≤ K_B * (δ * ‖ex‖ + ε * ‖ex‖) := by gcongr
      _ = K_B * (δ + ε) * ‖ex‖ := by ring
      _ ≤ K_B * (δ + ε) * (2 * ⟪vStar, N.starProjection ex⟫_ℝ) := by gcongr
      _ = M_B * (δ + ε) * ⟪vStar, N.starProjection ex⟫_ℝ := by rw [hMB_def]; ring
  have hrem_raw : ‖Bx‖ + ‖R.starProjection ex‖ + ‖Cx‖ ≤
      (K_B + K_C + 1) * (δ + ε) * ‖ex‖ := by
    have h1 : ‖Bx‖ ≤ K_B * (δ + ε) * ‖ex‖ := by
      calc ‖Bx‖ ≤ K_B * (‖R.starProjection ex‖ + ‖ex‖ ^ 2) := hB_bd
        _ ≤ K_B * (δ * ‖ex‖ + ε * ‖ex‖) := by gcongr
        _ = K_B * (δ + ε) * ‖ex‖ := by ring
    have h2 : ‖Cx‖ ≤ K_C * (δ + ε) * ‖ex‖ := by
      calc ‖Cx‖ ≤ K_C * ‖ex‖ ^ 2 := hC_bd
        _ ≤ K_C * (ε * ‖ex‖) := by gcongr
        _ ≤ K_C * ((δ + ε) * ‖ex‖) := by gcongr; linarith
        _ = K_C * (δ + ε) * ‖ex‖ := by ring
    have h3 : ‖R.starProjection ex‖ ≤ 1 * (δ + ε) * ‖ex‖ := by
      calc ‖R.starProjection ex‖ ≤ δ * ‖ex‖ := hPR_lt.le
        _ ≤ 1 * (δ + ε) * ‖ex‖ := by gcongr; linarith
    linarith
  have hrem_norm : ‖Bx‖ + ‖R.starProjection ex‖ + ‖Cx‖ ≤ M_w * (δ + ε) * ‖ex‖ := by
    have hnn : 0 ≤ (K_B + K_C + 1) * (δ + ε) * ‖ex‖ := by positivity
    calc ‖Bx‖ + ‖R.starProjection ex‖ + ‖Cx‖
        ≤ (K_B + K_C + 1) * (δ + ε) * ‖ex‖ := hrem_raw
      _ ≤ (2 * (K_B + K_C + 1)) * (δ + ε) * ‖ex‖ := by linarith
      _ = M_w * (δ + ε) * ‖ex‖ := by rw [hMw_def]
  have hrem_inner : ‖Bx‖ + ‖R.starProjection ex‖ + ‖Cx‖ ≤
      M_w * (δ + ε) * ⟪vStar, N.starProjection ex⟫_ℝ := by
    calc ‖Bx‖ + ‖R.starProjection ex‖ + ‖Cx‖
        ≤ (K_B + K_C + 1) * (δ + ε) * ‖ex‖ := hrem_raw
      _ ≤ (K_B + K_C + 1) * (δ + ε) * (2 * ⟪vStar, N.starProjection ex⟫_ℝ) := by gcongr
      _ = M_w * (δ + ε) * ⟪vStar, N.starProjection ex⟫_ℝ := by rw [hMw_def]; ring
  have hhalf_norm :
      ‖-(1 / 2 : ℝ) • N.starProjection ex‖ = (1 / 2 : ℝ) * ‖N.starProjection ex‖ := by
    calc ‖-(1 / 2 : ℝ) • N.starProjection ex‖
        = |-(1 / 2 : ℝ)| * ‖N.starProjection ex‖ := norm_smul _ _
      _ = (1 / 2 : ℝ) * ‖N.starProjection ex‖ := by norm_num
  have hw_upper_tri : ‖wx‖ ≤ (1 / 2 : ℝ) * ‖N.starProjection ex‖ +
      (‖Bx‖ + ‖R.starProjection ex‖ + ‖Cx‖) := by
    rw [hexp2]
    calc ‖-(1 / 2 : ℝ) • N.starProjection ex + (Bx - R.starProjection ex) + Cx‖
        ≤ ‖-(1 / 2 : ℝ) • N.starProjection ex + (Bx - R.starProjection ex)‖ + ‖Cx‖ :=
          norm_add_le _ _
      _ ≤ (‖-(1 / 2 : ℝ) • N.starProjection ex‖ + ‖Bx - R.starProjection ex‖) + ‖Cx‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖N.starProjection ex‖ + (‖Bx‖ + ‖R.starProjection ex‖ + ‖Cx‖) := by
          rw [hhalf_norm]; linarith [norm_sub_le Bx (R.starProjection ex)]
  have hw_lower_tri : (1 / 2 : ℝ) * ‖N.starProjection ex‖ -
      (‖Bx‖ + ‖R.starProjection ex‖ + ‖Cx‖) ≤ ‖wx‖ := by
    have h1 : ‖-(1 / 2 : ℝ) • N.starProjection ex‖ ≤ ‖wx‖ +
        ‖(Bx - R.starProjection ex) + Cx‖ := by
      have heq : -(1 / 2 : ℝ) • N.starProjection ex =
          wx - ((Bx - R.starProjection ex) + Cx) := by rw [hexp2]; abel
      rw [heq]; exact norm_sub_le _ _
    have h2 : ‖(Bx - R.starProjection ex) + Cx‖ ≤ ‖Bx‖ + ‖R.starProjection ex‖ + ‖Cx‖ := by
      calc ‖(Bx - R.starProjection ex) + Cx‖
          ≤ ‖Bx - R.starProjection ex‖ + ‖Cx‖ := norm_add_le _ _
        _ ≤ ‖Bx‖ + ‖R.starProjection ex‖ + ‖Cx‖ := by
            linarith [norm_sub_le Bx (R.starProjection ex)]
    rw [hhalf_norm] at h1; linarith
  have hPN_le : ‖N.starProjection ex‖ ≤ ‖ex‖ := N.norm_starProjection_apply_le ex
  have hrem_sixteenth : ‖Bx‖ + ‖R.starProjection ex‖ + ‖Cx‖ ≤ (1 / 16 : ℝ) * ‖ex‖ :=
    hrem_norm.trans (mul_le_mul_of_nonneg_right hMw_δε (norm_nonneg _))
  have hw_lo_ex : (3 / 8 : ℝ) * ‖ex‖ ≤ ‖wx‖ := by
    have h716 : (7 / 16 : ℝ) * ‖ex‖ ≤ (1 / 2 : ℝ) * ‖N.starProjection ex‖ := by
      rw [hPN_eq_inner]; linarith
    linarith
  have hw_hi_ex : ‖wx‖ ≤ (9 / 16 : ℝ) * ‖ex‖ := by linarith
  have hw_lo_in : (1 / 2 - M_w * (δ + ε)) * ⟪vStar, N.starProjection ex⟫_ℝ ≤ ‖wx‖ := by
    rw [hPN_eq_inner] at hw_lower_tri; linarith
  have hw_hi_in : ‖wx‖ ≤ (1 / 2 + M_w * (δ + ε)) * ⟪vStar, N.starProjection ex⟫_ℝ := by
    rw [hPN_eq_inner] at hw_upper_tri; linarith
  exact ⟨hinv, hPR_B, hPN_C, hB_inner, hC_bd, hexp1', hexp2,
    hw_lo_ex, hw_hi_ex, hw_lo_in, hw_hi_in, hrem_inner⟩

/-- Initial pure-pNM step preserves `starlikeDomain`, contracts `‖e₁‖ ≤ (5/8) ‖e₀‖`, and
contracts `‖P_N e₁‖ ≤ (9/16) ‖P_N e₀‖`. -/
theorem linearConv_step0
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar vStar : EuclideanSpace ℝ (Fin n)}
    {Ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hassump : PaperTwoRegularAssumptions f xStar vStar Ω ω)
    (hRN' : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ)
    (hPR_add_PN : (rangeSpace f xStar).starProjection + (nullSpace f xStar).starProjection =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    {K_B K_C ε δ M_B M_w : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hKB : 0 < K_B) (hKC : 0 < K_C)
    (hδ_le_eighth : δ ≤ 1 / 8)
    (hMB_def : M_B = 2 * K_B) (hMw_def : M_w = 2 * (K_B + K_C + 1))
    (hMw_δε : M_w * (δ + ε) ≤ 1 / 16)
    (hKC_ε : K_C * ε < (δ / 2) * ((7 / 16 : ℝ) * (7 / 8 : ℝ)))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ starlikeDomain xStar vStar ε δ)
    (hpt0 : let e₀ := errorVec xStar x₀
      let w₀ := pnmUpdateStep f (Ω x₀) (ω x₀) x₀
      let R := rangeSpace f xStar
      let N := nullSpace f xStar
      let B0 := N.starProjection (x₀ + w₀ - xStar) - (1 / 2 : ℝ) • N.starProjection e₀
      let C0 := R.starProjection (x₀ + w₀ - xStar)
      R.starProjection B0 = 0 ∧
      N.starProjection C0 = 0 ∧
      ‖B0‖ ≤ M_B * (δ + ε) * ⟪vStar, N.starProjection e₀⟫_ℝ ∧
      ‖C0‖ ≤ K_C * ‖e₀‖ ^ 2 ∧
      e₀ + w₀ = (1 / 2 : ℝ) • N.starProjection e₀ + B0 + C0) :
    let x₁ := x₀ + pnmUpdateStep f (Ω x₀) (ω x₀) x₀
    let e₀ := errorVec xStar x₀
    let e₁ := errorVec xStar x₁
    let N := nullSpace f xStar
    x₁ ∈ starlikeDomain xStar vStar ε δ ∧
    ‖e₁‖ ≤ (5 / 8 : ℝ) * ‖e₀‖ ∧
    ‖N.starProjection e₁‖ ≤ (9 / 16 : ℝ) * ‖N.starProjection e₀‖ := by
  set R := rangeSpace f xStar
  set N := nullSpace f xStar
  set w₀ := pnmUpdateStep f (Ω x₀) (ω x₀) x₀
  set x₁ := x₀ + w₀
  set e₀ := errorVec xStar x₀
  set e₁ := errorVec xStar x₁
  set B0 := N.starProjection (x₀ + w₀ - xStar) - (1 / 2 : ℝ) • N.starProjection e₀
  set C0 := R.starProjection (x₀ + w₀ - xStar)
  obtain ⟨hPR_B0, hPN_C0, hB0_norm, hC0, hexp0⟩ := hpt0
  have he1_eq : e₁ = (1 / 2 : ℝ) • N.starProjection e₀ + B0 + C0 := by
    have heq : e₁ = e₀ + w₀ := by dsimp only [e₁, e₀, x₁]; rw [errorVec_def, errorVec_def]; abel
    rw [heq]; exact hexp0
  have he0_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₀.1)
  have hinner0 : (7 / 8 : ℝ) * ‖e₀‖ < ⟪vStar, N.starProjection e₀⟫_ℝ :=
    seven_eighths_norm_lt_inner_starProjection
      hassump.dir_mem_nullSpace hassump.dir_norm hδ_le_eighth hx₀
  have hinner0_pos : 0 < ⟪vStar, N.starProjection e₀⟫_ℝ := by linarith [norm_nonneg e₀]
  have hMB_le_Mw : M_B ≤ M_w := by rw [hMB_def, hMw_def]; linarith
  have hMB_δε : M_B * (δ + ε) ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_right hMB_le_Mw (by positivity)).trans hMw_δε
  have hB0_ex : ‖B0‖ ≤ (1 / 16 : ℝ) * ‖e₀‖ := by
    have hPN0_le : ⟪vStar, N.starProjection e₀⟫_ℝ ≤ ‖e₀‖ := by
      calc ⟪vStar, N.starProjection e₀⟫_ℝ
          = |⟪vStar, N.starProjection e₀⟫_ℝ| := (abs_of_pos hinner0_pos).symm
        _ ≤ ‖vStar‖ * ‖N.starProjection e₀‖ := abs_real_inner_le_norm _ _
        _ = ‖N.starProjection e₀‖ := by rw [hassump.dir_norm, one_mul]
        _ ≤ ‖e₀‖ := N.norm_starProjection_apply_le _
    calc ‖B0‖ ≤ M_B * (δ + ε) * ⟪vStar, N.starProjection e₀⟫_ℝ := hB0_norm
      _ ≤ (1 / 16 : ℝ) * ‖e₀‖ :=
          mul_le_mul hMB_δε hPN0_le hinner0_pos.le (by norm_num)
  have hC0_ex : ‖C0‖ ≤ (1 / 16 : ℝ) * ‖e₀‖ := by
    have hKC_le_Mw : K_C ≤ M_w := by rw [hMw_def]; linarith
    have hKC_δε : K_C * ε ≤ 1 / 16 := by
      calc K_C * ε ≤ K_C * (δ + ε) := by gcongr; linarith
        _ ≤ M_w * (δ + ε) := by gcongr
        _ ≤ 1 / 16 := hMw_δε
    have he0_sq : ‖e₀‖ ^ 2 ≤ ε * ‖e₀‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hx₀.2.1.le (norm_nonneg _)
    calc ‖C0‖ ≤ K_C * ‖e₀‖ ^ 2 := hC0
      _ ≤ K_C * (ε * ‖e₀‖) := by gcongr
      _ = (K_C * ε) * ‖e₀‖ := by ring
      _ ≤ (1 / 16 : ℝ) * ‖e₀‖ := by gcongr
  have he1_le : ‖e₁‖ ≤ (5 / 8 : ℝ) * ‖e₀‖ := by
    rw [he1_eq]
    have hhalf : ‖(1 / 2 : ℝ) • N.starProjection e₀‖ =
        (1 / 2 : ℝ) * ‖N.starProjection e₀‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    calc ‖(1 / 2 : ℝ) • N.starProjection e₀ + B0 + C0‖
        ≤ ‖(1 / 2 : ℝ) • N.starProjection e₀ + B0‖ + ‖C0‖ := norm_add_le _ _
      _ ≤ (‖(1 / 2 : ℝ) • N.starProjection e₀‖ + ‖B0‖) + ‖C0‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ (5 / 8 : ℝ) * ‖e₀‖ := by
          rw [hhalf]; linarith [N.norm_starProjection_apply_le e₀]
  have hPN_e1 : N.starProjection e₁ = (1 / 2 : ℝ) • N.starProjection e₀ + B0 := by
    rw [he1_eq, map_add, map_add, hPN_C0, add_zero]
    have hNN : N.starProjection ((1 / 2 : ℝ) • N.starProjection e₀) =
        (1 / 2 : ℝ) • N.starProjection e₀ :=
      Submodule.starProjection_eq_self_iff.mpr (N.smul_mem _ (N.starProjection_apply_mem _))
    have hNB : N.starProjection B0 = B0 := Submodule.starProjection_eq_self_iff.mpr
      (N.sub_mem (N.starProjection_apply_mem _) (N.smul_mem _ (N.starProjection_apply_mem _)))
    rw [hNN, hNB]
  have hPR_e1 : R.starProjection e₁ = C0 := by
    rw [he1_eq, map_add, map_add, hPR_B0, add_zero]
    have hRN0 : R.starProjection ((1 / 2 : ℝ) • N.starProjection e₀) = 0 := by
      rw [map_smul]
      have hcomp := DFunLike.congr_fun
        (TwoRegularity.starProjection_splitting_of_range_eq_ker_orthogonal hRN').2.2.2.1 e₀
      have hcomp' : R.starProjection (N.starProjection e₀) = 0 := by
        simpa only [R, N, rangeSpace_def, nullSpace_def, ContinuousLinearMap.comp_apply,
          zero_apply] using hcomp
      rw [hcomp', smul_zero]
    have hRC : R.starProjection C0 = C0 :=
      Submodule.starProjection_eq_self_iff.mpr (R.starProjection_apply_mem _)
    rw [hRN0, zero_add, hRC]
  have hinner1_pos : (7 / 16 : ℝ) * ⟪vStar, N.starProjection e₀⟫_ℝ ≤
      ⟪vStar, N.starProjection e₁⟫_ℝ := by
    rw [hPN_e1, inner_add_right, real_inner_smul_right]
    have hB0_in : |⟪vStar, B0⟫_ℝ| ≤ (1 / 16 : ℝ) * ⟪vStar, N.starProjection e₀⟫_ℝ := by
      calc |⟪vStar, B0⟫_ℝ| ≤ ‖vStar‖ * ‖B0‖ := abs_real_inner_le_norm _ _
        _ = ‖B0‖ := by rw [hassump.dir_norm, one_mul]
        _ ≤ M_B * (δ + ε) * ⟪vStar, N.starProjection e₀⟫_ℝ := hB0_norm
        _ ≤ (1 / 16 : ℝ) * ⟪vStar, N.starProjection e₀⟫_ℝ := by gcongr
    linarith [(abs_le.mp hB0_in).1]
  have hinner1_strict : 0 < ⟪vStar, N.starProjection e₁⟫_ℝ := by
    have h716 : 0 < (7 / 16 : ℝ) * ⟪vStar, N.starProjection e₀⟫_ℝ := by positivity
    linarith
  obtain ⟨_, hPN1_norm⟩ := nullSpace_proj_eq_inner_smul
    hassump.finrank_nullSpace hassump.dir_mem_nullSpace hassump.dir_norm e₁
  have hPN1_eq_inner : ‖N.starProjection e₁‖ = ⟪vStar, N.starProjection e₁⟫_ℝ := by
    rw [hPN1_norm, abs_of_pos hinner1_strict]
  have hPR1_lt : ‖R.starProjection e₁‖ < (δ / 2) * ‖N.starProjection e₁‖ := by
    rw [hPR_e1, hPN1_eq_inner]
    have he0_sq : ‖e₀‖ ^ 2 ≤ ε * ‖e₀‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hx₀.2.1.le (norm_nonneg _)
    have h716 : (7 / 16 : ℝ) * ((7 / 8 : ℝ) * ‖e₀‖) ≤ ⟪vStar, N.starProjection e₁⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left hinner0.le (by norm_num : (0 : ℝ) ≤ 7 / 16)
      linarith
    calc ‖C0‖ ≤ K_C * ‖e₀‖ ^ 2 := hC0
      _ ≤ K_C * (ε * ‖e₀‖) := mul_le_mul_of_nonneg_left he0_sq hKC.le
      _ = (K_C * ε) * ‖e₀‖ := by ring
      _ < ((δ / 2) * ((7 / 16 : ℝ) * (7 / 8 : ℝ))) * ‖e₀‖ :=
          mul_lt_mul_of_pos_right hKC_ε he0_pos
      _ = (δ / 2) * ((7 / 16 : ℝ) * ((7 / 8 : ℝ) * ‖e₀‖)) := by ring
      _ ≤ (δ / 2) * ⟪vStar, N.starProjection e₁⟫_ℝ :=
          mul_le_mul_of_nonneg_left h716 (half_pos hδ).le
  have he0_lt : ‖e₀‖ < ε := by simpa only [e₀, errorVec_def] using hx₀.2.1
  have he1_lt : ‖x₁ - xStar‖ < ε :=
    (show ‖x₁ - xStar‖ ≤ (5 / 8 : ℝ) * ‖e₀‖ from he1_le).trans_lt
      (by linarith [he0_lt, norm_nonneg e₀])
  have hx1_mem : x₁ ∈ starlikeDomain xStar vStar ε δ :=
    mem_starlikeDomain_of_inner_pos_of_range_lt hPR_add_PN hassump.finrank_nullSpace
      hassump.dir_mem_nullSpace hassump.dir_norm he1_lt hinner1_strict hPR1_lt
  have hPN1_le : ‖N.starProjection e₁‖ ≤ (9 / 16 : ℝ) * ‖N.starProjection e₀‖ := by
    rw [hPN_e1]
    have hhalf : ‖(1 / 2 : ℝ) • N.starProjection e₀‖ =
        (1 / 2 : ℝ) * ‖N.starProjection e₀‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    obtain ⟨_, hPN0_norm⟩ := nullSpace_proj_eq_inner_smul
      hassump.finrank_nullSpace hassump.dir_mem_nullSpace hassump.dir_norm e₀
    have hPN0_eq : ‖N.starProjection e₀‖ = ⟪vStar, N.starProjection e₀⟫_ℝ := by
      rw [hPN0_norm, abs_of_pos hinner0_pos]
    have hB0_le : ‖B0‖ ≤ (1 / 16 : ℝ) * ‖N.starProjection e₀‖ := by
      rw [hPN0_eq]
      exact hB0_norm.trans (mul_le_mul_of_nonneg_right hMB_δε hinner0_pos.le)
    calc ‖(1 / 2 : ℝ) • N.starProjection e₀ + B0‖
        ≤ ‖(1 / 2 : ℝ) • N.starProjection e₀‖ + ‖B0‖ := norm_add_le _ _
      _ ≤ (9 / 16 : ℝ) * ‖N.starProjection e₀‖ := by rw [hhalf]; linarith
  exact ⟨hx1_mem, he1_le, hPN1_le⟩

/-- Safeguarding parameter bounds, error identities, and quadratic range projections for a single
depth-1 $\gamma$-safeguarded AA step. -/
theorem linearConv_step_aa_setup
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar vStar : EuclideanSpace ℝ (Fin n)}
    (hRN' : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ)
    (hfin : Module.finrank ℝ (nullSpace f xStar) = 1)
    (hv_mem : vStar ∈ nullSpace f xStar) (hv1 : ‖vStar‖ = 1)
    {K_C ε δ r C' C : ℝ}
    (hKC : 0 < K_C) (hr0 : 0 < r) (hr1 : r < 1)
    (hC'_def : C' = (1 / (1 - r) + 9 / (4 * (1 - r))) * K_C)
    (hC_def : C = ((1 + r) / (1 - r)) * K_C)
    (hδ_le_eighth : δ ≤ 1 / 8)
    {xPrev xCurr wPrev wCurr BPrev CPrev BCurr CCurr : EuclideanSpace ℝ (Fin n)}
    (hxPrev : xPrev ∈ starlikeDomain xStar vStar ε δ)
    (hxCurr : xCurr ∈ starlikeDomain xStar vStar ε δ)
    (he_step : ‖xCurr - xStar‖ ≤ (5 / 8 : ℝ) * ‖xPrev - xStar‖)
    (hPR_Bp : (rangeSpace f xStar).starProjection BPrev = 0)
    (hPN_Cp : (nullSpace f xStar).starProjection CPrev = 0)
    (hPR_Bc : (rangeSpace f xStar).starProjection BCurr = 0)
    (hPN_Cc : (nullSpace f xStar).starProjection CCurr = 0)
    (hBC_mem : BCurr ∈ nullSpace f xStar) (hBP_mem : BPrev ∈ nullSpace f xStar)
    (hCC_mem : CCurr ∈ rangeSpace f xStar) (hCP_mem : CPrev ∈ rangeSpace f xStar)
    (hexp_p : (xPrev - xStar) + wPrev =
      (1 / 2 : ℝ) • (nullSpace f xStar).starProjection (xPrev - xStar) + BPrev + CPrev)
    (hexp_c : (xCurr - xStar) + wCurr =
      (1 / 2 : ℝ) • (nullSpace f xStar).starProjection (xCurr - xStar) + BCurr + CCurr)
    (hCp_bd : ‖CPrev‖ ≤ K_C * ‖xPrev - xStar‖ ^ 2)
    (hCc_bd : ‖CCurr‖ ≤ K_C * ‖xCurr - xStar‖ ^ 2)
    (hw_p_lo : (3 / 8 : ℝ) * ‖xPrev - xStar‖ ≤ ‖wPrev‖)
    (hw_c_lo : (3 / 8 : ℝ) * ‖xCurr - xStar‖ ≤ ‖wCurr‖)
    (hw_c_hi : ‖wCurr‖ ≤ (9 / 16 : ℝ) * ‖xCurr - xStar‖) :
    let γ := gammaDepthOne wCurr wPrev
    let lam := adaptiveGammaSafeguarding γ wCurr wPrev r
    let α := lam * γ
    let η := ‖wCurr‖ / ‖wPrev‖
    let xNext := gammaAApNMStep r xCurr xPrev wCurr wPrev
    let thetaTilde := safeguardedStepGain r wCurr wPrev
    let R := rangeSpace f xStar
    let N := nullSpace f xStar
    0 < ‖wPrev‖ ∧ 0 < ‖wCurr‖ ∧ wCurr ≠ 0 ∧ η < 1 ∧
    |α| ≤ (min η r * η) / (1 - min η r * η) ∧
    |α| ≤ r / (1 - r) ∧ |α| ≤ (r / (1 - r)) * η ∧
    |1 - α| ≤ 1 / (1 - r) ∧
    (1 - r) / (1 + r) ≤ thetaTilde ∧ thetaTilde ≤ 1 ∧ 0 ≤ thetaTilde ∧
    ‖R.starProjection (xNext - xStar)‖ ≤ C' * ‖xCurr - xStar‖ ^ 2 ∧
    ‖R.starProjection (xNext - xStar)‖ ≤ C * max (‖xCurr - xStar‖ ^ 2) (‖xPrev - xStar‖ ^ 2) ∧
    N.starProjection (xNext - xStar) =
      (1 - α) • ((1 / 2 : ℝ) • N.starProjection (xCurr - xStar) + BCurr) +
      α • ((1 / 2 : ℝ) • N.starProjection (xPrev - xStar) + BPrev) ∧
    N.starProjection (xNext - xStar) =
      -N.starProjection (wCurr - α • (wCurr - wPrev)) +
      (2 * (1 - α)) • BCurr + (2 * α) • BPrev ∧
    ‖wCurr - α • (wCurr - wPrev)‖ = thetaTilde * ‖wCurr‖ ∧
    |α| * ‖xPrev - xStar‖ ≤ (3 * r / (2 * (1 - r))) * ‖xCurr - xStar‖ ∧
    (7 / 8 : ℝ) * ‖xPrev - xStar‖ < ⟪vStar, N.starProjection (xPrev - xStar)⟫_ℝ ∧
    (7 / 8 : ℝ) * ‖xCurr - xStar‖ < ⟪vStar, N.starProjection (xCurr - xStar)⟫_ℝ ∧
    ‖N.starProjection (xCurr - xStar)‖ = ⟪vStar, N.starProjection (xCurr - xStar)⟫_ℝ := by
  set R := rangeSpace f xStar
  set N := nullSpace f xStar
  set ePrev := xPrev - xStar
  set eCurr := xCurr - xStar
  set xNext := gammaAApNMStep r xCurr xPrev wCurr wPrev
  have hePrev_pos : 0 < ‖ePrev‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxPrev.1)
  have heCurr_pos : 0 < ‖eCurr‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxCurr.1)
  have hwp_pos : 0 < ‖wPrev‖ := by linarith
  have hwc_pos : 0 < ‖wCurr‖ := by linarith
  have hwc_ne : wCurr ≠ 0 := norm_pos_iff.mp hwc_pos
  have hwc_norm_ne : ‖wCurr‖ ≠ 0 := hwc_pos.ne'
  set η := ‖wCurr‖ / ‖wPrev‖
  have hη_pos : 0 < η := div_pos hwc_pos hwp_pos
  have hη_lt1 : η < 1 := by
    rw [div_lt_one hwp_pos]
    calc ‖wCurr‖ ≤ (9 / 16 : ℝ) * ‖eCurr‖ := hw_c_hi
      _ ≤ (9 / 16 : ℝ) * ((5 / 8 : ℝ) * ‖ePrev‖) := by gcongr
      _ < (3 / 8 : ℝ) * ‖ePrev‖ := by linarith
      _ ≤ ‖wPrev‖ := hw_p_lo
  set γ := gammaDepthOne wCurr wPrev
  set lam := adaptiveGammaSafeguarding γ wCurr wPrev r
  set α := lam * γ
  have hγ_eq : γ = andersonOneWeight (innerₗ (EuclideanSpace ℝ (Fin n))) wCurr wPrev :=
    gammaDepthOne_eq_andersonOneWeight wCurr wPrev
  have hη_form : η = formNorm (innerₗ (EuclideanSpace ℝ (Fin n))) wCurr /
      formNorm (innerₗ (EuclideanSpace ℝ (Fin n))) wPrev := by
    simp only [η, formNorm_innerₗ]
  have hlam_eq : lam = adaptiveGammaPow 2 r η γ := by
    dsimp only [lam]; rw [adaptiveGammaSafeguarding_def, adaptiveGamma_def]
  have hlam_mem : lam ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hlam_eq]; exact adaptiveGammaPow_mem_Icc (by norm_num) hr0.le hη_pos.le hη_lt1 γ
  have habs_α_eta : |α| ≤ (min η r * η) / (1 - min η r * η) := by
    have h1 := abs_adaptiveGammaPow_mul_le (p := 2) (by norm_num) hr0.le hη_pos.le hη_lt1 γ
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at h1
    simpa only [α, hlam_eq] using h1
  have hmin_le_r : min η r ≤ r := min_le_right _ _
  have hmin_le_η : min η r ≤ η := min_le_left _ _
  have hβ_nn : 0 ≤ min η r * η := mul_nonneg (le_min hη_pos.le hr0.le) hη_pos.le
  have hβ_lt_r : min η r * η < r :=
    (mul_le_mul_of_nonneg_right hmin_le_r hη_pos.le).trans_lt
      (by simpa using mul_lt_mul_of_pos_left hη_lt1 hr0)
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1mβ_pos : 0 < 1 - min η r * η := by linarith
  have habs_α_r : |α| ≤ r / (1 - r) :=
    habs_α_eta.trans (div_le_div₀ hr0.le hβ_lt_r.le h1mr_pos (sub_le_sub_left hβ_lt_r.le 1))
  have habs_α_η : |α| ≤ (r / (1 - r)) * η := by
    refine habs_α_eta.trans ?_
    have hnum : min η r * η ≤ r * η := mul_le_mul_of_nonneg_right hmin_le_r hη_pos.le
    exact (div_le_div₀ (by positivity) hnum h1mr_pos (sub_le_sub_left hβ_lt_r.le 1)).trans_eq
      (by ring)
  have habs_α_ηsq : |α| ≤ (1 / (1 - r)) * η ^ 2 := by
    refine habs_α_eta.trans ?_
    have hnum : min η r * η ≤ η ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hmin_le_η hη_pos.le
    exact (div_le_div₀ (sq_nonneg η) hnum h1mr_pos (sub_le_sub_left hβ_lt_r.le 1)).trans_eq
      (by ring)
  have habs_1mα : |1 - α| ≤ 1 / (1 - r) := by
    have h1 : |1 - α| ≤ 1 + |α| := by
      calc |1 - α| ≤ |(1 : ℝ)| + |α| := abs_sub (1 : ℝ) α
        _ = 1 + |α| := by rw [abs_one]
    have h2 : 1 + r / (1 - r) = 1 / (1 - r) := by field_simp [h1mr_pos.ne']; ring
    linarith
  have he2_eq : xNext - xStar = (1 - α) • (eCurr + wCurr) + α • (ePrev + wPrev) := by
    dsimp only [eCurr, ePrev, xNext]; rw [gammaAApNMStep_def]; module
  have hPR_N : ∀ u, R.starProjection (N.starProjection u) = 0 := fun u ↦ by
    have hcomp := DFunLike.congr_fun
      (TwoRegularity.starProjection_splitting_of_range_eq_ker_orthogonal hRN').2.2.2.1 u
    simpa only [R, N, rangeSpace_def, nullSpace_def, ContinuousLinearMap.comp_apply,
      zero_apply] using hcomp
  have hPR_step_c : R.starProjection (eCurr + wCurr) = CCurr := by
    rw [hexp_c, map_add, map_add, map_smul, hPR_N, smul_zero, zero_add, hPR_Bc, zero_add]
    exact Submodule.starProjection_eq_self_iff.mpr hCC_mem
  have hPR_step_p : R.starProjection (ePrev + wPrev) = CPrev := by
    rw [hexp_p, map_add, map_add, map_smul, hPR_N, smul_zero, zero_add, hPR_Bp, zero_add]
    exact Submodule.starProjection_eq_self_iff.mpr hCP_mem
  have hPN_step_c : N.starProjection (eCurr + wCurr) =
      (1 / 2 : ℝ) • N.starProjection eCurr + BCurr := by
    rw [hexp_c, map_add, map_add, hPN_Cc, add_zero]
    have hNN : N.starProjection ((1 / 2 : ℝ) • N.starProjection eCurr) =
        (1 / 2 : ℝ) • N.starProjection eCurr :=
      Submodule.starProjection_eq_self_iff.mpr (N.smul_mem _ (N.starProjection_apply_mem _))
    have hNB : N.starProjection BCurr = BCurr := Submodule.starProjection_eq_self_iff.mpr hBC_mem
    rw [hNN, hNB]
  have hPN_step_p : N.starProjection (ePrev + wPrev) =
      (1 / 2 : ℝ) • N.starProjection ePrev + BPrev := by
    rw [hexp_p, map_add, map_add, hPN_Cp, add_zero]
    have hNN : N.starProjection ((1 / 2 : ℝ) • N.starProjection ePrev) =
        (1 / 2 : ℝ) • N.starProjection ePrev :=
      Submodule.starProjection_eq_self_iff.mpr (N.smul_mem _ (N.starProjection_apply_mem _))
    have hNB : N.starProjection BPrev = BPrev := Submodule.starProjection_eq_self_iff.mpr hBP_mem
    rw [hNN, hNB]
  have hPR_e2 : R.starProjection (xNext - xStar) = (1 - α) • CCurr + α • CPrev := by
    rw [he2_eq, map_add, map_smul, map_smul, hPR_step_c, hPR_step_p]
  have hPN_e2 : N.starProjection (xNext - xStar) =
      (1 - α) • ((1 / 2 : ℝ) • N.starProjection eCurr + BCurr) +
      α • ((1 / 2 : ℝ) • N.starProjection ePrev + BPrev) := by
    rw [he2_eq, map_add, map_smul, map_smul, hPN_step_c, hPN_step_p]
  have hη_ex : η ≤ (3 / 2 : ℝ) * (‖eCurr‖ / ‖ePrev‖) := by
    dsimp only [η]
    calc ‖wCurr‖ / ‖wPrev‖ ≤ ((9 / 16 : ℝ) * ‖eCurr‖) / ((3 / 8 : ℝ) * ‖ePrev‖) :=
          div_le_div₀ (by positivity) hw_c_hi (by positivity) hw_p_lo
      _ = (3 / 2 : ℝ) * (‖eCurr‖ / ‖ePrev‖) := by field_simp [hePrev_pos.ne']; ring
  have hα_ek_sq : |α| * ‖ePrev‖ ^ 2 ≤ (9 / (4 * (1 - r))) * ‖eCurr‖ ^ 2 := by
    have hη2 : η ^ 2 ≤ (9 / 4 : ℝ) * (‖eCurr‖ ^ 2 / ‖ePrev‖ ^ 2) := by
      calc η ^ 2 ≤ ((3 / 2 : ℝ) * (‖eCurr‖ / ‖ePrev‖)) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_pos hη_pos, abs_of_pos (by positivity)]; exact hη_ex)
        _ = (9 / 4 : ℝ) * (‖eCurr‖ ^ 2 / ‖ePrev‖ ^ 2) := by ring
    calc |α| * ‖ePrev‖ ^ 2 ≤ ((1 / (1 - r)) * η ^ 2) * ‖ePrev‖ ^ 2 :=
          mul_le_mul_of_nonneg_right habs_α_ηsq (sq_nonneg _)
      _ ≤ ((1 / (1 - r)) * ((9 / 4 : ℝ) * (‖eCurr‖ ^ 2 / ‖ePrev‖ ^ 2))) * ‖ePrev‖ ^ 2 := by
          gcongr
      _ = (9 / (4 * (1 - r))) * ‖eCurr‖ ^ 2 := by field_simp [h1mr_pos.ne', hePrev_pos.ne']
  have hPR_e2_sharp : ‖R.starProjection (xNext - xStar)‖ ≤ C' * ‖eCurr‖ ^ 2 := by
    rw [hPR_e2]
    calc ‖(1 - α) • CCurr + α • CPrev‖ ≤ ‖(1 - α) • CCurr‖ + ‖α • CPrev‖ := norm_add_le _ _
      _ = |1 - α| * ‖CCurr‖ + |α| * ‖CPrev‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (1 / (1 - r)) * (K_C * ‖eCurr‖ ^ 2) + |α| * (K_C * ‖ePrev‖ ^ 2) := by gcongr
      _ = (1 / (1 - r)) * K_C * ‖eCurr‖ ^ 2 + K_C * (|α| * ‖ePrev‖ ^ 2) := by ring
      _ ≤ (1 / (1 - r)) * K_C * ‖eCurr‖ ^ 2 + K_C * ((9 / (4 * (1 - r))) * ‖eCurr‖ ^ 2) := by
          gcongr
      _ = C' * ‖eCurr‖ ^ 2 := by rw [hC'_def]; ring
  have hPR_e2_max : ‖R.starProjection (xNext - xStar)‖ ≤
      C * max (‖eCurr‖ ^ 2) (‖ePrev‖ ^ 2) := by
    rw [hPR_e2]
    have h1 : ‖CCurr‖ ≤ K_C * max (‖eCurr‖ ^ 2) (‖ePrev‖ ^ 2) :=
      hCc_bd.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hKC.le)
    have h2 : ‖CPrev‖ ≤ K_C * max (‖eCurr‖ ^ 2) (‖ePrev‖ ^ 2) :=
      hCp_bd.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hKC.le)
    calc ‖(1 - α) • CCurr + α • CPrev‖
        ≤ |1 - α| * ‖CCurr‖ + |α| * ‖CPrev‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (1 / (1 - r)) * (K_C * max (‖eCurr‖ ^ 2) (‖ePrev‖ ^ 2)) +
            (r / (1 - r)) * (K_C * max (‖eCurr‖ ^ 2) (‖ePrev‖ ^ 2)) := by gcongr
      _ = C * max (‖eCurr‖ ^ 2) (‖ePrev‖ ^ 2) := by
          rw [hC_def]; field_simp [h1mr_pos.ne']
  set thetaTilde := safeguardedStepGain r wCurr wPrev
  have hθ_low : (1 - r) / (1 + r) ≤ thetaTilde := by
    have h1 := div_le_safeguardedGain (isInnerProductForm_innerₗ (EuclideanSpace ℝ (Fin n)))
      (p := 2) le_rfl hr0 hr1 hwc_ne (by rw [← hη_form]; exact hη_lt1)
    simpa only [thetaTilde, safeguardedStepGain_def, adaptiveGammaSafeguarding_def,
      adaptiveGamma_def, ← hη_form, ← hγ_eq] using h1
  have hθ_hi : thetaTilde ≤ 1 :=
    safeguardedGain_le_one (isInnerProductForm_innerₗ (EuclideanSpace ℝ (Fin n)))
      wCurr wPrev hlam_mem.1 (hlam_mem.2.trans (by norm_num))
  have hθ_nn : 0 ≤ thetaTilde := (div_nonneg h1mr_pos.le (by linarith)).trans hθ_low
  have hPN_wc : N.starProjection wCurr = -(1 / 2 : ℝ) • N.starProjection eCurr + BCurr := by
    have heq := map_add N.starProjection eCurr wCurr
    rw [hPN_step_c] at heq
    have h1 : N.starProjection wCurr =
        ((1 / 2 : ℝ) • N.starProjection eCurr + BCurr) - N.starProjection eCurr :=
      eq_sub_of_add_eq' heq.symm
    rw [h1]; module
  have hPN_wp : N.starProjection wPrev = -(1 / 2 : ℝ) • N.starProjection ePrev + BPrev := by
    have heq := map_add N.starProjection ePrev wPrev
    rw [hPN_step_p] at heq
    have h1 : N.starProjection wPrev =
        ((1 / 2 : ℝ) • N.starProjection ePrev + BPrev) - N.starProjection ePrev :=
      eq_sub_of_add_eq' heq.symm
    rw [h1]; module
  have hPN_res_id : N.starProjection (xNext - xStar) =
      -N.starProjection (wCurr - α • (wCurr - wPrev)) +
      (2 * (1 - α)) • BCurr + (2 * α) • BPrev := by
    rw [hPN_e2]
    conv_rhs => rw [map_sub, map_smul, map_sub, hPN_wc, hPN_wp]
    module
  have hres_norm : ‖wCurr - α • (wCurr - wPrev)‖ = thetaTilde * ‖wCurr‖ := by
    have hdef : thetaTilde = ‖wCurr - α • (wCurr - wPrev)‖ / ‖wCurr‖ := by
      simp only [thetaTilde, safeguardedStepGain_def, safeguardedGain_def, formNorm_innerₗ,
        ← hγ_eq]
      rfl
    rw [hdef, div_mul_cancel₀ _ hwc_norm_ne]
  have hα_ek : |α| * ‖ePrev‖ ≤ (3 * r / (2 * (1 - r))) * ‖eCurr‖ := by
    calc |α| * ‖ePrev‖ ≤ ((r / (1 - r)) * η) * ‖ePrev‖ :=
          mul_le_mul_of_nonneg_right habs_α_η (norm_nonneg _)
      _ ≤ ((r / (1 - r)) * ((3 / 2 : ℝ) * (‖eCurr‖ / ‖ePrev‖))) * ‖ePrev‖ := by gcongr
      _ = (3 * r / (2 * (1 - r))) * ‖eCurr‖ := by field_simp [h1mr_pos.ne', hePrev_pos.ne']
  have hinner_k : (7 / 8 : ℝ) * ‖ePrev‖ < ⟪vStar, N.starProjection ePrev⟫_ℝ :=
    seven_eighths_norm_lt_inner_starProjection hv_mem hv1 hδ_le_eighth hxPrev
  have hinner_k1 : (7 / 8 : ℝ) * ‖eCurr‖ < ⟪vStar, N.starProjection eCurr⟫_ℝ :=
    seven_eighths_norm_lt_inner_starProjection hv_mem hv1 hδ_le_eighth hxCurr
  obtain ⟨_, hPNk1_norm⟩ := nullSpace_proj_eq_inner_smul hfin hv_mem hv1 eCurr
  have hPNk1_eq : ‖N.starProjection eCurr‖ = ⟪vStar, N.starProjection eCurr⟫_ℝ := by
    rw [hPNk1_norm, abs_of_pos (by linarith [norm_nonneg eCurr])]
  exact ⟨hwp_pos, hwc_pos, hwc_ne, hη_lt1, habs_α_eta, habs_α_r, habs_α_η, habs_1mα,
    hθ_low, hθ_hi, hθ_nn, hPR_e2_sharp, hPR_e2_max, hPN_e2, hPN_res_id, hres_norm,
    hα_ek, hinner_k, hinner_k1, hPNk1_eq⟩

end LinearStepEstimates

end Papers.arxiv_2508_12513

end
