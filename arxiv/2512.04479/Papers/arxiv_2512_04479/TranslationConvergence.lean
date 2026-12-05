module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479 (v2),
   https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.MultiTranslation

/-!
# Variation, Distance, and Shift Convergence Along Translated Equilibria

Convergence, continuity, and orthogonality-limit lemmas supporting Theorem 4.4
under standard Lean axioms: uniform first- and second-variation approximation along `BarH2 lam`
sequences `h_k → h`, continuity of the `L²(0, lam)` projection objective, broken-set strain
vanishing, and shifted integral limits against `unbrokenTranslationMode`.

## Main declarations

* `Papers.arxiv_2512_04479.brokenSet_strain_limit_zero_of_fv`.
* `Papers.arxiv_2512_04479.tendsto_firstVariation_seq_sub_zero`,
  `Papers.arxiv_2512_04479.tendsto_secondVariation_seq_sub_zero`.
* `Papers.arxiv_2512_04479.continuousOn_l2DistSq`.
* `Papers.arxiv_2512_04479.integral_mul_unbrokenTranslationMode_eq`,
  `Papers.arxiv_2512_04479.tendsto_integral_shift_val_mul_strain`.

## Source correspondence

* `1D_Dissipation.tex`:
  * Section 4.3, Theorem 4.4 (`\label{suffth}`, lines 773–805): asymptotic reduction along the
    multi-parameter translated equilibrium sequence `h_k = T(θ_k)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2512_04479

section TranslationConvergence

variable {lam : ℝ}

private local instance instIsFiniteMeasureIooTransConv : IsFiniteMeasure (volume.restrict
    ((⟨Ioo 0 lam, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-- Along a test sequence whose strains converge uniformly on `[0, lam]` to `w'` with `w' ≥ 0` on
`brokenSet hlam h` and whose first variations against an equilibrium `h` tend to `0`, `w'`
vanishes everywhere on `brokenSet hlam h`. -/
theorem brokenSet_strain_limit_zero_of_fv {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) (heq : IsEquilibrium ε W_star hlam h)
    (hnd : HasNondegenerateCracks hlam h) {u : ℕ → BarH2 lam} {w : BarH2 lam}
    (hu_test : ∀ k, u k ∈ testSubmodule hlam)
    (hu_fv_lim : Tendsto (fun k ↦ firstVariation ε W_star hlam h (u k)) atTop (𝓝 0))
    (hstr_unif : TendstoUniformlyOn (fun k ↦ invDefStrain hlam (u k)) (invDefStrain hlam w)
      atTop (Icc 0 lam))
    (hw_nonneg_B : ∀ y ∈ brokenSet hlam h, 0 ≤ invDefStrain hlam w y) :
    ∀ y ∈ brokenSet hlam h, invDefStrain hlam w y = 0 := by
  rcases (brokenSet hlam h).eq_empty_or_nonempty with hemp | hB_ne
  · intro y hy; rw [hemp] at hy; exact False.elim hy
  · have hcf : (crackFaces hlam h).Nonempty := by
      by_contra hno
      rw [Set.not_nonempty_iff_eq_empty, crackFaces_eq_brokenSet_inter_closure_goodSet] at hno
      have hdisj : Disjoint (brokenSet hlam h) (closure (goodSet hlam h)) :=
        Set.disjoint_iff_inter_eq_empty.2 hno
      have hcov : Icc 0 lam ⊆ brokenSet hlam h ∪ closure (goodSet hlam h) := fun y hy ↦ by
        by_cases hyB : y ∈ brokenSet hlam h
        · exact Or.inl hyB
        · exact Or.inr (subset_closure ((mem_goodSet_iff hlam h y).2
            ⟨hy, fun h0 ↦ hyB ((mem_brokenSet_iff hlam h y).2 ⟨hy, h0⟩)⟩))
      rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_Icc).1
          isPreconnected_Icc (brokenSet hlam h) (closure (goodSet hlam h))
          (isClosed_brokenSet hlam h) isClosed_closure hcov hdisj with hsubB | hsubG
      · exact brokenSet_ne_Icc_of_mem_admissibleSet hlam hh
          (Subset.antisymm (brokenSet_subset_Icc hlam h) hsubB)
      · obtain ⟨y_b, hy_b⟩ := hB_ne
        have hy_int : y_b ∈ brokenSet hlam h ∩ closure (goodSet hlam h) :=
          ⟨hy_b, hsubG (brokenSet_subset_Icc hlam h hy_b)⟩
        rwa [hno] at hy_int
    obtain ⟨μ, hm⟩ := (isEquilibrium_iff_exists_measureEquilibrium ε hWs hlam h).1 heq
    have hC_pos : 0 < invStress W_star 0 - duBoisReymondConst W_star hlam h μ :=
      sub_pos.2 (duBoisReymondConst_lt_invStress_zero hε hWs hlam hm hnd hcf)
    have hint_zero : Tendsto (fun k ↦ ∫ y in brokenSet hlam h, invDefStrain hlam (u k) y)
        atTop (𝓝 0) := by
      have heq_f : (fun k ↦ ∫ y in brokenSet hlam h, invDefStrain hlam (u k) y) = fun k ↦
          (invStress W_star 0 - duBoisReymondConst W_star hlam h μ)⁻¹ *
            firstVariation ε W_star hlam h (u k) := by
        ext k
        rw [firstVariation_eq_sub_duBoisReymondConst_mul_integral_brokenSet hε hWs hlam hm hnd
          (hu_test k), inv_mul_cancel_left₀ hC_pos.ne']
      rw [heq_f]
      simpa using hu_fv_lim.const_mul (invStress W_star 0 - duBoisReymondConst W_star hlam h μ)⁻¹
    have hint_w : Tendsto (fun k ↦ ∫ y in brokenSet hlam h, invDefStrain hlam (u k) y)
        atTop (𝓝 (∫ y in brokenSet hlam h, invDefStrain hlam w y)) := by
      rw [Metric.tendsto_atTop]; intro η hη
      rw [Metric.tendstoUniformlyOn_iff] at hstr_unif
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hstr_unif (η / (lam + 1)) (div_pos hη (by positivity)))
      refine ⟨N, fun k hk ↦ ?_⟩
      have hi_k : IntegrableOn (invDefStrain hlam (u k)) (brokenSet hlam h) volume :=
        (continuous_invDefStrain hlam _).continuousOn.integrableOn_Icc.mono_set
          (brokenSet_subset_Icc hlam h)
      have hi_w : IntegrableOn (invDefStrain hlam w) (brokenSet hlam h) volume :=
        (continuous_invDefStrain hlam w).continuousOn.integrableOn_Icc.mono_set
          (brokenSet_subset_Icc hlam h)
      rw [Real.dist_eq, ← MeasureTheory.integral_sub hi_k hi_w]
      have hmono : ∫ y in brokenSet hlam h, ‖invDefStrain hlam (u k) y - invDefStrain hlam w y‖ ≤
          ∫ _ in brokenSet hlam h, (η / (lam + 1)) := by
        refine setIntegral_mono_on (hi_k.sub hi_w).norm
          (integrableOn_const (hs := (isCompact_brokenSet hlam h).measure_lt_top.ne) :
            IntegrableOn (fun _ : ℝ ↦ η / (lam + 1)) (brokenSet hlam h) volume)
          (measurableSet_brokenSet hlam h) fun y hy ↦ ?_
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact (Real.dist_eq _ _ ▸ hN k hk y (brokenSet_subset_Icc hlam h hy)).le
      have hnorm : |∫ y in brokenSet hlam h, (invDefStrain hlam (u k) y - invDefStrain hlam w y)| ≤
          ∫ y in brokenSet hlam h, ‖invDefStrain hlam (u k) y - invDefStrain hlam w y‖ :=
        Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      have hvol : volume.real (brokenSet hlam h) ≤ lam := by
        simpa [Real.volume_real_Icc_of_le hlam.le] using
          MeasureTheory.measureReal_mono (μ := volume) (brokenSet_subset_Icc hlam h)
            isCompact_Icc.measure_lt_top.ne
      rw [setIntegral_const, smul_eq_mul] at hmono
      have hmul : volume.real (brokenSet hlam h) * (η / (lam + 1)) ≤ lam * (η / (lam + 1)) :=
        mul_le_mul_of_nonneg_right hvol (by positivity)
      have hlt_η : lam * (η / (lam + 1)) < η := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    have hB_int_zero : ∫ y in brokenSet hlam h, invDefStrain hlam w y = 0 :=
      tendsto_nhds_unique hint_w hint_zero
    have hw_int_zero : ∀ y ∈ interior (brokenSet hlam h), invDefStrain hlam w y = 0 := by
      intro y hy; by_contra hne
      have hpos_y : 0 < invDefStrain hlam w y :=
        lt_of_le_of_ne (hw_nonneg_B y (interior_subset hy)) (Ne.symm hne)
      obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
      have hab : y - r₀ / 2 < y + r₀ / 2 := by linarith
      have hsub : Icc (y - r₀ / 2) (y + r₀ / 2) ⊆ brokenSet hlam h := fun z hz ↦
        interior_subset (hr₀_ball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hz.1], by linarith [hz.2]⟩))
      have hint_pos : 0 < ∫ t in (y - r₀ / 2)..(y + r₀ / 2), invDefStrain hlam w t :=
        intervalIntegral.integral_pos hab (continuous_invDefStrain hlam w).continuousOn
          (fun t ht ↦ hw_nonneg_B t (hsub (Ioc_subset_Icc_self ht)))
          ⟨y, ⟨by linarith, by linarith⟩, hpos_y⟩
      have hint_mono : ∫ t in Ioc (y - r₀ / 2) (y + r₀ / 2), invDefStrain hlam w t ≤
          ∫ t in brokenSet hlam h, invDefStrain hlam w t :=
        setIntegral_mono_set
          ((continuous_invDefStrain hlam w).continuousOn.integrableOn_Icc.mono_set
            (brokenSet_subset_Icc hlam h))
          (ae_restrict_of_forall_mem (measurableSet_brokenSet hlam h) hw_nonneg_B)
          (Eventually.of_forall fun _ hx ↦ hsub (Ioc_subset_Icc_self hx))
      rw [intervalIntegral.integral_of_le hab.le] at hint_pos; linarith
    intro y hy
    exact (EqOn.closure hw_int_zero (continuous_invDefStrain hlam w) continuous_const)
      (brokenSet_subset_closure_interior hlam hnd hy)

private lemma inner_curv_eq_intervalIntegral (hlam : 0 < lam) (v w : BarH2 lam) :
    ⟪curvLp hlam v, curvLp hlam w⟫_ℝ = ∫ y in (0 : ℝ)..lam, invDefCurv v y * invDefCurv w y := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le hlam.le,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [curvLp_ae_eq_invDefCurv hlam v, curvLp_ae_eq_invDefCurv hlam w] with y hv hw
  rw [hv, hw, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]

private lemma invDefCurv_sub_ae_ts (g v : BarH2 lam) :
    invDefCurv (g - v) =ᵐ[volume.restrict (Ioo 0 lam)] fun y ↦ invDefCurv g y - invDefCurv v y := by
  have h1 := invDefCurv_smul_ae (-1 : ℝ) v
  rw [neg_one_smul] at h1
  filter_upwards [invDefCurv_add_ae g (-v), h1] with y ha hn
  rw [sub_eq_add_neg, ha, hn]; ring

/-- Uniform convergence of `firstVariation ε W_star hlam (h_k k) (w_k k)` to
`firstVariation ε W_star hlam h (w_k k)` when `h_k → h` in `BarH2 lam` and `‖w_k k‖ = 1`. -/
theorem tendsto_firstVariation_seq_sub_zero (ε : ℝ) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {h_k w_k : ℕ → BarH2 lam}
    (hhk_lim : Tendsto h_k atTop (𝓝 h)) (hwk_norm : ∀ k, ‖w_k k‖ = 1) :
    Tendsto (fun k ↦
        firstVariation ε W_star hlam (h_k k) (w_k k) - firstVariation ε W_star hlam h (w_k k))
      atTop (𝓝 0) := by
  let C_str : ℝ := ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam‖
  let M : ℝ := C_str * ‖h‖ + 1
  have hCstr_nn : 0 ≤ C_str := norm_nonneg _
  have huc : UniformContinuousOn (invStress W_star) (Icc (-M) M) :=
    (isCompact_Icc (a := -M) (b := M)).uniformContinuousOn_of_continuous
      (continuous_invStress hWs).continuousOn
  rw [Metric.tendsto_atTop]
  intro η hη
  have hη_str : 0 < η / (2 * (lam * C_str + 1)) := div_pos hη (by positivity)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ :=
    Metric.uniformContinuousOn_iff.1 huc (η / (2 * (lam * C_str + 1))) hη_str
  let δ_norm : ℝ :=
    min (1 / (C_str + 1)) (min (ρ₀ / (2 * (C_str + 1))) (η / (2 * (ε ^ 2 + 1))))
  have hδ_pos : 0 < δ_norm :=
    lt_min (div_pos zero_lt_one (by positivity))
      (lt_min (div_pos hρ₀_pos (by positivity)) (div_pos hη (by positivity)))
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hhk_lim δ_norm hδ_pos
  refine ⟨K, fun k hk ↦ ?_⟩
  have hk_dist : ‖h_k k - h‖ < δ_norm := (dist_eq_norm (h_k k) h) ▸ hK k hk
  have hk_le_1 : C_str * ‖h_k k - h‖ < 1 := by
    have h1 : ‖h_k k - h‖ < 1 / (C_str + 1) := hk_dist.trans_le (min_le_left _ _)
    calc C_str * ‖h_k k - h‖ ≤ C_str * (1 / (C_str + 1)) := by gcongr
      _ = C_str / (C_str + 1) := by ring
      _ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hk_lt_ρ : C_str * ‖h_k k - h‖ < ρ₀ := by
    have h1 : ‖h_k k - h‖ < ρ₀ / (2 * (C_str + 1)) :=
      hk_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    calc C_str * ‖h_k k - h‖ ≤ C_str * (ρ₀ / (2 * (C_str + 1))) := by gcongr
      _ = (ρ₀ / 2) * (C_str / (C_str + 1)) := by field_simp
      _ ≤ (ρ₀ / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith))
          (by positivity)
      _ < ρ₀ := by linarith
  have hk_lt_ε : ε ^ 2 * ‖h_k k - h‖ < η / 2 := by
    have h1 : ‖h_k k - h‖ < η / (2 * (ε ^ 2 + 1)) :=
      hk_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc ε ^ 2 * ‖h_k k - h‖ ≤ ε ^ 2 * (η / (2 * (ε ^ 2 + 1))) := by gcongr
      _ = (η / 2) * (ε ^ 2 / (ε ^ 2 + 1)) := by field_simp
      _ < (η / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (by linarith))
          (half_pos hη)
      _ = η / 2 := mul_one _
  have hi_k : IntervalIntegrable (fun y ↦
      ε ^ 2 * invDefCurv (h_k k) y * invDefCurv (w_k k) y +
        invStress W_star (invDefStrain hlam (h_k k) y) * invDefStrain hlam (w_k k) y)
      volume 0 lam :=
    ((intervalIntegrable_invDefCurv_mul hlam (h_k k) (w_k k)).const_mul (ε ^ 2) |>.congr
      fun _ _ ↦ by ring).add
      ((((continuous_invStress hWs).comp (continuous_invDefStrain hlam (h_k k))).mul
        (continuous_invDefStrain hlam (w_k k))).intervalIntegrable 0 lam)
  have hi_h : IntervalIntegrable (fun y ↦
      ε ^ 2 * invDefCurv h y * invDefCurv (w_k k) y +
        invStress W_star (invDefStrain hlam h y) * invDefStrain hlam (w_k k) y)
      volume 0 lam :=
    ((intervalIntegrable_invDefCurv_mul hlam h (w_k k)).const_mul (ε ^ 2) |>.congr
      fun _ _ ↦ by ring).add
      ((((continuous_invStress hWs).comp (continuous_invDefStrain hlam h)).mul
        (continuous_invDefStrain hlam (w_k k))).intervalIntegrable 0 lam)
  have hi_c : IntervalIntegrable
      (fun y ↦ ε ^ 2 * ((invDefCurv (h_k k) y - invDefCurv h y) * invDefCurv (w_k k) y))
      volume 0 lam :=
    (((intervalIntegrable_invDefCurv_mul hlam (h_k k) (w_k k)).sub
      (intervalIntegrable_invDefCurv_mul hlam h (w_k k))).const_mul (ε ^ 2)).congr
      fun _ _ ↦ by ring
  have hi_s : IntervalIntegrable (fun y ↦
      (invStress W_star (invDefStrain hlam (h_k k) y) - invStress W_star (invDefStrain hlam h y)) *
        invDefStrain hlam (w_k k) y) volume 0 lam :=
    (((((continuous_invStress hWs).comp (continuous_invDefStrain hlam (h_k k))).sub
      ((continuous_invStress hWs).comp (continuous_invDefStrain hlam h))).mul
      (continuous_invDefStrain hlam (w_k k))).intervalIntegrable 0 lam)
  have hdiff_split :
      firstVariation ε W_star hlam (h_k k) (w_k k) - firstVariation ε W_star hlam h (w_k k) =
      ε ^ 2 * ⟪curvLp hlam (h_k k - h), curvLp hlam (w_k k)⟫_ℝ +
        ∫ y in (0 : ℝ)..lam, (invStress W_star (invDefStrain hlam (h_k k) y) -
          invStress W_star (invDefStrain hlam h y)) * invDefStrain hlam (w_k k) y := by
    rw [firstVariation_def, firstVariation_def, ← intervalIntegral.integral_sub hi_k hi_h]
    have hc : ∫ y in (0 : ℝ)..lam,
        ((ε ^ 2 * invDefCurv (h_k k) y * invDefCurv (w_k k) y +
          invStress W_star (invDefStrain hlam (h_k k) y) * invDefStrain hlam (w_k k) y) -
        (ε ^ 2 * invDefCurv h y * invDefCurv (w_k k) y +
          invStress W_star (invDefStrain hlam h y) * invDefStrain hlam (w_k k) y)) =
        (∫ y in (0 : ℝ)..lam,
          ε ^ 2 * ((invDefCurv (h_k k) y - invDefCurv h y) * invDefCurv (w_k k) y)) +
        ∫ y in (0 : ℝ)..lam, (invStress W_star (invDefStrain hlam (h_k k) y) -
          invStress W_star (invDefStrain hlam h y)) * invDefStrain hlam (w_k k) y := by
      rw [← intervalIntegral.integral_add hi_c hi_s]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    rw [hc, intervalIntegral.integral_const_mul]
    congr 2
    rw [inner_curv_eq_intervalIntegral hlam (h_k k - h) (w_k k)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (invDefCurv_sub_ae_ts (h_k k) h),
      Measure.ae_ne volume lam] with y hy hne hyIoc
    rw [uIoc_of_le hlam.le] at hyIoc
    rw [hy ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩]
  have hcurv_bd : |ε ^ 2 * ⟪curvLp hlam (h_k k - h), curvLp hlam (w_k k)⟫_ℝ| < η / 2 := by
    rw [abs_mul, abs_pow, sq_abs]
    have hcs := abs_real_inner_le_norm (curvLp hlam (h_k k - h)) (curvLp hlam (w_k k))
    have hn1 := norm_curvLp_le hlam (h_k k - h)
    have hn2 := (norm_curvLp_le hlam (w_k k)).trans_eq (hwk_norm k)
    have hle : ε ^ 2 * |⟪curvLp hlam (h_k k - h), curvLp hlam (w_k k)⟫_ℝ| ≤
        ε ^ 2 * ‖h_k k - h‖ := by
      calc ε ^ 2 * |⟪curvLp hlam (h_k k - h), curvLp hlam (w_k k)⟫_ℝ|
          ≤ ε ^ 2 * (‖curvLp hlam (h_k k - h)‖ * ‖curvLp hlam (w_k k)‖) := by gcongr
        _ ≤ ε ^ 2 * (‖h_k k - h‖ * 1) := by gcongr
        _ = ε ^ 2 * ‖h_k k - h‖ := by ring
    linarith
  have hstr_bd : |∫ y in (0 : ℝ)..lam, (invStress W_star (invDefStrain hlam (h_k k) y) -
        invStress W_star (invDefStrain hlam h y)) * invDefStrain hlam (w_k k) y| < η / 2 := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := lam) (C := (η / (2 * (lam * C_str + 1))) * C_str)
      (f := fun y ↦ (invStress W_star (invDefStrain hlam (h_k k) y) -
        invStress W_star (invDefStrain hlam h y)) * invDefStrain hlam (w_k k) y) fun y _ ↦ by
      have hh_bd : |invDefStrain hlam h y| ≤ C_str * ‖h‖ :=
        Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam h y
      have hdiff_bd : |invDefStrain hlam (h_k k) y - invDefStrain hlam h y| ≤
          C_str * ‖h_k k - h‖ := by
        rw [← invDefStrain_sub]
        exact Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam (h_k k - h) y
      have hhk_bd : |invDefStrain hlam (h_k k) y| ≤ M := by
        have h1 : |invDefStrain hlam (h_k k) y| - |invDefStrain hlam h y| ≤
            |invDefStrain hlam (h_k k) y - invDefStrain hlam h y| := abs_sub_abs_le_abs_sub _ _
        dsimp [M]; linarith
      have hS_lt := hρ₀ (invDefStrain hlam (h_k k) y) (abs_le.1 hhk_bd)
        (invDefStrain hlam h y) (abs_le.1 (hh_bd.trans (by dsimp [M]; linarith)))
        (Real.dist_eq _ _ ▸ hdiff_bd.trans_lt hk_lt_ρ)
      have hw_bd : |invDefStrain hlam (w_k k) y| ≤ C_str := by
        have h1 := Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam (w_k k) y
        rwa [hwk_norm k, mul_one] at h1
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (Real.dist_eq _ _ ▸ hS_lt.le) hw_bd (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hlam] at hnorm
    have hlt : (η / (2 * (lam * C_str + 1))) * C_str * lam < η / 2 := by
      calc (η / (2 * (lam * C_str + 1))) * C_str * lam
          = (η / 2) * ((lam * C_str) / (lam * C_str + 1)) := by field_simp
        _ < (η / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (by linarith))
            (half_pos hη)
        _ = η / 2 := mul_one _
    linarith
  rw [Real.dist_eq, sub_zero, hdiff_split]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Uniform convergence of `secondVariation ε W_star hlam h (w_k k)` to
`secondVariation ε W_star hlam (h_k k) (w_k k)` when `h_k → h` in `BarH2 lam` and `‖w_k k‖ = 1`. -/
theorem tendsto_secondVariation_seq_sub_zero (ε : ℝ) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {h_k w_k : ℕ → BarH2 lam}
    (hhk_lim : Tendsto h_k atTop (𝓝 h)) (hwk_norm : ∀ k, ‖w_k k‖ = 1) :
    Tendsto (fun k ↦
        secondVariation ε W_star hlam h (w_k k) - secondVariation ε W_star hlam (h_k k) (w_k k))
      atTop (𝓝 0) := by
  let C_str : ℝ := ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam‖
  let M : ℝ := C_str * ‖h‖ + 1
  have hCstr_nn : 0 ≤ C_str := norm_nonneg _
  have huc : UniformContinuousOn (invModulus W_star) (Icc (-M) M) :=
    (isCompact_Icc (a := -M) (b := M)).uniformContinuousOn_of_continuous
      (continuous_invModulus hWs).continuousOn
  rw [Metric.tendsto_atTop]
  intro η hη
  have hη_str : 0 < η / (lam * C_str ^ 2 + 1) := div_pos hη (by positivity)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ :=
    Metric.uniformContinuousOn_iff.1 huc (η / (lam * C_str ^ 2 + 1)) hη_str
  let δ_norm : ℝ := min (1 / (C_str + 1)) (ρ₀ / (2 * (C_str + 1)))
  have hδ_pos : 0 < δ_norm :=
    lt_min (div_pos zero_lt_one (by positivity)) (div_pos hρ₀_pos (by positivity))
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hhk_lim δ_norm hδ_pos
  refine ⟨K, fun k hk ↦ ?_⟩
  have hk_dist : ‖h_k k - h‖ < δ_norm := (dist_eq_norm (h_k k) h) ▸ hK k hk
  have hk_le_1 : C_str * ‖h_k k - h‖ < 1 := by
    have h1 : ‖h_k k - h‖ < 1 / (C_str + 1) := hk_dist.trans_le (min_le_left _ _)
    calc C_str * ‖h_k k - h‖ ≤ C_str * (1 / (C_str + 1)) := by gcongr
      _ = C_str / (C_str + 1) := by ring
      _ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hk_lt_ρ : C_str * ‖h_k k - h‖ < ρ₀ := by
    have h1 : ‖h_k k - h‖ < ρ₀ / (2 * (C_str + 1)) := hk_dist.trans_le (min_le_right _ _)
    calc C_str * ‖h_k k - h‖ ≤ C_str * (ρ₀ / (2 * (C_str + 1))) := by gcongr
      _ = (ρ₀ / 2) * (C_str / (C_str + 1)) := by field_simp
      _ ≤ (ρ₀ / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith))
          (by positivity)
      _ < ρ₀ := by linarith
  have hi_h : IntervalIntegrable (fun y ↦
      ε ^ 2 * invDefCurv (w_k k) y ^ 2 +
        invModulus W_star (invDefStrain hlam h y) * invDefStrain hlam (w_k k) y ^ 2)
      volume 0 lam :=
    ((intervalIntegrable_invDefCurv_sq hlam (w_k k)).const_mul _).add
      ((((continuous_invModulus hWs).comp (continuous_invDefStrain hlam h)).mul
        ((continuous_invDefStrain hlam (w_k k)).pow 2)).intervalIntegrable 0 lam)
  have hi_k : IntervalIntegrable (fun y ↦
      ε ^ 2 * invDefCurv (w_k k) y ^ 2 +
        invModulus W_star (invDefStrain hlam (h_k k) y) * invDefStrain hlam (w_k k) y ^ 2)
      volume 0 lam :=
    ((intervalIntegrable_invDefCurv_sq hlam (w_k k)).const_mul _).add
      ((((continuous_invModulus hWs).comp (continuous_invDefStrain hlam (h_k k))).mul
        ((continuous_invDefStrain hlam (w_k k)).pow 2)).intervalIntegrable 0 lam)
  have hdiff_eq : secondVariation ε W_star hlam h (w_k k) -
      secondVariation ε W_star hlam (h_k k) (w_k k) =
      ∫ y in (0 : ℝ)..lam, (invModulus W_star (invDefStrain hlam h y) -
        invModulus W_star (invDefStrain hlam (h_k k) y)) * invDefStrain hlam (w_k k) y ^ 2 := by
    rw [secondVariation_def, secondVariation_def, ← intervalIntegral.integral_sub hi_h hi_k]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := lam) (C := (η / (lam * C_str ^ 2 + 1)) * C_str ^ 2)
    (f := fun y ↦ (invModulus W_star (invDefStrain hlam h y) -
      invModulus W_star (invDefStrain hlam (h_k k) y)) * invDefStrain hlam (w_k k) y ^ 2)
    fun y _ ↦ by
    have hh_bd : |invDefStrain hlam h y| ≤ C_str * ‖h‖ :=
      Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam h y
    have hdiff_bd : |invDefStrain hlam (h_k k) y - invDefStrain hlam h y| ≤ C_str * ‖h_k k - h‖ :=
      by rw [← invDefStrain_sub]; exact Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam (h_k k - h) y
    have hhk_bd : |invDefStrain hlam (h_k k) y| ≤ M := by
      have h1 : |invDefStrain hlam (h_k k) y| - |invDefStrain hlam h y| ≤
          |invDefStrain hlam (h_k k) y - invDefStrain hlam h y| := abs_sub_abs_le_abs_sub _ _
      dsimp [M]; linarith
    have hM_lt := hρ₀ (invDefStrain hlam h y) (abs_le.1 (hh_bd.trans (by dsimp [M]; linarith)))
      (invDefStrain hlam (h_k k) y) (abs_le.1 hhk_bd)
      (by rw [Real.dist_eq, abs_sub_comm]; exact hdiff_bd.trans_lt hk_lt_ρ)
    have hw_bd : |invDefStrain hlam (w_k k) y| ^ 2 ≤ C_str ^ 2 := by
      have h1 := Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam (w_k k) y
      rw [hwk_norm k, mul_one] at h1
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul (Real.dist_eq _ _ ▸ hM_lt.le) hw_bd (sq_nonneg _) (by positivity)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hlam] at hnorm
  have hlt : (η / (lam * C_str ^ 2 + 1)) * C_str ^ 2 * lam < η := by
    calc (η / (lam * C_str ^ 2 + 1)) * C_str ^ 2 * lam
        = η * ((lam * C_str ^ 2) / (lam * C_str ^ 2 + 1)) := by ring
      _ < η * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (by linarith)) hη
      _ = η := mul_one _
  rw [Real.dist_eq, sub_zero, hdiff_eq]
  exact hnorm.trans_lt hlt

/-- Continuity of the squared `L²(0, lam)` distance `θ ↦ ∫_0^lam (g - T θ)^2` along any continuous
family `T : X → BarH2 lam`. -/
theorem continuousOn_l2DistSq (hlam : 0 < lam) {X : Type*} [MetricSpace X]
    {T : X → BarH2 lam} {B : Set X} (hT : ContinuousOn T B) (g : BarH2 lam) :
    ContinuousOn (fun θ ↦ ∫ y in (0 : ℝ)..lam, (invDefVal hlam g y - invDefVal hlam (T θ) y) ^ 2)
      B := by
  let M_val : ℝ :=
    ‖(TauCeti.W1p.intervalRepresentativeL (p := 2) hlam).comp
      (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := ⟨Ioo 0 lam, isOpen_Ioo⟩) (p := 2) 1)‖
  have hMval_nn : 0 ≤ M_val := norm_nonneg _
  intro θ₀ hθ₀
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  let C_v : ℝ := lam * (2 * M_val * ‖g‖ + 2 * M_val * ‖T θ₀‖ + M_val + 1) * M_val + 1
  have hCv_pos : 0 < C_v := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hT θ₀ hθ₀) (min 1 (η / C_v))
    (lt_min zero_lt_one (div_pos hη hCv_pos))
  refine ⟨δ, hδ_pos, fun θ hθ hdist ↦ ?_⟩
  have hT_dist := hδ hθ hdist
  rw [dist_eq_norm] at hT_dist
  have hT_le_1 : ‖T θ - T θ₀‖ < 1 := hT_dist.trans_le (min_le_left _ _)
  have hT_lt_η : ‖T θ - T θ₀‖ < η / C_v := hT_dist.trans_le (min_le_right _ _)
  have hT_norm : ‖T θ‖ ≤ ‖T θ₀‖ + 1 := by
    have h1 : ‖T θ‖ - ‖T θ₀‖ ≤ ‖T θ - T θ₀‖ := norm_sub_norm_le _ _
    linarith
  have hi₁ : IntervalIntegrable (fun y ↦ (invDefVal hlam g y - invDefVal hlam (T θ) y) ^ 2)
      volume 0 lam :=
    (((continuous_invDefVal hlam g).sub (continuous_invDefVal hlam (T θ))).pow 2).intervalIntegrable
      0 lam
  have hi₀ : IntervalIntegrable (fun y ↦ (invDefVal hlam g y - invDefVal hlam (T θ₀) y) ^ 2)
      volume 0 lam :=
    (((continuous_invDefVal hlam g).sub
      (continuous_invDefVal hlam (T θ₀))).pow 2).intervalIntegrable 0 lam
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hi₁ hi₀]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := lam) (C := (2 * M_val * ‖g‖ + 2 * M_val * ‖T θ₀‖ + M_val + 1) * M_val * ‖T θ - T θ₀‖)
    (f := fun y ↦ (invDefVal hlam g y - invDefVal hlam (T θ) y) ^ 2 -
      (invDefVal hlam g y - invDefVal hlam (T θ₀) y) ^ 2) fun y _ ↦ by
    have hg_bd : |invDefVal hlam g y| ≤ M_val * ‖g‖ :=
      Real.norm_eq_abs _ ▸ norm_invDefVal_le hlam g y
    have hT0_bd : |invDefVal hlam (T θ₀) y| ≤ M_val * ‖T θ₀‖ :=
      Real.norm_eq_abs _ ▸ norm_invDefVal_le hlam (T θ₀) y
    have hT_bd : |invDefVal hlam (T θ) y| ≤ M_val * (‖T θ₀‖ + 1) :=
      (Real.norm_eq_abs _ ▸ norm_invDefVal_le hlam (T θ) y).trans
        (mul_le_mul_of_nonneg_left hT_norm hMval_nn)
    have hdiff_bd : |invDefVal hlam (T θ₀) y - invDefVal hlam (T θ) y| ≤
        M_val * ‖T θ - T θ₀‖ := by
      rw [abs_sub_comm, ← invDefVal_sub]
      exact Real.norm_eq_abs _ ▸ norm_invDefVal_le hlam (T θ - T θ₀) y
    have hid : (invDefVal hlam g y - invDefVal hlam (T θ) y) ^ 2 -
        (invDefVal hlam g y - invDefVal hlam (T θ₀) y) ^ 2 =
        (2 * invDefVal hlam g y - invDefVal hlam (T θ) y - invDefVal hlam (T θ₀) y) *
          (invDefVal hlam (T θ₀) y - invDefVal hlam (T θ) y) := by ring
    rw [Real.norm_eq_abs, hid, abs_mul]
    have hfac : |2 * invDefVal hlam g y - invDefVal hlam (T θ) y - invDefVal hlam (T θ₀) y| ≤
        2 * M_val * ‖g‖ + 2 * M_val * ‖T θ₀‖ + M_val + 1 := by
      calc |2 * invDefVal hlam g y - invDefVal hlam (T θ) y - invDefVal hlam (T θ₀) y|
          ≤ |2 * invDefVal hlam g y - invDefVal hlam (T θ) y| +
              |invDefVal hlam (T θ₀) y| := abs_sub _ _
        _ ≤ |2 * invDefVal hlam g y| + |invDefVal hlam (T θ) y| +
              |invDefVal hlam (T θ₀) y| := add_le_add (abs_sub _ _) le_rfl
        _ = 2 * |invDefVal hlam g y| + |invDefVal hlam (T θ) y| +
              |invDefVal hlam (T θ₀) y| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * (M_val * ‖g‖) + M_val * (‖T θ₀‖ + 1) + M_val * ‖T θ₀‖ := by gcongr
        _ ≤ 2 * M_val * ‖g‖ + 2 * M_val * ‖T θ₀‖ + M_val + 1 := by linarith
    calc |2 * invDefVal hlam g y - invDefVal hlam (T θ) y - invDefVal hlam (T θ₀) y| *
          |invDefVal hlam (T θ₀) y - invDefVal hlam (T θ) y|
        ≤ (2 * M_val * ‖g‖ + 2 * M_val * ‖T θ₀‖ + M_val + 1) * (M_val * ‖T θ - T θ₀‖) :=
          mul_le_mul hfac hdiff_bd (abs_nonneg _) (by positivity)
      _ = (2 * M_val * ‖g‖ + 2 * M_val * ‖T θ₀‖ + M_val + 1) * M_val * ‖T θ - T θ₀‖ := by ring
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hlam] at hnorm
  calc |∫ y in (0 : ℝ)..lam, ((invDefVal hlam g y - invDefVal hlam (T θ) y) ^ 2 -
        (invDefVal hlam g y - invDefVal hlam (T θ₀) y) ^ 2)|
      ≤ (2 * M_val * ‖g‖ + 2 * M_val * ‖T θ₀‖ + M_val + 1) * M_val * ‖T θ - T θ₀‖ * lam :=
        hnorm
    _ = (lam * (2 * M_val * ‖g‖ + 2 * M_val * ‖T θ₀‖ + M_val + 1) * M_val) * ‖T θ - T θ₀‖ := by
        ring
    _ ≤ C_v * ‖T θ - T θ₀‖ := mul_le_mul_of_nonneg_right (by dsimp [C_v]; linarith) (norm_nonneg _)
    _ < C_v * (η / C_v) := mul_lt_mul_of_pos_left hT_lt_η hCv_pos
    _ = η := mul_div_cancel₀ _ hCv_pos.ne'

/-- The `L²(0, lam)` inner product of any `w : BarH2 lam` against `unbrokenTranslationMode` on
`(r, s)` reduces to `∫_r^s w(y) h'(y) dy`. -/
theorem integral_mul_unbrokenTranslationMode_eq {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {r s : ℝ} (hrs : r < s)
    (hG : Ioo r s ⊆ goodSet hlam h) (hr : r ∈ crackFaces hlam h) (hs : s ∈ crackFaces hlam h)
    (w : BarH2 lam) :
    ∫ y in (0 : ℝ)..lam, invDefVal hlam w y *
        invDefVal hlam (unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs) y =
      ∫ y in r..s, invDefVal hlam w y * invDefStrain hlam h y := by
  let ξ := unbrokenTranslationMode hε hWs hlam heq hrs hG hr hs
  change ∫ y in (0 : ℝ)..lam, invDefVal hlam w y * invDefVal hlam ξ y =
    ∫ y in r..s, invDefVal hlam w y * invDefStrain hlam h y
  have hrIcc := ((mem_brokenSet_iff hlam h r).1 (crackFaces_subset_brokenSet hlam h hr)).1
  have hsIcc := ((mem_brokenSet_iff hlam h s).1 (crackFaces_subset_brokenSet hlam h hs)).1
  have hf_int : IntervalIntegrable (fun y ↦ invDefVal hlam w y * invDefVal hlam ξ y) volume 0 lam :=
    ((continuous_invDefVal hlam w).mul (continuous_invDefVal hlam ξ)).intervalIntegrable 0 lam
  have hsp1 := (intervalIntegral.integral_add_adjacent_intervals
    (hf_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hlam.le ▸ hrIcc)))
    (hf_int.mono_set (uIcc_subset_uIcc (uIcc_of_le hlam.le ▸ hrIcc) right_mem_uIcc))).symm
  have hf_rl : IntervalIntegrable (fun y ↦ invDefVal hlam w y * invDefVal hlam ξ y) volume r lam :=
    hf_int.mono_set (uIcc_subset_uIcc (uIcc_of_le hlam.le ▸ hrIcc) right_mem_uIcc)
  have hrs_lam : r ≤ lam := hrs.le.trans hsIcc.2
  have hs_mem_rl : s ∈ [[r, lam]] := uIcc_of_le hrs_lam ▸ ⟨hrs.le, hsIcc.2⟩
  have hsp2 := (intervalIntegral.integral_add_adjacent_intervals
    (hf_rl.mono_set (uIcc_subset_uIcc left_mem_uIcc hs_mem_rl))
    (hf_rl.mono_set (uIcc_subset_uIcc hs_mem_rl right_mem_uIcc))).symm
  have h0r : ∫ y in (0 : ℝ)..r, invDefVal hlam w y * invDefVal hlam ξ y = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun y hy ↦ by
      rw [uIcc_of_le hrIcc.1] at hy
      have hy0 : y ∈ Icc 0 lam := ⟨hy.1, hy.2.trans hrIcc.2⟩
      rw [(unbrokenTranslationMode_eq_zero_outside hε hWs hlam heq hrs hG hr hs).1 y hy0
        fun h' ↦ hy.2.not_gt h'.1, mul_zero], intervalIntegral.integral_zero]
  have hsl : ∫ y in s..lam, invDefVal hlam w y * invDefVal hlam ξ y = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun y hy ↦ by
      rw [uIcc_of_le hsIcc.2] at hy
      have hy0 : y ∈ Icc 0 lam := ⟨hsIcc.1.trans hy.1, hy.2⟩
      rw [(unbrokenTranslationMode_eq_zero_outside hε hWs hlam heq hrs hG hr hs).1 y hy0
        fun h' ↦ hy.1.not_gt h'.2, mul_zero], intervalIntegral.integral_zero]
  have hrs_eq : ∫ y in r..s, invDefVal hlam w y * invDefVal hlam ξ y =
      ∫ y in r..s, invDefVal hlam w y * invDefStrain hlam h y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hrs.le] at hy
      rw [(unbrokenTranslationMode_eq_on_Icc hε hWs hlam heq hrs hG hr hs hy).1]
  linarith

/-- Passing orthogonality `∫_r^s u_k(z + ϑ_k) h'(z) dz = 0` to the uniform limit `u_k → w` as
`ϑ_k → 0`. -/
theorem tendsto_integral_shift_val_mul_strain (hlam : 0 < lam) {q r s t : ℝ} (hq0 : 0 ≤ q)
    (hqr : q < r) (hrs : r < s) (hst : s < t) (htl : t ≤ lam) {h w : BarH2 lam}
    {u : ℕ → BarH2 lam} {ϑ : ℕ → ℝ} (hϑ_win : ∀ k, ϑ k ∈ Ioo (q - r) (t - s))
    (hϑ_lim : Tendsto ϑ atTop (𝓝 0))
    (hval_unif : TendstoUniformlyOn (fun k ↦ invDefVal hlam (u k)) (invDefVal hlam w)
      atTop (Icc 0 lam))
    (horth : ∀ k, ∫ z in r..s, invDefVal hlam (u k) (z + ϑ k) * invDefStrain hlam h z = 0) :
    ∫ z in r..s, invDefVal hlam w z * invDefStrain hlam h z = 0 := by
  let C_str : ℝ := ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam‖
  let C_h : ℝ := C_str * ‖h‖ + 1
  have hCh_pos : 0 < C_h := by positivity
  have huc : UniformContinuousOn (invDefVal hlam w) (Icc 0 lam) :=
    (isCompact_Icc (a := (0 : ℝ)) (b := lam)).uniformContinuousOn_of_continuous
      (continuous_invDefVal hlam w).continuousOn
  have hlim : Tendsto (fun k ↦ ∫ z in r..s, invDefVal hlam (u k) (z + ϑ k) * invDefStrain hlam h z)
      atTop (𝓝 (∫ z in r..s, invDefVal hlam w z * invDefStrain hlam h z)) := by
    rw [Metric.tendsto_atTop]; intro η hη
    let η₁ : ℝ := η / (2 * ((s - r) * C_h + 1))
    have hη₁_pos : 0 < η₁ := div_pos hη (by positivity)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.1 huc η₁ hη₁_pos
    rw [Metric.tendstoUniformlyOn_iff] at hval_unif
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (hval_unif η₁ hη₁_pos)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1 hϑ_lim δ₁ hδ₁_pos
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have h1 := hK₁ k ((le_max_left K₁ K₂).trans hk)
    have h2 : |ϑ k| < δ₁ := by simpa [Real.dist_eq] using hK₂ k ((le_max_right K₁ K₂).trans hk)
    have hi1 : IntervalIntegrable
        (fun z ↦ invDefVal hlam (u k) (z + ϑ k) * invDefStrain hlam h z) volume r s :=
      (((continuous_invDefVal hlam (u k)).comp (continuous_id.add continuous_const)).mul
        (continuous_invDefStrain hlam h)).intervalIntegrable r s
    have hi2 : IntervalIntegrable (fun z ↦ invDefVal hlam w z * invDefStrain hlam h z)
        volume r s :=
      ((continuous_invDefVal hlam w).mul (continuous_invDefStrain hlam h)).intervalIntegrable r s
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := s)
      (C := 2 * η₁ * C_h)
      (f := fun z ↦ invDefVal hlam (u k) (z + ϑ k) * invDefStrain hlam h z -
        invDefVal hlam w z * invDefStrain hlam h z) fun z hz ↦ by
      rw [uIoc_of_le hrs.le] at hz
      have hz_rs : z ∈ Icc r s := Ioc_subset_Icc_self hz
      have hz_Icc : z ∈ Icc 0 lam := ⟨(hq0.trans hqr.le).trans hz_rs.1,
        hz_rs.2.trans (hst.le.trans htl)⟩
      have hzθ_Icc : z + ϑ k ∈ Icc 0 lam := ⟨by linarith [hq0, hz_rs.1, (hϑ_win k).1],
        by linarith [htl, hz_rs.2, (hϑ_win k).2]⟩
      have ha1 : |invDefVal hlam (u k) (z + ϑ k) - invDefVal hlam w (z + ϑ k)| < η₁ := by
        have h := h1 (z + ϑ k) hzθ_Icc; rwa [Real.dist_eq, abs_sub_comm] at h
      have ha2 : |invDefVal hlam w (z + ϑ k) - invDefVal hlam w z| < η₁ :=
        hδ₁ (z + ϑ k) hzθ_Icc z hz_Icc (by rwa [Real.dist_eq, add_sub_cancel_left])
      have hdiff_val : |invDefVal hlam (u k) (z + ϑ k) - invDefVal hlam w z| ≤ 2 * η₁ := by
        have htri := abs_sub_le (invDefVal hlam (u k) (z + ϑ k))
          (invDefVal hlam w (z + ϑ k)) (invDefVal hlam w z)
        linarith
      have hh_bd : |invDefStrain hlam h z| ≤ C_h := by
        have hbd := Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam h z
        dsimp [C_h]; linarith
      rw [Real.norm_eq_abs, show invDefVal hlam (u k) (z + ϑ k) * invDefStrain hlam h z -
          invDefVal hlam w z * invDefStrain hlam h z =
          (invDefVal hlam (u k) (z + ϑ k) - invDefVal hlam w z) * invDefStrain hlam h z by ring,
        abs_mul]
      calc |invDefVal hlam (u k) (z + ϑ k) - invDefVal hlam w z| * |invDefStrain hlam h z|
          ≤ (2 * η₁) * C_h := mul_le_mul hdiff_val hh_bd (abs_nonneg _) (by positivity)
        _ = 2 * η₁ * C_h := by ring
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hrs)] at hnorm
    have hlt : 2 * η₁ * C_h * (s - r) < η := by
      dsimp [η₁]
      rw [show 2 * (η / (2 * ((s - r) * C_h + 1))) * C_h * (s - r) =
          η * (((s - r) * C_h) / ((s - r) * C_h + 1)) by field_simp]
      calc η * (((s - r) * C_h) / ((s - r) * C_h + 1))
          < η * 1 := mul_lt_mul_of_pos_left
              ((div_lt_one (by positivity)).2 (by linarith)) hη
        _ = η := mul_one _
    exact hnorm.trans_lt hlt
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (horth k).symm)

end TranslationConvergence

end Papers.arxiv_2512_04479

end
