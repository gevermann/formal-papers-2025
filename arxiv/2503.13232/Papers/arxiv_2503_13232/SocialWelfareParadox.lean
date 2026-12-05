module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Clarkson, Konstantin Avrachenkov,
   Eitan Altman, "Queues with inspection cost: To see or not to see?", arXiv:2503.13232 (v1),
   https://arxiv.org/abs/2503.13232, DOI: https://doi.org/10.1007/s11134-025-09940-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13232.SocialWelfare
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Reward Monotonicity and Braess-Type Paradox (Section 5.3 & Appendix C.2)

Formalizes reward comparative statics and the Braess-type social welfare paradox in Section 5.3
and Appendix C.2 of Clarkson, Avrachenkov, and Altman (`arXiv:2503.13232v1`):
- `theorem12_cyan_inc_reward_no_threshold_cross` and `theorem12_inc_reward_no_threshold_cross`
  (Theorem 12, `prop:inc_rew_no_thres_cross`, Appendix C.2): increasing `R` without increasing `n_e`
  strictly increases `SW` in the Cyan region (with marginal rate in `(0, 1)`) and non-strictly
  globally;
- `corollary14_incR_decSW` (Corollary 14, `corol:incRdecSW`): explicit rational witness where
  increasing `R` across `3 c_w / μ` increases `n_e` from `2` to `3` and strictly decreases `SW`.

## Main declarations

- `theorem12_cyan_inc_reward_no_threshold_cross`: Marginal rate `(0, 1)` in the Cyan region.
- `theorem12_inc_reward_no_threshold_cross`: Global Theorem 12 (`prop:inc_rew_no_thres_cross`).
- `corollary14_incR_decSW`: Corollary 14 (`corol:incRdecSW`).

## Source correspondence

- `PriceofInfo.tex`, Section 5.3 (`prop:inc_rew_no_thres_cross`,
  `corol:incRdecSW`) and Appendix C.2 (`append:proof:prop:inc_rew_no_thres_cross`).

## Formalization Notes

- Appendix C.2 (`PriceofInfo.tex:787`) omits the factor `n_e` inside `\widehat{g}(R)` that is
  used in `\eqref{eqn:proof_final_exp}` (`PriceofInfo.tex:790`); the formalized proof includes
  `n_e` in `\widehat{g}(R)`. See `Papers/arxiv_2503_13232/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2503_13232

noncomputable section

private lemma arith_geom_sum_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {n : ℕ} (hn1 : 1 ≤ n) :
    0 < 1 + (n : ℝ) * r ^ (n + 1) - ((n : ℝ) + 1) * r ^ n := by
  have hgeom : ∀ m : ℕ, (1 - r) ^ 2 * ∑ i ∈ Finset.range m, ((i : ℝ) + 1) * r ^ i =
      1 + (m : ℝ) * r ^ (m + 1) - ((m : ℝ) + 1) * r ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      simp only [pow_succ]
      push_cast
      ring
  have hsum_pos : 0 < ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * r ^ i := by
    refine Finset.sum_pos (fun i _ ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
    exact mul_pos (by positivity) (pow_pos hr0 i)
  rw [← hgeom n]
  exact mul_pos (sq_pos_of_pos (sub_pos.mpr hr1)) hsum_pos

private lemma geom_inv_sum_eq {r : ℝ} (hr0 : 0 < r) (n : ℕ) :
    (1 - r) * ∑ i ∈ Finset.range n, (r ^ (i + 1))⁻¹ = (r ^ n)⁻¹ - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    field_simp [hr0.ne', (pow_pos hr0 m).ne']
    ring

private lemma cyanSocialWelfareClosedForm_strictMonoOn {lam mu c_w C_I : ℝ} {n : ℕ}
    (hlam : 0 < lam) (hlmu : lam < mu) (hcw : 0 < c_w) (hCI_pos : 0 < C_I) (hn1 : 1 ≤ n) :
    StrictMonoOn (cyanSocialWelfareClosedForm lam mu c_w C_I n)
      (Set.Ioi (c_w * (n : ℝ) / mu)) := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  have hr_pos : 0 < trafficIntensity lam mu := by
    rw [trafficIntensity_apply]; exact div_pos hlam hmu
  have hr1 : trafficIntensity lam mu < 1 := by
    rw [trafficIntensity_apply]; exact (div_lt_one hmu).2 hlmu
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ (fun x hx ↦ ?_)
  · intro x hx
    exact (hasDerivAt_cyanSocialWelfareClosedForm hlam hlmu hcw hCI_pos
      hn1 hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi, Set.mem_Ioi] at hx
    have hderiv := hasDerivAt_cyanSocialWelfareClosedForm hlam hlmu hcw hCI_pos hn1 hx
    rw [hderiv.deriv]
    set r := trafficIntensity lam mu
    set b := c_w * (1 + (n : ℝ) * r ^ (n + 1) - ((n : ℝ) + 1) * r ^ n) / (mu * (1 - r))
    set k := 2 * C_I * ((r ^ n)⁻¹ - 1)
    set f := 2 * k * c_w / (mu * (1 - r))
    set d := C_I - c_w * (n : ℝ) / mu
    have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
    have hrn_lt1 : r ^ n < 1 := pow_lt_one₀ hr_pos.le hr1 (by omega)
    have hk_pos : 0 < k := mul_pos (by linarith) (sub_pos.mpr ((one_lt_inv₀ hrn_pos).2 hrn_lt1))
    have hf_pos : 0 < f :=
      div_pos (mul_pos (mul_pos (by norm_num) hk_pos) hcw) (mul_pos hmu (sub_pos.mpr hr1))
    have hxd_pos : 0 < x + d := by dsimp only [d]; linarith [sub_pos.mpr hx]
    set g := Real.sqrt ((x + d) ^ 2 + f)
    have hg_pos : 0 < g := Real.sqrt_pos.mpr (by positivity)
    have hg_gt_xd : x + d < g := by
      calc x + d = Real.sqrt ((x + d) ^ 2) := (Real.sqrt_sq hxd_pos.le).symm
        _ < g := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hS_pos : 0 < g - x - d := by linarith
    have hden_pos : 0 < 1 - r ^ n * (1 - k / (g - x - d)) := by
      have : 0 < r ^ n * (k / (g - x - d)) := mul_pos hrn_pos (div_pos hk_pos hS_pos)
      linarith
    have hb_pos : 0 < b :=
      div_pos (mul_pos hcw (arith_geom_sum_pos hr_pos hr1 hn1)) (mul_pos hmu (sub_pos.mpr hr1))
    have hgeom_inv : (1 - r) * ∑ i ∈ Finset.range n, (r ^ (i + 1))⁻¹ = (r ^ n)⁻¹ - 1 :=
      geom_inv_sum_eq hr_pos n
    have hsum_gt_n : (n : ℝ) < ∑ i ∈ Finset.range n, (r ^ (i + 1))⁻¹ := by
      have hcard : (n : ℝ) = ∑ _i ∈ Finset.range n, (1 : ℝ) := by simp
      rw [hcard]
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun i _ ↦ ?_)
      exact (one_lt_inv₀ (pow_pos hr_pos _)).2 (pow_lt_one₀ hr_pos.le hr1 (Nat.succ_ne_zero _))
    have hf_gt : 4 * C_I * c_w * (n : ℝ) / mu < f := by
      dsimp only [f, k]
      rw [← hgeom_inv]
      have h1 : 2 * (2 * C_I * ((1 - r) * ∑ i ∈ Finset.range n, (r ^ (i + 1))⁻¹)) * c_w /
          (mu * (1 - r)) =
          4 * C_I * c_w * (∑ i ∈ Finset.range n, (r ^ (i + 1))⁻¹) / mu := by
        field_simp [hmu.ne', (sub_pos.mpr hr1).ne']
        ring
      rw [h1]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsum_gt_n (by positivity)) hmu
    set X := 4 * C_I * c_w * (n : ℝ) / mu
    have hX_pos : 0 < X := by positivity
    set ghat := Real.sqrt ((x + d) ^ 2 + X)
    have hghat_pos : 0 < ghat := Real.sqrt_pos.mpr (by positivity)
    have hghat_lt_g : ghat < g := Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hghat_gt_xd : x + d < ghat := by
      calc x + d = Real.sqrt ((x + d) ^ 2) := (Real.sqrt_sq hxd_pos.le).symm
        _ < ghat := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hghat2 : ghat ^ 2 = (x + d) ^ 2 + X := Real.sq_sqrt (by positivity)
    have hfinal_pos : 0 < ghat * (ghat - x - d) + 2 * d * C_I := by
      have hrewrite : ghat * (ghat - x - d) + 2 * d * C_I =
          (x + d) ^ 2 + X / 2 - (x + d) * ghat + 2 * C_I ^ 2 := by
        have : ghat * (ghat - x - d) = ghat ^ 2 - (x + d) * ghat := by ring
        rw [this, hghat2]; dsimp only [d, X]; ring
      have hsq_ineq : ((x + d) * ghat) ^ 2 < ((x + d) ^ 2 + X / 2) ^ 2 := by
        have : ((x + d) * ghat) ^ 2 = (x + d) ^ 2 * ghat ^ 2 := by ring
        rw [this, hghat2]
        have hrem : 0 < X ^ 2 / 4 := by positivity
        linarith [show (x + d) ^ 2 * ((x + d) ^ 2 + X) + X ^ 2 / 4 =
          ((x + d) ^ 2 + X / 2) ^ 2 by ring]
      have hdiff_sq :
          0 < ((x + d) ^ 2 + X / 2 - (x + d) * ghat) *
            ((x + d) ^ 2 + X / 2 + (x + d) * ghat) := by
        have hid :
            ((x + d) ^ 2 + X / 2 - (x + d) * ghat) *
              ((x + d) ^ 2 + X / 2 + (x + d) * ghat) =
            ((x + d) ^ 2 + X / 2) ^ 2 - ((x + d) * ghat) ^ 2 := by ring
        linarith
      have hsum_pos : 0 < (x + d) ^ 2 + X / 2 + (x + d) * ghat := by positivity
      have hlt_main : (x + d) * ghat < (x + d) ^ 2 + X / 2 := by
        have hsub_pos := pos_of_mul_pos_left hdiff_sq hsum_pos.le
        linarith
      have hCI2_pos : 0 < 2 * C_I ^ 2 := by positivity
      linarith
    have hbracket_pos : 0 < g * (g - x - d) / (2 * C_I) + (g - x) + b / (1 - r ^ n) := by
      have h1 : ghat * (ghat - x - d) < g * (g - x - d) :=
        mul_lt_mul'' hghat_lt_g (by linarith) hghat_pos.le (by linarith)
      have h2 : 0 < g * (g - x - d) / (2 * C_I) + d := by
        rw [div_add', div_pos_iff]
        · left; exact ⟨by linarith, by linarith⟩
        · linarith
      have h3 : 0 < b / (1 - r ^ n) := div_pos hb_pos (sub_pos.mpr hrn_lt1)
      linarith
    have hnum_eq :
        (1 - r ^ n) * (1 - r ^ n * (1 - k / (g - x - d))) -
          k * r ^ n * (x * (1 - r ^ n) - b) / (g * (g - x - d)) =
        k * r ^ n * (1 - r ^ n) / (g * (g - x - d)) *
          (g * (g - x - d) / (2 * C_I) + (g - x) + b / (1 - r ^ n)) := by
      have hk_rn : k * r ^ n = 2 * C_I * (1 - r ^ n) := by
        dsimp only [k]
        field_simp [hrn_pos.ne']
      have h1rn_ne : 1 - r ^ n ≠ 0 := (sub_pos.mpr hrn_lt1).ne'
      have hg_ne : g ≠ 0 := hg_pos.ne'
      have hS_ne : g - x - d ≠ 0 := hS_pos.ne'
      obtain ⟨RN, hRN⟩ : ∃ RN, r ^ n = RN := ⟨r ^ n, rfl⟩
      rw [hRN] at h1rn_ne hk_rn ⊢
      generalize hb_g : b = B, hd_g : d = D, hk_g : k = K, hg_g : g = G at hg_ne hS_ne hk_rn ⊢
      field_simp [hg_ne, hS_ne, hCI_pos.ne', h1rn_ne]
      linear_combination ((RN - 1) * G * (G - x - D)) * hk_rn
    refine div_pos ?_ (sq_pos_of_pos hden_pos)
    rw [hnum_eq]
    exact mul_pos (div_pos (mul_pos (mul_pos hk_pos hrn_pos) (sub_pos.mpr hrn_lt1))
      (mul_pos hg_pos hS_pos)) hbracket_pos

/-- Theorem 12 (`prop:inc_rew_no_thres_cross`, Cyan region, Appendix C.2): in the Cyan region
(`costAllInspect12(R) < C_I`, `C_I < costNoInspect1(R')`, `0 ≤ U_I(1 - P_J^*, P_J^*)`), any
increase `R < R'` that does not increase `n_e` (`naorThreshold mu R' c_w = naorThreshold mu R c_w`)
strictly increases social welfare at a marginal rate strictly between `0` and `1`:
`0 < SW(R') - SW(R) < R' - R`. -/
theorem theorem12_cyan_inc_reward_no_threshold_cross {lam mu R R' c_w C_I : ℝ}
    (hp : IsValidParams lam mu R c_w C_I)
    (hCI_lo : costAllInspect12 lam mu R c_w < C_I)
    (hCI_hi : C_I < costNoInspect1 lam mu R c_w)
    (hCI_hi' : C_I < costNoInspect1 lam mu R' c_w)
    (hUI_nonneg : 0 ≤ utilityInspect lam mu R c_w C_I
      (1 - noBalkEquilJoinProb lam mu R c_w C_I) (noBalkEquilJoinProb lam mu R c_w C_I))
    (hR_lt : R < R') (hn_eq : naorThreshold mu R' c_w = naorThreshold mu R c_w) :
    0 < socialWelfare lam mu R' c_w C_I - socialWelfare lam mu R c_w C_I ∧
      socialWelfare lam mu R' c_w C_I - socialWelfare lam mu R c_w C_I < R' - R := by
  have hb := hp.toBase
  obtain ⟨hlam, hlmu, hcw, hmu, hR_gt, hr_pos, hr1⟩ := baseParams_props hb
  have hR'_gt : c_w / mu < R' := lt_trans hR_gt hR_lt
  have hRmu : c_w < R * mu := (div_lt_iff₀ hmu).1 hR_gt
  have hR'mu : c_w < R' * mu := (div_lt_iff₀ hmu).1 hR'_gt
  have hb' : IsValidBaseParams lam mu R' c_w :=
    isValidBaseParams_iff.mpr ⟨hlam, hlmu, hcw, hR'mu⟩
  have hp' : IsValidParams lam mu R' c_w C_I :=
    isValidParams_iff.mpr ⟨hb', (isValidParams_iff.mp hp).2⟩
  have hCI_pos : 0 < C_I := by
    have hnn := (costAllInspect12_nonneg_and_eq_zero_iff hb).1
    linarith
  have hCI_lo' : costAllInspect12 lam mu R' c_w < C_I := by
    have hanti := (costAllInspect12_eq_on_interval_and_strictAnti hlam hlmu hcw
      (one_le_naorThreshold hcw hRmu)).2
      ⟨(div_lt_iff₀ hmu).2 (naorThreshold_mul_lt hcw hRmu),
        (le_div_iff₀ hmu).2 (le_naorThreshold_add_one_mul hcw hRmu)⟩
      ⟨by rw [← hn_eq]; exact (div_lt_iff₀ hmu).2 (naorThreshold_mul_lt hcw hR'mu),
        by rw [← hn_eq]; exact (le_div_iff₀ hmu).2 (le_naorThreshold_add_one_mul hcw hR'mu)⟩
      hR_lt
    change costAllInspect12 lam mu R' c_w < costAllInspect12 lam mu R c_w at hanti
    linarith
  obtain ⟨_, _, hPJ_pos, hPJ_lt1⟩ := noBalkEquilJoinProb_bounds hp
  obtain ⟨_, _, hPJ'_pos, hPJ'_lt1⟩ := noBalkEquilJoinProb_bounds hp'
  set P_J := noBalkEquilJoinProb lam mu R c_w C_I
  set P_J' := noBalkEquilJoinProb lam mu R' c_w C_I
  have hpos := hPJ_pos hCI_lo
  have hlt1 := hPJ_lt1 hCI_hi
  have hpos' := hPJ'_pos hCI_lo'
  have hlt1' := hPJ'_lt1 hCI_hi'
  have hPJ_lt_PJ' : P_J < P_J' :=
    ((noBalkQuadY_and_joinProb_mono hp).2 hCI_pos R' hR_lt hn_eq).2
  set n := naorThreshold mu R c_w
  have hn1 : 1 ≤ n := one_le_naorThreshold hcw hRmu
  have hmono_cf := cyanSocialWelfareClosedForm_strictMonoOn hlam hlmu hcw hCI_pos hn1
  have hR_mem : R ∈ Set.Ioi (c_w * (n : ℝ) / mu) :=
    (div_lt_iff₀ hmu).2 (by linarith [naorThreshold_mul_lt hcw hRmu])
  have hR'_mem : R' ∈ Set.Ioi (c_w * (n : ℝ) / mu) := lt_trans hR_mem hR_lt
  have hcf_lt := hmono_cf hR_mem hR'_mem hR_lt
  rw [← cyanSocialWelfare_eq_closedForm hp hCI_pos hpos.le hlt1.le, ← hn_eq,
    ← cyanSocialWelfare_eq_closedForm hp' hCI_pos hpos'.le hlt1'.le] at hcf_lt
  obtain ⟨_, _, heq⟩ := noBalk_interior_isNashEquilibrium hp hCI_lo hCI_hi hUI_nonneg
  have hsw := (socialWelfare_eq_of_isNashEquilibrium hp heq).2.1 (sub_pos.mpr hlt1)
  have hUI'_nonneg : 0 ≤ utilityInspect lam mu R' c_w C_I (1 - P_J') P_J' := by
    linarith [hcf_lt]
  obtain ⟨_, _, heq'⟩ := noBalk_interior_isNashEquilibrium hp' hCI_lo' hCI_hi' hUI'_nonneg
  have hsw' := (socialWelfare_eq_of_isNashEquilibrium hp' heq').2.1 (sub_pos.mpr hlt1')
  refine ⟨by linarith, ?_⟩
  have hsw_J := (socialWelfare_eq_of_isNashEquilibrium hp heq).2.2.1 hpos
  have hsw'_J := (socialWelfare_eq_of_isNashEquilibrium hp' heq').2.2.1 hpos'
  have hs_R' : IsValidStrategy (1 - P_J) P_J :=
    isValidStrategy_iff.mpr ⟨sub_nonneg.mpr hlt1.le, hpos.le, by linarith⟩
  have hm_J := (lemma2_utilityJoin_mono hb' hs_R' (sub_pos.mpr hPJ_lt_PJ')).2.2
    (isValidStrategy_iff.mpr ⟨by linarith [hlt1'], by linarith [hpos], by linarith⟩)
  have h1 : 1 - P_J - (P_J' - P_J) = 1 - P_J' := by ring
  have h2 : P_J + (P_J' - P_J) = P_J' := by ring
  rw [h1, h2] at hm_J
  have hUJ_diff : utilityJoin lam mu R' c_w (1 - P_J) P_J -
      utilityJoin lam mu R c_w (1 - P_J) P_J = R' - R := by
    rw [utilityJoin_def, utilityJoin_def, expectedQueue_def, expectedQueue_def]
    simp only [steadyStateProb_def, steadyStateProb0_def, hn_eq]
    ring
  linarith

/-- Across all valid base parameters, `C_{I,0}(R) ≤ C_{I,0}^1(R)` (with equality for
`R ≥ c_w / (μ - λ)` and strict inequality for `R < c_w / (μ - λ)`). -/
lemma costNoInspect_le_costNoInspect1 {lam mu R c_w : ℝ}
    (hb : IsValidBaseParams lam mu R c_w) :
    costNoInspect lam mu R c_w ≤ costNoInspect1 lam mu R c_w := by
  obtain ⟨hlam, hlmu, hcw, hmu, hR_gt, _, _⟩ := baseParams_props hb
  rw [costNoInspect_def]
  split_ifs with hR_le
  · rcases eq_or_lt_of_le hR_le with rfl | hR_lt_b
    · exact le_of_eq (costNoInspect1_eq_costNoInspect23_at_boundary hlam hlmu hcw).symm
    · have hB_gt : c_w / mu < c_w / (mu - lam) :=
        lt_trans (scenario_thresholds_lt hb).1 (scenario_thresholds_lt hb).2.2
      have h23 := costNoInspect23_strictMonoOn hmu hcw hR_gt hB_gt hR_lt_b
      have h1 := costNoInspect1_strictAntiOn hlam hlmu hcw hR_gt hB_gt hR_lt_b
      have hag := costNoInspect1_eq_costNoInspect23_at_boundary hlam hlmu hcw
      change costNoInspect23 mu R c_w < costNoInspect23 mu (c_w / (mu - lam)) c_w at h23
      change costNoInspect1 lam mu (c_w / (mu - lam)) c_w < costNoInspect1 lam mu R c_w at h1
      linarith only [h23, h1, hag]
  · exact le_rfl

private lemma cyan_to_green_inc_reward {lam mu R0 R' c_w C_I : ℝ}
    (hp0 : IsValidParams lam mu R0 c_w C_I) (hp' : IsValidParams lam mu R' c_w C_I)
    (hCI_pos : 0 < C_I) (hR0_lt : R0 < R')
    (hn_eq : naorThreshold mu R' c_w = naorThreshold mu R0 c_w)
    (hCI_hi0 : C_I < costNoInspect1 lam mu R0 c_w)
    (hno1_le' : costNoInspect1 lam mu R' c_w ≤ C_I)
    (hSW0_eq : cyanSocialWelfareClosedForm lam mu c_w C_I (naorThreshold mu R0 c_w) R0 =
      socialWelfare lam mu R0 c_w C_I)
    (hSW0_nn : 0 ≤ socialWelfare lam mu R0 c_w C_I) :
    socialWelfare lam mu R0 c_w C_I < socialWelfare lam mu R' c_w C_I := by
  have hb0 := hp0.toBase
  obtain ⟨hlam, hlmu, hcw, hmu, hR0_gt, hr_pos, hr1⟩ := baseParams_props hb0
  have hR0mu : c_w < R0 * mu := (div_lt_iff₀ hmu).1 hR0_gt
  have hR'mu : c_w < R' * mu := by nlinarith
  set n := naorThreshold mu R0 c_w
  set r := trafficIntensity lam mu
  have hn1 : 1 ≤ n := one_le_naorThreshold hcw hR0mu
  have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
  set R_2 := c_w * (n : ℝ) / mu + c_w / (mu - lam) - C_I / r ^ n
  have hR0_lt_R2 : R0 < R_2 := by
    rw [costNoInspect1_def] at hCI_hi0
    have hmul : C_I < (c_w * (n : ℝ) / mu + c_w / (mu - lam) - R0) * r ^ n := by
      change C_I < r ^ n * (c_w * (n : ℝ) / mu + c_w / (mu - lam) - R0) at hCI_hi0
      linarith only [hCI_hi0]
    have hdiv := (div_lt_iff₀ hrn_pos).2 hmul
    dsimp only [R_2]
    linarith only [hdiv]
  have hR2_le_R' : R_2 ≤ R' := by
    rw [costNoInspect1_def, hn_eq] at hno1_le'
    have hmul : (c_w * (n : ℝ) / mu + c_w / (mu - lam) - R') * r ^ n ≤ C_I := by
      change r ^ n * (c_w * (n : ℝ) / mu + c_w / (mu - lam) - R') ≤ C_I at hno1_le'
      linarith only [hno1_le']
    have hdiv := (le_div_iff₀ hrn_pos).2 hmul
    dsimp only [R_2]
    linarith only [hdiv]
  have hb_2 : IsValidBaseParams lam mu R_2 c_w :=
    isValidBaseParams_iff.mpr ⟨hlam, hlmu, hcw, by nlinarith⟩
  have hp_2 : IsValidParams lam mu R_2 c_w C_I :=
    isValidParams_iff.mpr ⟨hb_2, hCI_pos.le⟩
  have hn_2 : naorThreshold mu R_2 c_w = n := by
    refine (naorThreshold_eq_iff hcw hn1).2 ⟨?_, ?_⟩
    · have := naorThreshold_mul_lt hcw hR0mu
      nlinarith only [this, hR0_lt_R2, hmu]
    · have hle' := le_naorThreshold_add_one_mul hcw hR'mu
      rw [hn_eq] at hle'
      nlinarith only [hle', hR2_le_R', hmu]
  have hno1_2 : costNoInspect1 lam mu R_2 c_w = C_I := by
    rw [costNoInspect1_def, hn_2]
    dsimp only [R_2]
    change r ^ n * (c_w * (n : ℝ) / mu + c_w / (mu - lam) -
      (c_w * (n : ℝ) / mu + c_w / (mu - lam) - C_I / r ^ n)) = C_I
    field_simp [hrn_pos.ne']
    ring
  have hPJ_2 : noBalkEquilJoinProb lam mu R_2 c_w C_I = 1 :=
    (noBalkEquilJoinProb_bounds hp_2).2.1 hno1_2.symm
  have hR0_mem : R0 ∈ Set.Ioi (c_w * (n : ℝ) / mu) :=
    (div_lt_iff₀ hmu).2 (by linarith only [naorThreshold_mul_lt hcw hR0mu])
  have hR2_mem : R_2 ∈ Set.Ioi (c_w * (n : ℝ) / mu) := lt_trans hR0_mem hR0_lt_R2
  have hcf_lt := cyanSocialWelfareClosedForm_strictMonoOn hlam hlmu hcw hCI_pos hn1
    hR0_mem hR2_mem hR0_lt_R2
  have hcf2 := cyanSocialWelfare_eq_closedForm hp_2 hCI_pos
    (by rw [hPJ_2]; exact zero_le_one) (by rw [hPJ_2])
  rw [hPJ_2, sub_self, hn_2] at hcf2
  rw [hSW0_eq, ← hcf2] at hcf_lt
  have hUI01_2 : utilityInspect lam mu R_2 c_w C_I 0 1 = R_2 - c_w / (mu - lam) := by
    have hci := hno1_2
    rw [costNoInspect1_def, trafficIntensity_apply, hn_2] at hci
    rw [utilityInspect_zero_left hb_2 zero_le_one le_rfl, trafficIntensity_apply, mul_one, hn_2]
    have hmu_r : mu - lam = mu * (1 - lam / mu) := by field_simp [hmu.ne']
    have h1r : 1 - lam / mu ≠ 0 := by
      have : lam / mu < 1 := (div_lt_one hmu).2 hlmu
      linarith only [this]
    rw [← hci, hmu_r, pow_succ (lam / mu) n]
    field_simp [hmu.ne', h1r]
    ring
  have hS1' : c_w / (mu - lam) < R' := by linarith only [hcf_lt, hUI01_2, hSW0_nn, hR2_le_R']
  have hsw' := (socialWelfare_green_region hp' hS1' hno1_le').1
  linarith only [hcf_lt, hUI01_2, hsw', hR2_le_R']

private lemma theorem12_blue_case {lam mu R R' c_w C_I : ℝ}
    (hp : IsValidParams lam mu R c_w C_I) (hp' : IsValidParams lam mu R' c_w C_I)
    (hR_lt : R < R') (hn_eq : naorThreshold mu R' c_w = naorThreshold mu R c_w)
    (hCI_all : C_I ≤ costAllInspect lam mu R c_w) :
    socialWelfare lam mu R c_w C_I < socialWelfare lam mu R' c_w C_I := by
  have hb := hp.toBase
  have hb' := hp'.toBase
  obtain ⟨hlam, hlmu, hcw, hmu, hR_gt, hr_pos, hr1⟩ := baseParams_props hb
  have hRmu : c_w < R * mu := (div_lt_iff₀ hmu).1 hR_gt
  have hR'mu : c_w < R' * mu := by nlinarith
  have heq_b := (proposition8_all_inspect_equilibrium hp).1.1 hCI_all
  have hsw := (socialWelfare_eq_of_isNashEquilibrium hp heq_b).2.1 one_pos
  set r := trafficIntensity lam mu
  set n := naorThreshold mu R c_w
  have hn1 : 1 ≤ n := one_le_naorThreshold hcw hRmu
  have hden_ne : 1 - r ^ (n + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr1 (Nat.succ_ne_zero _))).ne'
  have hblue_diff : ∀ {R0 : ℝ} (hb0 : IsValidBaseParams lam mu R0 c_w)
      (hp0 : IsValidParams lam mu R0 c_w C_I),
      C_I ≤ costAllInspect lam mu R0 c_w → naorThreshold mu R0 c_w = n →
      socialWelfare lam mu R0 c_w C_I - socialWelfare lam mu R c_w C_I =
        (1 - r ^ n) / (1 - r ^ (n + 1)) * (R0 - R) := by
    intro R0 hb0 hp0 hCI0 hn0
    have heq0 := (proposition8_all_inspect_equilibrium hp0).1.1 hCI0
    have hsw0 := (socialWelfare_eq_of_isNashEquilibrium hp0 heq0).2.1 one_pos
    rw [hsw0, hsw, utilityInspect_one_zero hb0, utilityInspect_one_zero hb, hn0]
    change (R0 * (1 - r ^ n) / (1 - r ^ (n + 1)) -
        c_w * (1 + (n : ℝ) * r ^ (n + 1) - ((n : ℝ) + 1) * r ^ n) /
          ((mu - lam) * (1 - r ^ (n + 1))) - C_I) -
      (R * (1 - r ^ n) / (1 - r ^ (n + 1)) -
        c_w * (1 + (n : ℝ) * r ^ (n + 1) - ((n : ℝ) + 1) * r ^ n) /
          ((mu - lam) * (1 - r ^ (n + 1))) - C_I) =
      (1 - r ^ n) / (1 - r ^ (n + 1)) * (R0 - R)
    field_simp [hden_ne, (sub_pos.mpr hlmu).ne']
    ring
  have hcoef_b_pos : 0 < (1 - r ^ n) / (1 - r ^ (n + 1)) :=
    div_pos (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr1 (by omega)))
      (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr1 (Nat.succ_ne_zero _)))
  by_cases hCI_all' : C_I ≤ costAllInspect lam mu R' c_w
  · have hdiff := hblue_diff hb' hp' hCI_all' hn_eq
    linarith only [hdiff, mul_pos hcoef_b_pos (sub_pos.mpr hR_lt)]
  · have hCI_gt_all' : costAllInspect lam mu R' c_w < C_I := not_le.mp hCI_all'
    set Rb := c_w * (2 / mu - 1 / (mu + lam))
    have hRb_lt_R' : Rb < R' := by
      by_contra hle
      have hR'_le := not_lt.mp hle
      have hR_le := le_trans hR_lt.le hR'_le
      have hc1 : costAllInspect lam mu R c_w = costAllInspect3 lam mu R c_w := by
        rw [costAllInspect_def, ite_eq_left hR_le]
      have hc2 : costAllInspect lam mu R' c_w = costAllInspect3 lam mu R' c_w := by
        rw [costAllInspect_def, ite_eq_left hR'_le]
      have h3 := (costAllInspect3_props (c_w := c_w) hlam hmu).2 hR_lt
      change costAllInspect3 lam mu R c_w < costAllInspect3 lam mu R' c_w at h3
      linarith only [hCI_all, hCI_gt_all', hc1, hc2, h3]
    have hCI_gt_12' : costAllInspect12 lam mu R' c_w < C_I := by
      rwa [costAllInspect_def, ite_eq_right (not_le.mpr hRb_lt_R')] at hCI_gt_all'
    have hCI_pos : 0 < C_I :=
      lt_of_le_of_lt (costAllInspect12_nonneg_and_eq_zero_iff hb').1 hCI_gt_12'
    set R1 := max R Rb
    have hR_le_R1 : R ≤ R1 := le_max_left R Rb
    have hRb_le_R1 : Rb ≤ R1 := le_max_right R Rb
    have hR1_lt_R' : R1 < R' := max_lt hR_lt hRb_lt_R'
    have hn_eq_of_bw : ∀ {R0 : ℝ}, R ≤ R0 → R0 ≤ R' → naorThreshold mu R0 c_w = n := by
      intro R0 hlo hhi
      refine (naorThreshold_eq_iff hcw hn1).2 ⟨?_, ?_⟩
      · nlinarith only [naorThreshold_mul_lt hcw hRmu, hlo, hmu]
      · have hle' := le_naorThreshold_add_one_mul hcw hR'mu
        rw [hn_eq] at hle'
        nlinarith only [hle', hhi, hmu]
    have hCI_le_12_R1 : C_I ≤ costAllInspect12 lam mu R1 c_w := by
      by_cases hR3 : R ≤ Rb
      · have hR1_eq : R1 = Rb := max_eq_right hR3
        have hcR : costAllInspect lam mu R c_w = costAllInspect3 lam mu R c_w := by
          rw [costAllInspect_def, ite_eq_left hR3]
        have h3_le : costAllInspect3 lam mu R c_w ≤ costAllInspect3 lam mu Rb c_w :=
          (costAllInspect3_props hlam hmu).2.monotone hR3
        have h3_eq := costAllInspect3_eq_costAllInspect12_at_boundary hlam hlmu hcw
        rw [hR1_eq]
        linarith only [hCI_all, hcR, h3_le, h3_eq]
      · have hR1_eq : R1 = R := max_eq_left (not_le.mp hR3).le
        have hcR : costAllInspect lam mu R c_w = costAllInspect12 lam mu R c_w := by
          rw [costAllInspect_def, ite_eq_right hR3]
        rw [hR1_eq]
        linarith only [hCI_all, hcR]
    set c12 := (1 - r) * r ^ n / (1 - r ^ (n + 1))
    have hc12_pos : 0 < c12 :=
      div_pos (mul_pos (sub_pos.mpr hr1) (pow_pos hr_pos n))
        (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr1 (Nat.succ_ne_zero n)))
    have hc12_eq : ∀ {R0 : ℝ}, naorThreshold mu R0 c_w = n →
        costAllInspect12 lam mu R0 c_w = c12 * (c_w * (n : ℝ) / mu + c_w / mu - R0) := by
      intro R0 hn0
      rw [costAllInspect12_def, hn0]
    set R_star := c_w * (n : ℝ) / mu + c_w / mu - C_I / c12
    have hR1_le_star : R1 ≤ R_star := by
      rw [hc12_eq (hn_eq_of_bw hR_le_R1 hR1_lt_R'.le), mul_comm] at hCI_le_12_R1
      have hdiv := (div_le_iff₀ hc12_pos).2 hCI_le_12_R1
      dsimp only [R_star]; linarith only [hdiv]
    have hstar_lt_R' : R_star < R' := by
      rw [hc12_eq hn_eq, mul_comm] at hCI_gt_12'
      have hdiv := (lt_div_iff₀ hc12_pos).2 hCI_gt_12'
      dsimp only [R_star]; linarith only [hdiv]
    have hR_le_star : R ≤ R_star := le_trans hR_le_R1 hR1_le_star
    have hRb_le_star : Rb ≤ R_star := le_trans hRb_le_R1 hR1_le_star
    have hb_star : IsValidBaseParams lam mu R_star c_w :=
      isValidBaseParams_iff.mpr ⟨hlam, hlmu, hcw, by nlinarith⟩
    have hp_star : IsValidParams lam mu R_star c_w C_I :=
      isValidParams_iff.mpr ⟨hb_star, hCI_pos.le⟩
    have hn_star : naorThreshold mu R_star c_w = n :=
      hn_eq_of_bw hR_le_star hstar_lt_R'.le
    have h12_star : costAllInspect12 lam mu R_star c_w = C_I := by
      rw [hc12_eq hn_star]
      dsimp only [R_star]
      field_simp [hc12_pos.ne']
      ring
    have hCI_le_all_star : C_I ≤ costAllInspect lam mu R_star c_w := by
      rw [costAllInspect_def]
      split_ifs with hle
      · have h_eq : R_star = Rb := le_antisymm hle hRb_le_star
        rw [h_eq]
        dsimp only [Rb]
        rw [costAllInspect3_eq_costAllInspect12_at_boundary hlam hlmu hcw]
        change C_I ≤ costAllInspect12 lam mu Rb c_w
        rw [← h_eq, h12_star]
      · exact h12_star.ge
    have hsw_star_diff := hblue_diff hb_star hp_star hCI_le_all_star hn_star
    have hsw_le_star : socialWelfare lam mu R c_w C_I ≤ socialWelfare lam mu R_star c_w C_I := by
      linarith only [hsw_star_diff, mul_nonneg hcoef_b_pos.le (sub_nonneg.mpr hR_le_star)]
    have heq_star := (proposition8_all_inspect_equilibrium hp_star).1.1 hCI_le_all_star
    have hsw_star_eq := (socialWelfare_eq_of_isNashEquilibrium hp_star heq_star).2.1 one_pos
    have hsw_star_nn : 0 ≤ socialWelfare lam mu R_star c_w C_I :=
      (socialWelfare_eq_of_isNashEquilibrium hp_star heq_star).2.2.2.2
    have hPJ_star : noBalkEquilJoinProb lam mu R_star c_w C_I = 0 :=
      (noBalkEquilJoinProb_bounds hp_star).1 h12_star.symm
    have hcf_star :
        cyanSocialWelfareClosedForm lam mu c_w C_I n R_star =
          socialWelfare lam mu R_star c_w C_I := by
      have hcf := cyanSocialWelfare_eq_closedForm hp_star hCI_pos
        (by rw [hPJ_star]) (by rw [hPJ_star]; exact zero_le_one)
      rw [hPJ_star, sub_zero, hn_star] at hcf
      linarith only [hcf, hsw_star_eq]
    have hCI_hi_star : C_I < costNoInspect1 lam mu R_star c_w := by
      have hUD0 : utilityDiff lam mu R_star c_w C_I 1 0 = 0 := by
        simpa using (utilityDiff_noBalk_eq_zero_iff hp_star le_rfl zero_le_one).2 hPJ_star.symm
      have hUD_lt := corollary3_utilityDiff_mono_c (C_I := C_I) hb_star
        (isValidStrategy_iff.mpr ⟨zero_le_one, le_rfl, by norm_num⟩) one_pos
        (isValidStrategy_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩)
      rw [sub_self, zero_add] at hUD_lt
      by_contra hle
      have hle_ui := (costNoInspect1_le_iff_utilityInspect_le_utilityJoin hb_star).1
        (not_lt.mp hle)
      simp only [utilityDiff_def] at hUD_lt hUD0
      linarith only [hUD_lt, hUD0, hle_ui]
    by_cases hCI_hi' : C_I < costNoInspect1 lam mu R' c_w
    · obtain ⟨_, _, hPJ'_pos, hPJ'_lt1⟩ := noBalkEquilJoinProb_bounds hp'
      set P_J' := noBalkEquilJoinProb lam mu R' c_w C_I
      have hpos' := hPJ'_pos hCI_gt_12'
      have hlt1' := hPJ'_lt1 hCI_hi'
      have hstar_mem : R_star ∈ Set.Ioi (c_w * (n : ℝ) / mu) := by
        rw [Set.mem_Ioi, div_lt_iff₀ hmu]
        have := naorThreshold_mul_lt hcw (by nlinarith : c_w < R_star * mu)
        rwa [hn_star, mul_comm] at this
      have hR'_mem : R' ∈ Set.Ioi (c_w * (n : ℝ) / mu) := lt_trans hstar_mem hstar_lt_R'
      have hcf_lt := (cyanSocialWelfareClosedForm_strictMonoOn hlam hlmu hcw hCI_pos hn1)
        hstar_mem hR'_mem hstar_lt_R'
      have hcf' := cyanSocialWelfare_eq_closedForm hp' hCI_pos hpos'.le hlt1'.le
      rw [hn_eq] at hcf'
      rw [hcf_star, ← hcf'] at hcf_lt
      obtain ⟨_, _, heq_c'⟩ := noBalk_interior_isNashEquilibrium hp' hCI_gt_12' hCI_hi'
        (by linarith only [hsw_star_nn, hcf_lt])
      have hsw'_eq := (socialWelfare_eq_of_isNashEquilibrium hp' heq_c').2.1 (sub_pos.mpr hlt1')
      linarith only [hsw_le_star, hcf_lt, hsw'_eq]
    · have hno1_le' : costNoInspect1 lam mu R' c_w ≤ C_I := not_lt.mp hCI_hi'
      have hlt := cyan_to_green_inc_reward hp_star hp' hCI_pos hstar_lt_R'
        (by rw [hn_star, hn_eq]) hCI_hi_star hno1_le' (by rwa [hn_star]) hsw_star_nn
      exact lt_of_le_of_lt hsw_le_star hlt

private lemma theorem12_noInspect_noBalk_case {lam mu R R' c_w C_I : ℝ}
    (hp : IsValidParams lam mu R c_w C_I) (hp' : IsValidParams lam mu R' c_w C_I)
    (hR_lt : R < R') (hCI_no : costNoInspect lam mu R c_w ≤ C_I)
    (hB0 : balkProb (equilStrategy lam mu R c_w C_I).1
      (equilStrategy lam mu R c_w C_I).2 = 0) :
    socialWelfare lam mu R c_w C_I < socialWelfare lam mu R' c_w C_I := by
  have hb := hp.toBase
  obtain ⟨hlam, hlmu, hcw, hmu, hR_gt, _, _⟩ := baseParams_props hb
  have hR'_gt : c_w / mu < R' := lt_trans hR_gt hR_lt
  by_cases hS1 : c_w / (mu - lam) < R
  · have hCI_no1 : costNoInspect1 lam mu R c_w ≤ C_I := by
      rwa [costNoInspect_def, ite_eq_right (not_le.mpr hS1)] at hCI_no
    have hlt := (socialWelfare_green_region hp hS1 hCI_no1).2.1 R' hR_lt
    linarith only [hlt, sub_pos.mpr hR_lt]
  · have hR_le := not_lt.mp hS1
    have heq := equilStrategy_spec hp
    have hPJ_eq := ((proposition7_no_inspect_equilibrium hp).2.1 hCI_no).2 hR_le
    have hq_eq := nashEquilibrium_unique hb heq hPJ_eq
    rw [balkProb_apply, hq_eq.1, hq_eq.2] at hB0
    have hPJ1 : blindJoinEquilNoInspect lam mu R c_w = 1 := by linarith only [hB0]
    have hR_eq : R = c_w / (mu - lam) := by
      rw [blindJoinEquilNoInspect_apply] at hPJ1
      have hml : 0 < mu - lam := sub_pos.mpr hlmu
      have hmul1 := (div_eq_one_iff_eq (mul_pos hb.reward_pos hlam).ne').mp hPJ1
      refine le_antisymm hR_le ?_
      rw [div_le_iff₀ hml]
      linarith only [hmul1, show R * (mu - lam) = R * mu - R * lam by ring]
    have hsw0 := (socialWelfare_eq_of_isNashEquilibrium hp hPJ_eq).2.2.1
      (by rw [hPJ1]; exact one_pos)
    rw [hPJ1, utilityJoin_zero_left hb zero_le_one le_rfl, mul_one, hR_eq, sub_self,
      ← hR_eq] at hsw0
    have hS1' : c_w / (mu - lam) < R' := hR_eq ▸ hR_lt
    have hCI_no1 : costNoInspect1 lam mu R c_w ≤ C_I := by
      rw [hR_eq] at hCI_no ⊢
      rwa [costNoInspect_def, ite_eq_left le_rfl,
        ← costNoInspect1_eq_costNoInspect23_at_boundary hlam hlmu hcw] at hCI_no
    have hanti1 := costNoInspect1_strictAntiOn hlam hlmu hcw hR_gt hR'_gt hR_lt
    change costNoInspect1 lam mu R' c_w < costNoInspect1 lam mu R c_w at hanti1
    have hsw' := (socialWelfare_green_region hp' hS1' (le_trans hanti1.le hCI_no1)).1
    rw [hsw0, hsw']
    exact sub_pos.mpr hS1'

private lemma theorem12_cyan_case {lam mu R R' c_w C_I : ℝ}
    (hp : IsValidParams lam mu R c_w C_I) (hp' : IsValidParams lam mu R' c_w C_I)
    (hR_lt : R < R') (hn_eq : naorThreshold mu R' c_w = naorThreshold mu R c_w)
    (hCI_gt_all : costAllInspect lam mu R c_w < C_I)
    (hCI_lt_no : C_I < costNoInspect lam mu R c_w)
    (hB0 : balkProb (equilStrategy lam mu R c_w C_I).1
      (equilStrategy lam mu R c_w C_I).2 = 0) :
    socialWelfare lam mu R c_w C_I < socialWelfare lam mu R' c_w C_I := by
  have hb := hp.toBase
  obtain ⟨hlam, hlmu, hcw, hmu, hR_gt, _, _⟩ := baseParams_props hb
  have heq := equilStrategy_spec hp
  set q := equilStrategy lam mu R c_w C_I
  have hs := isValidStrategy_iff.mp ((isNashEquilibrium_def lam mu R c_w C_I q.1 q.2).mp heq).1
  have hsum1 : q.1 + q.2 = 1 := by rw [balkProb_apply] at hB0; linarith only [hB0]
  have hCI_lo12 : costAllInspect12 lam mu R c_w < C_I := by
    by_cases hR3 : R ≤ c_w * (2 / mu - 1 / (mu + lam))
    · exfalso
      have hS3 := scenario3_iff.mpr ⟨hR_gt, hR3⟩
      have hne1 := (proposition6_scenario3_iff hb).2 hS3
      have hCI3 : costAllInspect3 lam mu R c_w < C_I := by
        rwa [costAllInspect_def, ite_eq_left hR3] at hCI_gt_all
      have hUI10_neg : utilityInspect lam mu R c_w C_I 1 0 < 0 :=
        not_le.mp fun h ↦
          not_le.mpr hCI3 ((le_costAllInspect3_iff_zero_le_utilityInspect hb hne1).2 h)
      have hUJ10_le : utilityJoin lam mu R c_w 1 0 ≤ 0 :=
        ((proposition6_scenario3_iff hb).1).2 hS3
      have heq_raw := (isNashEquilibrium_def lam mu R c_w C_I q.1 q.2).mp heq
      rcases eq_or_lt_of_le hs.2.1 with hq2_0 | hq2_pos
      · have hq1_1 : q.1 = 1 := by linarith only [hsum1, hq2_0]
        have hUI_ge := (heq_raw.2.1 (by linarith only [hq1_1])).2
        rw [hq1_1, ← hq2_0] at hUI_ge
        linarith only [hUI10_neg, hUI_ge]
      · have hm := (lemma2_utilityJoin_mono hb
          (isValidStrategy_iff.mpr ⟨zero_le_one, le_rfl, by norm_num⟩) hq2_pos).2.2
          (isValidStrategy_iff.mpr ⟨sub_nonneg.mpr (by linarith only [hs.1, hsum1]),
            by linarith only [hs.2.1], by linarith only⟩)
        have hq1_eq : 1 - q.2 = q.1 := by linarith only [hsum1]
        have hq2_eq : 0 + q.2 = q.2 := zero_add _
        rw [hq1_eq, hq2_eq] at hm
        have hUJ_ge := (heq_raw.2.2.1 hq2_pos).2
        linarith only [hUJ10_le, hm, hUJ_ge]
    · rwa [costAllInspect_def, ite_eq_right hR3] at hCI_gt_all
  have hCI_hi1 : C_I < costNoInspect1 lam mu R c_w :=
    lt_of_lt_of_le hCI_lt_no (costNoInspect_le_costNoInspect1 hb)
  obtain ⟨_, _, hPJ_pos, hPJ_lt1⟩ := noBalkEquilJoinProb_bounds hp
  set P_J := noBalkEquilJoinProb lam mu R c_w C_I
  have hpos := hPJ_pos hCI_lo12
  have hlt1 := hPJ_lt1 hCI_hi1
  have hUI_nonneg : 0 ≤ utilityInspect lam mu R c_w C_I (1 - P_J) P_J := by
    by_contra hneg
    have hUI_neg : utilityInspect lam mu R c_w C_I (1 - P_J) P_J < 0 := not_le.mp hneg
    have heq_raw := (isNashEquilibrium_def lam mu R c_w C_I q.1 q.2).mp heq
    have hq1_eq : q.1 = 1 - q.2 := by linarith only [hsum1]
    have hUD_q0 : utilityDiff lam mu R c_w C_I (1 - q.2) q.2 = 0 := by
      rw [utilityDiff_def]
      rcases eq_or_lt_of_le hs.1 with hq1_0 | hq1_pos
      · have hq2_1 : q.2 = 1 := by linarith only [hsum1, hq1_0]
        have hle_01 : utilityInspect lam mu R c_w C_I 0 1 ≤ utilityJoin lam mu R c_w 0 1 := by
          have hraw := (heq_raw.2.2.1 (by linarith only [hq2_1])).1
          rwa [← hq1_0, hq2_1] at hraw
        have hno1_le : costNoInspect1 lam mu R c_w ≤ C_I :=
          (costNoInspect1_le_iff_utilityInspect_le_utilityJoin hb).2 hle_01
        linarith only [hCI_hi1, hno1_le]
      · rcases eq_or_lt_of_le hs.2.1 with hq2_0 | hq2_pos
        · exfalso
          have hq1_1 : q.1 = 1 := by linarith only [hsum1, hq2_0]
          have heq10 : IsNashEquilibrium lam mu R c_w C_I 1 0 := by
            rw [← hq1_1, hq2_0]; exact heq
          have hle := (proposition8_all_inspect_equilibrium hp).1.2 heq10
          linarith only [hCI_gt_all, hle]
        · have hle1 := (heq_raw.2.1 hq1_pos).1
          have hle2 := (heq_raw.2.2.1 hq2_pos).1
          rw [← hq1_eq]
          linarith only [hle1, hle2]
    have hq2_eq : q.2 = P_J :=
      (utilityDiff_noBalk_eq_zero_iff hp hs.2.1 (by linarith only [hs.1, hsum1])).1 hUD_q0
    have hq1_pos : 0 < q.1 := by
      by_contra hle
      have hq1_0 : q.1 = 0 := le_antisymm (not_lt.mp hle) hs.1
      have hq2_1 : q.2 = 1 := by linarith only [hsum1, hq1_0]
      linarith only [hq2_eq, hq2_1, hlt1]
    have hUI_ge := (heq_raw.2.1 hq1_pos).2
    rw [hq1_eq, hq2_eq] at hUI_ge
    linarith only [hUI_neg, hUI_ge]
  by_cases hCI_hi' : C_I < costNoInspect1 lam mu R' c_w
  · have hlt := (theorem12_cyan_inc_reward_no_threshold_cross hp hCI_lo12 hCI_hi1 hCI_hi'
      hUI_nonneg hR_lt hn_eq).1
    linarith only [hlt]
  · have hno1_le' : costNoInspect1 lam mu R' c_w ≤ C_I := not_lt.mp hCI_hi'
    have hCI_pos : 0 < C_I :=
      lt_of_le_of_lt (costAllInspect12_nonneg_and_eq_zero_iff hb).1 hCI_lo12
    obtain ⟨_, _, heq_c⟩ := noBalk_interior_isNashEquilibrium hp hCI_lo12 hCI_hi1 hUI_nonneg
    have hsw_c := (socialWelfare_eq_of_isNashEquilibrium hp heq_c).2.1 (sub_pos.mpr hlt1)
    have hsw_nn := (socialWelfare_eq_of_isNashEquilibrium hp heq_c).2.2.2.2
    have hcf := cyanSocialWelfare_eq_closedForm hp hCI_pos hpos.le hlt1.le
    rw [← hsw_c] at hcf
    exact cyan_to_green_inc_reward hp hp' hCI_pos hR_lt hn_eq hCI_hi1 hno1_le' hcf.symm hsw_nn

/-- Theorem 12 (`prop:inc_rew_no_thres_cross`, global): across all valid parameter regimes, any
increase in `R` that does not increase `n_e` (`naorThreshold mu R' c_w = naorThreshold mu R c_w`)
preserves `SW(R) ≤ SW(R')`, and strictly increases `SW` whenever `P_B^* = 0` at `R`. -/
theorem theorem12_inc_reward_no_threshold_cross {lam mu R R' c_w C_I : ℝ}
    (hp : IsValidParams lam mu R c_w C_I)
    (hR_lt : R < R') (hn_eq : naorThreshold mu R' c_w = naorThreshold mu R c_w) :
    socialWelfare lam mu R c_w C_I ≤ socialWelfare lam mu R' c_w C_I ∧
    (balkProb (equilStrategy lam mu R c_w C_I).1 (equilStrategy lam mu R c_w C_I).2 = 0 →
      socialWelfare lam mu R c_w C_I < socialWelfare lam mu R' c_w C_I) := by
  have hb := hp.toBase
  obtain ⟨hlam, hlmu, hcw, hmu, hR_gt, _, _⟩ := baseParams_props hb
  have hR'_gt : c_w / mu < R' := lt_trans hR_gt hR_lt
  have hb' : IsValidBaseParams lam mu R' c_w :=
    isValidBaseParams_iff.mpr ⟨hlam, hlmu, hcw, (div_lt_iff₀ hmu).1 hR'_gt⟩
  have hp' : IsValidParams lam mu R' c_w C_I :=
    isValidParams_iff.mpr ⟨hb', (isValidParams_iff.mp hp).2⟩
  have heq := equilStrategy_spec hp
  have heq' := equilStrategy_spec hp'
  set q := equilStrategy lam mu R c_w C_I
  have hs := isValidStrategy_iff.mp ((isNashEquilibrium_def lam mu R c_w C_I q.1 q.2).mp heq).1
  by_cases hB_pos : 0 < balkProb q.1 q.2
  · rw [(socialWelfare_eq_of_isNashEquilibrium hp heq).2.2.2.1 hB_pos]
    exact ⟨(socialWelfare_eq_of_isNashEquilibrium hp' heq').2.2.2.2,
      fun h0 ↦ False.elim (lt_irrefl 0 (h0 ▸ hB_pos))⟩
  · have hB0 : balkProb q.1 q.2 = 0 := by
      rw [balkProb_apply] at hB_pos ⊢; linarith only [hB_pos, hs.2.2]
    have hlt : socialWelfare lam mu R c_w C_I < socialWelfare lam mu R' c_w C_I := by
      by_cases hCI_all : C_I ≤ costAllInspect lam mu R c_w
      · exact theorem12_blue_case hp hp' hR_lt hn_eq hCI_all
      · by_cases hCI_no : costNoInspect lam mu R c_w ≤ C_I
        · exact theorem12_noInspect_noBalk_case hp hp' hR_lt hCI_no hB0
        · exact theorem12_cyan_case hp hp' hR_lt hn_eq (not_le.mp hCI_all) (not_le.mp hCI_no) hB0
    exact ⟨hlt.le, fun _ ↦ hlt⟩

/-! ### Section 5.3: Corollary 14 (`corol:incRdecSW`) -/

/-- Corollary 14 (`corol:incRdecSW`): it is possible for an increase in the reward `R` to strictly
decrease social welfare when the optimal threshold `n_e` increases as a result. Witness:
`λ = 1/2, μ = 1, c_w = 1, C_I = 16/3379`, increasing `R` from `R_1 = 3` (`n_e = 2`,
`SW = 4789/3379`) to `R_2 = 3001/1000` (`n_e = 3`,
`SW ≤ U_I(1, 0) = 10007/7500 - 16/3379 < 4789/3379`). -/
theorem corollary14_incR_decSW :
    ∃ lam mu R1 R2 c_w C_I : ℝ,
      IsValidParams lam mu R1 c_w C_I ∧
      IsValidParams lam mu R2 c_w C_I ∧
      R1 < R2 ∧
      naorThreshold mu R1 c_w < naorThreshold mu R2 c_w ∧
      socialWelfare lam mu R2 c_w C_I < socialWelfare lam mu R1 c_w C_I := by
  refine ⟨1 / 2, 1, 3, 3001 / 1000, 1, 16 / 3379, ?_, ?_, by norm_num, ?_, ?_⟩
  · exact isValidParams_iff.mpr
      ⟨isValidBaseParams_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact isValidParams_iff.mpr
      ⟨isValidBaseParams_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · have hn1 : naorThreshold 1 3 1 = 2 :=
      (naorThreshold_eq_iff (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩
    have hn2 : naorThreshold 1 (3001 / 1000) 1 = 3 :=
      (naorThreshold_eq_iff (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩
    omega
  · have hb1 : IsValidBaseParams (1 / 2) 1 3 1 :=
      isValidBaseParams_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    have hp1 : IsValidParams (1 / 2) 1 3 1 (16 / 3379) :=
      isValidParams_iff.mpr ⟨hb1, by norm_num⟩
    have hb2 : IsValidBaseParams (1 / 2) 1 (3001 / 1000) 1 :=
      isValidBaseParams_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    have hp2 : IsValidParams (1 / 2) 1 (3001 / 1000) 1 (16 / 3379) :=
      isValidParams_iff.mpr ⟨hb2, by norm_num⟩
    have hn1 : naorThreshold 1 3 1 = 2 :=
      (naorThreshold_eq_iff (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩
    have hn2 : naorThreshold 1 (3001 / 1000) 1 = 3 :=
      (naorThreshold_eq_iff (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩
    have hs1 : IsValidStrategy (15 / 16) (1 / 16) :=
      isValidStrategy_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩
    have hUI1 : utilityInspect (1 / 2) 1 3 1 (16 / 3379) (15 / 16) (1 / 16) = 4789 / 3379 := by
      rw [utilityInspect_eq hb1 hs1, hn1]
      simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, Nat.cast_ofNat]
      norm_num
    have hUD1 : utilityDiff (1 / 2) 1 3 1 (16 / 3379) (15 / 16) (1 / 16) = 0 := by
      rw [utilityDiff_eq hb1 hs1, hn1]
      simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, Nat.cast_ofNat]
      norm_num
    have hUJ1 : utilityJoin (1 / 2) 1 3 1 (15 / 16) (1 / 16) = 4789 / 3379 := by
      rw [utilityDiff_def] at hUD1; linarith
    have heq1 : IsNashEquilibrium (1 / 2) 1 3 1 (16 / 3379) (15 / 16) (1 / 16) :=
      (isNashEquilibrium_def (1 / 2) 1 3 1 (16 / 3379) (15 / 16) (1 / 16)).mpr
        ⟨hs1, fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ ⟨by linarith, by linarith⟩,
          fun hB ↦ by rw [balkProb_apply] at hB; linarith⟩
    have hsw1 : socialWelfare (1 / 2) 1 3 1 (16 / 3379) = 4789 / 3379 := by
      rw [(socialWelfare_eq_of_isNashEquilibrium hp1 heq1).2.1 (by norm_num), hUI1]
    have hUI2_10 : utilityInspect (1 / 2) 1 (3001 / 1000) 1 (16 / 3379) 1 0 =
        10007 / 7500 - 16 / 3379 := by
      rw [utilityInspect_one_zero hb2, hn2]
      simp only [trafficIntensity_apply, Nat.cast_ofNat]
      norm_num
    have heq2 := equilStrategy_spec hp2
    set q2 := equilStrategy (1 / 2) 1 (3001 / 1000) 1 (16 / 3379)
    have heq2_raw := (isNashEquilibrium_def (1 / 2) 1 (3001 / 1000) 1 (16 / 3379) q2.1 q2.2).mp heq2
    have hs2 := isValidStrategy_iff.mp heq2_raw.1
    have hsw2_le : socialWelfare (1 / 2) 1 (3001 / 1000) 1 (16 / 3379) ≤
        10007 / 7500 - 16 / 3379 := by
      by_cases hB2 : 0 < balkProb q2.1 q2.2
      · rw [(socialWelfare_eq_of_isNashEquilibrium hp2 heq2).2.2.2.1 hB2]
        norm_num
      · rw [balkProb_apply] at hB2
        have hsum2 : q2.1 + q2.2 = 1 := by linarith
        by_cases hq2_1 : q2.1 = 0
        · have hq2_2 : q2.2 = 1 := by linarith
          rw [(socialWelfare_eq_of_isNashEquilibrium hp2 heq2).2.2.1 (by linarith),
            hq2_1, hq2_2, utilityJoin_zero_left hb2 zero_le_one le_rfl]
          norm_num
        · have hq2_1_pos : 0 < q2.1 := lt_of_le_of_ne hs2.1 (Ne.symm hq2_1)
          rw [(socialWelfare_eq_of_isNashEquilibrium hp2 heq2).2.1 hq2_1_pos]
          rcases eq_or_lt_of_le hs2.2.1 with hq2_2_0 | hq2_2_pos
          · have hq2_1_1 : q2.1 = 1 := by linarith
            rw [hq2_1_1, ← hq2_2_0, hUI2_10]
          · have hm := (lemma2_utilityInspect_mono hb2
              (isValidStrategy_iff.mpr ⟨zero_le_one, le_rfl, by norm_num⟩)
              hq2_2_pos (C_I := 16 / 3379)).2.2
              (isValidStrategy_iff.mpr ⟨sub_nonneg.mpr (by linarith [hs2.1, hs2.2.2]),
                by linarith [hs2.2.1], by linarith⟩)
            have h1 : 1 - q2.2 = q2.1 := by linarith
            rw [zero_add, h1, hUI2_10] at hm
            exact hm.le
    linarith

end

end Papers.arxiv_2503_13232
