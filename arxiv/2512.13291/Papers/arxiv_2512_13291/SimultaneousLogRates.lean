module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Junquera, "A non-local quenching
   system with coupled and uncoupled singular absorption terms", arXiv:2512.13291,
   https://arxiv.org/abs/2512.13291. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13291.SimultaneousRates
public import Papers.arxiv_2512_13291.SimultaneousSubcriticalRates

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Simultaneous Quenching Rates: Logarithmic Borderline Regimes & Unified Theorem 1.4

This module proves the borderline logarithmic cases (ii) and (iii) of Theorem 1.4
(`lema.qrate.sim`) of `arXiv:2512.13291v1`, together with the unified five-case statement:

* `Papers.arxiv_2512_13291.simultaneous_quenching_rate_case_ii`: when
  $p - \beta > 1 = q - \alpha$,
  $$u(x_u(t), t) \sim (T - t)^{\frac{1}{1+\alpha}}
      |\log(T - t)|^{\frac{p}{(p - 1 - \beta)(1 + \alpha)}}, \qquad
    v(x_u(t), t) \sim |\log(T - t)|^{\frac{1}{1 - p + \beta}},$$
  and the identical rates hold along $x_v(t)$ (correcting the sign typo $(1 - p - \beta)$ in
  the paper's printed exponent; see `Papers/arxiv_2512_13291/README.md` (`## Formalization Notes`)).
* `Papers.arxiv_2512_13291.simultaneous_quenching_rate_case_iii`: when
  $p - \beta = 1 < q - \alpha$,
  $$u(x_u(t), t) \sim |\log(T - t)|^{\frac{1}{1 - q + \alpha}}, \qquad
    v(x_u(t), t) \sim (T - t)^{\frac{1}{1+\beta}}
      |\log(T - t)|^{\frac{q}{(q - 1 - \alpha)(1 + \beta)}},$$
  and the identical rates hold along $x_v(t)$.
* `Papers.arxiv_2512_13291.simultaneous_quenching_rate`: unified statement combining cases
  (i)–(v) of Theorem 1.4 (`lema.qrate.sim`).

## Source correspondence

* `quenching_system_with_extra_terms_251021.tex`
  (`arXiv:2512.13291v1`): Section 1 (Theorem 1.4 / `lema.qrate.sim`, lines 229–273) and
  Section 5 (lines 921–975).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_2512_13291

section LogarithmicHelpers

private lemma rpow_neg_log_le_const_rpow_neg {y κ δ : ℝ}
    (hy : 0 < y) (hy1 : y ≤ Real.exp (-1)) (hκ : 0 < κ) (hδ : 0 < δ) :
    (-Real.log y) ^ κ ≤ (κ / δ) ^ κ * y ^ (-δ) := by
  have hlog_le : Real.log y ≤ -1 := by
    calc Real.log y ≤ Real.log (Real.exp (-1)) := Real.log_le_log hy hy1
      _ = -1 := Real.log_exp (-1)
  have hneg_pos : 0 < -Real.log y := by linarith
  have hz_pos : 0 < y ^ (-δ / κ) := Real.rpow_pos_of_pos hy _
  have hlog_z : Real.log (y ^ (-δ / κ)) ≤ y ^ (-δ / κ) :=
    (Real.log_le_sub_one_of_pos hz_pos).trans (by linarith)
  rw [Real.log_rpow hy] at hlog_z
  have hlin : -Real.log y ≤ (κ / δ) * y ^ (-δ / κ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_z (div_nonneg hκ.le hδ.le)
    have hcancel : (κ / δ) * (-δ / κ * Real.log y) = -Real.log y := by
      field_simp [hκ.ne', hδ.ne']
    rwa [hcancel] at hmul
  have hpow := Real.rpow_le_rpow hneg_pos.le hlin hκ.le
  rw [Real.mul_rpow (div_nonneg hκ.le hδ.le) hz_pos.le, ← Real.rpow_mul hy.le] at hpow
  have hexp : -δ / κ * κ = -δ := by field_simp [hκ.ne']
  rwa [hexp] at hpow

private lemma integral_neg_log_rpow_bounds {T_fin κ t s : ℝ}
    (hκ : 0 < κ) (hts : t ≤ s) (hsT : s < T_fin)
    (ht_small : T_fin - t ≤ Real.exp (-(2 * κ + 1))) :
    (s - t) * (-Real.log (T_fin - t)) ^ κ ≤
      ∫ τ in t..s, (-Real.log (T_fin - τ)) ^ κ ∧
    ∫ τ in t..s, (-Real.log (T_fin - τ)) ^ κ ≤
      2 * (T_fin - t) * (-Real.log (T_fin - t)) ^ κ := by
  have hLt_ge : 2 * κ + 1 ≤ -Real.log (T_fin - t) := by
    have h1 := Real.log_le_log (sub_pos.mpr (hts.trans_lt hsT)) ht_small
    rw [Real.log_exp] at h1
    linarith
  have hLt_pos : 0 < -Real.log (T_fin - t) := by linarith
  have hL_ge : ∀ τ ∈ Set.Icc t s, 2 * κ + 1 ≤ -Real.log (T_fin - τ) := by
    intro τ hτ
    have hτT : 0 < T_fin - τ := sub_pos.mpr (hτ.2.trans_lt hsT)
    have h1 := Real.log_le_log hτT (by linarith [hτ.1] : T_fin - τ ≤ T_fin - t)
    linarith
  have hcont_L : ContinuousOn (fun τ ↦ -Real.log (T_fin - τ)) (Set.Icc t s) := by
    refine ContinuousOn.neg (ContinuousOn.log (continuous_const.sub continuous_id).continuousOn ?_)
    intro τ hτ
    exact (sub_pos.mpr (hτ.2.trans_lt hsT)).ne'
  have hcont_pow : ContinuousOn (fun τ ↦ (-Real.log (T_fin - τ)) ^ κ) (Set.Icc t s) :=
    hcont_L.rpow_const fun τ hτ ↦ Or.inl (by linarith [hL_ge τ hτ])
  have hint_pow : IntervalIntegrable (fun τ ↦ (-Real.log (T_fin - τ)) ^ κ) volume t s :=
    hcont_pow.intervalIntegrable_of_Icc hts
  refine ⟨?_, ?_⟩
  · have hmono : ∀ τ ∈ Set.Icc t s,
        (-Real.log (T_fin - t)) ^ κ ≤ (-Real.log (T_fin - τ)) ^ κ := by
      intro τ hτ
      have hτT : 0 < T_fin - τ := sub_pos.mpr (hτ.2.trans_lt hsT)
      have hlog : -Real.log (T_fin - t) ≤ -Real.log (T_fin - τ) := by
        linarith [Real.log_le_log hτT (by linarith [hτ.1] : T_fin - τ ≤ T_fin - t)]
      exact Real.rpow_le_rpow hLt_pos.le hlog hκ.le
    calc (s - t) * (-Real.log (T_fin - t)) ^ κ
        = ∫ _ in t..s, (-Real.log (T_fin - t)) ^ κ := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ τ in t..s, (-Real.log (T_fin - τ)) ^ κ :=
            intervalIntegral.integral_mono_on hts intervalIntegrable_const hint_pow hmono
  · let F : ℝ → ℝ := fun τ ↦ -2 * (T_fin - τ) * (-Real.log (T_fin - τ)) ^ κ
    let F' : ℝ → ℝ := fun τ ↦
      2 * (-Real.log (T_fin - τ)) ^ κ - 2 * κ * (-Real.log (T_fin - τ)) ^ (κ - 1)
    have hderiv : ∀ τ ∈ Set.uIcc t s, HasDerivAt F (F' τ) τ := by
      intro τ hτ
      rw [Set.uIcc_of_le hts] at hτ
      have hτT : 0 < T_fin - τ := sub_pos.mpr (hτ.2.trans_lt hsT)
      have hL_pos : 0 < -Real.log (T_fin - τ) := by linarith [hL_ge τ hτ]
      have hw : HasDerivAt (fun x ↦ T_fin - x) (0 - 1) τ :=
        (hasDerivAt_const τ T_fin).sub (hasDerivAt_id' τ)
      have hL : HasDerivAt (fun x ↦ -Real.log (T_fin - x)) (-((0 - 1) / (T_fin - τ))) τ :=
        (hw.log hτT.ne').neg
      have hLp := hL.rpow_const (p := κ) (Or.inl hL_pos.ne')
      have hprod := ((hasDerivAt_const τ (-2 : ℝ)).mul hw).mul hLp
      convert hprod using 1
      dsimp [F']
      have hcancel : (T_fin - τ) * (T_fin - τ)⁻¹ = 1 := mul_inv_cancel₀ hτT.ne'
      calc 2 * (-Real.log (T_fin - τ)) ^ κ - 2 * κ * (-Real.log (T_fin - τ)) ^ (κ - 1)
          = 2 * (-Real.log (T_fin - τ)) ^ κ -
              2 * κ * (-Real.log (T_fin - τ)) ^ (κ - 1) * ((T_fin - τ) * (T_fin - τ)⁻¹) := by
              rw [hcancel, mul_one]
        _ = (0 * (T_fin - τ) + -2 * (0 - 1)) * (-Real.log (T_fin - τ)) ^ κ +
              -2 * (T_fin - τ) *
                (-((0 - 1) / (T_fin - τ)) * κ * (-Real.log (T_fin - τ)) ^ (κ - 1)) := by
              rw [div_eq_mul_inv]; ring
    have hcont_F' : ContinuousOn F' (Set.Icc t s) := by
      refine (continuousOn_const.mul hcont_pow).sub (continuousOn_const.mul ?_)
      exact hcont_L.rpow_const fun τ hτ ↦ Or.inl (by linarith [hL_ge τ hτ])
    have hint_F' : IntervalIntegrable F' volume t s :=
      hcont_F'.intervalIntegrable_of_Icc hts
    have hle_F' : ∀ τ ∈ Set.Icc t s, (-Real.log (T_fin - τ)) ^ κ ≤ F' τ := by
      intro τ hτ
      have hL_ge' := hL_ge τ hτ
      have hL_pos : 0 < -Real.log (T_fin - τ) := by linarith
      have hsub1 : (-Real.log (T_fin - τ)) ^ (κ - 1) * (-Real.log (T_fin - τ)) =
          (-Real.log (T_fin - τ)) ^ κ := by
        rw [Real.rpow_sub_one hL_pos.ne']
        exact div_mul_cancel₀ _ hL_pos.ne'
      have hpow_nn : 0 ≤ (-Real.log (T_fin - τ)) ^ (κ - 1) :=
        Real.rpow_nonneg hL_pos.le _
      dsimp [F']
      nlinarith
    have hFs_le : F s ≤ 0 := by
      dsimp [F]
      have hs_pos : 0 < T_fin - s := sub_pos.mpr hsT
      have hLs_nn : 0 ≤ (-Real.log (T_fin - s)) ^ κ :=
        Real.rpow_nonneg (by linarith [hL_ge s ⟨hts, le_rfl⟩]) _
      nlinarith
    calc ∫ τ in t..s, (-Real.log (T_fin - τ)) ^ κ
        ≤ ∫ τ in t..s, F' τ :=
            intervalIntegral.integral_mono_on hts hint_pow hint_F' hle_F'
      _ = F s - F t :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_F'
      _ ≤ 0 - F t := sub_le_sub_right hFs_le _
      _ = 2 * (T_fin - t) * (-Real.log (T_fin - t)) ^ κ := by dsimp [F]; ring

private lemma asympEquiv_neg_log_of_key_primitive_one_gt {T_fin lam mu r D : ℝ}
    {f g : ℝ → ℝ}
    (hT : 0 < T_fin) (hlam : 0 < lam) (hmu : 0 < mu) (hr : 0 < r)
    (hf_pos : ∀ t ∈ Set.Ico 0 T_fin, 0 < f t)
    (hg_pos : ∀ t ∈ Set.Ico 0 T_fin, 0 < g t)
    (hf_lim : Tendsto f (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0))
    (hest : ∀ t ∈ Set.Ico 0 T_fin,
      |mu * primitivePsi 1 (f t) - lam * primitivePsi (r + 1) (g t)| ≤ D) :
    AsympEquiv T_fin (fun t ↦ -Real.log (f t)) (fun t ↦ (g t) ^ (-r)) := by
  let B : ℝ := (2 * (|D| + lam / r)) / mu + 1
  let η : ℝ := Real.exp (-B)
  have hη : 0 < η := Real.exp_pos _
  have hIco : Set.Ico 0 T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT hT
  have hev : ∀ᶠ t in nhdsWithin T_fin (Set.Iio T_fin), f t < η :=
    hf_lim.eventually (gt_mem_nhds hη)
  obtain ⟨rad, hrad_pos, hrad_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hev.and hIco)
  let t₀ : ℝ := max 0 (T_fin - rad / 2)
  have ht₀ : t₀ ∈ Set.Ico 0 T_fin := ⟨le_max_left _ _, max_lt hT (by linarith)⟩
  refine AsympEquiv.of_eventually
    ⟨(mu * r) / (2 * lam), by positivity, (2 * mu * r) / lam, by positivity,
      t₀, ht₀, fun t ht ↦ ?_⟩
  have hmem : t ∈ Metric.ball T_fin rad ∩ Set.Iio T_fin := by
    refine ⟨?_, ht.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
    have : T_fin - rad / 2 ≤ t₀ := le_max_right _ _
    linarith [ht.1]
  obtain ⟨hf_lt, ht_ico⟩ := hrad_sub hmem
  have hfp := hf_pos t ht_ico
  have hgp := hg_pos t ht_ico
  have hlog_lt : Real.log (f t) ≤ -B := by
    calc Real.log (f t) ≤ Real.log η := Real.log_le_log hfp hf_lt.le
      _ = -B := Real.log_exp (-B)
  have hneg_ge : B ≤ -Real.log (f t) := by linarith
  have hneg_pos : 0 < -Real.log (f t) := by
    have : 0 < B := by dsimp [B]; positivity
    linarith
  have h_dom : 2 * (|D| + lam / r) ≤ mu * (-Real.log (f t)) := by
    have hmul := mul_le_mul_of_nonneg_left hneg_ge hmu.le
    have hmuB : mu * B = 2 * (|D| + lam / r) + mu := by
      dsimp [B]; field_simp [hmu.ne']
    linarith
  have he := abs_le.mp (hest t ht_ico)
  rw [primitivePsi_one_of_pos hfp, primitivePsi_of_ne_one (by linarith : r + 1 ≠ 1)] at he
  have hexp_eq : 1 - (r + 1) = -r := by ring
  rw [hexp_eq] at he
  have hdiv_eq : (g t) ^ (-r) / (-r) = -((g t) ^ (-r) / r) := by ring
  have hmu_eq : mu * Real.log (f t) = -(mu * (-Real.log (f t))) := by ring
  rw [hdiv_eq, hmu_eq] at he
  have hD_le : D ≤ |D| := le_abs_self D
  have hnegD_le : -D ≤ |D| := neg_le_abs D
  have hlam_r : 0 ≤ lam / r := div_nonneg hlam.le hr.le
  have h1 : lam * ((g t) ^ (-r) / r) ≤ mu * (-Real.log (f t)) + D := by linarith [he.2]
  have h2 : mu * (-Real.log (f t)) - D ≤ lam * ((g t) ^ (-r) / r) := by linarith [he.1]
  have h_upper : lam * ((g t) ^ (-r) / r) ≤ 2 * mu * (-Real.log (f t)) := by linarith
  have h_lower : (mu / 2) * (-Real.log (f t)) ≤ lam * ((g t) ^ (-r) / r) := by linarith
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left h_lower (div_nonneg hr.le hlam.le)
    have hc1 : r / lam * (mu / 2 * -Real.log (f t)) =
        mu * r / (2 * lam) * -Real.log (f t) := by field_simp [hlam.ne']
    have hc2 : r / lam * (lam * ((g t) ^ (-r) / r)) = (g t) ^ (-r) := by
      field_simp [hlam.ne', hr.ne']
    rwa [hc1, hc2] at hmul
  · have hmul := mul_le_mul_of_nonneg_left h_upper (div_nonneg hr.le hlam.le)
    have hc1 : r / lam * (lam * ((g t) ^ (-r) / r)) = (g t) ^ (-r) := by
      field_simp [hlam.ne', hr.ne']
    have hc2 : r / lam * (2 * mu * -Real.log (f t)) =
        2 * mu * r / lam * -Real.log (f t) := by field_simp [hlam.ne']
    rwa [hc1, hc2] at hmul

private lemma spatialMin_rpow_sub_and_integrable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ}
    {lam mu p q alpha beta : ℝ}
    {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v)
    {γ t s : ℝ} (hts : t ≤ s) (hIcc : Set.Icc t s ⊆ timeInterval T) :
    (spatialMin (u s)) ^ γ - (spatialMin (u t)) ^ γ =
      ∫ τ in t..s, γ * (spatialMin (u τ)) ^ (γ - 1) *
        (nonlocalDiff Ω J (u τ) (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ)) -
          lam * (v τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-p) *
            (u τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-alpha)) ∧
    IntervalIntegrable
      (fun τ ↦ γ * (spatialMin (u τ)) ^ (γ - 1) *
        (nonlocalDiff Ω J (u τ) (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ)) -
          lam * (v τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-p) *
            (u τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-alpha)))
      volume t s := by
  have hftc := spatialMin_rpow_sub_eq_integral hΩ hsol γ hts hIcc
  dsimp only at hftc
  refine ⟨hftc, ?_⟩
  obtain ⟨_, hae_diff, hdanskin⟩ := danskin_spatialMin_deriv_ae hΩ hsol hts hIcc
  obtain ⟨K_m, hK_m⟩ := lipschitzOnWith_spatialMin_u_sim hΩ hsol hts hIcc
  have hcont_m : ContinuousOn (fun τ ↦ spatialMin (u τ)) (Set.Icc t s) :=
    (continuous_spatialMin hΩ.nonempty hΩ.isBounded).comp_continuousOn
      (hsol.continuousOn_u.mono hIcc)
  obtain ⟨t_min, ht_min_mem, ht_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hts) hcont_m
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hts) hcont_m
  have hc0 : 0 < spatialMin (u t_min) :=
    spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u t_min)
      (hsol.u_pos (hIcc ht_min_mem))
  let M0 : ℝ := |γ| * max ((spatialMin (u t_min)) ^ (γ - 1)) ((spatialMin (u t_max)) ^ (γ - 1))
  have hM0_nn : 0 ≤ M0 :=
    mul_nonneg (abs_nonneg _) (le_max_of_le_left (Real.rpow_nonneg hc0.le _))
  have hL0 : LipschitzOnWith ⟨M0, hM0_nn⟩ (fun y : ℝ ↦ y ^ γ)
      (Set.Icc (spatialMin (u t_min)) (spatialMin (u t_max))) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ)
      (fun y hy ↦ (Real.hasDerivAt_rpow_const
        (Or.inl (hc0.trans_le hy.1).ne')).differentiableAt)
      (fun y hy ↦ ?_) (convex_Icc _ _)
    have hy_pos : 0 < y := hc0.trans_le hy.1
    have hderiv : deriv (fun x : ℝ ↦ x ^ γ) y = γ * y ^ (γ - 1) :=
      (Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')).deriv
    change (‖deriv (fun x : ℝ ↦ x ^ γ) y‖₊ : ℝ) ≤ M0
    rw [hderiv, coe_nnNorm, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
    rcases le_total (γ - 1) 0 with hle | hge
    · exact (Real.rpow_le_rpow_of_nonpos hc0 hy.1 hle).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow hy_pos.le hy.2 hge).trans (le_max_right _ _)
  have hac0 : AbsolutelyContinuousOnInterval (fun τ ↦ (spatialMin (u τ)) ^ γ) t s := by
    have hcomp0 : LipschitzOnWith (⟨M0, hM0_nn⟩ * K_m)
        (fun τ ↦ (spatialMin (u τ)) ^ γ) (Set.uIcc t s) := by
      rw [Set.uIcc_of_le hts]
      exact hL0.comp hK_m fun τ hτ ↦ ⟨ht_min hτ, ht_max hτ⟩
    exact hcomp0.absolutelyContinuousOnInterval
  refine hac0.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
  have hne_a : ∀ᶠ τ in ae (volume : Measure ℝ), τ ≠ t := ae_iff.mpr (by simp)
  have hne_b : ∀ᶠ τ in ae (volume : Measure ℝ), τ ≠ s := ae_iff.mpr (by simp)
  filter_upwards [hae_diff, hne_a, hne_b] with τ hdiff hτa hτb hτ_mem
  rw [Set.uIoc_of_le hts] at hτ_mem
  have hτ_icc : τ ∈ Set.Icc t s := ⟨hτ_mem.1.le, hτ_mem.2⟩
  have hτ_oo : τ ∈ Set.Ioo t s :=
    ⟨lt_of_le_of_ne hτ_mem.1.le (Ne.symm hτa), lt_of_le_of_ne hτ_mem.2 hτb⟩
  have hm_diff := hdiff hτ_icc
  have hm_pos : 0 < spatialMin (u τ) := hc0.trans_le (ht_min hτ_icc)
  have hchain : HasDerivAt (fun r ↦ (spatialMin (u r)) ^ γ)
      (γ * (spatialMin (u τ)) ^ (γ - 1) * deriv (fun r ↦ spatialMin (u r)) τ) τ := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (Or.inl hm_pos.ne') (p := γ)).comp τ hm_diff.hasDerivAt
  rw [hchain.deriv, hdanskin τ hτ_oo hm_diff]

private lemma spatialMin_rpow_ge_of_rhs_le {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ}
    {lam mu p q alpha beta : ℝ}
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    (hlim_u : Tendsto (fun t ↦ spatialMin (u t)) (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0))
    {γ B₁ t₀ : ℝ} (hγ : 0 < γ) (ht₀ : t₀ ∈ Set.Ico 0 T_fin)
    (hrhs : ∀ t ∈ Set.Ico t₀ T_fin,
      let x_u := spatialMinPt hΩ.nonempty hΩ.isBounded (u t);
      γ * (spatialMin (u t)) ^ (γ - 1) *
        (nonlocalDiff Ω J (u t) x_u - lam * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha)) ≤ -B₁) :
    ∀ t ∈ Set.Ico t₀ T_fin, B₁ * (T_fin - t) ≤ (spatialMin (u t)) ^ γ := by
  intro t ht
  have hpow_lim : Tendsto (fun s ↦ (spatialMin (u s)) ^ γ)
      (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0) := by
    simpa [Real.zero_rpow hγ.ne'] using hlim_u.rpow_const (Or.inr hγ.le)
  have hnhds : Set.Ico t T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT ht.2
  have hlim_lhs : Tendsto (fun s ↦ (spatialMin (u s)) ^ γ - (spatialMin (u t)) ^ γ)
      (nhdsWithin T_fin (Set.Iio T_fin)) (nhds (0 - (spatialMin (u t)) ^ γ)) :=
    hpow_lim.sub tendsto_const_nhds
  have hlim_rhs : Tendsto (fun s ↦ -B₁ * (s - t))
      (nhdsWithin T_fin (Set.Iio T_fin)) (nhds (-B₁ * (T_fin - t))) :=
    tendsto_const_nhds.mul ((continuous_id.sub continuous_const).continuousWithinAt)
  have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Filter.mem_of_superset hnhds fun s hs ↦ ?_)
  · linarith
  · change spatialMin (u s) ^ γ - spatialMin (u t) ^ γ ≤ -B₁ * (s - t)
    have hIcc : Set.Icc t s ⊆ timeInterval (T_fin : WithTop ℝ) := by
      rw [timeInterval_coe]
      exact fun τ hτ ↦ ⟨ht₀.1.trans (ht.1.trans hτ.1), hτ.2.trans_lt hs.2⟩
    obtain ⟨hftc, hint_rhs⟩ := spatialMin_rpow_sub_and_integrable hΩ hsol (γ := γ) hs.1 hIcc
    rw [hftc]
    calc ∫ τ in t..s, γ * (spatialMin (u τ)) ^ (γ - 1) *
            (nonlocalDiff Ω J (u τ) (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ)) -
              lam * (v τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-p) *
                (u τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-alpha))
        ≤ ∫ _ in t..s, (-B₁) :=
            intervalIntegral.integral_mono_on hs.1 hint_rhs intervalIntegrable_const
              (fun τ hτ ↦ hrhs τ ⟨ht.1.trans hτ.1, hτ.2.trans_lt hs.2⟩)
      _ = -B₁ * (s - t) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma spatialMin_rpow_le_of_rhs_ge {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ}
    {lam mu p q alpha beta : ℝ}
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    (hlim_u : Tendsto (fun t ↦ spatialMin (u t)) (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0))
    {γ B₂ t₀ : ℝ} (hγ : 0 < γ) (ht₀ : t₀ ∈ Set.Ico 0 T_fin)
    (hrhs : ∀ t ∈ Set.Ico t₀ T_fin,
      let x_u := spatialMinPt hΩ.nonempty hΩ.isBounded (u t);
      -B₂ ≤ γ * (spatialMin (u t)) ^ (γ - 1) *
        (nonlocalDiff Ω J (u t) x_u - lam * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha))) :
    ∀ t ∈ Set.Ico t₀ T_fin, (spatialMin (u t)) ^ γ ≤ B₂ * (T_fin - t) := by
  intro t ht
  have hpow_lim : Tendsto (fun s ↦ (spatialMin (u s)) ^ γ)
      (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0) := by
    simpa [Real.zero_rpow hγ.ne'] using hlim_u.rpow_const (Or.inr hγ.le)
  have hnhds : Set.Ico t T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT ht.2
  have hlim_lhs : Tendsto (fun s ↦ -B₂ * (s - t))
      (nhdsWithin T_fin (Set.Iio T_fin)) (nhds (-B₂ * (T_fin - t))) :=
    tendsto_const_nhds.mul ((continuous_id.sub continuous_const).continuousWithinAt)
  have hlim_rhs : Tendsto (fun s ↦ (spatialMin (u s)) ^ γ - (spatialMin (u t)) ^ γ)
      (nhdsWithin T_fin (Set.Iio T_fin)) (nhds (0 - (spatialMin (u t)) ^ γ)) :=
    hpow_lim.sub tendsto_const_nhds
  have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Filter.mem_of_superset hnhds fun s hs ↦ ?_)
  · linarith
  · change -B₂ * (s - t) ≤ spatialMin (u s) ^ γ - spatialMin (u t) ^ γ
    have hIcc : Set.Icc t s ⊆ timeInterval (T_fin : WithTop ℝ) := by
      rw [timeInterval_coe]
      exact fun τ hτ ↦ ⟨ht₀.1.trans (ht.1.trans hτ.1), hτ.2.trans_lt hs.2⟩
    obtain ⟨hftc, hint_rhs⟩ := spatialMin_rpow_sub_and_integrable hΩ hsol (γ := γ) hs.1 hIcc
    rw [hftc]
    calc -B₂ * (s - t) = ∫ _ in t..s, (-B₂) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ τ in t..s, γ * (spatialMin (u τ)) ^ (γ - 1) *
            (nonlocalDiff Ω J (u τ) (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ)) -
              lam * (v τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-p) *
                (u τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-alpha)) :=
            intervalIntegral.integral_mono_on hs.1 intervalIntegrable_const hint_rhs
              (fun τ hτ ↦ hrhs τ ⟨ht.1.trans hτ.1, hτ.2.trans_lt hs.2⟩)

end LogarithmicHelpers

/-! ### Theorem 1.4(ii), (iii), and Unified Theorem 1.4 -/

section LogarithmicAndUnifiedRates

/-- Theorem 1.4(ii) (`lema.qrate.sim`): for $p - \beta > 1 = q - \alpha$, any quenching
solution $(u, v)$ satisfies
$$u(x_u(t), t) \sim (T - t)^{\frac{1}{1+\alpha}}
    |\log(T - t)|^{\frac{p}{(p - 1 - \beta)(1 + \alpha)}}, \qquad
  v(x_u(t), t) \sim |\log(T - t)|^{\frac{1}{1 - p + \beta}},$$
and the identical asymptotic rates hold along $x_v(t)$ (with the corrected sign in the
logarithmic exponent; see `Papers/arxiv_2512_13291/README.md` (`## Formalization Notes`)). -/
theorem simultaneous_quenching_rate_case_ii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    (hq : Quenches T_fin u v)
    (hp_gt : 1 < p - beta) (hq_eq : q - alpha = 1) :
    let x_u : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (u t)
    let x_v : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (v t)
    let expULog : ℝ := p / ((p - 1 - beta) * (1 + alpha))
    let expVLog : ℝ := 1 / (1 - p + beta)
    AsympEquiv T_fin
      (fun t ↦ (T_fin - t) ^ ((1 : ℝ) / (1 + alpha)) * |Real.log (T_fin - t)| ^ expULog)
      (fun t ↦ u t (x_u t)) ∧
    AsympEquiv T_fin (fun t ↦ |Real.log (T_fin - t)| ^ expVLog)
      (fun t ↦ v t (x_u t)) ∧
    AsympEquiv T_fin
      (fun t ↦ (T_fin - t) ^ ((1 : ℝ) / (1 + alpha)) * |Real.log (T_fin - t)| ^ expULog)
      (fun t ↦ u t (x_v t)) ∧
    AsympEquiv T_fin (fun t ↦ |Real.log (T_fin - t)| ^ expVLog)
      (fun t ↦ v t (x_v t)) := by
  dsimp only
  have hsim := ((quenching_dichotomy_ge_one hΩ hJ hp hsol hq
    (hq_eq.ge.trans (le_max_right _ _))).2.2 ⟨hp_gt.le, hq_eq.ge⟩).1
  have hsim' := (isSimultaneousQuenching_iff T_fin u v).mp hsim
  have hlim_u := tendsto_spatialMin_of_quenchesComponent hΩ hJ hp hsol hsim'.1
  have hlim_v_xu := tendsto_v_at_spatialMinPt_u_of_ge_one hΩ hJ hp hsol hq hp_gt.le hq_eq.ge
  dsimp only at hlim_v_xu
  have hlim_u_xv := tendsto_v_at_spatialMinPt_u_of_ge_one hΩ hJ (isPosParams_swap_sim hp)
    (isClassicalSolution_swap_sim hsol) (quenches_swap_sim hq) hq_eq.ge hp_gt.le
  dsimp only at hlim_u_xv
  obtain ⟨D, _, hest⟩ := key_primitive_estimate hΩ hJ hp hsol
  let r : ℝ := p - 1 - beta
  have hr : 0 < r := by dsimp [r]; linarith
  let κ : ℝ := p / r
  have hκ : 0 < κ := div_pos hp.p_pos hr
  have ha1 : 0 < 1 + alpha := by linarith [hp.alpha_pos]
  have hpos_u_xu : ∀ t ∈ Set.Ico 0 T_fin, 0 < u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)) :=
    fun t ht ↦ hsol.u_pos (by rw [timeInterval_coe]; exact ht) _
  have hpos_v_xu : ∀ t ∈ Set.Ico 0 T_fin, 0 < v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)) :=
    fun t ht ↦ hsol.v_pos (by rw [timeInterval_coe]; exact ht) _
  have hpos_u_xv : ∀ t ∈ Set.Ico 0 T_fin, 0 < u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)) :=
    fun t ht ↦ hsol.u_pos (by rw [timeInterval_coe]; exact ht) _
  have hpos_v_xv : ∀ t ∈ Set.Ico 0 T_fin, 0 < v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)) :=
    fun t ht ↦ hsol.v_pos (by rw [timeInterval_coe]; exact ht) _
  have hpos_mu : ∀ t ∈ Set.Ico 0 T_fin, 0 < spatialMin (u t) := fun t ht ↦
    spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u t)
      (hsol.u_pos (by rw [timeInterval_coe]; exact ht))
  have hlim_u_xu : Tendsto (fun t ↦ u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)))
      (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0) :=
    hlim_u.congr fun t ↦ (spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)).symm
  have hr1 : p - beta = r + 1 := by dsimp [r]; ring
  have hv_r_xu : AsympEquiv T_fin
      (fun t ↦ -Real.log (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))))
      (fun t ↦ (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (-r)) := by
    refine asympEquiv_neg_log_of_key_primitive_one_gt (D := D) hq.pos_time hp.lam_pos hp.mu_pos hr
      hpos_u_xu hpos_v_xu hlim_u_xu (fun t ht ↦ ?_)
    have h1 := hest t (by rwa [timeInterval_coe]) (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))
    rwa [hq_eq, hr1] at h1
  have hv_r_xv : AsympEquiv T_fin
      (fun t ↦ -Real.log (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))))
      (fun t ↦ (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) ^ (-r)) := by
    refine asympEquiv_neg_log_of_key_primitive_one_gt (D := D) hq.pos_time hp.lam_pos hp.mu_pos hr
      hpos_u_xv hpos_v_xv hlim_u_xv (fun t ht ↦ ?_)
    have h1 := hest t (by rwa [timeInterval_coe]) (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))
    rwa [hq_eq, hr1] at h1
  obtain ⟨t_e, ht_e, hmu_small⟩ : ∃ t_e ∈ Set.Ico 0 T_fin, ∀ t ∈ Set.Ico t_e T_fin,
      spatialMin (u t) ≤ Real.exp (-1) := by
    have hev := hlim_u.eventually (gt_mem_nhds (Real.exp_pos (-1)))
    obtain ⟨rad, hrad_pos, hrad_sub⟩ :=
      Metric.mem_nhdsWithin_iff.mp (hev.and (Ico_mem_nhdsLT hq.pos_time))
    let t_e : ℝ := max 0 (T_fin - rad / 2)
    refine ⟨t_e, ⟨le_max_left _ _, max_lt hq.pos_time (by linarith)⟩, fun t ht ↦ ?_⟩
    have hmem : t ∈ Metric.ball T_fin rad ∩ Set.Iio T_fin := by
      refine ⟨?_, ht.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
      have : T_fin - rad / 2 ≤ t_e := le_max_right _ _
      linarith [ht.1]
    exact (hrad_sub hmem).1.le
  have hv_p_xu : AsympEquiv T_fin
      (fun t ↦ (-Real.log (spatialMin (u t))) ^ κ)
      (fun t ↦ (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (-p)) := by
    have hv_r_mu := hv_r_xu.congr_left ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t _ ↦ by
      rw [spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)]⟩
    have hpow := hv_r_mu.rpow_of_nonneg hκ.le
      ⟨t_e, ht_e, fun t ht ↦ by
        have h1 := Real.log_le_log (hpos_mu t ⟨ht_e.1.trans ht.1, ht.2⟩) (hmu_small t ht)
        rw [Real.log_exp] at h1; linarith⟩
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_nonneg (hpos_v_xu t ht).le _⟩
    refine hpow.congr_right ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
    rw [← Real.rpow_mul (hpos_v_xu t ht).le]
    congr 1; dsimp [κ]; field_simp [hr.ne']
  obtain ⟨t₁, ht₁, hrhs_u⟩ :=
    rhs_u_asymp_at_spatialMinPt hΩ hJ hp hsol hq.pos_time hlim_u hlim_v_xu
  dsimp only at hrhs_u
  rcases (asympEquiv_iff T_fin _ _).mp hv_p_xu with ⟨C₁, hC₁, C₂, hC₂, t₂, ht₂, hvp_bd⟩
  let t₃ : ℝ := max t₁ (max t₂ t_e)
  have ht₃ : t₃ ∈ Set.Ico 0 T_fin :=
    ⟨le_max_of_le_left ht₁.1, max_lt ht₁.2 (max_lt ht₂.2 ht_e.2)⟩
  let c₁ : ℝ := (lam / 2) * C₁
  let c₂ : ℝ := (3 * lam / 2) * C₂
  have hc₁ : 0 < c₁ := by positivity [hp.lam_pos]
  have hc₂ : 0 < c₂ := by positivity [hp.lam_pos]
  have hrhs_log : ∀ t ∈ Set.Ico t₃ T_fin,
      let x_u := spatialMinPt hΩ.nonempty hΩ.isBounded (u t);
      -c₂ * (spatialMin (u t)) ^ (-alpha) * (-Real.log (spatialMin (u t))) ^ κ ≤
        nonlocalDiff Ω J (u t) x_u - lam * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha) ∧
      nonlocalDiff Ω J (u t) x_u - lam * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha) ≤
        -c₁ * (spatialMin (u t)) ^ (-alpha) * (-Real.log (spatialMin (u t))) ^ κ := by
    intro t ht
    dsimp only
    have ht1 : t ∈ Set.Ico t₁ T_fin := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
    have ht2 : t ∈ Set.Ico t₂ T_fin :=
      ⟨((le_max_left _ _).trans (le_max_right _ _)).trans ht.1, ht.2⟩
    have ht_ico : t ∈ Set.Ico 0 T_fin := ⟨ht₃.1.trans ht.1, ht.2⟩
    have hmp := hpos_mu t ht_ico
    have hup_nn : 0 ≤ (spatialMin (u t)) ^ (-alpha) := Real.rpow_nonneg hmp.le _
    have hx_eq : u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)) = spatialMin (u t) :=
      spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)
    refine ⟨?_, ?_⟩
    · calc -c₂ * (spatialMin (u t)) ^ (-alpha) * (-Real.log (spatialMin (u t))) ^ κ
          = -(3 * lam / 2) * (C₂ * (-Real.log (spatialMin (u t))) ^ κ) *
              (spatialMin (u t)) ^ (-alpha) := by dsimp [c₂]; ring
        _ ≤ -(3 * lam / 2) * (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (-p) *
              (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (-alpha) := by
            rw [hx_eq]
            nlinarith [mul_le_mul_of_nonneg_right (hvp_bd t ht2).2 hup_nn, hp.lam_pos]
        _ ≤ _ := (hrhs_u t ht1).1
    · calc _ ≤ -(lam / 2) * (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (-p) *
              (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (-alpha) := (hrhs_u t ht1).2
        _ ≤ -(lam / 2) * (C₁ * (-Real.log (spatialMin (u t))) ^ κ) *
              (spatialMin (u t)) ^ (-alpha) := by
            rw [hx_eq]
            nlinarith [mul_le_mul_of_nonneg_right (hvp_bd t ht2).1 hup_nn, hp.lam_pos]
        _ = -c₁ * (spatialMin (u t)) ^ (-alpha) * (-Real.log (spatialMin (u t))) ^ κ := by
            dsimp [c₁]; ring
  -- Step A: Establish -log(m_u(t)) ~ -log(T - t) via polynomial upper/lower bounds
  let B₁ : ℝ := (1 + alpha) * c₁
  have hB₁ : 0 < B₁ := mul_pos ha1 hc₁
  have hmu_lo : ∀ t ∈ Set.Ico t₃ T_fin, B₁ * (T_fin - t) ≤ (spatialMin (u t)) ^ (1 + alpha) := by
    refine spatialMin_rpow_ge_of_rhs_le hΩ hsol hlim_u ha1 ht₃ (fun t ht ↦ ?_)
    dsimp only
    have ht_ico : t ∈ Set.Ico 0 T_fin := ⟨ht₃.1.trans ht.1, ht.2⟩
    have ht_e' : t ∈ Set.Ico t_e T_fin :=
      ⟨((le_max_right _ _).trans (le_max_right _ _)).trans ht.1, ht.2⟩
    have hmp := hpos_mu t ht_ico
    have hlog_ge : 1 ≤ -Real.log (spatialMin (u t)) := by
      have h1 := Real.log_le_log hmp (hmu_small t ht_e')
      rw [Real.log_exp] at h1; linarith
    have hpow_ge : 1 ≤ (-Real.log (spatialMin (u t))) ^ κ :=
      Real.one_le_rpow hlog_ge hκ.le
    have hpow_cancel : (spatialMin (u t)) ^ ((1 + alpha) - 1) * (spatialMin (u t)) ^ (-alpha) =
        1 := by
      rw [← Real.rpow_add hmp]
      have : (1 + alpha) - 1 + -alpha = 0 := by ring
      rw [this, Real.rpow_zero]
    have hpre_nn : 0 ≤ (1 + alpha) * (spatialMin (u t)) ^ ((1 + alpha) - 1) :=
      mul_nonneg ha1.le (Real.rpow_nonneg hmp.le _)
    calc (1 + alpha) * (spatialMin (u t)) ^ ((1 + alpha) - 1) *
          (nonlocalDiff Ω J (u t) (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)) -
            lam * (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (-p) *
              (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (-alpha))
        ≤ (1 + alpha) * (spatialMin (u t)) ^ ((1 + alpha) - 1) *
            (-c₁ * (spatialMin (u t)) ^ (-alpha) * (-Real.log (spatialMin (u t))) ^ κ) :=
          mul_le_mul_of_nonneg_left (hrhs_log t ht).2 hpre_nn
      _ = -B₁ * ((spatialMin (u t)) ^ ((1 + alpha) - 1) * (spatialMin (u t)) ^ (-alpha)) *
            (-Real.log (spatialMin (u t))) ^ κ := by dsimp [B₁]; ring
      _ = -B₁ * (-Real.log (spatialMin (u t))) ^ κ := by rw [hpow_cancel, mul_one]
      _ ≤ -B₁ * 1 := mul_le_mul_of_nonpos_left hpow_ge (by linarith)
      _ = -B₁ := mul_one _
  let γ₀ : ℝ := 2 + alpha
  have hγ₀ : 0 < γ₀ := by dsimp [γ₀]; linarith [hp.alpha_pos]
  let Cκ : ℝ := κ ^ κ
  have hCκ : 0 < Cκ := Real.rpow_pos_of_pos hκ _
  let B₂ : ℝ := γ₀ * c₂ * Cκ
  have hB₂ : 0 < B₂ := by positivity
  have hmu_hi : ∀ t ∈ Set.Ico t₃ T_fin, (spatialMin (u t)) ^ γ₀ ≤ B₂ * (T_fin - t) := by
    refine spatialMin_rpow_le_of_rhs_ge hΩ hsol hlim_u hγ₀ ht₃ (fun t ht ↦ ?_)
    dsimp only
    have ht_ico : t ∈ Set.Ico 0 T_fin := ⟨ht₃.1.trans ht.1, ht.2⟩
    have ht_e' : t ∈ Set.Ico t_e T_fin :=
      ⟨((le_max_right _ _).trans (le_max_right _ _)).trans ht.1, ht.2⟩
    have hmp := hpos_mu t ht_ico
    have hlog_bd : (-Real.log (spatialMin (u t))) ^ κ ≤ Cκ * (spatialMin (u t)) ^ (-1 : ℝ) := by
      simpa [Cκ] using rpow_neg_log_le_const_rpow_neg hmp (hmu_small t ht_e') hκ zero_lt_one
    have hpow_cancel : (spatialMin (u t)) ^ (γ₀ - 1) *
        ((spatialMin (u t)) ^ (-alpha) * (spatialMin (u t)) ^ (-1 : ℝ)) = 1 := by
      rw [← Real.rpow_add hmp, ← Real.rpow_add hmp]
      have : γ₀ - 1 + (-alpha + -1) = 0 := by dsimp [γ₀]; ring
      rw [this, Real.rpow_zero]
    have hpre_nn : 0 ≤ γ₀ * (spatialMin (u t)) ^ (γ₀ - 1) :=
      mul_nonneg hγ₀.le (Real.rpow_nonneg hmp.le _)
    have hup_nn : 0 ≤ (spatialMin (u t)) ^ (-alpha) := Real.rpow_nonneg hmp.le _
    calc -B₂ = -B₂ * ((spatialMin (u t)) ^ (γ₀ - 1) *
            ((spatialMin (u t)) ^ (-alpha) * (spatialMin (u t)) ^ (-1 : ℝ))) := by
          rw [hpow_cancel, mul_one]
      _ = γ₀ * (spatialMin (u t)) ^ (γ₀ - 1) *
            (-c₂ * (spatialMin (u t)) ^ (-alpha) * (Cκ * (spatialMin (u t)) ^ (-1 : ℝ))) := by
          dsimp [B₂]; ring
      _ ≤ γ₀ * (spatialMin (u t)) ^ (γ₀ - 1) *
            (-c₂ * (spatialMin (u t)) ^ (-alpha) * (-Real.log (spatialMin (u t))) ^ κ) := by
          refine mul_le_mul_of_nonneg_left ?_ hpre_nn
          nlinarith [mul_le_mul_of_nonneg_left hlog_bd hup_nn, hc₂]
      _ ≤ γ₀ * (spatialMin (u t)) ^ (γ₀ - 1) *
            (nonlocalDiff Ω J (u t) (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)) -
              lam * (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (-p) *
                (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (-alpha)) :=
          mul_le_mul_of_nonneg_left (hrhs_log t ht).1 hpre_nn
  let M_log : ℝ := max (2 * κ + 1) (max |Real.log B₁| (2 * |Real.log B₂|))
  have hM_pos : 0 < M_log := by
    have : 0 < 2 * κ + 1 := by linarith
    exact this.trans_le (le_max_left _ _)
  let t₄ : ℝ := max t₃ (T_fin - Real.exp (-M_log))
  have ht₄ : t₄ ∈ Set.Ico 0 T_fin :=
    ⟨le_max_of_le_left ht₃.1, max_lt ht₃.2 (sub_lt_self T_fin (Real.exp_pos _))⟩
  have hTt_small : ∀ t ∈ Set.Ico t₄ T_fin, T_fin - t ≤ Real.exp (-M_log) := by
    intro t ht
    have : T_fin - Real.exp (-M_log) ≤ t := (le_max_right _ _).trans ht.1
    linarith
  have hlogT_ge : ∀ t ∈ Set.Ico t₄ T_fin, M_log ≤ -Real.log (T_fin - t) := by
    intro t ht
    have h1 := Real.log_le_log (sub_pos.mpr ht.2) (hTt_small t ht)
    rw [Real.log_exp] at h1; linarith
  have hlog_equiv : AsympEquiv T_fin
      (fun t ↦ -Real.log (T_fin - t)) (fun t ↦ -Real.log (spatialMin (u t))) := by
    refine AsympEquiv.of_eventually
      ⟨1 / (2 * γ₀), by positivity, 2 / (1 + alpha), by positivity, t₄, ht₄, fun t ht ↦ ?_⟩
    have ht3 : t ∈ Set.Ico t₃ T_fin := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
    have ht_ico : t ∈ Set.Ico 0 T_fin := ⟨ht₄.1.trans ht.1, ht.2⟩
    have hmp := hpos_mu t ht_ico
    have hTt_pos : 0 < T_fin - t := sub_pos.mpr ht.2
    have hlogT := hlogT_ge t ht
    refine ⟨?_, ?_⟩
    · have h1 := Real.log_le_log (Real.rpow_pos_of_pos hmp _) (hmu_hi t ht3)
      rw [Real.log_rpow hmp, Real.log_mul hB₂.ne' hTt_pos.ne'] at h1
      have hB2_bd : Real.log B₂ ≤ |Real.log B₂| := le_abs_self _
      have h2 : 2 * |Real.log B₂| ≤ -Real.log (T_fin - t) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hlogT
      have h3 : 1 / 2 * -Real.log (T_fin - t) ≤ γ₀ * -Real.log (spatialMin (u t)) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h3 (div_nonneg zero_le_one hγ₀.le)
      have hc1 : 1 / γ₀ * (1 / 2 * -Real.log (T_fin - t)) =
          1 / (2 * γ₀) * -Real.log (T_fin - t) := by field_simp [hγ₀.ne']
      have hc2 : 1 / γ₀ * (γ₀ * -Real.log (spatialMin (u t))) =
          -Real.log (spatialMin (u t)) := by field_simp [hγ₀.ne']
      rwa [hc1, hc2] at hmul
    · have h1 := Real.log_le_log (mul_pos hB₁ hTt_pos) (hmu_lo t ht3)
      rw [Real.log_rpow hmp, Real.log_mul hB₁.ne' hTt_pos.ne'] at h1
      have hB1_bd : -Real.log B₁ ≤ |Real.log B₁| := neg_le_abs _
      have h2 : |Real.log B₁| ≤ -Real.log (T_fin - t) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hlogT
      have h3 : (1 + alpha) * -Real.log (spatialMin (u t)) ≤ 2 * -Real.log (T_fin - t) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left h3 (div_nonneg zero_le_one ha1.le)
      have hc1 : 1 / (1 + alpha) * ((1 + alpha) * -Real.log (spatialMin (u t))) =
          -Real.log (spatialMin (u t)) := by field_simp [ha1.ne']
      have hc2 : 1 / (1 + alpha) * (2 * -Real.log (T_fin - t)) =
          2 / (1 + alpha) * -Real.log (T_fin - t) := by ring
      rwa [hc1, hc2] at hmul
  -- Step B: Integrate u_t ~ -u^(-alpha) (-log(T - t))^kappa on [t, s] and let s -> T_fin
  let K₁ : ℝ := (1 + alpha) * c₁ * (1 / (2 * γ₀)) ^ κ
  let K₂ : ℝ := (1 + alpha) * c₂ * (2 / (1 + alpha)) ^ κ
  have hK₁ : 0 < K₁ := by positivity
  have hK₂ : 0 < K₂ := by positivity
  have hmu_rpow_rate : AsympEquiv T_fin
      (fun t ↦ (T_fin - t) * (-Real.log (T_fin - t)) ^ κ)
      (fun t ↦ (spatialMin (u t)) ^ (1 + alpha)) := by
    refine AsympEquiv.of_eventually ⟨K₁, hK₁, 2 * K₂, by positivity, t₄, ht₄, fun t ht ↦ ?_⟩
    have hpow_lim : Tendsto (fun s ↦ (spatialMin (u s)) ^ (1 + alpha))
        (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0) := by
      simpa [Real.zero_rpow ha1.ne'] using hlim_u.rpow_const (Or.inr ha1.le)
    have hnhds : Set.Ico t T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT ht.2
    have hlim_sub : Tendsto (fun s ↦ (spatialMin (u s)) ^ (1 + alpha) -
        (spatialMin (u t)) ^ (1 + alpha))
        (nhdsWithin T_fin (Set.Iio T_fin)) (nhds (0 - (spatialMin (u t)) ^ (1 + alpha))) :=
      hpow_lim.sub tendsto_const_nhds
    have hlim_lo_fn : Tendsto (fun s ↦ -K₁ * ((s - t) * (-Real.log (T_fin - t)) ^ κ))
        (nhdsWithin T_fin (Set.Iio T_fin))
        (nhds (-K₁ * ((T_fin - t) * (-Real.log (T_fin - t)) ^ κ))) :=
      tendsto_const_nhds.mul
        (((continuous_id.sub continuous_const).continuousWithinAt).mul tendsto_const_nhds)
    have hint_two : ∀ s ∈ Set.Ico t T_fin,
        -K₂ * (2 * (T_fin - t) * (-Real.log (T_fin - t)) ^ κ) ≤
          (spatialMin (u s)) ^ (1 + alpha) - (spatialMin (u t)) ^ (1 + alpha) ∧
        (spatialMin (u s)) ^ (1 + alpha) - (spatialMin (u t)) ^ (1 + alpha) ≤
          -K₁ * ((s - t) * (-Real.log (T_fin - t)) ^ κ) := by
      intro s hs
      have hIcc : Set.Icc t s ⊆ timeInterval (T_fin : WithTop ℝ) := by
        rw [timeInterval_coe]
        exact fun τ hτ ↦ ⟨ht₄.1.trans (ht.1.trans hτ.1), hτ.2.trans_lt hs.2⟩
      obtain ⟨hftc, hint_rhs⟩ := spatialMin_rpow_sub_and_integrable hΩ hsol hs.1 hIcc
      have hcont_L : ContinuousOn (fun τ ↦ -Real.log (T_fin - τ)) (Set.Icc t s) := by
        refine ContinuousOn.neg
          (ContinuousOn.log (continuous_const.sub continuous_id).continuousOn ?_)
        intro τ hτ; exact (sub_pos.mpr (hτ.2.trans_lt hs.2)).ne'
      have hint_log : IntervalIntegrable
          (fun τ ↦ (-Real.log (T_fin - τ)) ^ κ) volume t s := by
        refine (hcont_L.rpow_const fun τ hτ ↦ Or.inl ?_).intervalIntegrable_of_Icc hs.1
        have hτ4 : τ ∈ Set.Ico t₄ T_fin := ⟨ht.1.trans hτ.1, hτ.2.trans_lt hs.2⟩
        linarith [hlogT_ge τ hτ4]
      have hpw : ∀ τ ∈ Set.Icc t s,
          -K₂ * (-Real.log (T_fin - τ)) ^ κ ≤
            (1 + alpha) * (spatialMin (u τ)) ^ ((1 + alpha) - 1) *
              (nonlocalDiff Ω J (u τ) (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ)) -
                lam * (v τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-p) *
                  (u τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-alpha)) ∧
          (1 + alpha) * (spatialMin (u τ)) ^ ((1 + alpha) - 1) *
            (nonlocalDiff Ω J (u τ) (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ)) -
              lam * (v τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-p) *
                (u τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-alpha)) ≤
            -K₁ * (-Real.log (T_fin - τ)) ^ κ := by
        intro τ hτ
        have hτ4 : τ ∈ Set.Ico t₄ T_fin := ⟨ht.1.trans hτ.1, hτ.2.trans_lt hs.2⟩
        have hτ3 : τ ∈ Set.Ico t₃ T_fin := ⟨(le_max_left _ _).trans hτ4.1, hτ4.2⟩
        have hτ_ico : τ ∈ Set.Ico 0 T_fin := ⟨ht₄.1.trans hτ4.1, hτ4.2⟩
        have hmp := hpos_mu τ hτ_ico
        have hlogT_τ : 0 < -Real.log (T_fin - τ) := by linarith [hlogT_ge τ hτ4]
        have hpow_cancel : (spatialMin (u τ)) ^ ((1 + alpha) - 1) *
            (spatialMin (u τ)) ^ (-alpha) = 1 := by
          rw [← Real.rpow_add hmp]
          have : (1 + alpha) - 1 + -alpha = 0 := by ring
          rw [this, Real.rpow_zero]
        have hpre_nn : 0 ≤ (1 + alpha) * (spatialMin (u τ)) ^ ((1 + alpha) - 1) :=
          mul_nonneg ha1.le (Real.rpow_nonneg hmp.le _)
        have hlog_pow_lo : (1 / (2 * γ₀)) ^ κ * (-Real.log (T_fin - τ)) ^ κ ≤
            (-Real.log (spatialMin (u τ))) ^ κ := by
          rw [← Real.mul_rpow (div_nonneg zero_le_one (by positivity)) hlogT_τ.le]
          refine Real.rpow_le_rpow (by positivity) ?_ hκ.le
          have h1 := Real.log_le_log (Real.rpow_pos_of_pos hmp _) (hmu_hi τ hτ3)
          rw [Real.log_rpow hmp, Real.log_mul hB₂.ne' (sub_pos.mpr hτ4.2).ne'] at h1
          have hB2_bd : Real.log B₂ ≤ |Real.log B₂| := le_abs_self _
          have h2 : 2 * |Real.log B₂| ≤ -Real.log (T_fin - τ) :=
            ((le_max_right _ _).trans (le_max_right _ _)).trans (hlogT_ge τ hτ4)
          have h3 : 1 / 2 * -Real.log (T_fin - τ) ≤ γ₀ * -Real.log (spatialMin (u τ)) := by
            linarith
          have hmul := mul_le_mul_of_nonneg_left h3 (div_nonneg zero_le_one hγ₀.le)
          have hc1 : 1 / γ₀ * (1 / 2 * -Real.log (T_fin - τ)) =
              1 / (2 * γ₀) * -Real.log (T_fin - τ) := by field_simp [hγ₀.ne']
          have hc2 : 1 / γ₀ * (γ₀ * -Real.log (spatialMin (u τ))) =
              -Real.log (spatialMin (u τ)) := by field_simp [hγ₀.ne']
          rwa [hc1, hc2] at hmul
        have hlog_pow_hi : (-Real.log (spatialMin (u τ))) ^ κ ≤
            (2 / (1 + alpha)) ^ κ * (-Real.log (T_fin - τ)) ^ κ := by
          rw [← Real.mul_rpow (div_nonneg zero_le_two ha1.le) hlogT_τ.le]
          refine Real.rpow_le_rpow ?_ ?_ hκ.le
          · have h1 := Real.log_le_log hmp (hmu_small τ
              ⟨((le_max_right _ _).trans (le_max_right _ _)).trans hτ3.1, hτ3.2⟩)
            rw [Real.log_exp] at h1; linarith
          · have h1 := Real.log_le_log (mul_pos hB₁ (sub_pos.mpr hτ4.2)) (hmu_lo τ hτ3)
            rw [Real.log_rpow hmp, Real.log_mul hB₁.ne' (sub_pos.mpr hτ4.2).ne'] at h1
            have hB1_bd : -Real.log B₁ ≤ |Real.log B₁| := neg_le_abs _
            have h2 : |Real.log B₁| ≤ -Real.log (T_fin - τ) :=
              ((le_max_left _ _).trans (le_max_right _ _)).trans (hlogT_ge τ hτ4)
            have h3 : (1 + alpha) * -Real.log (spatialMin (u τ)) ≤ 2 * -Real.log (T_fin - τ) := by
              linarith
            have hmul := mul_le_mul_of_nonneg_left h3 (div_nonneg zero_le_one ha1.le)
            have hc1 : 1 / (1 + alpha) * ((1 + alpha) * -Real.log (spatialMin (u τ))) =
                -Real.log (spatialMin (u τ)) := by field_simp [ha1.ne']
            have hc2 : 1 / (1 + alpha) * (2 * -Real.log (T_fin - τ)) =
                2 / (1 + alpha) * -Real.log (T_fin - τ) := by ring
            rwa [hc1, hc2] at hmul
        refine ⟨?_, ?_⟩
        · calc -K₂ * (-Real.log (T_fin - τ)) ^ κ
              = -K₂ * ((spatialMin (u τ)) ^ ((1 + alpha) - 1) * (spatialMin (u τ)) ^ (-alpha)) *
                  (-Real.log (T_fin - τ)) ^ κ := by rw [hpow_cancel, mul_one]
            _ = (1 + alpha) * (spatialMin (u τ)) ^ ((1 + alpha) - 1) *
                  (-c₂ * (spatialMin (u τ)) ^ (-alpha) *
                    ((2 / (1 + alpha)) ^ κ * (-Real.log (T_fin - τ)) ^ κ)) := by
                dsimp [K₂]; ring
            _ ≤ (1 + alpha) * (spatialMin (u τ)) ^ ((1 + alpha) - 1) *
                  (-c₂ * (spatialMin (u τ)) ^ (-alpha) * (-Real.log (spatialMin (u τ))) ^ κ) := by
                refine mul_le_mul_of_nonneg_left ?_ hpre_nn
                have hup_nn : 0 ≤ (spatialMin (u τ)) ^ (-alpha) := Real.rpow_nonneg hmp.le _
                nlinarith [mul_le_mul_of_nonneg_left hlog_pow_hi hup_nn, hc₂]
            _ ≤ _ := mul_le_mul_of_nonneg_left (hrhs_log τ hτ3).1 hpre_nn
        · calc _ ≤ (1 + alpha) * (spatialMin (u τ)) ^ ((1 + alpha) - 1) *
                  (-c₁ * (spatialMin (u τ)) ^ (-alpha) * (-Real.log (spatialMin (u τ))) ^ κ) :=
                mul_le_mul_of_nonneg_left (hrhs_log τ hτ3).2 hpre_nn
            _ ≤ (1 + alpha) * (spatialMin (u τ)) ^ ((1 + alpha) - 1) *
                  (-c₁ * (spatialMin (u τ)) ^ (-alpha) *
                    ((1 / (2 * γ₀)) ^ κ * (-Real.log (T_fin - τ)) ^ κ)) := by
                refine mul_le_mul_of_nonneg_left ?_ hpre_nn
                have hup_nn : 0 ≤ (spatialMin (u τ)) ^ (-alpha) := Real.rpow_nonneg hmp.le _
                nlinarith [mul_le_mul_of_nonneg_left hlog_pow_lo hup_nn, hc₁]
            _ = -K₁ * ((spatialMin (u τ)) ^ ((1 + alpha) - 1) * (spatialMin (u τ)) ^ (-alpha)) *
                  (-Real.log (T_fin - τ)) ^ κ := by dsimp [K₁]; ring
            _ = -K₁ * (-Real.log (T_fin - τ)) ^ κ := by rw [hpow_cancel, mul_one]
      have hTt_small' : T_fin - t ≤ Real.exp (-(2 * κ + 1)) := by
        refine (hTt_small t ht).trans (Real.exp_le_exp.mpr ?_)
        linarith [le_max_left (2 * κ + 1) (max |Real.log B₁| (2 * |Real.log B₂|))]
      obtain ⟨hint_lo, hint_hi⟩ := integral_neg_log_rpow_bounds hκ hs.1 hs.2 hTt_small'
      rw [hftc]
      refine ⟨?_, ?_⟩
      · calc -K₂ * (2 * (T_fin - t) * (-Real.log (T_fin - t)) ^ κ)
            ≤ -K₂ * ∫ τ in t..s, (-Real.log (T_fin - τ)) ^ κ :=
              mul_le_mul_of_nonpos_left hint_hi (by linarith)
          _ = ∫ τ in t..s, (-K₂ * (-Real.log (T_fin - τ)) ^ κ) := by
              rw [intervalIntegral.integral_const_mul]
          _ ≤ _ := intervalIntegral.integral_mono_on hs.1 (hint_log.const_mul _) hint_rhs
              (fun τ hτ ↦ (hpw τ hτ).1)
      · calc _ ≤ ∫ τ in t..s, (-K₁ * (-Real.log (T_fin - τ)) ^ κ) :=
              intervalIntegral.integral_mono_on hs.1 hint_rhs (hint_log.const_mul _)
                (fun τ hτ ↦ (hpw τ hτ).2)
          _ = -K₁ * ∫ τ in t..s, (-Real.log (T_fin - τ)) ^ κ := by
              rw [intervalIntegral.integral_const_mul]
          _ ≤ -K₁ * ((s - t) * (-Real.log (T_fin - t)) ^ κ) :=
              mul_le_mul_of_nonpos_left hint_lo (by linarith)
    have hlo_lim := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_sub
      (Filter.mem_of_superset hnhds fun s hs ↦ (hint_two s hs).1)
    have hhi_lim := le_of_tendsto_of_tendsto hlim_sub hlim_lo_fn
      (Filter.mem_of_superset hnhds fun s hs ↦ (hint_two s hs).2)
    refine ⟨by linarith, by linarith⟩
  -- Step C: Deduce the four AsympEquiv conclusions from hmu_rpow_rate and hlog_equiv
  have habs_logT : ∀ t ∈ Set.Ico t₄ T_fin, |Real.log (T_fin - t)| = -Real.log (T_fin - t) := by
    intro t ht
    exact abs_of_neg (by linarith [hlogT_ge t ht, hM_pos])
  have hu_min_rate : AsympEquiv T_fin
      (fun t ↦ (T_fin - t) ^ ((1 : ℝ) / (1 + alpha)) *
        |Real.log (T_fin - t)| ^ (p / ((p - 1 - beta) * (1 + alpha))))
      (fun t ↦ spatialMin (u t)) := by
    have hpow := hmu_rpow_rate.rpow_of_nonneg (one_div_nonneg.mpr ha1.le)
      ⟨t₄, ht₄, fun t ht ↦ mul_nonneg (sub_nonneg.mpr ht.2.le)
        (Real.rpow_nonneg (by linarith [hlogT_ge t ht, hM_pos]) _)⟩
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_nonneg (hpos_mu t ht).le _⟩
    refine (hpow.congr_left ⟨t₄, ht₄, fun t ht ↦ ?_⟩).congr_right
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
    · have hTt_nn : 0 ≤ T_fin - t := sub_nonneg.mpr ht.2.le
      have hL_nn : 0 ≤ -Real.log (T_fin - t) := by linarith [hlogT_ge t ht, hM_pos]
      rw [Real.mul_rpow hTt_nn (Real.rpow_nonneg hL_nn _), ← Real.rpow_mul hL_nn, habs_logT t ht]
      congr 2; dsimp [κ, r]; field_simp [hr.ne', ha1.ne']
    · rw [← Real.rpow_mul (hpos_mu t ht).le, mul_one_div_cancel ha1.ne', Real.rpow_one]
  have hu_xu_rate : AsympEquiv T_fin
      (fun t ↦ (T_fin - t) ^ ((1 : ℝ) / (1 + alpha)) *
        |Real.log (T_fin - t)| ^ (p / ((p - 1 - beta) * (1 + alpha))))
      (fun t ↦ u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) :=
    hu_min_rate.congr_right ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t _ ↦
      (spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)).symm⟩
  have hv_xu_rate : AsympEquiv T_fin
      (fun t ↦ |Real.log (T_fin - t)| ^ ((1 : ℝ) / (1 - p + beta)))
      (fun t ↦ v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) := by
    have hv_r_logT : AsympEquiv T_fin
        (fun t ↦ |Real.log (T_fin - t)|)
        (fun t ↦ (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (-r)) := by
      have h1 := hlog_equiv.congr_right ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t _ ↦
        congrArg (fun x ↦ -Real.log x) (spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)).symm⟩
      exact (h1.trans hv_r_xu).congr_left ⟨t₄, ht₄, fun t ht ↦ (habs_logT t ht).symm⟩
    have hpow := hv_r_logT.rpow_of_nonpos (neg_nonpos.mpr (one_div_nonneg.mpr hr.le))
      ⟨t₄, ht₄, fun t ht ↦ by rw [habs_logT t ht]; linarith [hlogT_ge t ht, hM_pos]⟩
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_pos_of_pos (hpos_v_xu t ht) _⟩
    refine (hpow.congr_left ⟨t₄, ht₄, fun t _ ↦ ?_⟩).congr_right
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
    · congr 1; dsimp [r]; rw [← div_neg]; congr 1; ring
    · rw [← Real.rpow_mul (hpos_v_xu t ht).le]
      have hexp : -r * -(1 / r) = 1 := by field_simp [hr.ne']
      rw [hexp, Real.rpow_one]
  -- Compare x_v(t) and x_u(t) via spatial minima and key_primitive_estimate
  have hu_xv_le_exp : ∀ t ∈ Set.Ico 0 T_fin,
      u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)) ≤
        Real.exp (2 * D / mu) * u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)) := by
    intro t ht
    have hv_le : v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)) ≤
        v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)) := by
      rw [spatialMinPt_spec hΩ.nonempty hΩ.isBounded (v t)]
      exact spatialMin_le hΩ.isBounded (v t) _
    have hvr_ge : (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (-r) ≤
        (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (hpos_v_xv t ht) hv_le (by linarith)
    have h1 := abs_le.mp (hest t (by rwa [timeInterval_coe])
      (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)))
    have h2 := abs_le.mp (hest t (by rwa [timeInterval_coe])
      (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)))
    rw [hq_eq, hr1, primitivePsi_one_of_pos (hpos_u_xv t ht),
      primitivePsi_of_ne_one (by linarith : r + 1 ≠ 1)] at h1
    rw [hq_eq, hr1, primitivePsi_one_of_pos (hpos_u_xu t ht),
      primitivePsi_of_ne_one (by linarith : r + 1 ≠ 1)] at h2
    have hexp_eq : 1 - (r + 1) = -r := by ring
    rw [hexp_eq, div_neg] at h1 h2
    have hlam_r : lam * ((v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (-r) / r) ≤
        lam * ((v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) ^ (-r) / r) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hvr_ge hr.le) hp.lam_pos.le
    have hlog_le : Real.log (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) ≤
        Real.log (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) + 2 * D / mu := by
      have hmul_le : mu * Real.log (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) ≤
          mu * Real.log (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) + 2 * D := by
        linarith [h1.2, h2.1]
      have hdiv := div_le_div_of_nonneg_right hmul_le hp.mu_pos.le
      have hc1 : (mu * Real.log (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)))) / mu =
          Real.log (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) :=
        mul_div_cancel_left₀ _ hp.mu_pos.ne'
      have hc2 : (mu * Real.log (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) + 2 * D) / mu =
          Real.log (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) + 2 * D / mu := by
        field_simp [hp.mu_pos.ne']
      rwa [hc1, hc2] at hdiv
    calc u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))
        = Real.exp (Real.log (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)))) :=
          (Real.exp_log (hpos_u_xv t ht)).symm
      _ ≤ Real.exp (Real.log (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) + 2 * D / mu) :=
          Real.exp_le_exp.mpr hlog_le
      _ = Real.exp (2 * D / mu) * u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)) := by
          rw [Real.exp_add, Real.exp_log (hpos_u_xu t ht), mul_comm]
  have hu_xv_asymp_xu : AsympEquiv T_fin
      (fun t ↦ u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)))
      (fun t ↦ u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) := by
    refine AsympEquiv.of_eventually
      ⟨1, zero_lt_one, Real.exp (2 * D / mu), Real.exp_pos _, 0, ⟨le_rfl, hq.pos_time⟩,
        fun t ht ↦ ?_⟩
    have hu_le : u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)) ≤
        u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)) := by
      rw [spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)]
      exact spatialMin_le hΩ.isBounded (u t) _
    exact ⟨by linarith, hu_xv_le_exp t ht⟩
  have hu_xv_rate : AsympEquiv T_fin
      (fun t ↦ (T_fin - t) ^ ((1 : ℝ) / (1 + alpha)) *
        |Real.log (T_fin - t)| ^ (p / ((p - 1 - beta) * (1 + alpha))))
      (fun t ↦ u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) :=
    hu_xu_rate.trans hu_xv_asymp_xu
  have hv_xv_asymp_xu : AsympEquiv T_fin
      (fun t ↦ v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)))
      (fun t ↦ v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) := by
    let B_log : ℝ := 4 * |D| / mu + 1
    obtain ⟨t₅, ht₅, hlog_big⟩ : ∃ t₅ ∈ Set.Ico 0 T_fin, ∀ t ∈ Set.Ico t₅ T_fin,
        B_log ≤ -Real.log (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) := by
      have hev := hlim_u_xu.eventually (gt_mem_nhds (Real.exp_pos (-B_log)))
      obtain ⟨rad, hrad_pos, hrad_sub⟩ :=
        Metric.mem_nhdsWithin_iff.mp (hev.and (Ico_mem_nhdsLT hq.pos_time))
      let t₅ : ℝ := max 0 (T_fin - rad / 2)
      refine ⟨t₅, ⟨le_max_left _ _, max_lt hq.pos_time (by linarith)⟩, fun t ht ↦ ?_⟩
      have hmem : t ∈ Metric.ball T_fin rad ∩ Set.Iio T_fin := by
        refine ⟨?_, ht.2⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
        have : T_fin - rad / 2 ≤ t₅ := le_max_right _ _
        linarith [ht.1]
      have hlt := (hrad_sub hmem).1
      have h1 := Real.log_le_log (hpos_u_xu t ⟨(le_max_left _ _).trans ht.1, ht.2⟩) hlt.le
      rw [Real.log_exp] at h1; linarith
    have hlog_xv_xu : AsympEquiv T_fin
        (fun t ↦ -Real.log (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))))
        (fun t ↦ -Real.log (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)))) := by
      refine AsympEquiv.of_eventually ⟨1 / 2, by norm_num, 1, zero_lt_one, t₅, ht₅, fun t ht ↦ ?_⟩
      have ht_ico : t ∈ Set.Ico 0 T_fin := ⟨ht₅.1.trans ht.1, ht.2⟩
      have hu_le : u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)) ≤
          u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)) := by
        rw [spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)]
        exact spatialMin_le hΩ.isBounded (u t) _
      have hlog1 := Real.log_le_log (hpos_u_xv t ht_ico) (hu_xv_le_exp t ht_ico)
      rw [Real.log_mul (Real.exp_pos _).ne' (hpos_u_xu t ht_ico).ne', Real.log_exp] at hlog1
      have hlog2 := Real.log_le_log (hpos_u_xu t ht_ico) hu_le
      have hB_ge := hlog_big t ht
      have hD_bd : 2 * D / mu ≤ 2 * |D| / mu :=
        div_le_div_of_nonneg_right (by linarith [le_abs_self D]) hp.mu_pos.le
      have h42 : 4 * |D| / mu = 2 * (2 * |D| / mu) := by ring
      dsimp [B_log] at hB_ge
      refine ⟨by linarith, by linarith⟩
    have hvr_eq := (hv_r_xu.symm.trans hlog_xv_xu).trans hv_r_xv
    have hpow := hvr_eq.rpow_of_nonpos (neg_nonpos.mpr (one_div_nonneg.mpr hr.le))
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_pos_of_pos (hpos_v_xu t ht) _⟩
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_pos_of_pos (hpos_v_xv t ht) _⟩
    refine (hpow.congr_left ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩).congr_right
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
    · rw [← Real.rpow_mul (hpos_v_xu t ht).le]
      have hexp : -r * -(1 / r) = 1 := by field_simp [hr.ne']
      rw [hexp, Real.rpow_one]
    · rw [← Real.rpow_mul (hpos_v_xv t ht).le]
      have hexp : -r * -(1 / r) = 1 := by field_simp [hr.ne']
      rw [hexp, Real.rpow_one]
  exact ⟨hu_xu_rate, hv_xu_rate, hu_xv_rate, hv_xu_rate.trans hv_xv_asymp_xu⟩

/-- Theorem 1.4(iii) (`lema.qrate.sim`): for $p - \beta = 1 < q - \alpha$, any quenching
solution $(u, v)$ satisfies
$$u(x_u(t), t) \sim |\log(T - t)|^{\frac{1}{1 - q + \alpha}}, \qquad
  v(x_u(t), t) \sim (T - t)^{\frac{1}{1+\beta}}
    |\log(T - t)|^{\frac{q}{(q - 1 - \alpha)(1 + \beta)}},$$
and the identical asymptotic rates hold along $x_v(t)$ (obtained from Case (ii) by exchanging
$(u, \lambda, p, \alpha) \leftrightarrow (v, \mu, q, \beta)$). -/
theorem simultaneous_quenching_rate_case_iii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    (hq : Quenches T_fin u v)
    (hp_eq : p - beta = 1) (hq_gt : 1 < q - alpha) :
    let x_u : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (u t)
    let x_v : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (v t)
    let expULog : ℝ := 1 / (1 - q + alpha)
    let expVLog : ℝ := q / ((q - 1 - alpha) * (1 + beta))
    AsympEquiv T_fin (fun t ↦ |Real.log (T_fin - t)| ^ expULog)
      (fun t ↦ u t (x_u t)) ∧
    AsympEquiv T_fin
      (fun t ↦ (T_fin - t) ^ ((1 : ℝ) / (1 + beta)) * |Real.log (T_fin - t)| ^ expVLog)
      (fun t ↦ v t (x_u t)) ∧
    AsympEquiv T_fin (fun t ↦ |Real.log (T_fin - t)| ^ expULog)
      (fun t ↦ u t (x_v t)) ∧
    AsympEquiv T_fin
      (fun t ↦ (T_fin - t) ^ ((1 : ℝ) / (1 + beta)) * |Real.log (T_fin - t)| ^ expVLog)
      (fun t ↦ v t (x_v t)) := by
  have hswap := simultaneous_quenching_rate_case_ii hΩ hJ
    (isPosParams_swap_sim hp) (isClassicalSolution_swap_sim hsol) (quenches_swap_sim hq)
    hq_gt hp_eq
  dsimp only at hswap ⊢
  exact ⟨hswap.2.2.2, hswap.2.2.1, hswap.2.1, hswap.1⟩

/-- Theorem 1.4 (`lema.qrate.sim`): complete simultaneous quenching rate classification across all
five parameter regimes (i)–(v) of `arXiv:2512.13291v1`, incorporating the sharp logarithmic
exponents in (ii)–(iii) and uncoupled-exponent denominators in (iv) documented in
`Papers/arxiv_2512_13291/README.md` (`## Formalization Notes`). -/
theorem simultaneous_quenching_rate {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    (hq : Quenches T_fin u v) :
    let x_u : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (u t)
    let x_v : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (v t)
    let Δ : ℝ := p * q - (1 + alpha) * (1 + beta)
    let expU_i : ℝ := (p - 1 - beta) / Δ
    let expV_i : ℝ := (q - 1 - alpha) / Δ
    (1 < p - beta → 1 < q - alpha →
      AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expU_i) (fun t ↦ u t (x_u t)) ∧
      AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expV_i) (fun t ↦ v t (x_u t)) ∧
      AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expU_i) (fun t ↦ u t (x_v t)) ∧
      AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expV_i) (fun t ↦ v t (x_v t))) ∧
    (1 < p - beta → q - alpha = 1 →
      AsympEquiv T_fin
        (fun t ↦ (T_fin - t) ^ ((1 : ℝ) / (1 + alpha)) *
          |Real.log (T_fin - t)| ^ (p / ((p - 1 - beta) * (1 + alpha))))
        (fun t ↦ u t (x_u t)) ∧
      AsympEquiv T_fin (fun t ↦ |Real.log (T_fin - t)| ^ ((1 : ℝ) / (1 - p + beta)))
        (fun t ↦ v t (x_u t)) ∧
      AsympEquiv T_fin
        (fun t ↦ (T_fin - t) ^ ((1 : ℝ) / (1 + alpha)) *
          |Real.log (T_fin - t)| ^ (p / ((p - 1 - beta) * (1 + alpha))))
        (fun t ↦ u t (x_v t)) ∧
      AsympEquiv T_fin (fun t ↦ |Real.log (T_fin - t)| ^ ((1 : ℝ) / (1 - p + beta)))
        (fun t ↦ v t (x_v t))) ∧
    (p - beta = 1 → 1 < q - alpha →
      AsympEquiv T_fin (fun t ↦ |Real.log (T_fin - t)| ^ ((1 : ℝ) / (1 - q + alpha)))
        (fun t ↦ u t (x_u t)) ∧
      AsympEquiv T_fin
        (fun t ↦ (T_fin - t) ^ ((1 : ℝ) / (1 + beta)) *
          |Real.log (T_fin - t)| ^ (q / ((q - 1 - alpha) * (1 + beta))))
        (fun t ↦ v t (x_u t)) ∧
      AsympEquiv T_fin (fun t ↦ |Real.log (T_fin - t)| ^ ((1 : ℝ) / (1 - q + alpha)))
        (fun t ↦ u t (x_v t)) ∧
      AsympEquiv T_fin
        (fun t ↦ (T_fin - t) ^ ((1 : ℝ) / (1 + beta)) *
          |Real.log (T_fin - t)| ^ (q / ((q - 1 - alpha) * (1 + beta))))
        (fun t ↦ v t (x_v t))) ∧
    (p - beta = 1 → q - alpha = 1 →
      let denom : ℝ := (1 + alpha) * lam + (1 + beta) * mu
      AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ (lam / denom)) (fun t ↦ u t (x_u t)) ∧
      AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ (mu / denom)) (fun t ↦ v t (x_u t)) ∧
      AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ (lam / denom)) (fun t ↦ u t (x_v t)) ∧
      AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ (mu / denom)) (fun t ↦ v t (x_v t))) ∧
    (p - beta < 1 → q - alpha < 1 → IsSimultaneousQuenching T_fin u v →
      ∀ t_min ∈ Set.Ico 0 T_fin, (∀ t ∈ Set.Ico t_min T_fin, x_u t = x_v t) →
      AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expU_i) (fun t ↦ u t (x_u t)) ∧
      AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expV_i) (fun t ↦ v t (x_u t)) ∧
      AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expU_i) (fun t ↦ u t (x_v t)) ∧
      AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expV_i) (fun t ↦ v t (x_v t))) :=
  ⟨simultaneous_quenching_rate_case_i hΩ hJ hp hsol hq,
   simultaneous_quenching_rate_case_ii hΩ hJ hp hsol hq,
   simultaneous_quenching_rate_case_iii hΩ hJ hp hsol hq,
   simultaneous_quenching_rate_case_iv hΩ hJ hp hsol hq,
   simultaneous_quenching_rate_case_v hΩ hJ hp hsol hq⟩

end LogarithmicAndUnifiedRates

end Papers.arxiv_2512_13291
