module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yang, Jian Wang, "Weak irreducibility
   of stochastic delay differential equation driven by pure jump noise", arXiv:2509.01519,
   https://arxiv.org/abs/2509.01519. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01519.LipschitzExistence

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Global Dissipative Well-Posedness and Asymptotic Stability `(A1-1)`

This module formalizes the dissipative energy estimates `(3.3)`–`(3.7)`, global pathwise
existence and uniqueness for the deterministic delay equation `(2.2)`, the small-jump
equation `(2.3)`, and the full Lévy-driven equation `(1.1)` under `(H1)`, `(H2)`, and the
stability balance conditions of Proposition 3.1, as well as the global asymptotic stability
property `(A1-1)` ($\lim_{t \to \infty} \|X^\xi_t\|_r = 0$) (`arXiv:2509.01519`, Section 3).
-/

@[expose] public section

namespace Papers.arxiv_2509_01519

attribute [local instance] WeakDissipativeData.isProb_μ1 WeakDissipativeData.isProb_μ2

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal Topology

section DelayPairBound

variable {n : ℕ}

private lemma stronglyMeasurable_of_rightContinuous_real {g : ℝ → Euc n}
    (hg : IsRightContinuous g) : StronglyMeasurable g := by
  let approx : ℕ → ℝ → ℝ := fun m u ↦ ((⌊u * (2 : ℝ) ^ m⌋ : ℤ) + 1 : ℝ) / (2 : ℝ) ^ m
  refine stronglyMeasurable_of_tendsto atTop (f := fun m u ↦ g (approx m u)) (fun m ↦ ?_)
    (tendsto_pi_nhds.mpr fun u ↦ (hg u).tendsto.comp ?_)
  · have hd : Measurable fun k : ℤ ↦ g (((k : ℝ) + 1) / (2 : ℝ) ^ m) := Measurable.of_discrete
    exact hd.stronglyMeasurable.comp_measurable
      (Int.measurable_floor.comp (measurable_id.mul_const _))
  · have hgt : ∀ m, u < approx m u := fun m ↦ by
      dsimp only [approx]; rw [lt_div_iff₀ (by positivity)]; exact Int.lt_floor_add_one _
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_) (Eventually.of_forall hgt)
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
    have hdiv : (⌊u * (2 : ℝ) ^ m⌋ : ℝ) / (2 : ℝ) ^ m ≤ u :=
      (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
    have hpow := pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1) hm
    have h2 : approx m u = (⌊u * (2 : ℝ) ^ m⌋ : ℝ) / (2 : ℝ) ^ m + (1 / 2 : ℝ) ^ m := by
      dsimp only [approx]; rw [add_div, one_div_pow]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hgt m).le)]; linarith

private lemma stronglyMeasurable_nnreal_cadlag {x : ℝ≥0 → Euc n} (hx : IsCadlag x) :
    StronglyMeasurable x := by
  let ξ₀ : ExpCadlagPath n 1 := ⟨fun _ ↦ x 0, IsCadlag.const, ⟨0, by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_atBot]
    let B : ℝ := Real.log (ε / (‖x 0‖ + 1))
    refine ⟨⟨min B 0, Set.mem_Iic.mpr (min_le_right _ _)⟩, fun θ hθ ↦ ?_⟩
    rw [dist_zero_right, norm_smul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hθB : (θ : ℝ) ≤ B := le_trans hθ (min_le_left _ _)
    have hexp : Real.exp (θ : ℝ) ≤ ε / (‖x 0‖ + 1) :=
      (Real.exp_le_exp.mpr hθB).trans_eq (Real.exp_log (div_pos hε (by positivity)))
    calc Real.exp (θ : ℝ) * ‖x 0‖ ≤ (ε / (‖x 0‖ + 1)) * ‖x 0‖ :=
          mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ < (ε / (‖x 0‖ + 1)) * (‖x 0‖ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε (by positivity))
      _ = ε := div_mul_cancel₀ ε (by positivity)⟩⟩
  have hcad := isCadlag_splicePath ξ₀ hx rfl
  have heq : x = fun s : ℝ≥0 ↦ splicePath ξ₀ x (s : ℝ) :=
    funext fun s ↦ (splicePath_of_nonneg ξ₀ rfl s.2).symm
  rw [heq]
  exact (stronglyMeasurable_of_rightContinuous_real hcad.isRightContinuous).comp_measurable
    measurable_subtype_coe

/-- Delay integral bound for $H(y_s(\theta), w_s(\theta))$ extending `(3.6)` to arbitrary
càdlàg forcing $w$ with $w(0) = 0$. -/
theorem integral_exp_mul_delay_H_pair_le {r q₁ q₂ K t : ℝ} (hr : 0 < r)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hK : 0 ≤ K)
    {μ₁ : Measure NonposReal} [IsProbabilityMeasure μ₁]
    (hμ₁ : HasExpMoment μ₁ (max (2 * r) (q₁ * r)))
    {H : Euc n × Euc n → ℝ} (hH_cont : Continuous H) (hH_nonneg : ∀ p, 0 ≤ H p)
    (hH_bdd : ∀ a b, H (a, b) ≤ K * (‖a‖ ^ q₁ + ‖b‖ ^ q₂))
    {ξ : ExpCadlagPath n r} {y w : ℝ≥0 → Euc n}
    (hy : IsCadlag y) (hw : IsCadlag w) (hy0 : y 0 = ξ ⟨0, le_rfl⟩) (hw0 : w 0 = 0)
    (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) *
      (∫ θ : NonposReal,
        H (segment ξ y s.toNNReal θ, segment (0 : ExpCadlagPath n r) w s.toNNReal θ) ∂μ₁) ≤
      K * ‖ξ‖ ^ q₁ * expMoment μ₁ (q₁ * r) * ((Real.exp (2 * r * t) - 1) / (2 * r)) +
        expMoment μ₁ (2 * r) *
          ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * H (y s.toNNReal, w s.toNNReal) := by
  have hμ2 : HasExpMoment μ₁ (2 * r) := hasExpMoment_mono (le_max_left _ _) hμ₁
  have hμq : HasExpMoment μ₁ (q₁ * r) := hasExpMoment_mono (le_max_right _ _) hμ₁
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F : ℝ → NonposReal → ℝ := fun s θ ↦
    H (splicePath ξ y (s + (θ : ℝ)), splicePath (0 : ExpCadlagPath n r) w (s + (θ : ℝ)))
  have hsm_y : StronglyMeasurable (fun p : ℝ × NonposReal ↦ splicePath ξ y (p.1 + (p.2 : ℝ))) :=
    (stronglyMeasurable_of_rightContinuous_real
      (isCadlag_splicePath ξ hy hy0).isRightContinuous).comp_measurable
      (continuous_fst.add (continuous_subtype_val.comp continuous_snd)).measurable
  have hsm_w : StronglyMeasurable
      (fun p : ℝ × NonposReal ↦ splicePath (0 : ExpCadlagPath n r) w (p.1 + (p.2 : ℝ))) :=
    (stronglyMeasurable_of_rightContinuous_real
      (isCadlag_splicePath (0 : ExpCadlagPath n r) hw hw0).isRightContinuous).comp_measurable
      (continuous_fst.add (continuous_subtype_val.comp continuous_snd)).measurable
  have hF_sm : StronglyMeasurable (Function.uncurry F) :=
    (hH_cont.measurable.comp (hsm_y.measurable.prodMk hsm_w.measurable)).stronglyMeasurable
  obtain ⟨My, hMy⟩ := (isBounded_image_of_isCadlag_of_isCompact
    (hy.continuous_comp continuous_norm) isCompact_Icc).bddAbove
  obtain ⟨Mw, hMw⟩ := (isBounded_image_of_isCadlag_of_isCompact
    (hw.continuous_comp continuous_norm) isCompact_Icc).bddAbove
  let M_pos : ℝ := K * ((max My 0) ^ q₁ + (max Mw 0) ^ q₂)
  have hM_pos : 0 ≤ M_pos := by positivity
  let P : ℝ → NonposReal → ℝ := fun s θ ↦
    if 0 < s + (θ : ℝ) then Real.exp (2 * r * s) * F s θ else 0
  have hP_sm : StronglyMeasurable (Function.uncurry P) :=
    StronglyMeasurable.ite (measurableSet_lt measurable_const
      (measurable_fst.add (continuous_subtype_val.measurable.comp measurable_snd)))
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable.mul
        hF_sm)
      stronglyMeasurable_const
  let Mexp : ℝ := Real.exp (|2 * r| * t)
  have hexp_le : ∀ s ∈ Set.Ioc 0 t, Real.exp (2 * r * s) ≤ Mexp := fun s hs ↦
    Real.exp_le_exp.mpr <| (mul_le_mul_of_nonneg_right (le_abs_self _) hs.1.le).trans
      (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _))
  have hP_bdd : ∀ s ∈ Set.Ioc 0 t, ∀ θ : NonposReal, ‖P s θ‖ ≤ Mexp * M_pos := fun s hs θ ↦ by
    dsimp only [P]; split_ifs with hpos
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hH_nonneg _))]
      have hst : (s + (θ : ℝ)).toNNReal ≤ t.toNNReal :=
        Real.toNNReal_le_toNNReal (by linarith [show (θ : ℝ) ≤ 0 from θ.2, hs.2])
      have hy_le : ‖y (s + (θ : ℝ)).toNNReal‖ ≤ max My 0 :=
        (hMy ⟨_, ⟨zero_le, hst⟩, rfl⟩).trans (le_max_left _ _)
      have hw_le : ‖w (s + (θ : ℝ)).toNNReal‖ ≤ max Mw 0 :=
        (hMw ⟨_, ⟨zero_le, hst⟩, rfl⟩).trans (le_max_left _ _)
      have hF_le : F s θ ≤ M_pos := by
        dsimp only [F]
        have hnn : (⟨s + (θ : ℝ), hpos.le⟩ : ℝ≥0) = (s + (θ : ℝ)).toNNReal :=
          Subtype.ext (Real.coe_toNNReal _ hpos.le).symm
        rw [splicePath_of_pos _ _ hpos, splicePath_of_pos _ _ hpos, hnn]
        exact (hH_bdd _ _).trans (mul_le_mul_of_nonneg_left (add_le_add
          (Real.rpow_le_rpow (norm_nonneg _) hy_le hq₁.le)
          (Real.rpow_le_rpow (norm_nonneg _) hw_le hq₂.le)) hK)
      exact mul_le_mul (hexp_le s hs) hF_le (hH_nonneg _) (by positivity)
    · rw [norm_zero]; positivity
  have hP_int : Integrable (Function.uncurry P) (ν.prod μ₁) :=
    (integrable_const (Mexp * M_pos)).mono' hP_sm.aestronglyMeasurable
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc) |>.mono
        fun p hp ↦ hP_bdd p.1 hp p.2)
  have h_neg : ∀ s ∈ Set.Ioc 0 t, ∀ θ : NonposReal, s + (θ : ℝ) ≤ 0 →
      Real.exp (2 * r * s) * F s θ ≤
        (K * ‖ξ‖ ^ q₁ * Real.exp (2 * r * s)) * Real.exp (-(q₁ * r) * (θ : ℝ)) := by
    intro s hs θ hle
    dsimp only [F]
    rw [splicePath_of_nonpos _ _ hle, splicePath_of_nonpos _ _ hle]
    change Real.exp (2 * r * s) * H (ξ ⟨s + (θ : ℝ), hle⟩, 0) ≤ _
    have hH0 : H (ξ ⟨s + (θ : ℝ), hle⟩, 0) ≤ K * ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ^ q₁ := by
      simpa [Real.zero_rpow hq₂.ne'] using hH_bdd (ξ ⟨s + (θ : ℝ), hle⟩) 0
    have hnorm_xi : ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ≤ Real.exp (-r * (s + (θ : ℝ))) * ‖ξ‖ := by
      have h1 := ExpCadlagPath.exp_mul_norm_le_norm ξ ⟨s + (θ : ℝ), hle⟩
      change Real.exp (r * (s + (θ : ℝ))) * ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ≤ ‖ξ‖ at h1
      calc ‖ξ ⟨s + (θ : ℝ), hle⟩‖
          = Real.exp (-r * (s + (θ : ℝ))) *
              (Real.exp (r * (s + (θ : ℝ))) * ‖ξ ⟨s + (θ : ℝ), hle⟩‖) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (-r * (s + (θ : ℝ))) * ‖ξ‖ :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have hrp : ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ^ q₁ ≤
        Real.exp (-(q₁ * r) * (s + (θ : ℝ))) * ‖ξ‖ ^ q₁ := by
      calc ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ^ q₁ ≤ (Real.exp (-r * (s + (θ : ℝ))) * ‖ξ‖) ^ q₁ :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm_xi hq₁.le
        _ = Real.exp (-(q₁ * r) * (s + (θ : ℝ))) * ‖ξ‖ ^ q₁ := by
            rw [Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul]; congr 2; ring
    have hexp_s : Real.exp (-(q₁ * r) * (s + (θ : ℝ))) ≤ Real.exp (-(q₁ * r) * (θ : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith [mul_nonneg (mul_nonneg hq₁.le hr.le) hs.1.le])
    calc Real.exp (2 * r * s) * H (ξ ⟨s + (θ : ℝ), hle⟩, 0)
        ≤ Real.exp (2 * r * s) * (K * (Real.exp (-(q₁ * r) * (θ : ℝ)) * ‖ξ‖ ^ q₁)) := by
          gcongr; exact hH0.trans (mul_le_mul_of_nonneg_left
            (hrp.trans (mul_le_mul_of_nonneg_right hexp_s (by positivity))) hK)
      _ = (K * ‖ξ‖ ^ q₁ * Real.exp (2 * r * s)) * Real.exp (-(q₁ * r) * (θ : ℝ)) := by ring
  have hP_fub : (∫ s, ∫ θ : NonposReal, P s θ ∂μ₁ ∂ν) ≤
      expMoment μ₁ (2 * r) *
        ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * H (y s.toNNReal, w s.toNNReal) := by
    rw [integral_integral_swap hP_int]
    have hθ_le : ∀ θ : NonposReal, (∫ s, P s θ ∂ν) ≤
        Real.exp (-(2 * r) * (θ : ℝ)) *
          ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * H (y s.toNNReal, w s.toNNReal) := by
      intro θ
      have hset : Set.Ioc 0 t ∩ Set.Ioi (-(θ : ℝ)) = Set.Ioc (min t (-(θ : ℝ))) t := by
        ext s; simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Ioi, min_lt_iff]
        have hθ0 : 0 ≤ -(θ : ℝ) := neg_nonneg.mpr θ.2
        exact ⟨fun h ↦ ⟨Or.inr h.2, h.1.2⟩,
          fun h ↦ ⟨⟨hθ0.trans_lt (h.1.resolve_left h.2.not_gt), h.2⟩, h.1.resolve_left h.2.not_gt⟩⟩
      have hrew : ∀ s : ℝ, P s θ =
          (Set.Ioi (-(θ : ℝ))).indicator (fun s ↦ Real.exp (2 * r * s) * F s θ) s := fun s ↦ by
        dsimp only [P, Set.indicator]; simp only [Set.mem_Ioi]
        split_ifs with h1 h2
        · rfl
        · exact absurd (by linarith) h2
        · exact absurd (by linarith) h1
        · rfl
      simp_rw [hrew]
      change (∫ s in Set.Ioc 0 t, (Set.Ioi (-(θ : ℝ))).indicator _ s) ≤ _
      rw [setIntegral_indicator measurableSet_Ioi, hset]
      have hmin_le : min t (-(θ : ℝ)) ≤ t := min_le_left _ _
      have hshift := intervalIntegral.integral_comp_add_right
        (fun u : ℝ ↦ Real.exp (2 * r * (u - (θ : ℝ))) * H (y u.toNNReal, w u.toNNReal)) (θ : ℝ)
        (a := min t (-(θ : ℝ))) (b := t)
      simp_rw [add_sub_cancel_right] at hshift
      have hcongr_s : (∫ s in Set.Ioc (min t (-(θ : ℝ))) t, Real.exp (2 * r * s) * F s θ) =
          ∫ u in (min t (-(θ : ℝ)) + (θ : ℝ))..(t + (θ : ℝ)),
            Real.exp (2 * r * (u - (θ : ℝ))) * H (y u.toNNReal, w u.toNNReal) := by
        rw [← intervalIntegral.integral_of_le hmin_le, ← hshift,
          intervalIntegral.integral_of_le hmin_le, intervalIntegral.integral_of_le hmin_le]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hpos : 0 < s + (θ : ℝ) := by
          rcases le_total t (-(θ : ℝ)) with h | h
          · rw [min_eq_left h] at hs; linarith [hs.1, hs.2]
          · rw [min_eq_right h] at hs; linarith [hs.1]
        have hnn : (⟨s + (θ : ℝ), hpos.le⟩ : ℝ≥0) = (s + (θ : ℝ)).toNNReal :=
          Subtype.ext (Real.coe_toNNReal _ hpos.le).symm
        dsimp only [F]
        rw [splicePath_of_pos _ _ hpos, splicePath_of_pos _ _ hpos, hnn]
      rw [hcongr_s]
      have hsub_eq : (∫ u in (min t (-(θ : ℝ)) + (θ : ℝ))..(t + (θ : ℝ)),
          Real.exp (2 * r * (u - (θ : ℝ))) * H (y u.toNNReal, w u.toNNReal)) =
          Real.exp (-(2 * r) * (θ : ℝ)) *
            ∫ u in (min t (-(θ : ℝ)) + (θ : ℝ))..(t + (θ : ℝ)),
              Real.exp (2 * r * u) * H (y u.toNNReal, w u.toNNReal) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext u; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hsub_eq]
      have hint_rhs : IntervalIntegrable
          (fun u : ℝ ↦ Real.exp (2 * r * u) * H (y u.toNNReal, w u.toNNReal)) volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
        refine (integrableOn_const (C := Mexp * M_pos) (hs := measure_Ioc_lt_top.ne)
          (hC := ENNReal.coe_ne_top)).mono'
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).stronglyMeasurable.mul
            (hH_cont.measurable.comp ((stronglyMeasurable_nnreal_cadlag hy).measurable.comp
              continuous_real_toNNReal.measurable |>.prodMk
              ((stronglyMeasurable_nnreal_cadlag hw).measurable.comp
                continuous_real_toNNReal.measurable))).stronglyMeasurable).aestronglyMeasurable)
          (ae_restrict_mem measurableSet_Ioc |>.mono fun u hu ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hH_nonneg _))]
        have hut : u.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hu.2
        have hF_le : H (y u.toNNReal, w u.toNNReal) ≤ M_pos := (hH_bdd _ _).trans
          (mul_le_mul_of_nonneg_left (add_le_add
            (Real.rpow_le_rpow (norm_nonneg _)
              ((hMy ⟨_, ⟨zero_le, hut⟩, rfl⟩).trans (le_max_left _ _)) hq₁.le)
            (Real.rpow_le_rpow (norm_nonneg _)
              ((hMw ⟨_, ⟨zero_le, hut⟩, rfl⟩).trans (le_max_left _ _)) hq₂.le)) hK)
        exact mul_le_mul (hexp_le u hu) hF_le (hH_nonneg _) (by positivity)
      have hmono_int : (∫ u in (min t (-(θ : ℝ)) + (θ : ℝ))..(t + (θ : ℝ)),
          Real.exp (2 * r * u) * H (y u.toNNReal, w u.toNNReal)) ≤
          ∫ u in (0 : ℝ)..t, Real.exp (2 * r * u) * H (y u.toNNReal, w u.toNNReal) := by
        rcases le_total t (-(θ : ℝ)) with hle_t | hge_t
        · rw [min_eq_left hle_t, intervalIntegral.integral_same]
          exact intervalIntegral.integral_nonneg ht fun u _ ↦
            mul_nonneg (Real.exp_pos _).le (hH_nonneg _)
        · have hlo : min t (-(θ : ℝ)) + (θ : ℝ) = 0 := by rw [min_eq_right hge_t]; ring
          rw [hlo]
          exact intervalIntegral.integral_mono_interval le_rfl (by linarith)
            (by linarith [show (θ : ℝ) ≤ 0 from θ.2])
            (Eventually.of_forall fun u ↦ mul_nonneg (Real.exp_pos _).le (hH_nonneg _)) hint_rhs
      exact mul_le_mul_of_nonneg_left hmono_int (Real.exp_pos _).le
    calc (∫ θ : NonposReal, ∫ s, P s θ ∂ν ∂μ₁)
        ≤ ∫ θ : NonposReal, Real.exp (-(2 * r) * (θ : ℝ)) *
            (∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * H (y s.toNNReal, w s.toNNReal)) ∂μ₁ :=
          integral_mono (hP_int.integral_prod_right) (hμ2.mul_const _) hθ_le
      _ = expMoment μ₁ (2 * r) *
            ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * H (y s.toNNReal, w s.toNNReal) := by
          rw [integral_mul_const]; rfl
  have h_pt : ∀ s ∈ Set.Ioc 0 t, Real.exp (2 * r * s) * (∫ θ : NonposReal, F s θ ∂μ₁) ≤
      (K * ‖ξ‖ ^ q₁ * Real.exp (2 * r * s)) * expMoment μ₁ (q₁ * r) +
        ∫ θ : NonposReal, P s θ ∂μ₁ := fun s hs ↦ by
    have hint_P : Integrable (fun θ : NonposReal ↦ P s θ) μ₁ :=
      (integrable_const (Mexp * M_pos)).mono'
        (hP_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun θ ↦ hP_bdd s hs θ)
    have hint_neg : Integrable (fun θ : NonposReal ↦
        (K * ‖ξ‖ ^ q₁ * Real.exp (2 * r * s)) * Real.exp (-(q₁ * r) * (θ : ℝ))) μ₁ :=
      hμq.const_mul _
    have h_ub : ∀ θ : NonposReal, Real.exp (2 * r * s) * F s θ ≤
        (K * ‖ξ‖ ^ q₁ * Real.exp (2 * r * s)) * Real.exp (-(q₁ * r) * (θ : ℝ)) + P s θ := fun θ ↦ by
      by_cases hle : s + (θ : ℝ) ≤ 0
      · have hP0 : 0 ≤ P s θ := by
          dsimp only [P]; split_ifs; exacts [mul_nonneg (Real.exp_pos _).le (hH_nonneg _), le_rfl]
        linarith [h_neg s hs θ hle]
      · have hpos := not_le.mp hle
        have hPeq : P s θ = Real.exp (2 * r * s) * F s θ := by
          dsimp only [P]; simp only [hpos, ↓reduceIte]
        linarith [mul_nonneg (by positivity : 0 ≤ K * ‖ξ‖ ^ q₁ * Real.exp (2 * r * s))
          (Real.exp_pos (-(q₁ * r) * (θ : ℝ))).le]
    have hint_F : Integrable (fun θ : NonposReal ↦ Real.exp (2 * r * s) * F s θ) μ₁ :=
      (hint_neg.add hint_P).mono'
        (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable.mul
          hF_sm).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun θ ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hH_nonneg _))]; exact h_ub θ)
    rw [← integral_const_mul]
    calc ∫ θ : NonposReal, Real.exp (2 * r * s) * F s θ ∂μ₁
        ≤ ∫ θ : NonposReal,
            ((K * ‖ξ‖ ^ q₁ * Real.exp (2 * r * s)) * Real.exp (-(q₁ * r) * (θ : ℝ)) + P s θ) ∂μ₁ :=
          integral_mono hint_F (hint_neg.add hint_P) h_ub
      _ = (K * ‖ξ‖ ^ q₁ * Real.exp (2 * r * s)) * expMoment μ₁ (q₁ * r) +
            ∫ θ : NonposReal, P s θ ∂μ₁ := by
          rw [integral_add hint_neg hint_P, integral_const_mul]; rfl
  have hb_int : IntervalIntegrable
      (fun s : ℝ ↦ (K * ‖ξ‖ ^ q₁ * Real.exp (2 * r * s)) * expMoment μ₁ (q₁ * r)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hb_ν : Integrable (fun s : ℝ ↦
      (K * ‖ξ‖ ^ q₁ * Real.exp (2 * r * s)) * expMoment μ₁ (q₁ * r)) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hb_int
  have hP_l : Integrable (fun s : ℝ ↦ ∫ θ : NonposReal, P s θ ∂μ₁) ν := hP_int.integral_prod_left
  have hint_rhs : Integrable (fun s : ℝ ↦
      (K * ‖ξ‖ ^ q₁ * Real.exp (2 * r * s)) * expMoment μ₁ (q₁ * r) +
        ∫ θ : NonposReal, P s θ ∂μ₁) ν :=
    hb_ν.add hP_l
  have hint_lhs : Integrable
      (fun s : ℝ ↦ Real.exp (2 * r * s) * (∫ θ : NonposReal, F s θ ∂μ₁)) ν :=
    hint_rhs.mono'
      ((((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable.mul
        hF_sm).integral_prod_right (ν := μ₁)).aestronglyMeasurable.congr
        (Eventually.of_forall fun s ↦ integral_const_mul (Real.exp (2 * r * s)) (F s)))
      (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (integral_nonneg fun θ ↦ hH_nonneg _))]
        exact h_pt s hs)
  have h_mono : (∫ s, Real.exp (2 * r * s) * ∫ θ : NonposReal, F s θ ∂μ₁ ∂ν) ≤
      (∫ s in (0 : ℝ)..t, (K * ‖ξ‖ ^ q₁ * Real.exp (2 * r * s)) * expMoment μ₁ (q₁ * r)) +
        ∫ s, ∫ θ : NonposReal, P s θ ∂μ₁ ∂ν := by
    have hm := integral_mono_ae hint_lhs hint_rhs (ae_restrict_mem measurableSet_Ioc |>.mono h_pt)
    rw [integral_add hb_ν hP_l] at hm
    rw [intervalIntegral.integral_of_le ht]
    exact hm
  have hexp_int : (∫ s in (0 : ℝ)..t,
      (K * ‖ξ‖ ^ q₁ * Real.exp (2 * r * s)) * expMoment μ₁ (q₁ * r)) =
      K * ‖ξ‖ ^ q₁ * expMoment μ₁ (q₁ * r) * ((Real.exp (2 * r * t) - 1) / (2 * r)) := by
    have hrew : (fun s : ℝ ↦ (K * ‖ξ‖ ^ q₁ * Real.exp (2 * r * s)) * expMoment μ₁ (q₁ * r)) =
        fun s : ℝ ↦ (K * ‖ξ‖ ^ q₁ * expMoment μ₁ (q₁ * r)) • Real.exp ((2 * r) * s) := by
      ext s; simp [smul_eq_mul]; ring
    rw [hrew, intervalIntegral.integral_smul,
      intervalIntegral.integral_comp_mul_left (fun u ↦ Real.exp u) (show 2 * r ≠ 0 by positivity)]
    simp [integral_exp, smul_eq_mul, div_eq_inv_mul]
  have hcongr_lhs : (∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) *
      (∫ θ : NonposReal,
        H (segment ξ y s.toNNReal θ, segment (0 : ExpCadlagPath n r) w s.toNNReal θ) ∂μ₁)) =
      ∫ s, Real.exp (2 * r * s) * ∫ θ : NonposReal, F s θ ∂μ₁ ∂ν := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    congr 1; refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only [F]
    rw [segment_apply hy hy0 s.toNNReal θ,
      segment_apply hw (show w 0 = (0 : ExpCadlagPath n r) ⟨0, le_rfl⟩ from hw0) s.toNNReal θ,
      Real.coe_toNNReal s hs.1.le]
  rw [hcongr_lhs]
  linarith [h_mono, hP_fub, hexp_int]

end DelayPairBound

/-! ### Dissipative a priori bound and global well-posedness `(3.3)`–`(3.7)` -/

section DissipativeGlobal

variable {n : ℕ} {r : ℝ}

/-- Explicit nondecreasing energy bound $B(r, hd, \xi, w, T)$ controlling $e^{2rt}\|y(t) - w(t)\|^2$
on $[0, T]$ for any pathwise integral solution under `(H1)`, `(H2)`, and `hd.IsStable`. -/
noncomputable def dissipativeEnergyBound (r : ℝ) {f : ExpCadlagPath n r → Euc n}
    (hd : WeakDissipativeData r f) (ξ : ExpCadlagPath n r) (w : ℝ≥0 → Euc n) (T : ℝ≥0) : ℝ :=
  ‖ξ ⟨0, le_rfl⟩‖ ^ 2 +
    hd.lam1 * (T : ℝ) * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r) +
    hd.K1 * hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
      ((Real.exp (2 * r * (T : ℝ)) - 1) / (2 * r)) +
    r⁻¹ * ∫ s in (0 : ℝ)..(T : ℝ),
      Real.exp (2 * r * s) * ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2

/-- Definitional unfolding of `dissipativeEnergyBound`. -/
theorem dissipativeEnergyBound_def (r : ℝ) {f : ExpCadlagPath n r → Euc n}
    (hd : WeakDissipativeData r f) (ξ : ExpCadlagPath n r) (w : ℝ≥0 → Euc n) (T : ℝ≥0) :
    dissipativeEnergyBound r hd ξ w T =
      ‖ξ ⟨0, le_rfl⟩‖ ^ 2 +
        hd.lam1 * (T : ℝ) * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r) +
        hd.K1 * hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
          ((Real.exp (2 * r * (T : ℝ)) - 1) / (2 * r)) +
        r⁻¹ * ∫ s in (0 : ℝ)..(T : ℝ),
          Real.exp (2 * r * s) * ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2 := rfl

theorem dissipativeEnergyBound_nonneg (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hd : WeakDissipativeData r f) (ξ : ExpCadlagPath n r) (w : ℝ≥0 → Euc n) (T : ℝ≥0) :
    0 ≤ dissipativeEnergyBound r hd ξ w T := by
  dsimp only [dissipativeEnergyBound]
  have h1 : 0 ≤ hd.lam1 * (T : ℝ) * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r) :=
    mul_nonneg (mul_nonneg (mul_nonneg hd.lam1_nonneg T.2) (sq_nonneg _))
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hexp_ge : 1 ≤ Real.exp (2 * r * (T : ℝ)) :=
    Real.one_le_exp (mul_nonneg (by positivity) T.2)
  have h2 : 0 ≤ hd.K1 * hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
      ((Real.exp (2 * r * (T : ℝ)) - 1) / (2 * r)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hd.K1_nonneg hd.K_nonneg)
      (Real.rpow_nonneg (norm_nonneg _) _)) (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
      (div_nonneg (sub_nonneg.mpr hexp_ge) (by positivity))
  have h3 : 0 ≤ r⁻¹ * ∫ s in (0 : ℝ)..(T : ℝ),
      Real.exp (2 * r * s) * ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hr.le) (intervalIntegral.integral_nonneg T.2 fun s _ ↦
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  linarith [sq_nonneg ‖ξ ⟨0, le_rfl⟩‖]

theorem dissipativeEnergyBound_mono (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hd : WeakDissipativeData r f) (ξ : ExpCadlagPath n r)
    {w : ℝ≥0 → Euc n} (hw : IsCadlag w) (hw0 : w 0 = 0) {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂) :
    dissipativeEnergyBound r hd ξ w T₁ ≤ dissipativeEnergyBound r hd ξ w T₂ := by
  dsimp only [dissipativeEnergyBound]
  have hT_coe : (T₁ : ℝ) ≤ (T₂ : ℝ) := NNReal.coe_le_coe.mpr hT
  have h1 : hd.lam1 * (T₁ : ℝ) * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r) ≤
      hd.lam1 * (T₂ : ℝ) * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r) := by
    gcongr
    · exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
    · exact hd.lam1_nonneg
  have h2 : hd.K1 * hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
      ((Real.exp (2 * r * (T₁ : ℝ)) - 1) / (2 * r)) ≤
      hd.K1 * hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
        ((Real.exp (2 * r * (T₂ : ℝ)) - 1) / (2 * r)) := by
    gcongr
    · exact mul_nonneg (mul_nonneg (mul_nonneg hd.K1_nonneg hd.K_nonneg)
        (Real.rpow_nonneg (norm_nonneg _) _)) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hint2 : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (2 * r * s) * ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2)
      volume 0 (T₂ : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume)
      (show (0 : ℝ) ≤ (T₂ : ℝ) from T₂.2)]
    obtain ⟨_, C, _, hC_nn, _, hC⟩ :=
      bddAbove_norm_drift_segment hr hf (0 : ExpCadlagPath n r) hw hw0 T₂
    have hm : Measurable fun s : ℝ ↦
        Real.exp (2 * r * s) * ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        ((continuous_norm.pow 2).measurable.comp (hf_meas.comp
          ((measurable_segment_nnreal (0 : ExpCadlagPath n r) hw hw0).comp
            continuous_real_toNNReal.measurable)))
    refine (integrableOn_const (C := Real.exp (2 * r * (T₂ : ℝ)) * C ^ 2)
      (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)).mono' hm.aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have hsT : s.toNNReal ≤ T₂ := Real.toNNReal_le_iff_le_coe.mpr hs.2
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
      (pow_le_pow_left₀ (norm_nonneg _) (hC s.toNNReal hsT) 2) (sq_nonneg _) (Real.exp_pos _).le
  have h3 : r⁻¹ * ∫ s in (0 : ℝ)..(T₁ : ℝ),
        Real.exp (2 * r * s) * ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2 ≤
      r⁻¹ * ∫ s in (0 : ℝ)..(T₂ : ℝ),
        Real.exp (2 * r * s) * ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2 :=
    mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl T₁.2 hT_coe
        (Eventually.of_forall fun s ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hint2)
      (inv_nonneg.mpr hr.le)
  linarith

/-- Explicit uniform radius on $D_r$ over $[0, T]$ implied by `dissipativeEnergyBound`. -/
noncomputable def aprioriSegmentRadius (r : ℝ) {f : ExpCadlagPath n r → Euc n}
    (hd : WeakDissipativeData r f) (ξ : ExpCadlagPath n r) (w : ℝ≥0 → Euc n) (T : ℝ≥0) : ℝ :=
  ‖ξ‖ + Real.sqrt (2 * dissipativeEnergyBound r hd ξ w T * (1 + Real.exp (2 * r * (T : ℝ)))) +
    Real.sqrt 2 * sSup ((fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖w u‖) '' Set.Icc 0 T)

/-- Definitional unfolding of `aprioriSegmentRadius`. -/
theorem aprioriSegmentRadius_def (r : ℝ) {f : ExpCadlagPath n r → Euc n}
    (hd : WeakDissipativeData r f) (ξ : ExpCadlagPath n r) (w : ℝ≥0 → Euc n) (T : ℝ≥0) :
    aprioriSegmentRadius r hd ξ w T =
      ‖ξ‖ + Real.sqrt (2 * dissipativeEnergyBound r hd ξ w T * (1 + Real.exp (2 * r * (T : ℝ)))) +
        Real.sqrt 2 * sSup ((fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖w u‖) '' Set.Icc 0 T) := rfl

theorem aprioriSegmentRadius_nonneg {f : ExpCadlagPath n r → Euc n}
    (hd : WeakDissipativeData r f) (ξ : ExpCadlagPath n r) (w : ℝ≥0 → Euc n) (T : ℝ≥0) :
    0 ≤ aprioriSegmentRadius r hd ξ w T := by
  dsimp only [aprioriSegmentRadius]
  have hsup : 0 ≤ sSup ((fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖w u‖) '' Set.Icc 0 T) := by
    by_cases hbdd : BddAbove ((fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖w u‖) '' Set.Icc 0 T)
    · exact le_trans (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        (le_csSup hbdd ⟨0, ⟨le_rfl, T.2⟩, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  positivity

/-- Interval integrability of the weighted inner-product derivative term
$e^{2rs}(2r\|x_0 + \int_0^s g(v)\,dv\|^2 + 2\langle x_0 + \int_0^s g(v)\,dv, g(s)\rangle)$
for bounded strongly measurable $g$. -/
theorem intervalIntegrable_exp_mul_inner_primitive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {r : ℝ} (hr : 0 < r) {g : ℝ → E} {Cg : ℝ}
    (hg_sm : StronglyMeasurable g) (hg_bdd : ∀ s : ℝ, ‖g s‖ ≤ Cg) (x₀ : E) {t : ℝ}
    (ht0 : 0 ≤ t) :
    IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (2 * r * s) *
        (2 * r * ‖x₀ + ∫ v in (0 : ℝ)..s, g v‖ ^ 2 +
          2 * inner ℝ (x₀ + ∫ v in (0 : ℝ)..s, g v) (g s)))
      volume 0 t := by
  have hCg_nn : 0 ≤ Cg := (norm_nonneg (g 0)).trans (hg_bdd 0)
  have h_int_g : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    (intervalIntegrable_const (c := Cg)).mono_fun' hg_sm.aestronglyMeasurable
      (ae_of_all _ hg_bdd)
  have hprim : Continuous (fun s : ℝ ↦ x₀ + ∫ v in (0 : ℝ)..s, g v) :=
    continuous_const.add (intervalIntegral.continuous_primitive h_int_g 0)
  have hsm : StronglyMeasurable
      (fun s : ℝ ↦ Real.exp (2 * r * s) *
        (2 * r * ‖x₀ + ∫ v in (0 : ℝ)..s, g v‖ ^ 2 +
          2 * inner ℝ (x₀ + ∫ v in (0 : ℝ)..s, g v) (g s))) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).stronglyMeasurable).mul
      (((continuous_const.mul ((continuous_norm.pow 2).comp hprim)).stronglyMeasurable).add
        (((Continuous.stronglyMeasurable continuous_inner).comp_measurable
          (hprim.measurable.prodMk hg_sm.measurable)).const_mul (2 : ℝ)))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht0]
  refine (integrableOn_const (C := Real.exp (2 * r * t) *
      (|2 * r| * (‖x₀‖ + Cg * t) ^ 2 + 2 * ((‖x₀‖ + Cg * t) * Cg)))
    (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)).mono' hsm.aestronglyMeasurable
    (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hint_norm : ‖∫ v in (0 : ℝ)..s, g v‖ ≤ Cg * s := by
    calc ‖∫ v in (0 : ℝ)..s, g v‖ ≤ Cg * |s - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ ↦ hg_bdd _
      _ = Cg * s := by rw [sub_zero, abs_of_pos hs.1]
  have hutil_le : ‖x₀ + ∫ v in (0 : ℝ)..s, g v‖ ≤ ‖x₀‖ + Cg * t := by
    calc ‖x₀ + ∫ v in (0 : ℝ)..s, g v‖
        ≤ ‖x₀‖ + ‖∫ v in (0 : ℝ)..s, g v‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + Cg * s := add_le_add_right hint_norm _
      _ ≤ ‖x₀‖ + Cg * t := add_le_add_right (mul_le_mul_of_nonneg_left hs.2 hCg_nn) _
  have h_abs : |2 * r * ‖x₀ + ∫ v in (0 : ℝ)..s, g v‖ ^ 2 +
      2 * inner ℝ (x₀ + ∫ v in (0 : ℝ)..s, g v) (g s)| ≤
      |2 * r| * (‖x₀‖ + Cg * t) ^ 2 + 2 * ((‖x₀‖ + Cg * t) * Cg) := by
    calc |2 * r * ‖x₀ + ∫ v in (0 : ℝ)..s, g v‖ ^ 2 +
            2 * inner ℝ (x₀ + ∫ v in (0 : ℝ)..s, g v) (g s)|
        ≤ |2 * r * ‖x₀ + ∫ v in (0 : ℝ)..s, g v‖ ^ 2| +
            |2 * inner ℝ (x₀ + ∫ v in (0 : ℝ)..s, g v) (g s)| := abs_add_le _ _
      _ = |2 * r| * ‖x₀ + ∫ v in (0 : ℝ)..s, g v‖ ^ 2 +
            2 * |inner ℝ (x₀ + ∫ v in (0 : ℝ)..s, g v) (g s)| := by
          rw [abs_mul (2 * r), abs_of_nonneg (sq_nonneg ‖x₀ + ∫ v in (0 : ℝ)..s, g v‖),
            abs_mul 2 (inner ℝ (x₀ + ∫ v in (0 : ℝ)..s, g v) (g s)),
            abs_of_pos (two_pos : (0 : ℝ) < 2)]
      _ ≤ |2 * r| * (‖x₀‖ + Cg * t) ^ 2 + 2 * ((‖x₀‖ + Cg * t) * Cg) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hutil_le 2) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul hutil_le (hg_bdd s) (norm_nonneg _)
                (add_nonneg (norm_nonneg _) (mul_nonneg hCg_nn ht0)))) zero_le_two)
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
    h_abs (abs_nonneg _) (Real.exp_pos _).le

theorem energy_forcedDelaySol_le (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hd : WeakDissipativeData r f) (hstab : hd.IsStable) (ξ : ExpCadlagPath n r)
    {w y : ℝ≥0 → Euc n} (hw : IsCadlag w) (hw0 : w 0 = 0) (hy : IsCadlag y)
    {T : ℝ≥0} (hsol : ∀ t ≤ T,
      y t = ξ ⟨0, le_rfl⟩ + (∫ s in (0 : ℝ)..(t : ℝ), f (segment ξ y s.toNNReal)) + w t) :
    ∀ t : ℝ, 0 ≤ t → t ≤ (T : ℝ) →
      Real.exp (2 * r * t) * ‖y t.toNNReal - w t.toNNReal‖ ^ 2 ≤
        dissipativeEnergyBound r hd ξ w T +
          r * ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * ‖y s.toNNReal - w s.toNNReal‖ ^ 2 := by
  have hy0 : y 0 = ξ ⟨0, le_rfl⟩ := by
    have h0 := hsol 0 zero_le
    simp only [hw0, NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at h0
    exact h0
  let u : ℝ≥0 → Euc n := fun s ↦ y s - w s
  have hu_cad : IsCadlag u := hy.sub hw
  have hu0 : u 0 = ξ ⟨0, le_rfl⟩ := by simp [u, hy0, hw0]
  obtain ⟨_, Cg, _, hCg_nn, _, hCg⟩ := bddAbove_norm_drift_segment hr hf ξ hy hy0 T
  let g : ℝ → Euc n := fun s ↦
    if 0 ≤ s ∧ s ≤ (T : ℝ) then f (segment ξ y s.toNNReal) else 0
  have hg_sm : StronglyMeasurable g :=
    StronglyMeasurable.ite (measurableSet_Icc (a := (0 : ℝ)) (b := (T : ℝ)))
      (hf_meas.comp ((measurable_segment_nnreal ξ hy hy0).comp
        continuous_real_toNNReal.measurable)).stronglyMeasurable
      stronglyMeasurable_const
  have hg_bdd : ∀ s : ℝ, ‖g s‖ ≤ Cg := fun s ↦ by
    dsimp only [g]; split_ifs with hs
    · exact hCg s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    · rw [norm_zero]; exact hCg_nn
  let utilde : ℝ → Euc n := fun t ↦ ξ ⟨0, le_rfl⟩ + ∫ s in (0 : ℝ)..t, g s
  have hutilde_eq : ∀ t : ℝ, 0 ≤ t → t ≤ (T : ℝ) → utilde t = u t.toNNReal := fun t ht0 htT ↦ by
    dsimp only [utilde, u]
    have htnn : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr htT
    rw [hsol t.toNNReal htnn, Real.coe_toNNReal t ht0]
    have hint_eq : (∫ s in (0 : ℝ)..t, g s) =
        ∫ s in (0 : ℝ)..t, f (segment ξ y s.toNNReal) := by
      rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      simp only [g, hs.1.le, hs.2.trans htT, and_self, ↓reduceIte]
    rw [hint_eq]; abel
  have hseg_diff : ∀ s : ℝ≥0,
      segment ξ y s - segment (0 : ExpCadlagPath n r) w s = segment ξ u s := fun s ↦ by
    refine ExpCadlagPath.ext fun θ ↦ ?_
    change segment ξ y s θ - segment (0 : ExpCadlagPath n r) w s θ = segment ξ u s θ
    rw [segment_apply hy hy0 s θ,
      segment_apply hw (show w 0 = (0 : ExpCadlagPath n r) ⟨0, le_rfl⟩ from hw0) s θ,
      segment_apply hu_cad hu0 s θ]
    by_cases hle : (s : ℝ) + (θ : ℝ) ≤ 0
    · rw [splicePath_of_nonpos _ _ hle, splicePath_of_nonpos _ _ hle, splicePath_of_nonpos _ _ hle]
      simp
    · have hpos := not_le.mp hle
      rw [splicePath_of_pos _ _ hpos, splicePath_of_pos _ _ hpos, splicePath_of_pos _ _ hpos]
  obtain ⟨_, Cf, _, hCf_nn, _, hCf⟩ :=
    bddAbove_norm_drift_segment hr hf (0 : ExpCadlagPath n r) hw hw0 T
  have hint_fw : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (2 * r * s) * ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2)
      volume 0 (T : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume)
      (show (0 : ℝ) ≤ (T : ℝ) from T.2)]
    have hm : Measurable fun s : ℝ ↦
        Real.exp (2 * r * s) * ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        ((continuous_norm.pow 2).measurable.comp (hf_meas.comp
          ((measurable_segment_nnreal (0 : ExpCadlagPath n r) hw hw0).comp
            continuous_real_toNNReal.measurable)))
    refine (integrableOn_const (C := Real.exp (2 * r * (T : ℝ)) * Cf ^ 2)
      (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)).mono' hm.aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
      (pow_le_pow_left₀ (norm_nonneg _) (hCf s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)) 2)
      (sq_nonneg _) (Real.exp_pos _).le
  have hint_u2 : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2) volume 0 (T : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume)
      (show (0 : ℝ) ≤ (T : ℝ) from T.2)]
    obtain ⟨Mu, hMu⟩ := (isBounded_image_of_isCadlag_of_isCompact
      (hu_cad.continuous_comp continuous_norm) isCompact_Icc).bddAbove
    have hm : Measurable fun s : ℝ ↦ Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        ((continuous_norm.pow 2).measurable.comp
          ((stronglyMeasurable_nnreal_cadlag hu_cad).measurable.comp
            continuous_real_toNNReal.measurable))
    refine (integrableOn_const (C := Real.exp (2 * r * (T : ℝ)) * (max Mu 0) ^ 2)
      (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)).mono' hm.aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hu_le : ‖u s.toNNReal‖ ≤ max Mu 0 :=
      (hMu ⟨_, ⟨zero_le, hsT⟩, rfl⟩).trans (le_max_left _ _)
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
      (pow_le_pow_left₀ (norm_nonneg _) hu_le 2) (sq_nonneg _) (Real.exp_pos _).le
  intro t ht0 htT
  change Real.exp (2 * r * t) * ‖u t.toNNReal‖ ^ 2 ≤
    dissipativeEnergyBound r hd ξ w T +
      r * ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2
  have hcr := exp_mul_norm_sq_eq_integral hg_sm hg_bdd (ξ ⟨0, le_rfl⟩) (fun _ _ ↦ rfl) r t ht0
  have hutilde_t : ξ ⟨0, le_rfl⟩ + ∫ s in (0 : ℝ)..t, g s = u t.toNNReal := hutilde_eq t ht0 htT
  rw [hutilde_t] at hcr
  have hcr_congr : (∫ s in (0 : ℝ)..t,
      Real.exp (2 * r * s) * (2 * r * ‖utilde s‖ ^ 2 + 2 * inner ℝ (utilde s) (g s))) =
      ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) *
        (2 * r * ‖u s.toNNReal‖ ^ 2 +
          2 * inner ℝ (u s.toNNReal) (f (segment ξ y s.toNNReal))) := by
    rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [hutilde_eq s hs.1.le (hs.2.trans htT)]
    simp only [g, hs.1.le, hs.2.trans htT, and_self, ↓reduceIte]
  rw [hcr_congr] at hcr
  let rhs : ℝ → ℝ := fun s ↦ Real.exp (2 * r * s) *
    (hd.K1 * (∫ θ : NonposReal, hd.H (segment ξ y s.toNNReal θ)
        (segment (0 : ExpCadlagPath n r) w s.toNNReal θ) ∂hd.μ1) -
      hd.K2 * hd.H (y s.toNNReal) (w s.toNNReal) +
      hd.lam1 * (∫ θ : NonposReal, ‖segment ξ u s.toNNReal θ‖ ^ 2 ∂hd.μ2) -
      (hd.lam2 - 3 * r) * ‖u s.toNNReal‖ ^ 2 +
      r⁻¹ * ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2)
  have h_pt : ∀ s ∈ Set.Ioc 0 t,
      Real.exp (2 * r * s) * (2 * r * ‖u s.toNNReal‖ ^ 2 +
        2 * inner ℝ (u s.toNNReal) (f (segment ξ y s.toNNReal))) ≤ rhs s := fun s _ ↦ by
    let φ := segment ξ y s.toNNReal
    let ψ := segment (0 : ExpCadlagPath n r) w s.toNNReal
    have hφ0 : φ ⟨0, le_rfl⟩ = y s.toNNReal := by
      rw [segment_apply hy hy0 s.toNNReal ⟨0, le_rfl⟩, add_zero,
        splicePath_of_nonneg ξ hy0 (show (0 : ℝ) ≤ (s.toNNReal : ℝ) from s.toNNReal.2)]
      rfl
    have hψ0 : ψ ⟨0, le_rfl⟩ = w s.toNNReal := by
      rw [segment_apply hw (show w 0 = (0 : ExpCadlagPath n r) ⟨0, le_rfl⟩ from hw0)
        s.toNNReal ⟨0, le_rfl⟩, add_zero,
        splicePath_of_nonneg (0 : ExpCadlagPath n r) hw0
          (show (0 : ℝ) ≤ (s.toNNReal : ℝ) from s.toNNReal.2)]
      rfl
    have hdiss := hd.dissipative φ ψ
    change 2 * inner ℝ (φ ⟨0, le_rfl⟩ - ψ ⟨0, le_rfl⟩) (f φ - f ψ) ≤
      hd.K1 * (∫ θ : NonposReal, hd.H (φ θ) (ψ θ) ∂hd.μ1) -
        hd.K2 * hd.H (φ ⟨0, le_rfl⟩) (ψ ⟨0, le_rfl⟩) +
        hd.lam1 * (∫ θ : NonposReal, ‖(φ - ψ) θ‖ ^ 2 ∂hd.μ2) -
        hd.lam2 * ‖φ ⟨0, le_rfl⟩ - ψ ⟨0, le_rfl⟩‖ ^ 2 at hdiss
    rw [hφ0, hψ0, hseg_diff s.toNNReal] at hdiss
    have hyoung : 2 * inner ℝ (u s.toNNReal) (f ψ) ≤
        r * ‖u s.toNNReal‖ ^ 2 + r⁻¹ * ‖f ψ‖ ^ 2 := by
      have hcs : inner ℝ (u s.toNNReal) (f ψ) ≤ ‖u s.toNNReal‖ * ‖f ψ‖ := real_inner_le_norm _ _
      have hsq : 0 ≤ (r * ‖u s.toNNReal‖ - ‖f ψ‖) ^ 2 := sq_nonneg _
      have hmul : 2 * (‖u s.toNNReal‖ * ‖f ψ‖) ≤ r * ‖u s.toNNReal‖ ^ 2 + r⁻¹ * ‖f ψ‖ ^ 2 := by
        have h1 : 2 * r * (‖u s.toNNReal‖ * ‖f ψ‖) ≤
            r ^ 2 * ‖u s.toNNReal‖ ^ 2 + ‖f ψ‖ ^ 2 := by linarith
        calc 2 * (‖u s.toNNReal‖ * ‖f ψ‖)
            = r⁻¹ * (2 * r * (‖u s.toNNReal‖ * ‖f ψ‖)) := by field_simp [hr.ne']
          _ ≤ r⁻¹ * (r ^ 2 * ‖u s.toNNReal‖ ^ 2 + ‖f ψ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hr.le)
          _ = r * ‖u s.toNNReal‖ ^ 2 + r⁻¹ * ‖f ψ‖ ^ 2 := by field_simp [hr.ne']
      linarith
    have hsplit_inner : inner ℝ (u s.toNNReal) (f φ) =
        inner ℝ (u s.toNNReal) (f φ - f ψ) + inner ℝ (u s.toNNReal) (f ψ) := by
      rw [← inner_add_right, sub_add_cancel]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    dsimp only [rhs, φ, ψ] at hdiss hyoung ⊢
    change 2 * r * ‖u s.toNNReal‖ ^ 2 + 2 * inner ℝ (u s.toNNReal) (f φ) ≤ _
    rw [hsplit_inner]
    linarith
  have hint_lhs : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (2 * r * s) * (2 * r * ‖u s.toNNReal‖ ^ 2 +
        2 * inner ℝ (u s.toNNReal) (f (segment ξ y s.toNNReal)))) volume 0 t := by
    have hcongr : EqOn
        (fun s : ℝ ↦ Real.exp (2 * r * s) * (2 * r * ‖utilde s‖ ^ 2 + 2 * inner ℝ (utilde s) (g s)))
        (fun s : ℝ ↦ Real.exp (2 * r * s) * (2 * r * ‖u s.toNNReal‖ ^ 2 +
          2 * inner ℝ (u s.toNNReal) (f (segment ξ y s.toNNReal)))) (Set.Ioc 0 t) :=
      fun s hs ↦ by
        dsimp only
        rw [hutilde_eq s hs.1.le (hs.2.trans htT)]
        simp only [g, hs.1.le, hs.2.trans htT, and_self, ↓reduceIte]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht0]
    exact IntegrableOn.congr_fun
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht0).mp
        (intervalIntegrable_exp_mul_inner_primitive hr hg_sm hg_bdd (ξ ⟨0, le_rfl⟩) ht0))
      hcongr measurableSet_Ioc
  have hH_pair := integral_exp_mul_delay_H_pair_le hr hd.q1_pos hd.q2_pos hd.K_nonneg
    hd.expMoment_μ1 hd.continuous_H (fun p ↦ hd.H_nonneg p.1 p.2) hd.H_growth hy hw hy0 hw0 ht0
  have hu_sq := integral_exp_mul_delay_sq_le hr hd.expMoment_μ2 hu_cad hu0 ht0
  have h_int_rhs : IntervalIntegrable rhs volume 0 t ∧
      (∫ s in (0 : ℝ)..t, rhs s) ≤
        hd.K1 * (hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
          ((Real.exp (2 * r * t) - 1) / (2 * r))) +
        hd.lam1 * (t * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r)) +
        r * (∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2) +
        r⁻¹ * (∫ s in (0 : ℝ)..t,
          Real.exp (2 * r * s) * ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2) := by
    let f1 : ℝ → ℝ := fun s ↦ Real.exp (2 * r * s) *
      (∫ θ : NonposReal, hd.H (segment ξ y s.toNNReal θ)
        (segment (0 : ExpCadlagPath n r) w s.toNNReal θ) ∂hd.μ1)
    let f2 : ℝ → ℝ := fun s ↦ Real.exp (2 * r * s) * hd.H (y s.toNNReal) (w s.toNNReal)
    let f3 : ℝ → ℝ := fun s ↦ Real.exp (2 * r * s) *
      (∫ θ : NonposReal, ‖segment ξ u s.toNNReal θ‖ ^ 2 ∂hd.μ2)
    let f4 : ℝ → ℝ := fun s ↦ Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2
    let f5 : ℝ → ℝ := fun s ↦ Real.exp (2 * r * s) *
      ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2
    have h_rhs_eq : rhs = fun s ↦
        hd.K1 * f1 s - hd.K2 * f2 s + hd.lam1 * f3 s - (hd.lam2 - 3 * r) * f4 s + r⁻¹ * f5 s := by
      ext s; dsimp only [rhs, f1, f2, f3, f4, f5]; ring
    have hf2_int : IntervalIntegrable f2 volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht0]
      obtain ⟨My, hMy⟩ := (isBounded_image_of_isCadlag_of_isCompact
        (f := fun x : ℝ≥0 ↦ ‖y x‖) (hy.continuous_comp continuous_norm) isCompact_Icc).bddAbove
      obtain ⟨Mw, hMw⟩ := (isBounded_image_of_isCadlag_of_isCompact
        (f := fun x : ℝ≥0 ↦ ‖w x‖) (hw.continuous_comp continuous_norm) isCompact_Icc).bddAbove
      have hm : Measurable f2 :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
          (hd.continuous_H.measurable.comp
            (((stronglyMeasurable_nnreal_cadlag hy).measurable.comp
              continuous_real_toNNReal.measurable).prodMk
              ((stronglyMeasurable_nnreal_cadlag hw).measurable.comp
                continuous_real_toNNReal.measurable)))
      refine (integrableOn_const (C := Real.exp (2 * r * t) *
        (hd.K * ((max My 0) ^ hd.q1 + (max Mw 0) ^ hd.q2)))
        (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)).mono' hm.aestronglyMeasurable
        (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hd.H_nonneg _ _))]
      have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans htT)
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
        ((hd.H_growth _ _).trans (mul_le_mul_of_nonneg_left (add_le_add
          (Real.rpow_le_rpow (norm_nonneg _)
            ((hMy ⟨_, ⟨zero_le, hsT⟩, rfl⟩).trans (le_max_left _ _)) hd.q1_pos.le)
          (Real.rpow_le_rpow (norm_nonneg _)
            ((hMw ⟨_, ⟨zero_le, hsT⟩, rfl⟩).trans (le_max_left _ _)) hd.q2_pos.le)) hd.K_nonneg))
        (hd.H_nonneg _ _) (Real.exp_pos _).le
    have hf1_int : IntervalIntegrable f1 volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht0]
      obtain ⟨My, hMy⟩ := (isBounded_image_of_isCadlag_of_isCompact
        (f := fun x : ℝ≥0 ↦ ‖y x‖) (hy.continuous_comp continuous_norm) isCompact_Icc).bddAbove
      obtain ⟨Mw, hMw⟩ := (isBounded_image_of_isCadlag_of_isCompact
        (f := fun x : ℝ≥0 ↦ ‖w x‖) (hw.continuous_comp continuous_norm) isCompact_Icc).bddAbove
      have hsm_y := stronglyMeasurable_of_rightContinuous_real
        (isCadlag_splicePath ξ hy hy0).isRightContinuous
      have hsm_w := stronglyMeasurable_of_rightContinuous_real
        (isCadlag_splicePath (0 : ExpCadlagPath n r) hw hw0).isRightContinuous
      let G : ℝ × NonposReal → ℝ := fun p ↦ Real.exp (2 * r * p.1) *
        hd.H (splicePath ξ y (p.1 + (p.2 : ℝ)))
          (splicePath (0 : ExpCadlagPath n r) w (p.1 + (p.2 : ℝ)))
      have hG_sm : StronglyMeasurable G :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable).mul
          (hd.continuous_H.measurable.comp
            ((hsm_y.measurable.comp (continuous_fst.add
              (continuous_subtype_val.comp continuous_snd)).measurable).prodMk
            (hsm_w.measurable.comp (continuous_fst.add
              (continuous_subtype_val.comp continuous_snd)).measurable))).stronglyMeasurable
      let CG : ℝ := Real.exp (2 * r * t) * hd.K *
        (‖ξ‖ ^ hd.q1 + (max My 0) ^ hd.q1 + (max Mw 0) ^ hd.q2)
      have hCG_nn : 0 ≤ CG :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le hd.K_nonneg)
          (add_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg (le_max_right _ _) _)) (Real.rpow_nonneg (le_max_right _ _) _))
      have hμq := hasExpMoment_mono (le_max_right _ _) hd.expMoment_μ1
      have hG_bdd : ∀ s ∈ Set.Ioc 0 t, ∀ θ : NonposReal,
          ‖G (s, θ)‖ ≤ CG * Real.exp (-(hd.q1 * r) * (θ : ℝ)) := fun s hs θ ↦ by
        dsimp only [G]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hd.H_nonneg _ _))]
        have hexp_s : Real.exp (2 * r * s) ≤ Real.exp (2 * r * t) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity))
        by_cases hle : s + (θ : ℝ) ≤ 0
        · rw [splicePath_of_nonpos _ _ hle, splicePath_of_nonpos _ _ hle]
          have hH0 : hd.H (ξ ⟨s + (θ : ℝ), hle⟩) 0 ≤ hd.K * ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ^ hd.q1 := by
            simpa [Real.zero_rpow hd.q2_pos.ne'] using
              hd.H_growth (ξ ⟨s + (θ : ℝ), hle⟩) 0
          have hnorm_xi : ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ≤ Real.exp (-r * (s + (θ : ℝ))) * ‖ξ‖ := by
            have h1 := ExpCadlagPath.exp_mul_norm_le_norm ξ ⟨s + (θ : ℝ), hle⟩
            change Real.exp (r * (s + (θ : ℝ))) * ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ≤ ‖ξ‖ at h1
            calc ‖ξ ⟨s + (θ : ℝ), hle⟩‖
                = Real.exp (-r * (s + (θ : ℝ))) *
                    (Real.exp (r * (s + (θ : ℝ))) * ‖ξ ⟨s + (θ : ℝ), hle⟩‖) := by
                  rw [← mul_assoc, ← Real.exp_add]; simp
              _ ≤ Real.exp (-r * (s + (θ : ℝ))) * ‖ξ‖ :=
                  mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          have hrp : ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ^ hd.q1 ≤
              Real.exp (-(hd.q1 * r) * (θ : ℝ)) * ‖ξ‖ ^ hd.q1 := by
            calc ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ^ hd.q1
                ≤ (Real.exp (-r * (s + (θ : ℝ))) * ‖ξ‖) ^ hd.q1 :=
                  Real.rpow_le_rpow (norm_nonneg _) hnorm_xi hd.q1_pos.le
              _ = Real.exp (-(hd.q1 * r) * (s + (θ : ℝ))) * ‖ξ‖ ^ hd.q1 := by
                  rw [Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul]
                  congr 2; ring
              _ ≤ Real.exp (-(hd.q1 * r) * (θ : ℝ)) * ‖ξ‖ ^ hd.q1 :=
                  mul_le_mul_of_nonneg_right
                    (Real.exp_le_exp.mpr
                      (by linarith [mul_nonneg (mul_nonneg hd.q1_pos.le hr.le) hs.1.le]))
                    (Real.rpow_nonneg (norm_nonneg _) _)
          calc Real.exp (2 * r * s) * hd.H (ξ ⟨s + (θ : ℝ), hle⟩) 0
              ≤ Real.exp (2 * r * t) * (hd.K * (Real.exp (-(hd.q1 * r) * (θ : ℝ)) * ‖ξ‖ ^ hd.q1)) :=
                mul_le_mul hexp_s (hH0.trans (mul_le_mul_of_nonneg_left hrp hd.K_nonneg))
                  (hd.H_nonneg _ _) (Real.exp_pos _).le
            _ ≤ CG * Real.exp (-(hd.q1 * r) * (θ : ℝ)) := by
                dsimp only [CG]
                have : ‖ξ‖ ^ hd.q1 ≤ ‖ξ‖ ^ hd.q1 + (max My 0) ^ hd.q1 + (max Mw 0) ^ hd.q2 := by
                  linarith [Real.rpow_nonneg (le_max_right My 0) hd.q1,
                    Real.rpow_nonneg (le_max_right Mw 0) hd.q2]
                have hnn : 0 ≤ Real.exp (2 * r * t) * hd.K * Real.exp (-(hd.q1 * r) * (θ : ℝ)) :=
                  mul_nonneg (mul_nonneg (Real.exp_pos _).le hd.K_nonneg) (Real.exp_pos _).le
                nlinarith
        · have hpos := not_le.mp hle
          have hst : (s + (θ : ℝ)).toNNReal ≤ T :=
            Real.toNNReal_le_iff_le_coe.mpr (by linarith [show (θ : ℝ) ≤ 0 from θ.2, hs.2, htT])
          have hnn : (⟨s + (θ : ℝ), hpos.le⟩ : ℝ≥0) = (s + (θ : ℝ)).toNNReal :=
            Subtype.ext (Real.coe_toNNReal _ hpos.le).symm
          rw [splicePath_of_pos _ _ hpos, splicePath_of_pos _ _ hpos, hnn]
          have hH_le : hd.H (y (s + (θ : ℝ)).toNNReal) (w (s + (θ : ℝ)).toNNReal) ≤
              hd.K * ((max My 0) ^ hd.q1 + (max Mw 0) ^ hd.q2) :=
            (hd.H_growth _ _).trans (mul_le_mul_of_nonneg_left (add_le_add
              (Real.rpow_le_rpow (norm_nonneg _)
                ((hMy ⟨_, ⟨zero_le, hst⟩, rfl⟩).trans (le_max_left _ _)) hd.q1_pos.le)
              (Real.rpow_le_rpow (norm_nonneg _)
                ((hMw ⟨_, ⟨zero_le, hst⟩, rfl⟩).trans (le_max_left _ _)) hd.q2_pos.le))
              hd.K_nonneg)
          have hexp1 : 1 ≤ Real.exp (-(hd.q1 * r) * (θ : ℝ)) :=
            Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos
              (neg_nonpos.mpr (mul_nonneg hd.q1_pos.le hr.le)) θ.2)
          calc Real.exp (2 * r * s) * hd.H (y (s + (θ : ℝ)).toNNReal) (w (s + (θ : ℝ)).toNNReal)
              ≤ Real.exp (2 * r * t) * (hd.K * ((max My 0) ^ hd.q1 + (max Mw 0) ^ hd.q2)) :=
                mul_le_mul hexp_s hH_le (hd.H_nonneg _ _) (Real.exp_pos _).le
            _ ≤ CG := by
                dsimp only [CG]
                have : 0 ≤ Real.exp (2 * r * t) * hd.K * ‖ξ‖ ^ hd.q1 :=
                  mul_nonneg (mul_nonneg (Real.exp_pos _).le hd.K_nonneg)
                    (Real.rpow_nonneg (norm_nonneg _) _)
                linarith
            _ ≤ CG * Real.exp (-(hd.q1 * r) * (θ : ℝ)) := le_mul_of_one_le_right hCG_nn hexp1
      have hcongr : EqOn (fun s : ℝ ↦ ∫ θ : NonposReal, G (s, θ) ∂hd.μ1) f1 (Set.Ioc 0 t) :=
        fun s hs ↦ by
          dsimp only [f1, G]; rw [integral_const_mul]; congr 1
          refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
          dsimp only
          rw [segment_apply hy hy0 s.toNNReal θ,
            segment_apply hw (show w 0 = (0 : ExpCadlagPath n r) ⟨0, le_rfl⟩ from hw0) s.toNNReal θ,
            Real.coe_toNNReal s hs.1.le]
      refine IntegrableOn.congr_fun ?_ hcongr measurableSet_Ioc
      refine (integrableOn_const (C := CG * expMoment hd.μ1 (hd.q1 * r))
        (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)).mono'
        (hG_sm.integral_prod_right (ν := hd.μ1)).aestronglyMeasurable
        (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ ?_)
      have hint_s : Integrable (fun θ : NonposReal ↦ G (s, θ)) hd.μ1 :=
        (hμq.const_mul CG).mono'
          (hG_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Eventually.of_forall (hG_bdd s hs))
      rw [Real.norm_of_nonneg
        (integral_nonneg fun θ ↦ mul_nonneg (Real.exp_pos _).le (hd.H_nonneg _ _))]
      calc ∫ θ : NonposReal, G (s, θ) ∂hd.μ1
          ≤ ∫ θ : NonposReal, CG * Real.exp (-(hd.q1 * r) * (θ : ℝ)) ∂hd.μ1 :=
            integral_mono hint_s (hμq.const_mul CG) (fun θ ↦ (le_abs_self _).trans (hG_bdd s hs θ))
        _ = CG * expMoment hd.μ1 (hd.q1 * r) := by rw [integral_const_mul]; rfl
    have hf3_int : IntervalIntegrable f3 volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht0]
      obtain ⟨Ru, _, hRu_pos, _, hRu, _⟩ := bddAbove_norm_drift_segment hr hf ξ hu_cad hu0 T
      let G3 : ℝ × NonposReal → ℝ := fun p ↦
        Real.exp (2 * r * p.1) * ‖splicePath ξ u (p.1 + (p.2 : ℝ))‖ ^ 2
      have hsm_u := stronglyMeasurable_of_rightContinuous_real
        (isCadlag_splicePath ξ hu_cad hu0).isRightContinuous
      have hG3_sm : StronglyMeasurable G3 :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable).mul
          ((continuous_norm.pow 2).measurable.comp (hsm_u.measurable.comp
            (continuous_fst.add
              (continuous_subtype_val.comp continuous_snd)).measurable)).stronglyMeasurable
      have hcongr : EqOn (fun s : ℝ ↦ ∫ θ : NonposReal, G3 (s, θ) ∂hd.μ2) f3 (Set.Ioc 0 t) :=
        fun s hs ↦ by
          dsimp only [f3, G3]; rw [integral_const_mul]; congr 1
          refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
          dsimp only
          rw [segment_apply hu_cad hu0 s.toNNReal θ, Real.coe_toNNReal s hs.1.le]
      refine IntegrableOn.congr_fun ?_ hcongr measurableSet_Ioc
      refine (integrableOn_const (C := Real.exp (2 * r * t) * Ru ^ 2 * expMoment hd.μ2 (2 * r))
        (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)).mono'
        (hG3_sm.integral_prod_right (ν := hd.μ2)).aestronglyMeasurable
        (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ ?_)
      have hG3_bdd : ∀ θ : NonposReal,
          ‖G3 (s, θ)‖ ≤
            (Real.exp (2 * r * t) * Ru ^ 2) * Real.exp (-(2 * r) * (θ : ℝ)) := fun θ ↦ by
        dsimp only [G3]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        have hseg_eq : splicePath ξ u (s + (θ : ℝ)) = segment ξ u s.toNNReal θ := by
          rw [segment_apply hu_cad hu0 s.toNNReal θ, Real.coe_toNNReal s hs.1.le]
        rw [hseg_eq]
        have hnorm1 : ‖segment ξ u s.toNNReal θ‖ ≤ Ru * Real.exp (-r * (θ : ℝ)) := by
          have h1 := ExpCadlagPath.exp_mul_norm_le_norm (segment ξ u s.toNNReal) θ
          change Real.exp (r * (θ : ℝ)) * ‖segment ξ u s.toNNReal θ‖ ≤
            ‖segment ξ u s.toNNReal‖ at h1
          have h2 := h1.trans (hRu s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans htT)))
          calc ‖segment ξ u s.toNNReal θ‖
              = Real.exp (-r * (θ : ℝ)) *
                  (Real.exp (r * (θ : ℝ)) * ‖segment ξ u s.toNNReal θ‖) := by
                rw [← mul_assoc, ← Real.exp_add]; simp
            _ ≤ Real.exp (-r * (θ : ℝ)) * Ru := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
            _ = Ru * Real.exp (-r * (θ : ℝ)) := mul_comm _ _
        have hsq : ‖segment ξ u s.toNNReal θ‖ ^ 2 ≤ Ru ^ 2 * Real.exp (-(2 * r) * (θ : ℝ)) := by
          calc ‖segment ξ u s.toNNReal θ‖ ^ 2 ≤ (Ru * Real.exp (-r * (θ : ℝ))) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
            _ = Ru ^ 2 * Real.exp (-(2 * r) * (θ : ℝ)) := by
                rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        calc Real.exp (2 * r * s) * ‖segment ξ u s.toNNReal θ‖ ^ 2
            ≤ Real.exp (2 * r * t) * (Ru ^ 2 * Real.exp (-(2 * r) * (θ : ℝ))) :=
              mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
                hsq (sq_nonneg _) (Real.exp_pos _).le
          _ = (Real.exp (2 * r * t) * Ru ^ 2) * Real.exp (-(2 * r) * (θ : ℝ)) := by ring
      have hint_s : Integrable (fun θ : NonposReal ↦ G3 (s, θ)) hd.μ2 :=
        (hd.expMoment_μ2.const_mul (Real.exp (2 * r * t) * Ru ^ 2)).mono'
          (hG3_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Eventually.of_forall hG3_bdd)
      rw [Real.norm_of_nonneg
        (integral_nonneg fun θ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      calc ∫ θ : NonposReal, G3 (s, θ) ∂hd.μ2
          ≤ ∫ θ : NonposReal,
              (Real.exp (2 * r * t) * Ru ^ 2) * Real.exp (-(2 * r) * (θ : ℝ)) ∂hd.μ2 :=
            integral_mono hint_s (hd.expMoment_μ2.const_mul _)
              (fun θ ↦ (le_abs_self _).trans (hG3_bdd θ))
        _ = Real.exp (2 * r * t) * Ru ^ 2 * expMoment hd.μ2 (2 * r) := by
            rw [integral_const_mul]; rfl
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := T.2
    have hf4_int : IntervalIntegrable f4 volume 0 t := hint_u2.mono_set (by
      rw [Set.uIcc_of_le ht0, Set.uIcc_of_le hT0]; exact Set.Icc_subset_Icc le_rfl htT)
    have hf5_int : IntervalIntegrable f5 volume 0 t := hint_fw.mono_set (by
      rw [Set.uIcc_of_le ht0, Set.uIcc_of_le hT0]; exact Set.Icc_subset_Icc le_rfl htT)
    have hint_rhs : IntervalIntegrable rhs volume 0 t := by
      rw [h_rhs_eq]
      exact (((hf1_int.const_mul hd.K1).sub (hf2_int.const_mul hd.K2)).add
        (hf3_int.const_mul hd.lam1)).sub (hf4_int.const_mul (hd.lam2 - 3 * r)) |>.add
        (hf5_int.const_mul r⁻¹)
    have h_rhs_val : (∫ s in (0 : ℝ)..t, rhs s) =
        hd.K1 * (∫ s in (0 : ℝ)..t, f1 s) - hd.K2 * (∫ s in (0 : ℝ)..t, f2 s) +
          hd.lam1 * (∫ s in (0 : ℝ)..t, f3 s) -
          (hd.lam2 - 3 * r) * (∫ s in (0 : ℝ)..t, f4 s) +
          r⁻¹ * (∫ s in (0 : ℝ)..t, f5 s) := by
      rw [h_rhs_eq,
        intervalIntegral.integral_add
          ((((hf1_int.const_mul hd.K1).sub (hf2_int.const_mul hd.K2)).add
            (hf3_int.const_mul hd.lam1)).sub (hf4_int.const_mul (hd.lam2 - 3 * r)))
          (hf5_int.const_mul r⁻¹),
        intervalIntegral.integral_sub
          (((hf1_int.const_mul hd.K1).sub (hf2_int.const_mul hd.K2)).add
            (hf3_int.const_mul hd.lam1))
          (hf4_int.const_mul (hd.lam2 - 3 * r)),
        intervalIntegral.integral_add
          ((hf1_int.const_mul hd.K1).sub (hf2_int.const_mul hd.K2))
          (hf3_int.const_mul hd.lam1),
        intervalIntegral.integral_sub (hf1_int.const_mul hd.K1) (hf2_int.const_mul hd.K2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hf2_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, f2 s :=
      intervalIntegral.integral_nonneg ht0 fun s _ ↦
        mul_nonneg (Real.exp_pos _).le (hd.H_nonneg _ _)
    have hf4_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, f4 s :=
      intervalIntegral.integral_nonneg ht0 fun s _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    obtain ⟨hstab1, hstab2⟩ := hstab
    have hK_term : hd.K1 * (∫ s in (0 : ℝ)..t, f1 s) - hd.K2 * (∫ s in (0 : ℝ)..t, f2 s) ≤
        hd.K1 * (hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
          ((Real.exp (2 * r * t) - 1) / (2 * r))) := by
      have h1 : hd.K1 * (∫ s in (0 : ℝ)..t, f1 s) ≤
          hd.K1 * (hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
            ((Real.exp (2 * r * t) - 1) / (2 * r)) +
            expMoment hd.μ1 (2 * r) * (∫ s in (0 : ℝ)..t, f2 s)) :=
        mul_le_mul_of_nonneg_left hH_pair hd.K1_nonneg
      nlinarith
    have hlam_term : hd.lam1 * (∫ s in (0 : ℝ)..t, f3 s) -
        (hd.lam2 - 3 * r) * (∫ s in (0 : ℝ)..t, f4 s) ≤
        hd.lam1 * (t * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r)) + r * (∫ s in (0 : ℝ)..t, f4 s) := by
      have h1 : hd.lam1 * (∫ s in (0 : ℝ)..t, f3 s) ≤
          hd.lam1 * (t * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r) +
            expMoment hd.μ2 (2 * r) * (∫ s in (0 : ℝ)..t, f4 s)) :=
        mul_le_mul_of_nonneg_left hu_sq hd.lam1_nonneg
      nlinarith
    refine ⟨hint_rhs, ?_⟩
    rw [h_rhs_val]; dsimp only [f4, f5] at hlam_term ⊢; linarith
  have h_int_lhs : (∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) *
        (2 * r * ‖u s.toNNReal‖ ^ 2 +
          2 * inner ℝ (u s.toNNReal) (f (segment ξ y s.toNNReal)))) ≤
      ∫ s in (0 : ℝ)..t, rhs s := by
    rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
    exact integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht0).mp hint_lhs)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht0).mp h_int_rhs.1)
      (ae_restrict_mem measurableSet_Ioc |>.mono h_pt)
  have hB_mono : ‖ξ ⟨0, le_rfl⟩‖ ^ 2 +
      hd.K1 * (hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
        ((Real.exp (2 * r * t) - 1) / (2 * r))) +
      hd.lam1 * (t * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r)) +
      r⁻¹ * (∫ s in (0 : ℝ)..t,
        Real.exp (2 * r * s) * ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2) ≤
      dissipativeEnergyBound r hd ξ w T := by
    dsimp only [dissipativeEnergyBound]
    have h1 : hd.lam1 * (t * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r)) ≤
        hd.lam1 * (T : ℝ) * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r) := by
      have hrew : hd.lam1 * (t * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r)) =
          hd.lam1 * t * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r) := by ring
      rw [hrew]; gcongr
      · exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
      · exact hd.lam1_nonneg
    have h2 : hd.K1 * (hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
        ((Real.exp (2 * r * t) - 1) / (2 * r))) ≤
        hd.K1 * hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
          ((Real.exp (2 * r * (T : ℝ)) - 1) / (2 * r)) := by
      have hrew : hd.K1 * (hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
          ((Real.exp (2 * r * t) - 1) / (2 * r))) =
          hd.K1 * hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
            ((Real.exp (2 * r * t) - 1) / (2 * r)) := by ring
      rw [hrew]; gcongr
      exact mul_nonneg (mul_nonneg (mul_nonneg hd.K1_nonneg hd.K_nonneg)
        (Real.rpow_nonneg (norm_nonneg _) _)) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    have h3 : r⁻¹ * (∫ s in (0 : ℝ)..t,
          Real.exp (2 * r * s) * ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2) ≤
        r⁻¹ * (∫ s in (0 : ℝ)..(T : ℝ),
          Real.exp (2 * r * s) * ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl ht0 htT
        (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hint_fw)
        (inv_nonneg.mpr hr.le)
    linarith
  have h_int_rhs' := h_int_rhs.2
  linarith

/-- **A priori dissipative estimate** (`arXiv:2509.01519`, Section 3, Eqs. `(3.3)`–`(3.7)`):
any càdlàg path $y$ satisfying the integral equation on $[0, T]$ under `(H1)`, `(H2)`, and
`hd.IsStable` obeys $e^{2rt}\|y(t) - w(t)\|^2 \le B(T)(1 + e^{2rT})$ and
$\|\text{segment}\,\xi\,y\,t\|_r \le \text{aprioriSegmentRadius}(T)$ for all $t \le T$. -/
theorem apriori_forcedDelaySol_le (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hd : WeakDissipativeData r f) (hstab : hd.IsStable) (ξ : ExpCadlagPath n r)
    {w y : ℝ≥0 → Euc n} (hw : IsCadlag w) (hw0 : w 0 = 0) (hy : IsCadlag y)
    {T : ℝ≥0} (hsol : ∀ t ≤ T,
      y t = ξ ⟨0, le_rfl⟩ + (∫ s in (0 : ℝ)..(t : ℝ), f (segment ξ y s.toNNReal)) + w t) :
    (∀ t ≤ T, Real.exp (2 * r * (t : ℝ)) * ‖y t - w t‖ ^ 2 ≤
      dissipativeEnergyBound r hd ξ w T * (1 + Real.exp (2 * r * (T : ℝ)))) ∧
    (∀ t ≤ T, ‖segment ξ y t‖ ≤ aprioriSegmentRadius r hd ξ w T) := by
  have hy0 : y 0 = ξ ⟨0, le_rfl⟩ := by
    have h0 := hsol 0 zero_le
    simp only [hw0, NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at h0
    exact h0
  let u : ℝ≥0 → Euc n := fun s ↦ y s - w s
  have hu_cad : IsCadlag u := hy.sub hw
  have hint_u2 : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2) volume 0 (T : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume)
      (show (0 : ℝ) ≤ (T : ℝ) from T.2)]
    obtain ⟨Mu, hMu⟩ := (isBounded_image_of_isCadlag_of_isCompact
      (hu_cad.continuous_comp continuous_norm) isCompact_Icc).bddAbove
    have hm : Measurable fun s : ℝ ↦ Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        ((continuous_norm.pow 2).measurable.comp
          ((stronglyMeasurable_nnreal_cadlag hu_cad).measurable.comp
            continuous_real_toNNReal.measurable))
    refine (integrableOn_const (C := Real.exp (2 * r * (T : ℝ)) * (max Mu 0) ^ 2)
      (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)).mono' hm.aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hu_le : ‖u s.toNNReal‖ ≤ max Mu 0 :=
      (hMu ⟨_, ⟨zero_le, hsT⟩, rfl⟩).trans (le_max_left _ _)
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
      (pow_le_pow_left₀ (norm_nonneg _) hu_le 2) (sq_nonneg _) (Real.exp_pos _).le
  have h_energy := energy_forcedDelaySol_le hr hf hf_meas hd hstab ξ hw hw0 hy hsol
  let B : ℝ := dissipativeEnergyBound r hd ξ w T
  have hB_nn : 0 ≤ B := dissipativeEnergyBound_nonneg hr hd ξ w T
  let Φ : ℝ → ℝ := fun t ↦
    Real.exp (-r * t) * ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 (T : ℝ)) := by
    obtain ⟨Mu, hMu⟩ := (isBounded_image_of_isCadlag_of_isCompact
      (hu_cad.continuous_comp continuous_norm) isCompact_Icc).bddAbove
    let h_tr : ℝ → ℝ := fun s ↦
      if 0 ≤ s ∧ s ≤ (T : ℝ) then Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2 else 0
    have hh_sm : StronglyMeasurable h_tr :=
      StronglyMeasurable.ite (measurableSet_Icc (a := (0 : ℝ)) (b := (T : ℝ)))
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
          ((continuous_norm.pow 2).measurable.comp
            ((stronglyMeasurable_nnreal_cadlag hu_cad).measurable.comp
              continuous_real_toNNReal.measurable))).stronglyMeasurable
        stronglyMeasurable_const
    have hh_bdd : ∀ s : ℝ, ‖h_tr s‖ ≤ Real.exp (2 * r * (T : ℝ)) * (max Mu 0) ^ 2 := fun s ↦ by
      dsimp only [h_tr]; split_ifs with hs
      · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        have hu_le : ‖u s.toNNReal‖ ≤ max Mu 0 :=
          (hMu ⟨_, ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩, rfl⟩).trans (le_max_left _ _)
        exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
          (pow_le_pow_left₀ (norm_nonneg _) hu_le 2) (sq_nonneg _) (Real.exp_pos _).le
      · rw [norm_zero]; positivity
    have hh_int : ∀ a b : ℝ, IntervalIntegrable h_tr volume a b := fun a b ↦ by
      rw [intervalIntegrable_iff]
      refine (integrableOn_const (C := Real.exp (2 * r * (T : ℝ)) * (max Mu 0) ^ 2)
        (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)).mono' hh_sm.aestronglyMeasurable
        (ae_restrict_mem measurableSet_Ioc |>.mono fun s _ ↦ hh_bdd s)
    have hcont_int : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, h_tr s := by
      rw [Metric.continuous_iff]
      intro t ε hε
      let C := Real.exp (2 * r * (T : ℝ)) * (max Mu 0) ^ 2
      have hC_nn : 0 ≤ C := by positivity
      refine ⟨ε / (C + 1), div_pos hε (by positivity), fun t' ht' ↦ ?_⟩
      have hsub : (∫ s in (0 : ℝ)..t', h_tr s) - (∫ s in (0 : ℝ)..t, h_tr s) =
          ∫ s in t..t', h_tr s := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hh_int 0 t) (hh_int t t')]; abel
      rw [Real.dist_eq, hsub]
      calc ‖∫ s in t..t', h_tr s‖ ≤ C * |t' - t| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ hh_bdd s
        _ < (C + 1) * (ε / (C + 1)) := by
            rw [Real.dist_eq] at ht'
            have h1 : C * |t' - t| ≤ (C + 1) * |t' - t| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            exact h1.trans_lt (mul_lt_mul_of_pos_left ht' (by positivity))
        _ = ε := by field_simp [show C + 1 ≠ 0 by positivity]
    have hcont_all : Continuous fun t : ℝ ↦ Real.exp (-r * t) * ∫ s in (0 : ℝ)..t, h_tr s :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont_int
    refine hcont_all.continuousOn.congr fun t ht ↦ ?_
    dsimp only [Φ]; congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [h_tr, hs.1.le, hs.2.trans ht.2, and_self, ↓reduceIte]
  have hΦ_step : ∀ x z : ℝ, 0 ≤ x → x ≤ z → z ≤ (T : ℝ) → Φ z - Φ x ≤ (z - x) * (r * Φ z + B) := by
    intro x z hx hxz hzT
    have hz0 : 0 ≤ z := hx.trans hxz
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := T.2
    have hint_0z := hint_u2.mono_set (by
      rw [Set.uIcc_of_le hz0, Set.uIcc_of_le hT0]; exact Set.Icc_subset_Icc le_rfl hzT)
    have hint_0x := hint_u2.mono_set (by
      rw [Set.uIcc_of_le hx, Set.uIcc_of_le hT0]; exact Set.Icc_subset_Icc le_rfl (hxz.trans hzT))
    have hint_xz := hint_u2.mono_set (by
      rw [Set.uIcc_of_le hxz, Set.uIcc_of_le hT0]; exact Set.Icc_subset_Icc hx hzT)
    have hsplit : (∫ s in (0 : ℝ)..z, Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2) =
        (∫ s in (0 : ℝ)..x, Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2) +
          ∫ s in x..z, Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals hint_0x hint_xz).symm
    have hnonneg_x : 0 ≤ ∫ s in (0 : ℝ)..x, Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2 :=
      intervalIntegral.integral_nonneg hx fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hexp_le : Real.exp (-r * z) ≤ Real.exp (-r * x) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp_z_le1 : Real.exp (-r * z) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h_int_xz : (∫ s in x..z, Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2) ≤
        (z - x) * (B + r * (∫ v in (0 : ℝ)..z, Real.exp (2 * r * v) * ‖u v.toNNReal‖ ^ 2)) := by
      calc (∫ s in x..z, Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2)
          ≤ ∫ _ in x..z,
              (B + r * (∫ v in (0 : ℝ)..z, Real.exp (2 * r * v) * ‖u v.toNNReal‖ ^ 2)) := by
            refine intervalIntegral.integral_mono_on hxz hint_xz intervalIntegrable_const
              fun s hs ↦ ?_
            have hs0 : 0 ≤ s := hx.trans hs.1
            have h1 := h_energy s hs0 (hs.2.trans hzT)
            have h2 : (∫ v in (0 : ℝ)..s, Real.exp (2 * r * v) * ‖u v.toNNReal‖ ^ 2) ≤
                ∫ v in (0 : ℝ)..z, Real.exp (2 * r * v) * ‖u v.toNNReal‖ ^ 2 :=
              intervalIntegral.integral_mono_interval le_rfl hs0 hs.2
                (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
                hint_0z
            nlinarith
        _ = (z - x) * (B + r * (∫ v in (0 : ℝ)..z, Real.exp (2 * r * v) * ‖u v.toNNReal‖ ^ 2)) := by
            simp [smul_eq_mul]; ring
    have hterm1 : Real.exp (-r * z) *
        (∫ s in (0 : ℝ)..x, Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2) ≤
        Real.exp (-r * x) *
          (∫ s in (0 : ℝ)..x, Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hexp_le hnonneg_x
    have hterm2 : Real.exp (-r * z) *
        (∫ s in x..z, Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2) ≤ (z - x) * (r * Φ z + B) := by
      have hpos_int :
          0 ≤ B + r * ∫ v in (0 : ℝ)..z, Real.exp (2 * r * v) * ‖u v.toNNReal‖ ^ 2 := by
        have : 0 ≤ ∫ v in (0 : ℝ)..z, Real.exp (2 * r * v) * ‖u v.toNNReal‖ ^ 2 :=
          intervalIntegral.integral_nonneg hz0 fun _ _ ↦
            mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
        exact add_nonneg hB_nn (mul_nonneg hr.le this)
      calc Real.exp (-r * z) * (∫ s in x..z, Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2)
          ≤ Real.exp (-r * z) * ((z - x) *
              (B + r * ∫ v in (0 : ℝ)..z, Real.exp (2 * r * v) * ‖u v.toNNReal‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h_int_xz (Real.exp_pos _).le
        _ = (z - x) * (Real.exp (-r * z) * B + r * Φ z) := by dsimp only [Φ]; ring
        _ ≤ (z - x) * (r * Φ z + B) := by
            refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hxz)
            nlinarith [mul_le_of_le_one_left hB_nn hexp_z_le1]
    have hΦ_split : Φ z = Real.exp (-r * z) *
        (∫ s in (0 : ℝ)..x, Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2) +
        Real.exp (-r * z) *
          (∫ s in x..z, Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2) := by
      dsimp only [Φ]; rw [hsplit, mul_add]
    have hΦx_eq : Φ x = Real.exp (-r * x) *
        (∫ s in (0 : ℝ)..x, Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2) := rfl
    linarith
  have hgron := le_gronwallBound_of_liminf_deriv_right_le (f' := fun t ↦ r * Φ t + B)
    (δ := 0) (K := r) (ε := B) (a := 0) (b := (T : ℝ)) hΦ_cont
    (fun x hx r₀ hr₀ ↦ by
      have hcont_rhs : ContinuousWithinAt (fun z : ℝ ↦ r * Φ z + B) (Set.Ioi x) x := by
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨δ', hδ', hδ'_lt⟩ := Metric.continuousWithinAt_iff.mp
          (hΦ_cont.continuousWithinAt (Set.Ico_subset_Icc_self hx)) (ε / r) (div_pos hε hr)
        refine ⟨min δ' ((T : ℝ) - x), lt_min hδ' (sub_pos.mpr hx.2), fun {z} hz hdz ↦ ?_⟩
        have hz_mem : z ∈ Set.Icc 0 (T : ℝ) := by
          refine ⟨hx.1.trans hz.le, ?_⟩
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz)] at hdz
          have := lt_of_lt_of_le hdz (min_le_right _ _)
          linarith
        have h1 := hδ'_lt hz_mem (lt_of_lt_of_le hdz (min_le_left _ _))
        rw [Real.dist_eq] at h1 ⊢
        have hdiff : (r * Φ z + B) - (r * Φ x + B) = r * (Φ z - Φ x) := by ring
        rw [hdiff, abs_mul, abs_of_pos hr]
        exact (mul_lt_mul_of_pos_left h1 hr).trans_eq (mul_div_cancel₀ ε hr.ne')
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU
      obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcont_rhs
        (r₀ - (r * Φ x + B)) (sub_pos.mpr hr₀)
      let z := x + min (min (δ₁ / 2) (δ₂ / 2)) ((T : ℝ) - x)
      have hz_gt : x < z := by
        have : 0 < (T : ℝ) - x := sub_pos.mpr hx.2
        dsimp only [z]; linarith [lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) this]
      have hz_leT : z ≤ (T : ℝ) := by
        dsimp only [z]; linarith [min_le_right (min (δ₁ / 2) (δ₂ / 2)) ((T : ℝ) - x)]
      have hz_dist1 : dist z x < δ₁ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz_gt)]
        dsimp only [z]; linarith [min_le_left (min (δ₁ / 2) (δ₂ / 2)) ((T : ℝ) - x),
          min_le_left (δ₁ / 2) (δ₂ / 2)]
      have hz_dist2 : dist z x < δ₂ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz_gt)]
        dsimp only [z]; linarith [min_le_left (min (δ₁ / 2) (δ₂ / 2)) ((T : ℝ) - x),
          min_le_right (δ₁ / 2) (δ₂ / 2)]
      refine ⟨z, hδ₁_sub ⟨hz_dist1, hz_gt⟩, ?_⟩
      have hclose := hδ₂_sub hz_gt hz_dist2
      rw [Real.dist_eq] at hclose
      have hpos : 0 < z - x := sub_pos.mpr hz_gt
      have hdiv : (z - x)⁻¹ * (Φ z - Φ x) ≤ r * Φ z + B := by
        rw [inv_mul_le_iff₀ hpos]; exact hΦ_step x z hx.1 hz_gt.le hz_leT
      linarith [(abs_lt.mp hclose).2])
    (by simp [hΦ0])
    (fun _ _ ↦ by ring_nf; exact le_rfl)
  have hu_bound : ∀ t ≤ T, Real.exp (2 * r * (t : ℝ)) * ‖y t - w t‖ ^ 2 ≤
      B * (1 + Real.exp (2 * r * (T : ℝ))) := by
    intro t htT
    have ht0 : 0 ≤ (t : ℝ) := t.2
    have ht_coe : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
    have hΦt : Φ (t : ℝ) ≤ (B / r) * Real.exp (r * (t : ℝ)) := by
      have hg := hgron (t : ℝ) ⟨ht0, ht_coe⟩
      simp only [gronwallBound, hr.ne', ↓reduceIte, sub_zero, zero_mul, zero_add] at hg
      have hsub : B / r * (Real.exp (r * (t : ℝ)) - 1) ≤ (B / r) * Real.exp (r * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (div_nonneg hB_nn hr.le)
      exact hg.trans hsub
    have hint_le : (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2) ≤
        (B / r) * Real.exp (2 * r * (t : ℝ)) := by
      calc (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2)
          = Real.exp (r * (t : ℝ)) * Φ (t : ℝ) := by
            dsimp only [Φ]; rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (r * (t : ℝ)) * ((B / r) * Real.exp (r * (t : ℝ))) :=
            mul_le_mul_of_nonneg_left hΦt (Real.exp_pos _).le
        _ = (B / r) * Real.exp (2 * r * (t : ℝ)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have he1 := h_energy (t : ℝ) ht0 ht_coe
    rw [Real.toNNReal_coe] at he1
    have hexp_mon : Real.exp (2 * r * (t : ℝ)) ≤ Real.exp (2 * r * (T : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_coe (by positivity))
    have h1 : r * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2 ≤
        B * Real.exp (2 * r * (t : ℝ)) := by
      calc r * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2
          ≤ r * ((B / r) * Real.exp (2 * r * (t : ℝ))) :=
            mul_le_mul_of_nonneg_left hint_le hr.le
        _ = B * Real.exp (2 * r * (t : ℝ)) := by field_simp [hr.ne']
    have h2 : B * Real.exp (2 * r * (t : ℝ)) ≤ B * Real.exp (2 * r * (T : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp_mon hB_nn
    calc Real.exp (2 * r * (t : ℝ)) * ‖y t - w t‖ ^ 2
        ≤ B + r * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * r * s) * ‖u s.toNNReal‖ ^ 2 := he1
      _ ≤ B + B * Real.exp (2 * r * (T : ℝ)) := add_le_add_right (h1.trans h2) B
      _ = B * (1 + Real.exp (2 * r * (T : ℝ))) := by ring
  refine ⟨hu_bound, fun t htT ↦ ?_⟩
  have hns := norm_segment_le hr hy hy0 t
  have hexp_le1 : Real.exp (-r * (t : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) t.2)
  have hbdd_w : BddAbove ((fun q : ℝ≥0 ↦ Real.exp (r * (q : ℝ)) * ‖w q‖) '' Set.Icc 0 T) :=
    (isBounded_image_of_isCadlag_of_isCompact
      (f := fun q : ℝ≥0 ↦ Real.exp (r * (q : ℝ)) * ‖w q‖)
      (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).isCadlag).mul
        (hw.continuous_comp continuous_norm)) isCompact_Icc).bddAbove
  have hsup_w_nn : 0 ≤ sSup ((fun q : ℝ≥0 ↦ Real.exp (r * (q : ℝ)) * ‖w q‖) '' Set.Icc 0 T) :=
    le_trans (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (le_csSup hbdd_w ⟨0, ⟨le_rfl, T.2⟩, rfl⟩)
  have hsup_le : sSup ((fun v : ℝ≥0 ↦ Real.exp (r * (v : ℝ)) * ‖y v‖) '' Set.Icc 0 t) ≤
      Real.sqrt (2 * B * (1 + Real.exp (2 * r * (T : ℝ)))) +
        Real.sqrt 2 * sSup ((fun v : ℝ≥0 ↦ Real.exp (r * (v : ℝ)) * ‖w v‖) '' Set.Icc 0 T) := by
    refine csSup_le ⟨_, ⟨0, ⟨le_rfl, t.2⟩, rfl⟩⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    have hvT : v ≤ T := hv.2.trans htT
    have hy_sq : ‖y v‖ ^ 2 ≤ 2 * ‖y v - w v‖ ^ 2 + 2 * ‖w v‖ ^ 2 := by
      have h1 : ‖y v‖ ≤ ‖y v - w v‖ + ‖w v‖ := by simpa using norm_add_le (y v - w v) (w v)
      calc ‖y v‖ ^ 2 ≤ (‖y v - w v‖ + ‖w v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (‖y v - w v‖ + ‖w v‖) ^ 2 + (‖y v - w v‖ - ‖w v‖) ^ 2 :=
            le_add_of_nonneg_right (sq_nonneg _)
        _ = 2 * ‖y v - w v‖ ^ 2 + 2 * ‖w v‖ ^ 2 := by ring
    have hexp_sq : (Real.exp (r * (v : ℝ)) * ‖y v‖) ^ 2 ≤
        2 * (B * (1 + Real.exp (2 * r * (T : ℝ)))) +
          2 * (Real.exp (r * (v : ℝ)) * ‖w v‖) ^ 2 := by
      calc (Real.exp (r * (v : ℝ)) * ‖y v‖) ^ 2
          = Real.exp (2 * r * (v : ℝ)) * ‖y v‖ ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        _ ≤ Real.exp (2 * r * (v : ℝ)) * (2 * ‖y v - w v‖ ^ 2 + 2 * ‖w v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hy_sq (Real.exp_pos _).le
        _ = 2 * (Real.exp (2 * r * (v : ℝ)) * ‖y v - w v‖ ^ 2) +
              2 * (Real.exp (r * (v : ℝ)) * ‖w v‖) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
        _ ≤ 2 * (B * (1 + Real.exp (2 * r * (T : ℝ)))) +
              2 * (Real.exp (r * (v : ℝ)) * ‖w v‖) ^ 2 :=
            add_le_add_left (mul_le_mul_of_nonneg_left (hu_bound v hvT) zero_le_two) _
    have hw_le : Real.exp (r * (v : ℝ)) * ‖w v‖ ≤
        sSup ((fun q : ℝ≥0 ↦ Real.exp (r * (q : ℝ)) * ‖w q‖) '' Set.Icc 0 T) :=
      le_csSup hbdd_w ⟨v, ⟨hv.1, hvT⟩, rfl⟩
    have hsqrt_le : Real.exp (r * (v : ℝ)) * ‖y v‖ ≤
        Real.sqrt (2 * B * (1 + Real.exp (2 * r * (T : ℝ)))) +
          Real.sqrt 2 * (Real.exp (r * (v : ℝ)) * ‖w v‖) := by
      set A₁ := Real.sqrt (2 * B * (1 + Real.exp (2 * r * (T : ℝ))))
      set A₂ := Real.sqrt 2 * (Real.exp (r * (v : ℝ)) * ‖w v‖)
      have hA₁ : 0 ≤ A₁ := Real.sqrt_nonneg _
      have hA₂ : 0 ≤ A₂ := by positivity
      have hsq1 : A₁ ^ 2 = 2 * B * (1 + Real.exp (2 * r * (T : ℝ))) :=
        Real.sq_sqrt (by positivity)
      have hsq2 : A₂ ^ 2 = 2 * (Real.exp (r * (v : ℝ)) * ‖w v‖) ^ 2 := by
        dsimp only [A₂]; rw [mul_pow, Real.sq_sqrt zero_le_two]
      have hsq_rhs : 2 * (B * (1 + Real.exp (2 * r * (T : ℝ)))) +
          2 * (Real.exp (r * (v : ℝ)) * ‖w v‖) ^ 2 ≤ (A₁ + A₂) ^ 2 := by
        have h2ab : 0 ≤ 2 * A₁ * A₂ := mul_nonneg (mul_nonneg zero_le_two hA₁) hA₂
        calc 2 * (B * (1 + Real.exp (2 * r * (T : ℝ)))) +
              2 * (Real.exp (r * (v : ℝ)) * ‖w v‖) ^ 2
            = A₁ ^ 2 + A₂ ^ 2 := by rw [hsq1, hsq2]; ring
          _ ≤ A₁ ^ 2 + 2 * A₁ * A₂ + A₂ ^ 2 := by linarith
          _ = (A₁ + A₂) ^ 2 := by ring
      exact (sq_le_sq₀ (by positivity) (add_nonneg hA₁ hA₂)).mp (hexp_sq.trans hsq_rhs)
    have hmul_w : Real.sqrt 2 * (Real.exp (r * (v : ℝ)) * ‖w v‖) ≤
        Real.sqrt 2 * sSup ((fun q : ℝ≥0 ↦ Real.exp (r * (q : ℝ)) * ‖w q‖) '' Set.Icc 0 T) :=
      mul_le_mul_of_nonneg_left hw_le (Real.sqrt_nonneg 2)
    linarith
  have h1 : Real.exp (-r * (t : ℝ)) * ‖ξ‖ ≤ ‖ξ‖ :=
    mul_le_of_le_one_left (norm_nonneg ξ) hexp_le1
  have hpos_rhs : 0 ≤ Real.sqrt (2 * B * (1 + Real.exp (2 * r * (T : ℝ)))) +
      Real.sqrt 2 * sSup ((fun v : ℝ≥0 ↦ Real.exp (r * (v : ℝ)) * ‖w v‖) '' Set.Icc 0 T) := by
    positivity
  have h2 : Real.exp (-r * (t : ℝ)) *
      sSup ((fun v : ℝ≥0 ↦ Real.exp (r * (v : ℝ)) * ‖y v‖) '' Set.Icc 0 t) ≤
      Real.sqrt (2 * B * (1 + Real.exp (2 * r * (T : ℝ)))) +
        Real.sqrt 2 * sSup ((fun v : ℝ≥0 ↦ Real.exp (r * (v : ℝ)) * ‖w v‖) '' Set.Icc 0 T) :=
    (mul_le_mul_of_nonneg_left hsup_le (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left hpos_rhs hexp_le1)
  dsimp only [aprioriSegmentRadius, B] at h2 ⊢
  linarith

end DissipativeGlobal

end Papers.arxiv_2509_01519
