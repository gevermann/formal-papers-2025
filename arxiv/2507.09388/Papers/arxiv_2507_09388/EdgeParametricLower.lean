module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388v1,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.InformationTheory.DifferentialPrivacy.RelPrivacy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2507_09388.ScoreAttackCompleteness

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.Statistics.HighDimensional.MetricFano
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Edge-DP Parametric $\ell_\infty$ Minimax Lower Bound (Theorem 2.2)

Formalizes coordinate clipping (`clipToUnitBall`), the score-attack privacy lower bound,
the classical Fano non-private lower bound, and Theorem 2.2 (`thm_ranking_lower_bound`)
for *Optimal Differentially Private Ranking from Pairwise Comparisons* (`arXiv:2507.09388v1`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2507_09388

/-! ### Section 4: Coordinate clipping, privacy & non-private lower bounds, and Theorem 2.2 -/

/-- Coordinate-wise projection onto the $\ell_\infty$ unit ball $[-1, 1]^n$. -/
def clipToUnitBall {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ max (-1) (min 1 (x i))

lemma continuous_clipToUnitBall {n : ℕ} : Continuous (clipToUnitBall (n := n)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ continuous_const.max
    (continuous_const.min (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)))

lemma measurable_clipToUnitBall {n : ℕ} : Measurable (clipToUnitBall (n := n)) :=
  continuous_clipToUnitBall.measurable

lemma abs_clipToUnitBall_le_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |clipToUnitBall x i| ≤ 1 := by
  change |max (-1 : ℝ) (min 1 (x i))| ≤ 1
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma norm_clipToUnitBall_sub_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ UncenteredParamBall n) :
    ‖WithLp.ofLp (clipToUnitBall x - θ)‖ ≤ ‖WithLp.ofLp (x - θ)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i
  have hθi : -1 ≤ θ i ∧ θ i ≤ 1 := abs_le.mp ((mem_uncenteredParamBall_iff.mp hθ) i)
  have hi : |clipToUnitBall x i - θ i| ≤ |x i - θ i| := by
    change |max (-1 : ℝ) (min 1 (x i)) - θ i| ≤ |x i - θ i|
    rcases le_total (x i) (-1) with hlo | hlo
    · rw [min_eq_right (by linarith), max_eq_left hlo, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rcases le_total (x i) 1 with hhi | hhi
      · rw [min_eq_right hhi, max_eq_right hlo]
      · rw [min_eq_left hhi, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  simpa [Real.norm_eq_abs] using
    hi.trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp (x - θ)) i)

/-- **Privacy term of Theorem 2.2**: for any $(\varepsilon, \delta)$-edge-DP mechanism `M` under
Section 2.1's `EdgeSwapAdj` with $n \ge 2$, $6 \log n / n < p \le 1$, $0 < \varepsilon < 1$,
$n p \varepsilon \ge 1$, and $0 \le \delta \le (32 \kappa_1 n)^{-1}$, there exists
$\theta \in \Theta$ whose expected $\ell_\infty$ error is at least
$\min(1/15, (32 (2 + \max(0, \log(64 \kappa_1))) \kappa_1)^{-1}) / (n p \varepsilon)$. -/
theorem edge_parametric_privacy_lower_bound {n : ℕ} (hn : 2 ≤ n)
    {F : ℝ → ℝ} {κ₁ κ₂ p ε δ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (hp_lo : 6 * Real.log n / n < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hnpe : 1 ≤ n * p * ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ (32 * κ₁ * n)⁻¹)
    {M : EdgeDataset n → Measure (EuclideanSpace ℝ (Fin n))}
    (hM_prob : ∀ Y, IsProbabilityMeasure (M Y))
    (hM_int : ∀ Y, Integrable (fun v ↦ ‖WithLp.ofLp v‖) (M Y))
    (hDP : IsRelDifferentiallyPrivate EdgeSwapAdj M ε δ) :
    ∃ θ ∈ ParamBall n,
      min (1 / 15 : ℝ) (32 * (2 + max 0 (Real.log (64 * κ₁))) * κ₁)⁻¹ * (1 / (n * p * ε)) ≤
        ∫ Y, (∫ v, ‖WithLp.ofLp (v - θ)‖ ∂M Y) ∂edgeDataMeasure p (parametricProbMatrix F θ) := by
  have hκ₁ : 0 < κ₁ := hF.κ₁_pos
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hp0 : 0 < p := lt_trans (by positivity) hp_lo
  have hn16 : 16 ≤ n := sixteen_le_of_six_mul_log_div_lt hn hp_lo hp1
  set R : ℝ := 2 + max 0 (Real.log (64 * κ₁))
  have hR2 : 2 ≤ R := by dsimp [R]; linarith [le_max_left 0 (Real.log (64 * κ₁))]
  have hR1 : 1 < R := by linarith
  have hR_pos : 0 < R := by linarith
  by_contra hnot; push Not at hnot
  let M' : EdgeDataset n → Measure (EuclideanSpace ℝ (Fin n)) := fun Y ↦ (M Y).map clipToUnitBall
  have hM'_prob : ∀ Y, IsProbabilityMeasure (M' Y) := fun Y ↦ by
    have _ := hM_prob Y
    exact ⟨by rw [Measure.map_apply measurable_clipToUnitBall MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hM'_bdd : ∀ Y, ∀ᵐ v ∂M' Y, ∀ i, |v i| ≤ 1 := fun Y ↦
    (ae_map_iff measurable_clipToUnitBall.aemeasurable (by
      rw [show {v : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |v i| ≤ 1} =
          ⋂ i : Fin n, {v : EuclideanSpace ℝ (Fin n) | |v i| ≤ 1} by ext; simp]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).abs.measurable
          measurable_const)).mpr (ae_of_all _ fun x i ↦ abs_clipToUnitBall_le_one x i)
  have hM'_int : ∀ Y, Integrable (fun v ↦ ‖WithLp.ofLp v‖) (M' Y) := fun Y ↦ by
    have _ := hM'_prob Y
    refine Integrable.of_bound
      (continuous_norm.comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))).aestronglyMeasurable 1
      ((hM'_bdd Y).mono fun v hv ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i ↦ by simpa [Real.norm_eq_abs] using hv i
  have hM'_risk : ∀ θ ∈ ParamBall n,
      ∫ Y, (∫ v, ‖WithLp.ofLp (v - θ)‖ ∂M' Y) ∂edgeDataMeasure p (parametricProbMatrix F θ) <
        min (1 / 15 : ℝ) (32 * R * κ₁)⁻¹ * (1 / (n * p * ε)) := fun θ hθ ↦ by
    have _ := isProbabilityMeasure_edgeDataMeasure hp0.le hp1 (isPairwiseProbMatrix_parametric hF θ)
    refine (integral_mono Integrable.of_finite Integrable.of_finite fun Y ↦ ?_).trans_lt (hnot θ hθ)
    have _ := hM_prob Y
    have hc : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.ofLp (v - θ)‖ :=
      continuous_norm.comp ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp
        (continuous_id.sub continuous_const))
    rw [integral_map measurable_clipToUnitBall.aemeasurable hc.aestronglyMeasurable]
    refine integral_mono (Integrable.of_bound
      (hc.comp continuous_clipToUnitBall).aestronglyMeasurable 2 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i; change |clipToUnitBall x i - θ i| ≤ 2
        linarith [abs_clipToUnitBall_le_one x i, (mem_paramBall_iff.mp hθ).1 i,
          abs_sub (clipToUnitBall x i) (θ i)]))
      (integrable_sub_ofLp (hM_int Y) θ)
      (fun x ↦ norm_clipToUnitBall_sub_le x (mem_uncenteredParamBall_iff.mpr
        (mem_paramBall_iff.mp hθ).1))
  have htail : 4 * κ₁ * (n : ℝ) * ε *
      Real.exp (-(((R - 1) ^ 2 * ((n : ℝ) * p)) / (2 * (1 + (R - 1) / 3)))) ≤ 1 / 16 := by
    have hnp : 6 * Real.log n < (n : ℝ) * p := by
      have h := mul_lt_mul_of_pos_left hp_lo hn_pos
      rwa [mul_div_cancel₀ _ hn_pos.ne'] at h
    have hlog16 : 4 * Real.log 2 ≤ Real.log n := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 16) (by exact_mod_cast hn16 : (16 : ℝ) ≤ n)
      rwa [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at h
    have hlog_gt1 : 1 < Real.log n := by linarith [Real.log_two_gt_d9]
    have hden_le : 2 * (1 + (R - 1) / 3) ≤ (8 / 3 : ℝ) * (R - 1) := by linarith
    have hexp_ge : Real.log (64 * κ₁ * n) ≤
        ((R - 1) ^ 2 * ((n : ℝ) * p)) / (2 * (1 + (R - 1) / 3)) := by
      have hdiv : (3 / 8 : ℝ) * (R - 1) * ((n : ℝ) * p) ≤
          ((R - 1) ^ 2 * ((n : ℝ) * p)) / (2 * (1 + (R - 1) / 3)) := by
        have h := div_le_div_of_nonneg_left
          (mul_nonneg (sq_nonneg (R - 1)) (mul_nonneg hn_pos.le hp0.le))
          (by linarith : (0 : ℝ) < 2 * (1 + (R - 1) / 3)) hden_le
        refine le_trans ?_ h
        have hRsub : R - 1 ≠ 0 := by linarith
        field_simp [hRsub]
        linarith
      have hmul : (9 / 4 : ℝ) * (R - 1) * Real.log n ≤ (3 / 8 : ℝ) * (R - 1) * ((n : ℝ) * p) := by
        nlinarith
      have hlog_split : Real.log (64 * κ₁ * n) = Real.log (64 * κ₁) + Real.log n :=
        Real.log_mul (by positivity) hn_pos.ne'
      have hmax0 : 0 ≤ max 0 (Real.log (64 * κ₁)) := le_max_left _ _
      have hmax1 : Real.log (64 * κ₁) ≤ max 0 (Real.log (64 * κ₁)) := le_max_right _ _
      have hR_sub : R - 1 = 1 + max 0 (Real.log (64 * κ₁)) := by dsimp [R]; ring
      rw [hlog_split]
      nlinarith
    have hexp_le : Real.exp (-(((R - 1) ^ 2 * ((n : ℝ) * p)) / (2 * (1 + (R - 1) / 3)))) ≤
        (64 * κ₁ * n)⁻¹ := by
      calc Real.exp (-(((R - 1) ^ 2 * ((n : ℝ) * p)) / (2 * (1 + (R - 1) / 3))))
          ≤ Real.exp (-Real.log (64 * κ₁ * n)) := Real.exp_le_exp.mpr (neg_le_neg hexp_ge)
        _ = (64 * κ₁ * n)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    calc 4 * κ₁ * (n : ℝ) * ε *
          Real.exp (-(((R - 1) ^ 2 * ((n : ℝ) * p)) / (2 * (1 + (R - 1) / 3))))
        ≤ 4 * κ₁ * (n : ℝ) * 1 * (64 * κ₁ * n)⁻¹ := by
          refine mul_le_mul ?_ hexp_le (Real.exp_pos _).le (by positivity)
          have h4 : 0 ≤ 4 * κ₁ * (n : ℝ) := by positivity
          nlinarith
      _ = 1 / 16 := by field_simp [hκ₁.ne', hn_pos.ne']; ring
  let k0 : Fin n := ⟨0, by omega⟩; have _ := isProbabilityMeasure_scorePriorMeasure n
  have hlo := prop_ranking_attack_completeness hn hF hp0.le hp1 hM'_prob hM'_int (fun θ hθ ↦
    (hM'_risk θ hθ).le.trans ((mul_le_of_le_one_right (le_min (by norm_num) (by positivity))
      ((div_le_one (by linarith)).mpr hnpe)).trans (min_le_left _ _))) k0
  have hΦ_int := (continuous_and_integrable_scoreAttack_expectation hF hp0.le hp1
    hM'_prob hM'_int k0).2
  have hhi_ae : ∀ᵐ u ∂scorePriorMeasure n,
      (∑ e : Pair n, ∫ Y, (∫ v, scoreAttack F (centerVec u) v Y k0 e ∂M' Y) ∂
        edgeDataMeasure p (parametricProbMatrix F (centerVec u))) < 1 / 4 :=
    (ae_abs_le_half_scorePriorMeasure n).mono fun u hu ↦ by
      have hmem := centerVec_mem_paramBall (by omega) hu
      have _ := isProbabilityMeasure_edgeDataMeasure hp0.le hp1
        (isPairwiseProbMatrix_parametric hF (centerVec u))
      have hsnd := sum_integral_scoreAttack_le_of_edgeSwapAdj_param hn hF hp0 hp1 hε0.le hε1.le
        hδ0 hR1 (mem_uncenteredParamBall_iff.mpr (mem_paramBall_iff.mp hmem).1) hM'_prob
        (hDP.map measurable_clipToUnitBall) hM'_bdd k0
      have hr : ∫ Y, (∫ v, |v k0 - centerVec u k0| ∂M' Y) ∂
            edgeDataMeasure p (parametricProbMatrix F (centerVec u)) <
          min (1 / 15 : ℝ) (32 * R * κ₁)⁻¹ * (1 / (n * p * ε)) :=
        (integral_mono Integrable.of_finite Integrable.of_finite fun Y ↦ by
          have _ := hM'_prob Y
          exact integral_mono (((integrable_coord_of_norm (hM'_int Y) k0).sub
            (integrable_const _)).abs) (integrable_sub_ofLp (hM'_int Y) _) fun v ↦ by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp (v - centerVec u)) k0
        ).trans_lt (hM'_risk (centerVec u) hmem)
      have h1 : 2 * R * κ₁ * n * p * ε * (∫ Y, (∫ v, |v k0 - centerVec u k0| ∂M' Y) ∂
            edgeDataMeasure p (parametricProbMatrix F (centerVec u))) < 1 / 16 :=
        (mul_lt_mul_of_pos_left hr (by positivity : 0 < 2 * R * κ₁ * (n : ℝ) * p * ε)).trans_le <|
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (by positivity)) (by positivity)).trans_eq (by field_simp; ring)
      have h2 : 4 * κ₁ * ((n : ℝ) - 1) * δ ≤ 1 / 8 :=
        ((show 4 * κ₁ * ((n : ℝ) - 1) * δ ≤ 4 * κ₁ * n * δ by
          nlinarith [show 0 ≤ 4 * κ₁ * δ by positivity]).trans
          (mul_le_mul_of_nonneg_left hδ1 (by positivity))).trans_eq (by field_simp; ring)
      linarith
  have hpos_int : 0 < ∫ u, ((1 / 4 : ℝ) - ∑ e : Pair n, ∫ Y,
      (∫ v, scoreAttack F (centerVec u) v Y k0 e ∂M' Y) ∂
        edgeDataMeasure p (parametricProbMatrix F (centerVec u))) ∂scorePriorMeasure n := by
    have hnn := hhi_ae.mono fun _ h ↦ sub_nonneg.mpr h.le
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h0 ↦ ?_
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn
      ((integrable_const (1 / 4 : ℝ)).sub hΦ_int)).mp h0.symm
    have hbot : ∀ᵐ _ ∂scorePriorMeasure n, False :=
      (hhi_ae.and hae0).mono fun _ ⟨hlt, heq⟩ ↦ by dsimp only [Pi.zero_apply] at heq; linarith
    exact absurd (ae_iff.mp hbot) (by simp)
  rw [integral_sub (integrable_const (1 / 4 : ℝ)) hΦ_int, integral_const, probReal_univ,
    one_smul] at hpos_int
  linarith

private lemma klDiv_edgePairLaw_half_le {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    InformationTheory.klDiv (edgePairLaw p q) (edgePairLaw p (1 / 2)) ≤
      ENNReal.ofReal (4 * p * (q - 1 / 2) ^ 2) := by
  have _ := isProbabilityMeasure_edgePairLaw hp0.le hp1 hq0.le hq1.le
  have _ := isProbabilityMeasure_edgePairLaw hp0.le hp1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hμ := edgePairLaw_real_singleton hp0.le hp1 hq0.le hq1.le
  have hν := edgePairLaw_real_singleton hp0.le hp1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hac : edgePairLaw p q ≪ edgePairLaw p (1 / 2) :=
    Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
      rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hr0 : (edgePairLaw p (1 / 2)).real {y} = 0 := by
        rw [Measure.real, measure_mono_null (Set.singleton_subset_iff.mpr
          ((Set.toFinite s).mem_toFinset.mp hy)) hs, ENNReal.toReal_zero]
      cases y with
      | unobserved => rw [hν.1] at hr0; simp [edgePairLaw_def, hr0]
      | firstWins => rw [hν.2.1] at hr0; linarith
      | secondWins => rw [hν.2.2] at hr0; linarith
  have hne : ∀ y : EdgeObs, y ≠ .unobserved → edgePairLaw p (1 / 2) {y} ≠ 0 := fun y hy h ↦ by
    have hr : (edgePairLaw p (1 / 2)).real {y} = 0 := by rw [Measure.real, h, ENNReal.toReal_zero]
    cases y with
    | unobserved => exact hy rfl
    | firstWins => rw [hν.2.1] at hr; linarith
    | secondWins => rw [hν.2.2] at hr; linarith
  have hu0 : (1 - p) * llr (edgePairLaw p q) (edgePairLaw p (1 / 2)) .unobserved = 0 := by
    rcases eq_or_lt_of_le hp1 with rfl | hp_lt
    · simp
    · have hne0 : edgePairLaw p (1 / 2) {.unobserved} ≠ 0 := fun h ↦ by
        have hr : (edgePairLaw p (1 / 2)).real {.unobserved} = 0 := by
          rw [Measure.real, h, ENNReal.toReal_zero]
        rw [hν.1] at hr; linarith
      rw [llr, Measure.rnDeriv_eq_measure_singleton_div hne0 (measure_ne_top _ _),
        ENNReal.toReal_div]
      change (1 - p) * Real.log ((edgePairLaw p q).real {.unobserved} /
        (edgePairLaw p (1 / 2)).real {.unobserved}) = 0
      rw [hμ.1, hν.1, div_self (by linarith), Real.log_one, mul_zero]
  rw [InformationTheory.klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype Integrable.of_finite, probReal_univ, probReal_univ, add_sub_cancel_right]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [edgeObs_univ]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, smul_eq_mul, hμ.1, hμ.2.1, hμ.2.2, hu0, zero_add]
  rw [llr, llr, Measure.rnDeriv_eq_measure_singleton_div (hne _ (by decide)) (measure_ne_top _ _),
    Measure.rnDeriv_eq_measure_singleton_div (hne _ (by decide)) (measure_ne_top _ _),
    ENNReal.toReal_div, ENNReal.toReal_div]
  change p * q * Real.log ((edgePairLaw p q).real {.firstWins} /
      (edgePairLaw p (1 / 2)).real {.firstWins}) +
    p * (1 - q) * Real.log ((edgePairLaw p q).real {.secondWins} /
      (edgePairLaw p (1 / 2)).real {.secondWins}) ≤ 4 * p * (q - 1 / 2) ^ 2
  rw [hμ.2.1, hμ.2.2, hν.2.1, hν.2.2, show p * q / (p * (1 / 2)) = 2 * q by field_simp,
    show p * (1 - q) / (p * (1 - 1 / 2)) = 2 * (1 - q) by field_simp; ring]
  have hm1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by linarith : 0 < 2 * q))
    hq0.le
  have hm2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by linarith : 0 < 2 * (1 - q))) (sub_nonneg.mpr hq1.le)
  linarith [mul_le_mul_of_nonneg_left (show q * Real.log (2 * q) + (1 - q) * Real.log (2 * (1 - q))
    ≤ 4 * (q - 1 / 2) ^ 2 by nlinarith) hp0.le]

/-- **Non-private Fano lower bound** (first term of Theorem 2.2): for $n \ge 16$, regular link $F$,
and $6 \log n / n < p \le 1$, any randomized mechanism `M` incurs $\ell_\infty$ risk at least
$\frac{1}{4} \min(1, \kappa_1^{-1}) \sqrt{\log n / (n p)}$ at some $\theta \in \Theta$. -/
theorem edge_parametric_nonprivate_lower_bound {n : ℕ} (hn : 16 ≤ n)
    {F : ℝ → ℝ} {κ₁ κ₂ p : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (hp_lo : 6 * Real.log n / n < p) (hp1 : p ≤ 1)
    {M : EdgeDataset n → Measure (EuclideanSpace ℝ (Fin n))}
    (hM_prob : ∀ Y, IsProbabilityMeasure (M Y))
    (hM_int : ∀ Y, Integrable (fun v ↦ ‖WithLp.ofLp v‖) (M Y)) :
    ∃ θ ∈ ParamBall n,
      (1 / 4 : ℝ) * min 1 κ₁⁻¹ * Real.sqrt (Real.log n / (n * p)) ≤
        ∫ Y, (∫ v, ‖WithLp.ofLp (v - θ)‖ ∂M Y) ∂edgeDataMeasure p (parametricProbMatrix F θ) := by
  have hκ₁ : 0 < κ₁ := hF.κ₁_pos; have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hp0 : 0 < p := lt_trans (by positivity) hp_lo
  have hratio_le : Real.log n / (n * p) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(div_lt_iff₀ hn_pos).mp hp_lo]
  let Δ : ℝ := min 1 κ₁⁻¹ * Real.sqrt (Real.log n / (n * p))
  have hΔ0 : 0 ≤ Δ := by positivity
  have hΔ1 : Δ ≤ 1 := (mul_le_mul (min_le_left _ _) (by simpa using Real.sqrt_le_sqrt hratio_le)
    (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hΔ_inv : κ₁ * Δ ≤ Real.sqrt (Real.log n / (n * p)) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))
      hκ₁.le).trans_eq (by field_simp)
  let θ_pack : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦
    WithLp.toLp 2 fun i ↦ (if i = j then Δ else 0) - (n : ℝ)⁻¹ * Δ
  have hpack_mem : ∀ j : Fin n, θ_pack j ∈ ParamBall n := fun j ↦ by
    rw [mem_paramBall_iff]; refine ⟨fun i ↦ ?_, ?_⟩
    · change |(if i = j then Δ else 0) - (n : ℝ)⁻¹ * Δ| ≤ 1
      have hinv_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n))
      split_ifs
      · rw [abs_of_nonneg (by nlinarith)]; nlinarith
      · rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]; nlinarith
    · change ∑ i : Fin n, ((if i = j then Δ else 0) - (n : ℝ)⁻¹ * Δ) = 0
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd
        (Finset.mem_univ j) h), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp; ring
  have hsep : ∀ j k : Fin n, j ≠ k →
      ENNReal.ofReal Δ ≤ ENNReal.ofReal ‖WithLp.ofLp (θ_pack j - θ_pack k)‖ := fun j k hjk ↦
    ENNReal.ofReal_le_ofReal <| by
      have hle := norm_le_pi_norm (WithLp.ofLp (θ_pack j - θ_pack k)) j
      have hev : (WithLp.ofLp (θ_pack j - θ_pack k)) j = Δ := by
        change ((if j = j then Δ else 0) - (n : ℝ)⁻¹ * Δ) -
          ((if j = k then Δ else 0) - (n : ℝ)⁻¹ * Δ) = Δ
        simp only [↓reduceIte, hjk]; ring
      rwa [hev, Real.norm_eq_abs, abs_of_nonneg hΔ0] at hle
  let ν : Fin n → Measure (EdgeDataset n) := fun j ↦
    edgeDataMeasure p (parametricProbMatrix F (θ_pack j))
  let Q : Measure (EdgeDataset n) := edgeDataMeasure p (parametricProbMatrix F (0 : Fin n → ℝ))
  have _ : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦
    isProbabilityMeasure_edgeDataMeasure hp0.le hp1 (isPairwiseProbMatrix_parametric hF (θ_pack j))
  have _ : IsProbabilityMeasure Q :=
    isProbabilityMeasure_edgeDataMeasure hp0.le hp1 (isPairwiseProbMatrix_parametric hF _)
  have hkl : ∀ j : Fin n, InformationTheory.klDiv (ν j) Q ≤
      ENNReal.ofReal ((1 / 4) * Real.log n) := fun j ↦ by
    have _ : ∀ e : Pair n, IsProbabilityMeasure
        (edgePairLaw p (parametricProbMatrix F (θ_pack j) e.fst e.snd)) := fun e ↦
      isProbabilityMeasure_edgePairLaw hp0.le hp1
        ((isPairwiseProbMatrix_parametric hF (θ_pack j)).nonneg _ _)
        ((isPairwiseProbMatrix_parametric hF (θ_pack j)).le_one _ _)
    have _ : ∀ e : Pair n, IsProbabilityMeasure
        (edgePairLaw p (parametricProbMatrix F (0 : Fin n → ℝ) e.fst e.snd)) := fun e ↦
      isProbabilityMeasure_edgePairLaw hp0.le hp1
        ((isPairwiseProbMatrix_parametric hF _).nonneg _ _)
        ((isPairwiseProbMatrix_parametric hF _).le_one _ _)
    have _ := isProbabilityMeasure_edgePairLaw hp0.le hp1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rw [show ν j = Measure.pi fun e : Pair n ↦
        edgePairLaw p (parametricProbMatrix F (θ_pack j) e.fst e.snd) from edgeDataMeasure_def _ _,
      show Q = Measure.pi fun e : Pair n ↦
        edgePairLaw p (parametricProbMatrix F (0 : Fin n → ℝ) e.fst e.snd) from
          edgeDataMeasure_def _ _, InformationTheory.klDiv_pi_eq_sum]
    have hpair : ∀ e : Pair n,
        InformationTheory.klDiv (edgePairLaw p (parametricProbMatrix F (θ_pack j) e.fst e.snd))
          (edgePairLaw p (parametricProbMatrix F (0 : Fin n → ℝ) e.fst e.snd)) ≤
        if e.fst = j ∨ e.snd = j then ENNReal.ofReal ((κ₁ ^ 2 / 4) * p * Δ ^ 2) else 0 := fun e ↦ by
      rw [show parametricProbMatrix F (0 : Fin n → ℝ) e.fst e.snd = 1 / 2 by
        simp [parametricProbMatrix_def, hF.apply_zero]]
      have hdiff_eq : θ_pack j e.fst - θ_pack j e.snd =
          (if e.fst = j then Δ else 0) - (if e.snd = j then Δ else 0) := by
        change ((if e.fst = j then Δ else 0) - (n : ℝ)⁻¹ * Δ) -
          ((if e.snd = j then Δ else 0) - (n : ℝ)⁻¹ * Δ) = _; ring
      by_cases hinc : e.fst = j ∨ e.snd = j
      · simp only [hinc, ↓reduceIte]
        set q := parametricProbMatrix F (θ_pack j) e.fst e.snd
        have hq_diff : |θ_pack j e.fst - θ_pack j e.snd| = Δ := by
          rw [hdiff_eq]; rcases hinc with h1 | h2
          · simp only [h1, h1 ▸ e.ne.symm, ↓reduceIte, sub_zero, abs_of_nonneg hΔ0]
          · simp only [h2, h2 ▸ e.ne, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg hΔ0]
        have hq_bd : |q - 1 / 2| ≤ (κ₁ / 4) * Δ := by
          have hlip := hF.abs_sub_le (θ_pack j e.fst - θ_pack j e.snd) 0
          rw [sub_zero, hF.apply_zero, hq_diff] at hlip
          simpa [q, parametricProbMatrix_def] using hlip
        have hqm : 0 < q ∧ q < 1 := by
          simpa only [q, parametricProbMatrix_def] using
            hF.range_open (θ_pack j e.fst - θ_pack j e.snd)
        refine (klDiv_edgePairLaw_half_le hp0 hp1 hqm.1 hqm.2).trans (ENNReal.ofReal_le_ofReal ?_)
        have hsq : (q - 1 / 2) ^ 2 ≤ ((κ₁ / 4) * Δ) ^ 2 := by
          rw [← sq_abs (q - 1 / 2)]; exact pow_le_pow_left₀ (abs_nonneg _) hq_bd 2
        nlinarith
      · simp only [hinc, ↓reduceIte]; push Not at hinc
        rw [show parametricProbMatrix F (θ_pack j) e.fst e.snd = 1 / 2 by
          rw [parametricProbMatrix_def, hdiff_eq]
          simp only [hinc.1, hinc.2, ↓reduceIte, sub_self, hF.apply_zero],
          InformationTheory.klDiv_self]
    calc ∑ e : Pair n, InformationTheory.klDiv
            (edgePairLaw p (parametricProbMatrix F (θ_pack j) e.fst e.snd))
            (edgePairLaw p (parametricProbMatrix F (0 : Fin n → ℝ) e.fst e.snd))
        ≤ ∑ e : Pair n, if e.fst = j ∨ e.snd = j then
            ENNReal.ofReal ((κ₁ ^ 2 / 4) * p * Δ ^ 2) else 0 := Finset.sum_le_sum fun e _ ↦ hpair e
      _ = ENNReal.ofReal (((n : ℝ) - 1) * ((κ₁ ^ 2 / 4) * p * Δ ^ 2)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), sum_incident_pairs_card j,
            Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      _ ≤ ENNReal.ofReal ((1 / 4) * Real.log n) := ENNReal.ofReal_le_ofReal <| by
          have hsq : (κ₁ * Δ) ^ 2 ≤ Real.log n / (n * p) :=
            (pow_le_pow_left₀ (by positivity) hΔ_inv 2).trans_eq (Real.sq_sqrt (by positivity))
          have h2 : (1 / 4) * ((n : ℝ) * p) * (κ₁ * Δ) ^ 2 ≤ (1 / 4) * Real.log n :=
            (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp)
          nlinarith [show 0 ≤ (κ₁ ^ 2 / 4) * p * Δ ^ 2 by positivity]
  let ρ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x y ↦ ENNReal.ofReal ‖WithLp.ofLp (x - y)‖
  have hρ_symm : ∀ x y, ρ x y = ρ y x := fun x y ↦ by
    dsimp only [ρ]; rw [show WithLp.ofLp (x - y) = -WithLp.ofLp (y - x) by ext; simp, norm_neg]
  have hρ_tri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z := fun x y z ↦ by
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal <| by
      rw [show WithLp.ofLp (x - z) = WithLp.ofLp (x - y) + WithLp.ofLp (y - z) by ext; simp]
      exact norm_add_le _ _
  let κ : ProbabilityTheory.Kernel (EdgeDataset n) (EuclideanSpace ℝ (Fin n)) :=
    ⟨M, Measurable.of_discrete⟩
  have _ : ProbabilityTheory.IsMarkovKernel κ := ⟨hM_prob⟩
  have hfano := ProbabilityTheory.fano_fin_anchor_kernel_max_erisk_ge_ofReal
    (hr := (by omega : 2 ≤ n)) hρ_symm hρ_tri
    (fun j ↦ ENNReal.measurable_ofReal.comp (continuous_norm.comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp
        (continuous_const.sub continuous_id))).measurable)
    hΔ0 (by positivity) hsep Q hkl κ
  have hlog2 : Real.log 2 ≤ (1 / 4) * Real.log n := by
    have hpow := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 4)
      (by exact_mod_cast hn : (2 : ℝ) ^ 4 ≤ (n : ℝ))
    rw [Real.log_pow] at hpow; push_cast at hpow; linarith
  have hlo_en : ENNReal.ofReal (Δ / 4) ≤ ⨆ j : Fin n, ∫⁻ Y, (∫⁻ v, ρ (θ_pack j) v ∂M Y) ∂ν j :=
    (ENNReal.ofReal_le_ofReal (by
      have : ((1 / 4) * Real.log n + Real.log 2) / Real.log n ≤ 1 / 2 := by
        rw [div_le_iff₀ hlog_pos]; linarith
      nlinarith)).trans hfano
  have hfin : ∃ j : Fin n, Δ / 4 ≤ ∫ Y, (∫ v, ‖WithLp.ofLp (v - θ_pack j)‖ ∂M Y) ∂ν j := by
    by_contra hlt; push Not at hlt; have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨j₀, hj₀⟩ := Finite.exists_max
      (fun j : Fin n ↦ ∫⁻ Y, (∫⁻ v, ρ (θ_pack j) v ∂M Y) ∂ν j)
    refine ((iSup_le hj₀).trans_lt ?_).not_ge hlo_en
    rw [show ∫⁻ Y, (∫⁻ v, ρ (θ_pack j₀) v ∂M Y) ∂ν j₀ =
        ENNReal.ofReal (∫ Y, (∫ v, ‖WithLp.ofLp (v - θ_pack j₀)‖ ∂M Y) ∂ν j₀) from by
      rw [ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (ae_of_all _ fun Y ↦ integral_nonneg fun _ ↦ norm_nonneg _)]
      refine lintegral_congr fun Y ↦ ?_; have _ := hM_prob Y
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_sub_ofLp (hM_int Y) (θ_pack j₀))
        (ae_of_all _ fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun v ↦ hρ_symm (θ_pack j₀) v]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < Δ / 4)).mpr (hlt j₀)
  obtain ⟨j, hj⟩ := hfin
  exact ⟨θ_pack j, hpack_mem j,
    by simpa [Δ, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hj⟩

/-- **Theorem 2.2** (`thm: ranking lower bound`, `2_Edge_Privacy.tex:165-170`): combined minimax
$\ell_\infty$ lower bound for $(\varepsilon, \delta)$-edge-differentially private estimation of
$\theta \in \Theta$ under Section 2.1's `EdgeSwapAdj` and a regular pairwise comparison link $F$. -/
theorem thm_ranking_lower_bound {n : ℕ} (hn : 16 ≤ n)
    {F : ℝ → ℝ} {κ₁ κ₂ p ε δ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (hp_lo : 6 * Real.log n / n < p) (hp1 : p ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hnpe : 1 ≤ n * p * ε)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ (32 * κ₁ * n)⁻¹)
    {M : EdgeDataset n → Measure (EuclideanSpace ℝ (Fin n))}
    (hM_prob : ∀ Y, IsProbabilityMeasure (M Y))
    (hM_int : ∀ Y, Integrable (fun v ↦ ‖WithLp.ofLp v‖) (M Y))
    (hDP : IsRelDifferentiallyPrivate EdgeSwapAdj M ε δ) :
    ∃ θ ∈ ParamBall n,
      min (1 / 30 : ℝ) (64 * (2 + max 0 (Real.log (64 * κ₁))) * κ₁)⁻¹ *
          (Real.sqrt (Real.log n / (n * p)) + 1 / (n * p * ε)) ≤
        ∫ Y, (∫ v, ‖WithLp.ofLp (v - θ)‖ ∂M Y) ∂edgeDataMeasure p (parametricProbMatrix F θ) := by
  have hκ₁ : 0 < κ₁ := hF.κ₁_pos; have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hp0 : 0 < p := lt_trans (by positivity) hp_lo
  set R : ℝ := 2 + max 0 (Real.log (64 * κ₁))
  have hR2 : 2 ≤ R := by dsimp [R]; linarith [le_max_left 0 (Real.log (64 * κ₁))]
  have hR_pos : 0 < R := by linarith
  set c : ℝ := min (1 / 30 : ℝ) (64 * R * κ₁)⁻¹
  have hc0 : 0 ≤ c := le_min (by norm_num) (by positivity)
  have hc_priv : 2 * c ≤ min (1 / 15 : ℝ) (32 * R * κ₁)⁻¹ :=
    le_min (by linarith [min_le_left (1 / 30 : ℝ) (64 * R * κ₁)⁻¹])
      ((by linarith [min_le_right (1 / 30 : ℝ) (64 * R * κ₁)⁻¹] :
          2 * c ≤ 2 * (64 * R * κ₁)⁻¹).trans_eq (by field_simp; ring))
  have hc_nonp : 2 * c ≤ (1 / 4 : ℝ) * min 1 κ₁⁻¹ := by
    have hinv_le : 2 * (64 * R * κ₁)⁻¹ ≤ (1 / 4 : ℝ) * κ₁⁻¹ := by
      rw [show 2 * (64 * R * κ₁)⁻¹ = (32 * R * κ₁)⁻¹ by field_simp; ring,
        show (1 / 4 : ℝ) * κ₁⁻¹ = (4 * κ₁)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) (by nlinarith)
    exact (le_min (by linarith [min_le_left (1 / 30 : ℝ) (64 * R * κ₁)⁻¹]) <|
      (by linarith [min_le_right (1 / 30 : ℝ) (64 * R * κ₁)⁻¹] :
        2 * c ≤ 2 * (64 * R * κ₁)⁻¹).trans hinv_le).trans_eq
      (mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)).symm
  rcases le_total (1 / (n * p * ε)) (Real.sqrt (Real.log n / (n * p))) with hle | hle
  · obtain ⟨θ, hθ, hbd⟩ := edge_parametric_nonprivate_lower_bound hn hF hp_lo hp1 hM_prob hM_int
    exact ⟨θ, hθ, le_trans (by nlinarith [Real.sqrt_nonneg (Real.log n / (n * p))]) hbd⟩
  · obtain ⟨θ, hθ, hbd⟩ := edge_parametric_privacy_lower_bound (by omega) hF hp_lo hp1 hε0 hε1 hnpe
      hδ0 hδ1 hM_prob hM_int hDP
    exact ⟨θ, hθ, le_trans (by nlinarith [show 0 ≤ 1 / ((n : ℝ) * p * ε) by positivity]) hbd⟩

end Papers.arxiv_2507_09388
