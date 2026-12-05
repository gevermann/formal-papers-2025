module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2507_09388.ScoreAttack

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# Score-Attack Completeness (Proposition 2.4) and Prior-Averaged Counterexamples

Formalizes the uncentered-ball shift-invariance counterexample (Erratum 3(b)), the smooth
polynomial prior `scorePriorMeasure`, coordinate differentiation (eq. (6.3)), Proposition 2.4
(`prop_ranking_attack_completeness`), and Erratum 3(a) witnesses for `arXiv:2507.09388`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2507_09388

/-! ### Section 3: Proposition 2.4 (attack completeness), Errata 3(b) & 3(a) -/

lemma integrable_sub_ofLp {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : Integrable (fun v ↦ ‖WithLp.ofLp v‖) μ)
    (θ : EuclideanSpace ℝ (Fin n)) : Integrable (fun v ↦ ‖WithLp.ofLp (v - θ)‖) μ :=
  (hμ.add (integrable_const ‖WithLp.ofLp θ‖)).mono'
    (continuous_norm.comp ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp
      (continuous_id.sub continuous_const))).aestronglyMeasurable
    (ae_of_all _ fun v ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact norm_sub_le (WithLp.ofLp v) (WithLp.ofLp θ))

lemma integrable_coord_of_norm {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : Integrable (fun v ↦ ‖WithLp.ofLp v‖) μ) (k : Fin n) :
    Integrable (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) μ :=
  hμ.mono' (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).aestronglyMeasurable
    (ae_of_all _ fun v ↦ norm_le_pi_norm (WithLp.ofLp v) k)

/-- **Erratum 3(b) counterexample**: over the uncentered ball `UncenteredParamBall n`, shift
invariance $\theta \mapsto \theta + c\mathbf{1}$ makes the worst-case $\ell_\infty$ risk at least
$1$ for every randomized mechanism `M`, rendering `sup_{θ ∈ Θ} E‖M(Y) - θ‖_∞ < 1/4` vacuous. -/
theorem exists_uncenteredParamBall_risk_ge_one {n : ℕ} (hn : 1 ≤ n)
    {F : ℝ → ℝ} {κ₁ κ₂ p : ℝ} (hF : IsRegularLink F κ₁ κ₂) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {M : EdgeDataset n → Measure (EuclideanSpace ℝ (Fin n))}
    (hM_prob : ∀ Y, IsProbabilityMeasure (M Y))
    (hM_int : ∀ Y, Integrable (fun v ↦ ‖WithLp.ofLp v‖) (M Y)) :
    ∃ θ ∈ UncenteredParamBall n,
      1 ≤ ∫ Y, (∫ v, ‖WithLp.ofLp (v - θ)‖ ∂M Y) ∂edgeDataMeasure p (parametricProbMatrix F θ) := by
  let θ₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let θ₂ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
  have hρ_eq : parametricProbMatrix F θ₁ = parametricProbMatrix F θ₂ := by
    funext i j; simp [parametricProbMatrix_def, θ₁, θ₂]
  set P := edgeDataMeasure p (parametricProbMatrix F θ₁)
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_edgeDataMeasure hp0 hp1 (isPairwiseProbMatrix_parametric hF θ₁)
  have hsum : 2 ≤ (∫ Y, (∫ v, ‖WithLp.ofLp (v - θ₁)‖ ∂M Y) ∂P) +
      ∫ Y, (∫ v, ‖WithLp.ofLp (v - θ₂)‖ ∂M Y) ∂P := by
    rw [← integral_add Integrable.of_finite Integrable.of_finite,
      show (2 : ℝ) = ∫ _ : EdgeDataset n, (2 : ℝ) ∂P by simp]
    refine integral_mono (integrable_const _) Integrable.of_finite fun Y ↦ ?_; have _ := hM_prob Y
    rw [← integral_add (integrable_sub_ofLp (hM_int Y) θ₁) (integrable_sub_ofLp (hM_int Y) θ₂),
      show (2 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin n), (2 : ℝ) ∂M Y by simp]
    refine integral_mono (integrable_const _)
      ((integrable_sub_ofLp (hM_int Y) θ₁).add (integrable_sub_ofLp (hM_int Y) θ₂)) fun v ↦ ?_
    have h1 : |v ⟨0, hn⟩ - 1| ≤ ‖WithLp.ofLp (v - θ₁)‖ := by
      simpa [θ₁, Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp (v - θ₁)) ⟨0, hn⟩
    have h2 : |v ⟨0, hn⟩ - (-1)| ≤ ‖WithLp.ofLp (v - θ₂)‖ := by
      simpa [θ₂, Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp (v - θ₂)) ⟨0, hn⟩
    have h3 := abs_sub_le (1 : ℝ) (v ⟨0, hn⟩) (-1); rw [abs_sub_comm 1 (v ⟨0, hn⟩)] at h3
    rw [show (1 : ℝ) - (-1) = 2 by ring, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3; linarith
  by_cases h : 1 ≤ ∫ Y, (∫ v, ‖WithLp.ofLp (v - θ₁)‖ ∂M Y) ∂P
  · exact ⟨θ₁, mem_uncenteredParamBall_iff.mpr fun _ ↦ by simp [θ₁], h⟩
  · exact ⟨θ₂, mem_uncenteredParamBall_iff.mpr fun _ ↦ by simp [θ₂], by rw [← hρ_eq]; linarith⟩

/-- Smooth prior density $q(t) = \frac{15}{8}(1 - (2t)^2)^2 \mathbf{1}_{|t| \le 1/2}$. -/
noncomputable def scorePriorDensity (t : ℝ) : ℝ :=
  if |t| ≤ 1 / 2 then (15 / 8) * (1 - (2 * t) ^ 2) ^ 2 else 0

/-- Coordinate prior measure on $\mathbb{R}$ with density `scorePriorDensity`. -/
noncomputable def scorePriorCoordMeasure : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (scorePriorDensity t)

/-- Product prior measure on $\mathbb{R}^n$ with i.i.d. `scorePriorCoordMeasure` coordinates. -/
noncomputable def scorePriorMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ scorePriorCoordMeasure

/-- Centering projection $\theta(u)_i = u_i - \frac{1}{n}\sum_j u_j$ onto `ParamBall n`. -/
noncomputable def centerVec {n : ℕ} (u : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ u i - (n : ℝ)⁻¹ * ∑ j : Fin n, u j

lemma centerVec_mem_paramBall {n : ℕ} (hn : 1 ≤ n) {u : Fin n → ℝ} (hu : ∀ i, |u i| ≤ 1 / 2) :
    centerVec u ∈ ParamBall n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mem_paramBall_iff]
  refine ⟨fun i ↦ ?_, by simp only [centerVec, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul,
    sub_self]⟩
  simp only [centerVec]
  have hs : |∑ j : Fin n, u j| ≤ (n : ℝ) * (1 / 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j _ ↦ hu j).trans_eq (by simp)
  have havg : |(n : ℝ)⁻¹ * ∑ j : Fin n, u j| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq (by
      rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul])
  exact (abs_sub _ _).trans (by linarith [hu i])

lemma parametricProbMatrix_centerVec {n : ℕ} (F : ℝ → ℝ) (u : Fin n → ℝ) :
    parametricProbMatrix F (centerVec u) = parametricProbMatrix F u := by
  funext i j; simp [parametricProbMatrix_def, centerVec]

private noncomputable def scorePriorPoly (t : ℝ) : ℝ := (15 / 8) * (1 - (2 * t) ^ 2) ^ 2
private noncomputable def scorePriorPolyDeriv (t : ℝ) : ℝ := -30 * t * (1 - 4 * t ^ 2)

private lemma hasDerivAt_scorePriorPoly (t : ℝ) :
    HasDerivAt scorePriorPoly (scorePriorPolyDeriv t) t :=
  ((((hasDerivAt_const t (1 : ℝ)).sub
    (((hasDerivAt_id t).const_mul (2 : ℝ)).pow 2)).pow 2).const_mul
    (15 / 8 : ℝ)).congr_deriv (by dsimp [scorePriorPolyDeriv]; ring)

private lemma scorePriorDensity_eq_indicator :
    scorePriorDensity = (Icc (-1 / 2 : ℝ) (1 / 2)).indicator scorePriorPoly := by
  ext t; simp only [scorePriorDensity, scorePriorPoly, Set.indicator, Set.mem_Icc, abs_le]
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring]

lemma isProbabilityMeasure_scorePriorCoordMeasure :
    IsProbabilityMeasure scorePriorCoordMeasure := by
  have hc : Continuous scorePriorPoly := by unfold scorePriorPoly; fun_prop
  have hd : ∀ t ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun x : ℝ ↦ (15 / 8) * (x - (8 / 3) * x ^ 3 + (16 / 5) * x ^ 5))
        (scorePriorPoly t) t := fun t _ ↦
    ((((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).const_mul (8 / 3 : ℝ))).add
      (((hasDerivAt_id t).pow 5).const_mul (16 / 5 : ℝ))).const_mul (15 / 8 : ℝ)).congr_deriv
      (by dsimp [scorePriorPoly]; ring)
  have hint : Integrable scorePriorDensity volume := by
    rw [scorePriorDensity_eq_indicator]
    exact (hc.continuousOn.integrableOn_Icc (μ := volume)).integrable_indicator measurableSet_Icc
  refine ⟨?_⟩
  rw [scorePriorCoordMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun t ↦ by unfold scorePriorDensity; split_ifs <;> positivity),
    scorePriorDensity_eq_indicator, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  norm_num

lemma isProbabilityMeasure_scorePriorMeasure (n : ℕ) :
    IsProbabilityMeasure (scorePriorMeasure n) := by
  have _ := isProbabilityMeasure_scorePriorCoordMeasure; unfold scorePriorMeasure; infer_instance

lemma ae_abs_le_half_scorePriorMeasure (n : ℕ) :
    ∀ᵐ u ∂scorePriorMeasure n, ∀ i : Fin n, |u i| ≤ 1 / 2 := by
  have _ := isProbabilityMeasure_scorePriorCoordMeasure
  have h1 : ∀ᵐ t ∂scorePriorCoordMeasure, |t| ≤ 1 / 2 := by
    rw [ae_iff]
    have hm : MeasurableSet {t : ℝ | ¬ |t| ≤ 1 / 2} :=
      (measurableSet_le continuous_abs.measurable measurable_const).compl
    rw [scorePriorCoordMeasure, withDensity_apply _ hm]
    exact setLIntegral_eq_zero hm fun t ht ↦ by
      change ENNReal.ofReal (scorePriorDensity t) = 0
      rw [scorePriorDensity, ite_eq_right_iff.mpr fun h ↦ absurd h ht, ENNReal.ofReal_zero]
  rw [ae_all_iff]
  exact fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ scorePriorCoordMeasure)
    i).quasiMeasurePreserving.ae h1

private lemma scorePriorPoly_integrals :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), scorePriorPolyDeriv t) = 0 ∧
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), (-t) * scorePriorPolyDeriv t) = 1 ∧
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), |scorePriorPolyDeriv t|) = 15 / 4 := by
  have hcd : Continuous scorePriorPolyDeriv := by unfold scorePriorPolyDeriv; fun_prop
  refine ⟨by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_scorePriorPoly t) (hcd.intervalIntegrable _ _)]
             norm_num [scorePriorPoly], ?_, ?_⟩
  · have hd : ∀ t ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun x : ℝ ↦ 10 * x ^ 3 - 24 * x ^ 5) ((-t) * scorePriorPolyDeriv t) t :=
      fun t _ ↦ ((((hasDerivAt_id t).pow 3).const_mul (10 : ℝ)).sub
        (((hasDerivAt_id t).pow 5).const_mul (24 : ℝ))).congr_deriv
        (by dsimp [scorePriorPolyDeriv]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.neg.mul hcd).intervalIntegrable _ _)]; norm_num
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (hcd.abs.intervalIntegrable _ _) (hcd.abs.intervalIntegrable _ _)]
    have hL : ∫ t in (-1 / 2 : ℝ)..(0 : ℝ), |scorePriorPolyDeriv t| = 15 / 8 := by
      rw [intervalIntegral.integral_congr (g := scorePriorPolyDeriv) fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0)] at ht
          exact abs_of_nonneg (by dsimp [scorePriorPolyDeriv]; nlinarith [ht.1, ht.2]),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_scorePriorPoly t)
          (hcd.intervalIntegrable _ _)]; norm_num [scorePriorPoly]
    have hR : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), |scorePriorPolyDeriv t| = 15 / 8 := by
      rw [intervalIntegral.integral_congr (g := fun t ↦ -scorePriorPolyDeriv t) fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
          exact abs_of_nonpos (by dsimp [scorePriorPolyDeriv]; nlinarith [ht.1, ht.2]),
        intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ hasDerivAt_scorePriorPoly t) (hcd.intervalIntegrable _ _)]
      norm_num [scorePriorPoly]
    linarith

/-- Exact coordinate differentiation identity for finite-dataset expectations under
`edgeDataMeasure` (`6_Proofs_Edge_Privacy.tex`, eq. (6.3)). -/
theorem hasDerivAt_expected_coord {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ p : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {M : EdgeDataset n → Measure (EuclideanSpace ℝ (Fin n))}
    (hM_prob : ∀ Y, IsProbabilityMeasure (M Y))
    (hM_int : ∀ Y, Integrable (fun v ↦ ‖WithLp.ofLp v‖) (M Y))
    (u : Fin n → ℝ) (k : Fin n) (t : ℝ) :
    let u' := Function.update u k t; let θ := centerVec u'
    HasDerivAt
      (fun s ↦ ∫ Y, (∫ v, v k ∂M Y) ∂
        edgeDataMeasure p (parametricProbMatrix F (Function.update u k s)))
      (∑ e : Pair n, ∫ Y, (∫ v, scoreAttack F θ v Y k e ∂M Y) ∂
        edgeDataMeasure p (parametricProbMatrix F θ)) t := by
  intro u' θ
  have hF_diff : Differentiable ℝ F := hF.contDiff.differentiable (by norm_num)
  have hθ_diff : ∀ e : Pair n, θ e.fst - θ e.snd = u' e.fst - u' e.snd := fun e ↦ by
    simp [θ, centerVec]
  let Pu : ℝ → Measure (EdgeDataset n) := fun s ↦
    edgeDataMeasure p (parametricProbMatrix F (Function.update u k s))
  set Pθ := edgeDataMeasure p (parametricProbMatrix F θ)
  have hPu_prob : ∀ s, IsProbabilityMeasure (Pu s) := fun s ↦
    isProbabilityMeasure_edgeDataMeasure hp0 hp1
      (isPairwiseProbMatrix_parametric hF (WithLp.toLp 2 (Function.update u k s)))
  have _ := isProbabilityMeasure_edgeDataMeasure hp0 hp1 (isPairwiseProbMatrix_parametric hF θ)
  have hu_d : ∀ i : Fin n,
      HasDerivAt (fun s ↦ Function.update u k s i) (if k = i then (1 : ℝ) else 0) t := fun i ↦ by
    by_cases h : k = i
    · subst h; simp only [Function.update_self, ↓reduceIte]; exact hasDerivAt_id t
    · simp only [Function.update_of_ne (Ne.symm h), h, ↓reduceIte]; exact hasDerivAt_const t _
  have hterm : ∀ (Y : EdgeDataset n) (e : Pair n),
      HasDerivAt
        (fun s ↦ (edgePairLaw p (F (Function.update u k s e.fst -
          Function.update u k s e.snd))).real {Y e})
        ((edgePairLaw p (F (θ e.fst - θ e.snd))).real {Y e} *
          (-edgeTermScore F (Y e) e θ * pairDiffVec e k)) t := fun Y e ↦ by
    let d : ℝ → ℝ := fun s ↦ Function.update u k s e.fst - Function.update u k s e.snd
    have hFd : HasDerivAt (fun s ↦ F (d s)) (deriv F (d t) * pairDiffVec e k) t :=
      (hF_diff (d t)).hasDerivAt.comp t
        (by rw [pairDiffVec_apply]; exact (hu_d e.fst).sub (hu_d e.snd))
    have hdt : d t = θ e.fst - θ e.snd := (hθ_diff e).symm
    have hst := edgePairLaw_real_singleton hp0 hp1
      (hF.range_open (θ e.fst - θ e.snd)).1.le (hF.range_open (θ e.fst - θ e.snd)).2.le
    have h1 : F (θ e.fst - θ e.snd) ≠ 0 := (hF.range_open _).1.ne'
    have h2 : 1 - F (θ e.fst - θ e.snd) ≠ 0 := (sub_pos.mpr (hF.range_open _).2).ne'
    cases hYe : Y e with
    | unobserved =>
      rw [show (fun s ↦ (edgePairLaw p (F (d s))).real {.unobserved}) = fun _ ↦ 1 - p from
        funext fun s ↦ (edgePairLaw_real_singleton hp0 hp1 (hF.range_open _).1.le
          (hF.range_open _).2.le).1]
      simp only [edgeTermScore_def, neg_zero, zero_mul, mul_zero]; exact hasDerivAt_const t _
    | firstWins =>
      rw [show (fun s ↦ (edgePairLaw p (F (d s))).real {.firstWins}) = fun s ↦ p * F (d s) from
        funext fun s ↦ (edgePairLaw_real_singleton hp0 hp1 (hF.range_open _).1.le
          (hF.range_open _).2.le).2.1, hst.2.1, edgeTermScore_def, deriv_pairLoss hF true]
      refine (hFd.const_mul p).congr_deriv ?_; rw [hdt]; simp only [↓reduceIte]
      field_simp [h1, h2]; ring
    | secondWins =>
      rw [show (fun s ↦ (edgePairLaw p (F (d s))).real {.secondWins}) =
        fun s ↦ p * (1 - F (d s)) from funext fun s ↦ (edgePairLaw_real_singleton hp0 hp1
          (hF.range_open _).1.le (hF.range_open _).2.le).2.2,
        hst.2.2, edgeTermScore_def, deriv_pairLoss hF false]
      refine (((hasDerivAt_const t (1 : ℝ)).sub hFd).const_mul p).congr_deriv ?_
      rw [hdt]; simp only [Bool.false_eq_true, ↓reduceIte]; field_simp [h1, h2]; ring
  set S : EdgeDataset n → ℝ := fun Y ↦ ∑ e : Pair n, -edgeTermScore F (Y e) e θ * pairDiffVec e k
  have hP_d : ∀ Y : EdgeDataset n, HasDerivAt (fun s ↦ (Pu s).real {Y}) (Pθ.real {Y} * S Y) t :=
    fun Y ↦ by
      rw [show (fun s ↦ (Pu s).real {Y}) = fun s ↦ ∏ e : Pair n,
            (edgePairLaw p (F (Function.update u k s e.fst -
              Function.update u k s e.snd))).real {Y e} from funext fun s ↦ by
        rw [edgeDataMeasure_real_singleton hp0 hp1 (isPairwiseProbMatrix_parametric hF
          (WithLp.toLp 2 (Function.update u k s))) Y]
        exact Finset.prod_congr rfl fun e _ ↦ by simp [parametricProbMatrix_def]]
      refine (HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Pair n)))
        fun e _ ↦ hterm Y e).congr_deriv ?_
      rw [edgeDataMeasure_real_singleton hp0 hp1 (isPairwiseProbMatrix_parametric hF θ) Y]
      simp only [S, Finset.mul_sum, smul_eq_mul, parametricProbMatrix_def]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.prod_congr rfl fun e' _ ↦ by rw [← hθ_diff e'],
        ← Finset.mul_prod_erase (Finset.univ : Finset (Pair n))
          (fun e' ↦ (edgePairLaw p (F (θ e'.fst - θ e'.snd))).real {Y e'}) (Finset.mem_univ e)]
      ring
  have hscore_zero : ∑ Y : EdgeDataset n, Pθ.real {Y} * S Y = 0 := by
    have hd1 := HasDerivAt.fun_sum fun Y (_ : Y ∈ Finset.univ) ↦ hP_d Y
    rw [show (fun s ↦ ∑ Y : EdgeDataset n, (Pu s).real {Y}) = fun _ ↦ 1 from
      funext fun s ↦ by have _ := hPu_prob s; exact sum_probReal_singleton _] at hd1
    exact hd1.unique (hasDerivAt_const t (1 : ℝ))
  rw [show (fun s ↦ ∫ Y, (∫ v, v k ∂M Y) ∂Pu s) =
      fun s ↦ ∑ Y : EdgeDataset n, (Pu s).real {Y} * (∫ v, v k ∂M Y) from funext fun s ↦ by
    have _ := hPu_prob s; rw [integral_fintype Integrable.of_finite]; simp only [smul_eq_mul]]
  refine (HasDerivAt.fun_sum fun Y (_ : Y ∈ Finset.univ) ↦
    (hP_d Y).mul_const (∫ v, v k ∂M Y)).congr_deriv ?_
  have hRHS : ∑ e : Pair n, ∫ Y, (∫ v, scoreAttack F θ v Y k e ∂M Y) ∂Pθ =
      ∑ Y : EdgeDataset n, Pθ.real {Y} * S Y * ((∫ v, v k ∂M Y) - θ k) := by
    simp_rw [integral_fintype Integrable.of_finite, smul_eq_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_; have _ := hM_prob Y
    simp_rw [show ∀ e : Pair n, ∫ v, scoreAttack F θ v Y k e ∂M Y =
        ((∫ v, v k ∂M Y) - θ k) * (-edgeTermScore F (Y e) e θ * pairDiffVec e k) from fun e ↦ by
      rw [show (fun v : EuclideanSpace ℝ (Fin n) ↦ scoreAttack F θ v Y k e) =
          fun v ↦ (v k - θ k) * (-edgeTermScore F (Y e) e θ * pairDiffVec e k) by
        ext v; simp [scoreAttack_def]; ring, integral_mul_const,
        integral_sub (integrable_coord_of_norm (hM_int Y) k) (integrable_const _),
        integral_const, probReal_univ, one_smul]]
    dsimp only [S]; rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hRHS, show ∑ Y : EdgeDataset n, Pθ.real {Y} * S Y * ((∫ v, v k ∂M Y) - θ k) =
      (∑ Y : EdgeDataset n, Pθ.real {Y} * S Y * (∫ v, v k ∂M Y)) -
      θ k * ∑ Y : EdgeDataset n, Pθ.real {Y} * S Y by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    hscore_zero, mul_zero, sub_zero]

lemma continuous_and_integrable_scoreAttack_expectation {n : ℕ}
    {F : ℝ → ℝ} {κ₁ κ₂ p : ℝ} (hF : IsRegularLink F κ₁ κ₂) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {M : EdgeDataset n → Measure (EuclideanSpace ℝ (Fin n))}
    (hM_prob : ∀ Y, IsProbabilityMeasure (M Y))
    (hM_int : ∀ Y, Integrable (fun v ↦ ‖WithLp.ofLp v‖) (M Y)) (k : Fin n) :
    let Φ : (Fin n → ℝ) → ℝ := fun u ↦ ∑ e : Pair n, ∫ Y,
      (∫ v, scoreAttack F (centerVec u) v Y k e ∂M Y) ∂
        edgeDataMeasure p (parametricProbMatrix F (centerVec u))
    Continuous Φ ∧ Integrable Φ (scorePriorMeasure n) := by
  intro Φ; have hFc : Continuous F := hF.contDiff.continuous
  have hFdc : Continuous (deriv F) := hF.contDiff.continuous_deriv (by norm_num)
  have hc_apply : ∀ i : Fin n, Continuous fun u : Fin n → ℝ ↦ centerVec u i := fun i ↦
    (continuous_apply i).sub (continuous_const.mul
      (continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j))
  have hcont : Continuous Φ := by
    have hP_c : ∀ Y : EdgeDataset n, Continuous fun u : Fin n → ℝ ↦
        (edgeDataMeasure p (parametricProbMatrix F (centerVec u))).real {Y} := fun Y ↦ by
      rw [show (fun u : Fin n → ℝ ↦
            (edgeDataMeasure p (parametricProbMatrix F (centerVec u))).real {Y}) =
          fun u ↦ ∏ e : Pair n, (edgePairLaw p (F (centerVec u e.fst -
            centerVec u e.snd))).real {Y e} from funext fun u ↦ by
        rw [edgeDataMeasure_real_singleton hp0 hp1 (isPairwiseProbMatrix_parametric hF _) Y]
        exact Finset.prod_congr rfl fun e _ ↦ by simp [parametricProbMatrix_def]]
      refine continuous_finsetProd Finset.univ fun e _ ↦ ?_
      have hcd := hFc.comp ((hc_apply e.fst).sub (hc_apply e.snd))
      have hs := fun u ↦ edgePairLaw_real_singleton hp0 hp1
        (hF.range_open (centerVec u e.fst - centerVec u e.snd)).1.le
        (hF.range_open (centerVec u e.fst - centerVec u e.snd)).2.le
      cases hYe : Y e with
      | unobserved => simp only [fun u ↦ (hs u).1]; exact continuous_const
      | firstWins => simp only [fun u ↦ (hs u).2.1]; exact continuous_const.mul hcd
      | secondWins =>
        simp only [fun u ↦ (hs u).2.2]; exact continuous_const.mul (continuous_const.sub hcd)
    have hsc_c : ∀ (Y : EdgeDataset n) (e : Pair n),
        Continuous fun u : Fin n → ℝ ↦ edgeTermScore F (Y e) e (centerVec u) := fun Y e ↦ by
      have hd := (hc_apply e.fst).sub (hc_apply e.snd)
      cases hYe : Y e with
      | unobserved => simp only [edgeTermScore_def]; exact continuous_const
      | firstWins | secondWins =>
        simp only [edgeTermScore_def, deriv_pairLoss hF, Bool.false_eq_true, ↓reduceIte]
        exact ((hFc.comp hd).sub continuous_const).mul ((hFdc.comp hd).div
          ((hFc.comp hd).mul (continuous_const.sub (hFc.comp hd))) fun _ ↦
            (mul_pos (hF.range_open _).1 (sub_pos.mpr (hF.range_open _).2)).ne')
    rw [show Φ = fun u ↦ ∑ e : Pair n, ∑ Y : EdgeDataset n,
        (edgeDataMeasure p (parametricProbMatrix F (centerVec u))).real {Y} *
          (((∫ v, v k ∂M Y) - centerVec u k) *
            (-edgeTermScore F (Y e) e (centerVec u) * pairDiffVec e k)) from funext fun u ↦
      Finset.sum_congr rfl fun e _ ↦ by
        have _ := isProbabilityMeasure_edgeDataMeasure hp0 hp1 (isPairwiseProbMatrix_parametric hF
          (centerVec u))
        rw [integral_fintype Integrable.of_finite]; simp only [smul_eq_mul]
        refine Finset.sum_congr rfl fun Y _ ↦ congrArg _ ?_; have _ := hM_prob Y
        rw [show (fun v : EuclideanSpace ℝ (Fin n) ↦ scoreAttack F (centerVec u) v Y k e) =
            fun v ↦ (v k - centerVec u k) *
              (-edgeTermScore F (Y e) e (centerVec u) * pairDiffVec e k) by
          ext v; simp [scoreAttack_def]; ring,
          integral_mul_const, integral_sub (integrable_coord_of_norm (hM_int Y) k)
            (integrable_const _), integral_const, probReal_univ, one_smul]]
    exact continuous_finsetSum Finset.univ fun e _ ↦ continuous_finsetSum Finset.univ fun Y _ ↦
      (hP_c Y).mul ((continuous_const.sub (hc_apply k)).mul ((hsc_c Y e).neg.mul continuous_const))
  have _ := isProbabilityMeasure_scorePriorMeasure n
  obtain ⟨B, hB⟩ := (isCompact_univ_pi fun _ : Fin n ↦
    isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn hcont.continuousOn
  exact ⟨hcont, Integrable.of_bound hcont.aestronglyMeasurable B <|
    (ae_abs_le_half_scorePriorMeasure n).mono fun u hu ↦ hB u fun i _ ↦
      ⟨by linarith [(abs_le.mp (hu i)).1], (abs_le.mp (hu i)).2⟩⟩

/-- **Proposition 2.4 (`prop: ranking attack completeness`, `2_Edge_Privacy.tex`, repaired over
`ParamBall n`)**: for $n \ge 2$, any regular link $F$, $0 \le p \le 1$, and any mechanism `M`
with $\sup_{\theta \in \Theta_0} \mathbb{E}\|M(Y) - \theta\|_\infty \le 1/15$, the prior-averaged
score attack satisfies $\mathbb{E}_{u \sim \pi}[\sum_e \mathbb{E}_{Y|\theta(u)} A^{(k)}_e] \ge 1/4$.
-/
theorem prop_ranking_attack_completeness {n : ℕ} (hn : 2 ≤ n)
    {F : ℝ → ℝ} {κ₁ κ₂ p : ℝ} (hF : IsRegularLink F κ₁ κ₂) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {M : EdgeDataset n → Measure (EuclideanSpace ℝ (Fin n))}
    (hM_prob : ∀ Y, IsProbabilityMeasure (M Y))
    (hM_int : ∀ Y, Integrable (fun v ↦ ‖WithLp.ofLp v‖) (M Y))
    (hrisk : ∀ θ ∈ ParamBall n,
      ∫ Y, (∫ v, ‖WithLp.ofLp (v - θ)‖ ∂M Y) ∂edgeDataMeasure p (parametricProbMatrix F θ) ≤ 1 / 15)
    (k : Fin n) :
    (1 / 4 : ℝ) ≤ ∫ u, (∑ e : Pair n, ∫ Y, (∫ v, scoreAttack F (centerVec u) v Y k e ∂M Y) ∂
      edgeDataMeasure p (parametricProbMatrix F (centerVec u))) ∂scorePriorMeasure n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have _ := isProbabilityMeasure_scorePriorCoordMeasure
  have _ := isProbabilityMeasure_scorePriorMeasure (m + 1)
  have _ := isProbabilityMeasure_scorePriorMeasure m
  let Φ : (Fin (m + 1) → ℝ) → ℝ := fun u ↦ ∑ e : Pair (m + 1), ∫ Y,
    (∫ v, scoreAttack F (centerVec u) v Y k e ∂M Y) ∂
      edgeDataMeasure p (parametricProbMatrix F (centerVec u))
  have ⟨hΦ_cont, hΦ_int⟩ :=
    continuous_and_integrable_scoreAttack_expectation hF hp0 hp1 hM_prob hM_int k
  have ⟨h_int_d, h_int_td, h_int_abs⟩ := scorePriorPoly_integrals
  have hcd : Continuous scorePriorPolyDeriv := by unfold scorePriorPolyDeriv; fun_prop
  have h1D : ∀ u' : Fin m → ℝ, (∀ j, |u' j| ≤ 1 / 2) →
      (1 / 4 : ℝ) ≤ ∫ t, Φ (k.insertNth t u') ∂scorePriorCoordMeasure := fun u' hu' ↦ by
    let g : ℝ → ℝ := fun t ↦ ∫ Y, (∫ v, v k ∂M Y) ∂
      edgeDataMeasure p (parametricProbMatrix F (k.insertNth t u'))
    have hg_d : ∀ t : ℝ, HasDerivAt g (Φ (k.insertNth t u')) t := fun t ↦ by
      have hupd : ∀ s : ℝ, Function.update (k.insertNth (α := fun _ ↦ ℝ) t u') k s =
          k.insertNth (α := fun _ ↦ ℝ) s u' := fun s ↦ by
        ext i; rcases eq_or_ne i k with rfl | hi
        · simp
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; simp
      simpa only [hupd] using
        hasDerivAt_expected_coord hF hp0 hp1 hM_prob hM_int (k.insertNth t u') k t
    have hΦ_t_cont : Continuous fun t : ℝ ↦ Φ (k.insertNth t u') :=
      hΦ_cont.comp (continuous_pi fun i ↦ by
        rcases eq_or_ne i k with rfl | hi
        · simp only [Fin.insertNth_apply_same]; exact continuous_id
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          simp only [Fin.insertNth_apply_succAbove]; exact continuous_const)
    have hq_int : ∫ t, Φ (k.insertNth t u') ∂scorePriorCoordMeasure =
        ∫ t in (-1 / 2 : ℝ)..(1 / 2), scorePriorPoly t * Φ (k.insertNth t u') := by
      have hmeas_d : Measurable scorePriorDensity :=
        Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
          (by fun_prop) measurable_const
      rw [scorePriorCoordMeasure, TauCeti.Probability.integral_withDensity_ofReal
          hmeas_d.aemeasurable (ae_of_all _ fun t ↦ by
            unfold scorePriorDensity; split_ifs <;> positivity),
        show (fun t : ℝ ↦ scorePriorDensity t • Φ (k.insertNth t u')) =
          (Icc (-1 / 2 : ℝ) (1 / 2)).indicator fun t ↦ scorePriorPoly t * Φ (k.insertNth t u') by
          ext t; rw [smul_eq_mul, scorePriorDensity_eq_indicator, Set.indicator_mul_left],
        integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (by norm_num)]
    rw [hq_int, intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ hasDerivAt_scorePriorPoly t) (fun t _ ↦ hg_d t)
      (hcd.intervalIntegrable _ _) (hΦ_t_cont.intervalIntegrable _ _),
      show scorePriorPoly (1 / 2) * g (1 / 2) - scorePriorPoly (-1 / 2) * g (-1 / 2) = 0 by
        norm_num [scorePriorPoly], zero_sub]
    let S' : ℝ := ∑ j : Fin m, u' j
    have hck : ∀ t : ℝ, centerVec (k.insertNth t u') k =
        (1 - ((m + 1 : ℕ) : ℝ)⁻¹) * t - ((m + 1 : ℕ) : ℝ)⁻¹ * S' := fun t ↦ by
      simp only [centerVec, Fin.insertNth_apply_same, S', Fin.sum_univ_succAbove _ k,
        Fin.insertNth_apply_succAbove]; ring
    have h_main : ∫ t in (-1 / 2 : ℝ)..(1 / 2),
        (-centerVec (k.insertNth t u') k) * scorePriorPolyDeriv t = 1 - ((m + 1 : ℕ) : ℝ)⁻¹ := by
      have hf1 : IntervalIntegrable (fun t : ℝ ↦ (1 - ((m + 1 : ℕ) : ℝ)⁻¹) *
          ((-t) * scorePriorPolyDeriv t)) volume (-1 / 2) (1 / 2) :=
        (continuous_const.mul (continuous_id.neg.mul hcd)).intervalIntegrable _ _
      have hf2 : IntervalIntegrable (fun t : ℝ ↦ (((m + 1 : ℕ) : ℝ)⁻¹ * S') *
          scorePriorPolyDeriv t) volume (-1 / 2) (1 / 2) :=
        (continuous_const.mul hcd).intervalIntegrable _ _
      rw [show (fun t : ℝ ↦ (-centerVec (k.insertNth t u') k) * scorePriorPolyDeriv t) =
            fun t ↦ (1 - ((m + 1 : ℕ) : ℝ)⁻¹) * ((-t) * scorePriorPolyDeriv t) +
              (((m + 1 : ℕ) : ℝ)⁻¹ * S') * scorePriorPolyDeriv t from funext fun t ↦ by
            rw [hck t]; ring,
        intervalIntegral.integral_add hf1 hf2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, h_int_td, h_int_d]; ring
    have hbias : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        |g t - centerVec (k.insertNth t u') k| ≤ 1 / 15 := fun t ht ↦ by
      set θt := centerVec (k.insertNth t u')
      set Pt := edgeDataMeasure p (parametricProbMatrix F θt)
      have _ : IsProbabilityMeasure Pt :=
        isProbabilityMeasure_edgeDataMeasure hp0 hp1 (isPairwiseProbMatrix_parametric hF θt)
      have hmem : θt ∈ ParamBall (m + 1) := centerVec_mem_paramBall (by omega) fun i ↦ by
        rcases eq_or_ne i k with rfl | hi
        · simpa [Fin.insertNth_apply_same] using abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          simpa [Fin.insertNth_apply_succAbove] using hu' j
      have hdiff : g t - θt k = ∫ Y, (∫ v, (v k - θt k) ∂M Y) ∂Pt := by
        have h1 : g t = ∫ Y, (∫ v, v k ∂M Y) ∂Pt := by
          dsimp only [g, Pt, θt]; rw [parametricProbMatrix_centerVec]
        have h2 : θt k = ∫ _ : EdgeDataset (m + 1), θt k ∂Pt := by simp
        calc g t - θt k = (∫ Y, (∫ v, v k ∂M Y) ∂Pt) - ∫ _ : EdgeDataset (m + 1), θt k ∂Pt := by
              rw [h1, ← h2]
          _ = ∫ Y, ((∫ v, v k ∂M Y) - θt k) ∂Pt :=
              (integral_sub Integrable.of_finite (integrable_const _)).symm
          _ = ∫ Y, (∫ v, (v k - θt k) ∂M Y) ∂Pt := integral_congr_ae (ae_of_all _ fun Y ↦ by
              have _ := hM_prob Y; dsimp only
              rw [integral_sub (integrable_coord_of_norm (hM_int Y) k) (integrable_const _),
                integral_const, probReal_univ, one_smul])
      rw [hdiff]
      exact (abs_integral_le_integral_abs.trans (integral_mono Integrable.of_finite
        Integrable.of_finite fun Y ↦ by
          have _ := hM_prob Y
          exact abs_integral_le_integral_abs.trans
            (integral_mono (((integrable_coord_of_norm (hM_int Y) k).sub
              (integrable_const _)).abs) (integrable_sub_ofLp (hM_int Y) θt) fun v ↦ by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp (v - θt)) k))).trans
        (hrisk θt hmem)
    have hg_c : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hg_d t).continuousAt
    have hc_ck : Continuous fun t : ℝ ↦ centerVec (k.insertNth t u') k := by simp_rw [hck]; fun_prop
    have hf_main : IntervalIntegrable (fun t : ℝ ↦ (-centerVec (k.insertNth t u') k) *
        scorePriorPolyDeriv t) volume (-1 / 2) (1 / 2) := (hc_ck.neg.mul hcd).intervalIntegrable _ _
    have hf_err : IntervalIntegrable (fun t : ℝ ↦ (centerVec (k.insertNth t u') k - g t) *
        scorePriorPolyDeriv t) volume (-1 / 2) (1 / 2) :=
      ((hc_ck.sub hg_c).mul hcd).intervalIntegrable _ _
    have hsplit : -(∫ t in (-1 / 2 : ℝ)..(1 / 2), scorePriorPolyDeriv t * g t) =
        (∫ t in (-1 / 2 : ℝ)..(1 / 2), (-centerVec (k.insertNth t u') k) * scorePriorPolyDeriv t) +
        ∫ t in (-1 / 2 : ℝ)..(1 / 2), (centerVec (k.insertNth t u') k - g t) *
          scorePriorPolyDeriv t := by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_add hf_main hf_err]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have herr : -(1 / 4 : ℝ) ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2),
        (centerVec (k.insertNth t u') k - g t) * scorePriorPolyDeriv t := by
      have hf_lo : IntervalIntegrable (fun t : ℝ ↦ (-(1 / 15 : ℝ)) * |scorePriorPolyDeriv t|)
          volume (-1 / 2) (1 / 2) := (continuous_const.mul hcd.abs).intervalIntegrable _ _
      have hle := intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
        hf_lo hf_err fun t ht ↦ by
          have h1 : |((centerVec (k.insertNth t u') k - g t) * scorePriorPolyDeriv t)| ≤
              (1 / 15) * |scorePriorPolyDeriv t| := by
            rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_right (hbias t ht) (abs_nonneg _)
          linarith [neg_abs_le ((centerVec (k.insertNth t u') k - g t) * scorePriorPolyDeriv t)]
      rw [intervalIntegral.integral_const_mul, h_int_abs] at hle; linarith
    have hm1 : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hn)
    linarith
  let e_pi := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  have hmp : MeasurePreserving e_pi (scorePriorMeasure (m + 1))
      (scorePriorCoordMeasure.prod (scorePriorMeasure m)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ scorePriorCoordMeasure) k
  have hcomp : Integrable (fun p ↦ Φ (e_pi.symm p))
      (scorePriorCoordMeasure.prod (scorePriorMeasure m)) := by
    rw [← hmp.integrable_comp_emb e_pi.measurableEmbedding]
    rwa [show (fun p ↦ Φ (e_pi.symm p)) ∘ e_pi = Φ from funext fun u ↦ by simp [e_pi]]
  rw [show (∫ u, Φ u ∂scorePriorMeasure (m + 1)) =
      ∫ u', (∫ t, Φ (k.insertNth t u') ∂scorePriorCoordMeasure) ∂scorePriorMeasure m from by
    rw [show ∫ u, Φ u ∂scorePriorMeasure (m + 1) =
        ∫ p, Φ (e_pi.symm p) ∂(scorePriorCoordMeasure.prod (scorePriorMeasure m)) from by
      rw [← hmp.integral_comp' (g := fun p ↦ Φ (e_pi.symm p))]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [e_pi]),
      integral_prod_symm _ hcomp]; rfl]
  exact (show (1 / 4 : ℝ) = ∫ _ : Fin m → ℝ, (1 / 4 : ℝ) ∂scorePriorMeasure m by simp).trans_le
    (integral_mono_ae (integrable_const _) hcomp.integral_prod_right
      ((ae_abs_le_half_scorePriorMeasure m).mono fun u' hu' ↦ h1D u' hu'))

/-- **Erratum 3(a) expectation contradiction**: under the hypotheses of Proposition 2.4, the
prior-averaged expectation of `literalScoreAttack` at $k = n - 1$ is $\le -1/4 < 0$. -/
theorem literalScoreAttack_last_double_integral_le_neg {n : ℕ} (hn : 2 ≤ n)
    {F : ℝ → ℝ} {κ₁ κ₂ p : ℝ} (hF : IsRegularLink F κ₁ κ₂) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {M : EdgeDataset n → Measure (EuclideanSpace ℝ (Fin n))}
    (hM_prob : ∀ Y, IsProbabilityMeasure (M Y))
    (hM_int : ∀ Y, Integrable (fun v ↦ ‖WithLp.ofLp v‖) (M Y))
    (hrisk : ∀ θ ∈ ParamBall n,
      ∫ Y, (∫ v, ‖WithLp.ofLp (v - θ)‖ ∂M Y) ∂edgeDataMeasure p (parametricProbMatrix F θ) ≤
        1 / 15) :
    ∫ u, (∑ e : Pair n, ∫ Y, (∫ v, literalScoreAttack F (centerVec u) v Y ⟨n - 1, by omega⟩ e
      ∂M Y) ∂edgeDataMeasure p (parametricProbMatrix F (centerVec u))) ∂scorePriorMeasure n ≤
      -1 / 4 := by
  have hcomp :=
    prop_ranking_attack_completeness hn hF hp0 hp1 hM_prob hM_int hrisk ⟨n - 1, by omega⟩
  rw [show (fun u : Fin n → ℝ ↦ ∑ e : Pair n, ∫ Y, (∫ v, literalScoreAttack F (centerVec u) v Y
        ⟨n - 1, by omega⟩ e ∂M Y) ∂edgeDataMeasure p (parametricProbMatrix F (centerVec u))) =
      fun u ↦ -(∑ e : Pair n, ∫ Y, (∫ v, scoreAttack F (centerVec u) v Y ⟨n - 1, by omega⟩ e ∂M Y)
        ∂edgeDataMeasure p (parametricProbMatrix F (centerVec u))) from funext fun u ↦ by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hfst : e.fst ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have hlt : e.fst.1 < e.snd.1 := e.lt; have hv : e.fst.1 = n - 1 := congrArg Fin.val h; omega
    by_cases hsnd : e.snd = ⟨n - 1, by omega⟩
    · simp_rw [literalScoreAttack_eq_neg_scoreAttack_of_snd_eq hF _ _ _ _ hsnd, integral_neg]
    · have h0 : ∀ v Y, literalScoreAttack F (centerVec u) v Y ⟨n - 1, by omega⟩ e = 0 :=
        fun _ _ ↦ by
          rw [literalScoreAttack_def]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (fun h' ↦ h'.2.elim hfst hsnd)
      simp_rw [h0, scoreAttack_eq_zero_of_not_incident F _ _ _ _ hfst hsnd, integral_zero,
        neg_zero], integral_neg]; linarith

/-- Concrete $n = 2$ non-vacuous witness for Erratum 3(a): on `logisticLink`, `p = 1`, `θ = 0`,
`literalScoreAttack` at $k = 1$ has expectation $-1/2 < 0$ while `scoreAttack` has $+1/2 > 0$. -/
theorem literalScoreAttack_two_item_witness :
    let e0 : Pair 2 := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    let vHat : EdgeDataset 2 → EuclideanSpace ℝ (Fin 2) := fun Y ↦
      if Y e0 = .firstWins then WithLp.toLp 2 ![1, -1] else WithLp.toLp 2 ![-1, 1]
    let P := edgeDataMeasure 1 (parametricProbMatrix logisticLink (0 : EuclideanSpace ℝ (Fin 2)))
    (∑ e : Pair 2, ∫ Y, literalScoreAttack logisticLink 0 (vHat Y) Y ⟨1, by omega⟩ e ∂P) = -1 / 2 ∧
    (∑ e : Pair 2, ∫ Y, scoreAttack logisticLink 0 (vHat Y) Y ⟨1, by omega⟩ e ∂P) = 1 / 2 := by
  intro e0 vHat P; have hF := isRegularLink_logisticLink
  have hρ := isPairwiseProbMatrix_parametric hF (0 : EuclideanSpace ℝ (Fin 2))
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_edgeDataMeasure zero_le_one le_rfl hρ
  have huniq : ∀ e : Pair 2, e = e0 := fun e ↦ by
    have := e.lt; exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hsnd0 : e0.snd = ⟨1, by omega⟩ := by simp [e0, Pair.snd_def]
  have hsc : ∫ Y, scoreAttack logisticLink 0 (vHat Y) Y ⟨1, by omega⟩ e0 ∂P = 1 / 2 := by
    rw [integral_fintype Integrable.of_finite]; simp only [smul_eq_mul]
    have hs := edgePairLaw_real_singleton zero_le_one le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rw [Finset.sum_congr rfl fun Y _ ↦ show P.real {Y} *
        scoreAttack logisticLink 0 (vHat Y) Y ⟨1, by omega⟩ e0 = P.real {Y} * (1 / 2) by
      rw [show P.real {Y} = (edgePairLaw 1 (1 / 2)).real {Y e0} by
        rw [edgeDataMeasure_real_singleton zero_le_one le_rfl hρ Y,
          Finset.prod_eq_single e0 (fun e _ he ↦ absurd (huniq e) he)
            (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [parametricProbMatrix_def, hF.apply_zero]]
      cases hYe : Y e0 with
      | unobserved => rw [hs.1]; norm_num
      | firstWins =>
        rw [scoreAttack_of_snd_eq hF 0 (vHat Y) Y ⟨1, by omega⟩ (by simp [hYe]) hsnd0]
        have hv1 : vHat Y ⟨1, by omega⟩ = (-1 : ℝ) := by simp [vHat, hYe]
        have h0 : ∀ i : Fin 2, (0 : EuclideanSpace ℝ (Fin 2)) i = 0 := fun _ ↦ rfl
        rw [hv1, h0, h0, h0, hYe]
        simp only [sub_zero, reduceCtorEq, ↓reduceIte, hF.apply_zero, deriv_logisticLink_zero]
        norm_num
      | secondWins =>
        rw [scoreAttack_of_snd_eq hF 0 (vHat Y) Y ⟨1, by omega⟩ (by simp [hYe]) hsnd0]
        have hv1 : vHat Y ⟨1, by omega⟩ = (1 : ℝ) := by simp [vHat, hYe]
        have h0 : ∀ i : Fin 2, (0 : EuclideanSpace ℝ (Fin 2)) i = 0 := fun _ ↦ rfl
        rw [hv1, h0, h0, h0, hYe]
        simp only [sub_zero, ↓reduceIte, hF.apply_zero, deriv_logisticLink_zero]
        norm_num,
      ← Finset.sum_mul, sum_probReal_singleton P, one_mul]
  refine ⟨?_, by rw [Finset.sum_eq_single e0 (fun e _ he ↦ absurd (huniq e) he)
      (fun h ↦ absurd (Finset.mem_univ _) h), hsc]⟩
  rw [Finset.sum_eq_single e0 (fun e _ he ↦ absurd (huniq e) he)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp_rw [literalScoreAttack_eq_neg_scoreAttack_of_snd_eq hF 0 _ _ ⟨1, by omega⟩ hsnd0,
    integral_neg, hsc]; ring


end Papers.arxiv_2507_09388
