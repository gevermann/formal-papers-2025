module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Birke, Tim Greger, "Bias Reduction
   for nonparametric Estimators applied to functional Data Analysis", arXiv:2511.16389 (v1),
   https://arxiv.org/abs/2511.16389. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16389.BiasReducedBias
public import Papers.arxiv_2511_16389.BiasReducedVarianceHelpers

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Probability.Independence.Integration

/-!
# Asymptotic Variance of Bias-Reduced Functional Kernel Estimators (Theorem 3.8 / Appendix 3.7)

This module proves the asymptotic variance expansion (`\label{TheoVar}`, compiled Theorem 3.8,
referred to as Theorem 3.7 in Appendix A.2) and its specializations to one-parameter ($j = 1$)
and two-parameter ($j = 2$) OLS weights, functional regression, conditional distribution, and
double-kernel conditional density estimation from Melanie Birke and Tim Greger, *Bias Reduction
for nonparametric Estimators applied to functional Data Analysis* (`arXiv:2511.16389v1`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.16389».variance_biasReducedEst`: general asymptotic variance expansion
  (`\label{TheoVar}`) for arbitrary constant weight vectors $g \in \mathbb{R}^B$ with
  $\sum_{i=1}^B g_i = 1$.
- `Papers.«arxiv-2511.16389».variance_biasReducedFunctionalEst` and
  `Papers.«arxiv-2511.16389».variance_biasReducedTwoParamWeightEst`: instantiations for
  one-parameter ($g_{\cdot, 1}$) and two-parameter ($g_{\cdot, 2}$) OLS weights ($j = 1, 2$).
- `Papers.«arxiv-2511.16389».variance_biasReducedRegEst`,
  `Papers.«arxiv-2511.16389».variance_biasReducedCdfEst`, and
  `Papers.«arxiv-2511.16389».variance_biasReducedDensEst`: specializations to functional
  regression, conditional CDF, and double-kernel conditional density estimation (line 469).

## Source correspondence

From `biasreduct_check.2_eingereicht.tex` (`arXiv:2511.16389v1`):

- Section 3.1, Assumption $A_7$, compiled Theorem 3.8 (`TheoVar`, lines 455--470), and Appendix A.2
  (lines 790--855).
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics ENNReal Matrix NNReal

namespace Papers.arxiv_2511_16389

/-! ### 1. Private Helpers for Variance Asymptotics -/

section Helpers

private lemma condMean_single_branch_r_sq_le {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn_pos : 0 < (n : ℝ))
    {X : ℕ → Ω → E} (hX_meas : ∀ k, Measurable (X k))
    (hX_fin_indep : iIndepFun (fun l : Fin n ↦ X l) P)
    {X₀ : Ω → E} (hX₀ : Measurable X₀) (hX_id : ∀ k, IdentDistrib (X k) X₀ P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {χ : E} {h₀ ci : ℝ}
    (hh₀ : 0 < h₀) (hci : 1 ≤ ci) (hL : 0 < smallBallProb P X₀ χ h₀)
    {d_n : E → ℝ} (hd_meas : Measurable d_n) {M_d : ℝ} (hM_d_nn : 0 ≤ M_d)
    (hd_ball : ∀ x : E, ‖x - χ‖ ≤ ci * h₀ → |d_n x| ≤ M_d)
    {mχ M_m : ℝ} (hM_m_nn : 0 ≤ M_m) (hmχ_sq : mχ ^ 2 ≤ M_m) :
    let S : Ω → ℝ := fun ω ↦ ∑ l : Fin n, K (‖X l ω - χ‖ / (ci * h₀))
    let A : Ω → ℝ := fun ω ↦
      if S ω = 0 then 0 else (∑ k : Fin n, d_n (X k ω) * K (‖X k ω - χ‖ / (ci * h₀))) / S ω
    let β : ℝ := (∫ ω', d_n (X₀ ω') * K (‖X₀ ω' - χ‖ / (ci * h₀)) ∂P) /
      (∫ ω', K (‖X₀ ω' - χ‖ / (ci * h₀)) ∂P)
    let r : Ω → ℝ := fun ω ↦ (A ω - β) - (if S ω = 0 then mχ else 0)
    Integrable (fun ω ↦ r ω ^ 2) P ∧
      ∫ ω, r ω ^ 2 ∂P ≤
        (16 * (K 0 ^ 2 / K 1 ^ 2) * M_d ^ 2) / ((n : ℝ) * smallBallProb P X₀ χ h₀) +
          2 * (4 * M_d ^ 2 + M_m) *
            Real.exp (-(K 1 ^ 2 / (8 * (K 0 ^ 2 + K 0 * K 1 / 6)) *
              ((n : ℝ) * smallBallProb P X₀ χ h₀))) := by
  intro S A β r
  have hci_pos : 0 < ci := zero_lt_one.trans_le hci
  have hh_i : 0 < ci * h₀ := mul_pos hci_pos hh₀
  have hLi_ge : smallBallProb P X₀ χ h₀ ≤ smallBallProb P X₀ χ (ci * h₀) :=
    smallBallProb_mono P X₀ χ (le_mul_of_one_le_left hh₀.le hci)
  have hLi : 0 < smallBallProb P X₀ χ (ci * h₀) := hL.trans_le hLi_ge
  have hμ_bds := integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK hh_i
  let μ : ℝ := ∫ ω', K (‖X₀ ω' - χ‖ / (ci * h₀)) ∂P
  have hμ_pos : 0 < μ := (mul_pos hK.2.2.1 hLi).trans_le hμ_bds.1
  have hgX_m : Measurable (fun x : E ↦ K (‖x - χ‖ / (ci * h₀))) :=
    hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const _)
  have hS_m : Measurable S := Finset.measurable_sum Finset.univ fun l _ ↦ hgX_m.comp (hX_meas l)
  have hr_meas : Measurable r := by
    have hnum_m : Measurable (fun ω ↦ ∑ k : Fin n, d_n (X k ω) * K (‖X k ω - χ‖ / (ci * h₀))) :=
      Finset.measurable_sum Finset.univ fun k _ ↦
        (hd_meas.comp (hX_meas k)).mul (hgX_m.comp (hX_meas k))
    exact ((Measurable.ite (measurableSet_eq_fun hS_m measurable_const) measurable_const
      (hnum_m.div hS_m)).sub measurable_const).sub
      (Measurable.ite (measurableSet_eq_fun hS_m measurable_const) measurable_const
        measurable_const)
  have hA_bdd : ∀ ω, |A ω| ≤ M_d := fun ω ↦ by
    dsimp [A]
    split_ifs with hS0
    · simpa using hM_d_nn
    · have hSp : 0 < S ω :=
        lt_of_le_of_ne (Finset.sum_nonneg fun l _ ↦ hK.nonneg _) (Ne.symm hS0)
      rw [abs_div, abs_of_pos hSp, div_le_iff₀ hSp]
      calc |∑ k : Fin n, d_n (X k ω) * K (‖X k ω - χ‖ / (ci * h₀))|
          ≤ ∑ k : Fin n, |d_n (X k ω) * K (‖X k ω - χ‖ / (ci * h₀))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin n, M_d * K (‖X k ω - χ‖ / (ci * h₀)) := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, abs_of_nonneg (hK.nonneg _)]
            by_cases hxk : ‖X k ω - χ‖ ≤ ci * h₀
            · exact mul_le_mul_of_nonneg_right (hd_ball (X k ω) hxk) (hK.nonneg _)
            · simp [hK.1 _ fun hm ↦ hxk ((div_le_one hh_i).mp hm.2)]
        _ = M_d * S ω := by rw [← Finset.mul_sum]
  have hK_int : Integrable (fun ω' ↦ K (‖X₀ ω' - χ‖ / (ci * h₀))) P :=
    (integrable_kernel_moments_omega hX₀ hK χ hh_i).1
  have hdK_int : Integrable (fun ω' ↦ d_n (X₀ ω') * K (‖X₀ ω' - χ‖ / (ci * h₀))) P :=
    (hK_int.const_mul M_d).mono'
      ((hd_meas.comp hX₀).mul (hgX_m.comp hX₀)).aestronglyMeasurable (.of_forall fun ω' ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
        by_cases hx0 : ‖X₀ ω' - χ‖ ≤ ci * h₀
        · exact mul_le_mul_of_nonneg_right (hd_ball (X₀ ω') hx0) (hK.nonneg _)
        · simp [hK.1 _ fun hm ↦ hx0 ((div_le_one hh_i).mp hm.2)])
  have hβ_bdd : |β| ≤ M_d := by
    dsimp [β]
    rw [abs_div, abs_of_pos hμ_pos, div_le_iff₀ hμ_pos]
    calc |∫ ω', d_n (X₀ ω') * K (‖X₀ ω' - χ‖ / (ci * h₀)) ∂P|
        ≤ ∫ ω', |d_n (X₀ ω') * K (‖X₀ ω' - χ‖ / (ci * h₀))| ∂P := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun ω' ↦ d_n (X₀ ω') * K (‖X₀ ω' - χ‖ / (ci * h₀)))
      _ ≤ ∫ ω', M_d * K (‖X₀ ω' - χ‖ / (ci * h₀)) ∂P :=
          integral_mono hdK_int.norm (hK_int.const_mul M_d) fun ω' ↦ by
            dsimp only; rw [abs_mul, abs_of_nonneg (hK.nonneg _)]
            by_cases hx0 : ‖X₀ ω' - χ‖ ≤ ci * h₀
            · exact mul_le_mul_of_nonneg_right (hd_ball (X₀ ω') hx0) (hK.nonneg _)
            · simp [hK.1 _ fun hm ↦ hx0 ((div_le_one hh_i).mp hm.2)]
      _ = M_d * μ := integral_const_mul _ _
  have hr_bdd : ∀ ω, |r ω| ≤ 2 * M_d + |mχ| := fun ω ↦ by
    dsimp [r]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
    · have h1 := hA_bdd ω; linarith only [h1, hβ_bdd]
    · split_ifs <;> simp
  have hr_int : Integrable (fun ω ↦ r ω ^ 2) P :=
    Integrable.of_bound (hr_meas.pow_const 2).aestronglyMeasurable
      ((2 * M_d + |mχ|) ^ 2) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hr_bdd ω) 2)
  refine ⟨hr_int, ?_⟩
  let cB : ℝ := K 1 ^ 2 / (8 * (K 0 ^ 2 + K 0 * K 1 / 6))
  have hcB_pos : 0 < cB :=
    div_pos (sq_pos_of_pos hK.2.2.1) (by have := hK.pos_zero; have := hK.2.2.1; positivity)
  let Bset : Set Ω := {ω | S ω ≤ (n : ℝ) * μ / 2}
  have hBset_meas : MeasurableSet Bset := measurableSet_le hS_m measurable_const
  have hsplit_r : ∫ ω, r ω ^ 2 ∂P =
      (∫ ω, Bsetᶜ.indicator (fun ω' ↦ r ω' ^ 2) ω ∂P) +
        ∫ ω, Bset.indicator (fun ω' ↦ r ω' ^ 2) ω ∂P := by
    rw [← integral_add (hr_int.indicator hBset_meas.compl) (hr_int.indicator hBset_meas)]
    exact integral_congr_ae (.of_forall fun ω ↦ by by_cases hω : ω ∈ Bset <;> simp [hω])
  have hprob_B : P.real Bset ≤ Real.exp (-(cB * ((n : ℝ) * smallBallProb P X₀ χ h₀))) := by
    have hbern := prob_sum_kernel_le_half_mean_le (χ := χ) (fun l : Fin n ↦ hX_meas l)
      hX_fin_indep hX₀ (fun l : Fin n ↦ hX_id l) hK hh_i
    refine hbern.trans (Real.exp_le_exp.mpr ?_)
    dsimp only [cB]
    rw [neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLi_ge hn_pos.le) hcB_pos.le
  have hbad_r : ∫ ω, Bset.indicator (fun ω' ↦ r ω' ^ 2) ω ∂P ≤
      2 * (4 * M_d ^ 2 + M_m) * Real.exp (-(cB * ((n : ℝ) * smallBallProb P X₀ χ h₀))) := by
    let M_r2 : ℝ := 2 * (4 * M_d ^ 2 + M_m)
    have hpw_b : ∀ ω, Bset.indicator (fun ω' ↦ r ω' ^ 2) ω ≤ Bset.indicator (fun _ ↦ M_r2) ω :=
      fun ω ↦ by
        by_cases hω : ω ∈ Bset
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (hr_bdd ω) 2
          rw [sq_abs] at h1
          have h2 : (2 * M_d + |mχ|) ^ 2 ≤ 2 * (4 * M_d ^ 2 + mχ ^ 2) := by
            have hsqm : |mχ| ^ 2 = mχ ^ 2 := sq_abs _
            nlinarith only [sq_nonneg (2 * M_d - |mχ|), hsqm]
          dsimp only [M_r2]; linarith only [h1, h2, hmχ_sq]
        · simp [hω]
    calc ∫ ω, Bset.indicator (fun ω' ↦ r ω' ^ 2) ω ∂P
        ≤ ∫ ω, Bset.indicator (fun _ ↦ M_r2) ω ∂P :=
          integral_mono (hr_int.indicator hBset_meas)
            ((integrable_const M_r2).indicator hBset_meas) hpw_b
      _ = M_r2 * P.real Bset := by
          rw [integral_indicator hBset_meas, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ M_r2 * Real.exp (-(cB * ((n : ℝ) * smallBallProb P X₀ χ h₀))) :=
          mul_le_mul_of_nonneg_left hprob_B (by positivity)
  let u_fn : E → ℝ := fun x ↦ (d_n x - β) * K (‖x - χ‖ / (ci * h₀))
  have hu_meas : Measurable u_fn := (hd_meas.sub measurable_const).mul hgX_m
  have hu_bdd : ∀ x, |u_fn x| ≤ 2 * M_d * K (‖x - χ‖ / (ci * h₀)) := fun x ↦ by
    dsimp [u_fn]; rw [abs_mul, abs_of_nonneg (hK.nonneg _)]
    by_cases hx : ‖x - χ‖ ≤ ci * h₀
    · refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (hK.nonneg _)
      have hdx := hd_ball x hx; linarith only [hdx, hβ_bdd]
    · simp [hK.1 _ fun hm ↦ hx ((div_le_one hh_i).mp hm.2)]
  let U : Fin n → Ω → ℝ := fun k ω ↦ u_fn (X k ω)
  have hU_indep : iIndepFun U P := hX_fin_indep.comp (fun _ x ↦ u_fn x) (fun _ ↦ hu_meas)
  have hU_L2 : ∀ k : Fin n, MemLp (U k) 2 P := fun k ↦
    MemLp.of_bound (hu_meas.comp (hX_meas k)).aestronglyMeasurable (2 * M_d * K 0)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp [U]
        exact (hu_bdd _).trans (mul_le_mul_of_nonneg_left (hK.le_zero _) (by positivity)))
  have hU_mean : ∀ k : Fin n, ∫ ω, U k ω ∂P = 0 := fun k ↦ by
    have hid_u : ∫ ω, U k ω ∂P = ∫ ω', u_fn (X₀ ω') ∂P := ((hX_id k).comp hu_meas).integral_eq
    rw [hid_u]
    have hsub_u : (fun ω' ↦ u_fn (X₀ ω')) =
        fun ω' ↦ d_n (X₀ ω') * K (‖X₀ ω' - χ‖ / (ci * h₀)) -
          β * K (‖X₀ ω' - χ‖ / (ci * h₀)) := by ext ω'; dsimp [u_fn]; ring
    rw [hsub_u, integral_sub hdK_int (hK_int.const_mul β), integral_const_mul]
    dsimp [β, μ]; rw [div_mul_cancel₀ _ hμ_pos.ne', sub_self]
  have hU_sum_sq : ∫ ω, (∑ k : Fin n, U k ω) ^ 2 ∂P ≤
      (n : ℝ) * (4 * M_d ^ 2) * (K 0 ^ 2 * smallBallProb P X₀ χ (ci * h₀)) := by
    have hpair : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → ∫ ω, U k₁ ω * U k₂ ω ∂P = 0 := fun k₁ k₂ hne ↦ by
      rw [(hU_indep.indepFun hne).integral_fun_mul_eq_mul_integral
        (hU_L2 k₁).aestronglyMeasurable (hU_L2 k₂).aestronglyMeasurable, hU_mean k₁, zero_mul]
    have hexp : (fun ω ↦ (∑ k : Fin n, U k ω) ^ 2) =
        fun ω ↦ ∑ k₁ : Fin n, ∑ k₂ : Fin n, U k₁ ω * U k₂ ω := by
      ext ω; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hint_kk : ∀ k₁ k₂ : Fin n, Integrable (fun ω ↦ U k₁ ω * U k₂ ω) P :=
      fun k₁ k₂ ↦ (hU_L2 k₁).integrable_mul (hU_L2 k₂)
    rw [hexp, integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hint_kk k₁ k₂]
    have hdiag : ∑ k₁ : Fin n, ∫ ω, ∑ k₂ : Fin n, U k₁ ω * U k₂ ω ∂P =
        ∑ k : Fin n, ∫ ω, U k ω ^ 2 ∂P := Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_finsetSum _ fun k₂ _ ↦ hint_kk k k₂,
        Finset.sum_eq_single k (fun k₂ _ hne ↦ hpair k k₂ hne.symm) (by simp)]
      exact integral_congr_ae (.of_forall fun ω ↦ (sq (U k ω)).symm)
    rw [hdiag]
    have hk_le : ∀ k : Fin n, ∫ ω, U k ω ^ 2 ∂P ≤
        (4 * M_d ^ 2) * (K 0 ^ 2 * smallBallProb P X₀ χ (ci * h₀)) := fun k ↦ by
      have hid_u2 : ∫ ω, U k ω ^ 2 ∂P = ∫ ω', u_fn (X₀ ω') ^ 2 ∂P :=
        ((hX_id k).comp (hu_meas.pow_const 2)).integral_eq
      rw [hid_u2]
      have hK2_int : Integrable (fun ω' ↦ K (‖X₀ ω' - χ‖ / (ci * h₀)) ^ 2) P :=
        Integrable.of_bound ((hgX_m.pow_const 2).comp hX₀).aestronglyMeasurable (K 0 ^ 2)
          (.of_forall fun ω' ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (hK.nonneg _) (hK.le_zero _) 2)
      have hu2_int : Integrable (fun ω' ↦ u_fn (X₀ ω') ^ 2) P :=
        (hK2_int.const_mul (4 * M_d ^ 2)).mono'
          ((hu_meas.pow_const 2).comp hX₀).aestronglyMeasurable (.of_forall fun ω' ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (hu_bdd _) 2).trans_eq (by ring))
      calc ∫ ω', u_fn (X₀ ω') ^ 2 ∂P
          ≤ ∫ ω', (4 * M_d ^ 2) * K (‖X₀ ω' - χ‖ / (ci * h₀)) ^ 2 ∂P :=
            integral_mono hu2_int (hK2_int.const_mul _) fun ω' ↦ by
              dsimp only; rw [← sq_abs]
              exact (pow_le_pow_left₀ (abs_nonneg _) (hu_bdd _) 2).trans_eq (by ring)
        _ = (4 * M_d ^ 2) * ∫ ω', K (‖X₀ ω' - χ‖ / (ci * h₀)) ^ 2 ∂P := integral_const_mul _ _
        _ ≤ (4 * M_d ^ 2) * (K 0 ^ 2 * smallBallProb P X₀ χ (ci * h₀)) :=
            mul_le_mul_of_nonneg_left hμ_bds.2.2 (by positivity)
    exact (Finset.sum_le_sum fun k _ ↦ hk_le k).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])
  have hgood_r : ∫ ω, Bsetᶜ.indicator (fun ω' ↦ r ω' ^ 2) ω ∂P ≤
      (16 * (K 0 ^ 2 / K 1 ^ 2) * M_d ^ 2) / ((n : ℝ) * smallBallProb P X₀ χ h₀) := by
    have hpw_g : ∀ ω, Bsetᶜ.indicator (fun ω' ↦ r ω' ^ 2) ω ≤
        (4 / ((n : ℝ) * μ) ^ 2) * (∑ k : Fin n, U k ω) ^ 2 := fun ω ↦ by
      by_cases hω : ω ∈ Bsetᶜ
      · rw [Set.indicator_of_mem hω]
        have hS_gt : (n : ℝ) * μ / 2 < S ω := lt_of_not_ge hω
        have hS_pos : 0 < S ω := (div_pos (mul_pos hn_pos hμ_pos) zero_lt_two).trans hS_gt
        have hS_ne : S ω ≠ 0 := hS_pos.ne'
        have hr_eq : r ω = (∑ k : Fin n, U k ω) / S ω := by
          dsimp [r, A, U, u_fn]
          simp only [hS_ne, ↓reduceIte, sub_zero]
          have hnum : (∑ k : Fin n, (d_n (X k ω) - β) * K (‖X k ω - χ‖ / (ci * h₀))) =
              (∑ k : Fin n, d_n (X k ω) * K (‖X k ω - χ‖ / (ci * h₀))) - β * S ω := by
            dsimp [S]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hnum, sub_div, mul_div_cancel_right₀ _ hS_ne]
        rw [hr_eq, div_pow]
        have hden_ge : (((n : ℝ) * μ) ^ 2) / 4 ≤ S ω ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hS_gt.le 2
          have h2 : ((n : ℝ) * μ / 2) ^ 2 = (((n : ℝ) * μ) ^ 2) / 4 := by ring
          linarith only [h1, h2]
        calc (∑ k : Fin n, U k ω) ^ 2 / S ω ^ 2
            ≤ (∑ k : Fin n, U k ω) ^ 2 / ((((n : ℝ) * μ) ^ 2) / 4) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_ge
          _ = (4 / ((n : ℝ) * μ) ^ 2) * (∑ k : Fin n, U k ω) ^ 2 := by ring
      · rw [Set.indicator_of_notMem hω]; positivity
    have hU_sum_L2 : MemLp (fun ω ↦ ∑ k : Fin n, U k ω) 2 P :=
      memLp_finsetSum Finset.univ fun k _ ↦ hU_L2 k
    calc ∫ ω, Bsetᶜ.indicator (fun ω' ↦ r ω' ^ 2) ω ∂P
        ≤ ∫ ω, (4 / ((n : ℝ) * μ) ^ 2) * (∑ k : Fin n, U k ω) ^ 2 ∂P :=
          integral_mono (hr_int.indicator hBset_meas.compl)
            (hU_sum_L2.integrable_sq.const_mul _) hpw_g
      _ = (4 / ((n : ℝ) * μ) ^ 2) * ∫ ω, (∑ k : Fin n, U k ω) ^ 2 ∂P := integral_const_mul _ _
      _ ≤ (4 / ((n : ℝ) * (K 1 * smallBallProb P X₀ χ (ci * h₀))) ^ 2) *
            ((n : ℝ) * (4 * M_d ^ 2) * (K 0 ^ 2 * smallBallProb P X₀ χ (ci * h₀))) := by
          have hden_pos : 0 < (n : ℝ) * (K 1 * smallBallProb P X₀ χ (ci * h₀)) :=
            mul_pos hn_pos (mul_pos hK.2.2.1 hLi)
          refine mul_le_mul ?_ hU_sum_sq (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
          refine div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hden_pos) ?_
          exact pow_le_pow_left₀ hden_pos.le (mul_le_mul_of_nonneg_left hμ_bds.1 hn_pos.le) 2
      _ = (16 * (K 0 ^ 2 / K 1 ^ 2) * M_d ^ 2) / ((n : ℝ) * smallBallProb P X₀ χ (ci * h₀)) := by
          have hK1_ne : K 1 ≠ 0 := hK.2.2.1.ne'
          have hLi_ne : smallBallProb P X₀ χ (ci * h₀) ≠ 0 := hLi.ne'
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp; ring
      _ ≤ (16 * (K 0 ^ 2 / K 1 ^ 2) * M_d ^ 2) / ((n : ℝ) * smallBallProb P X₀ χ h₀) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hLi_ge hn_pos.le)
  rw [hsplit_r]; exact add_le_add hgood_r hbad_r

/-- Convergence to $0$ of the normalized variance of the conditional-mean term
$(n L_\chi(h_0(n)) / D_n(\chi)) \mathrm{Var}(\sum_{k=1}^n G_{n,k} m_n(X_k))$. -/
private lemma condMean_var_tendsto_zero {B : ℕ} (hB : 0 < B) {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {C g : Fin B → ℝ}
    (hC : ∀ i, 1 ≤ C i) (hg_sum : ∑ i : Fin B, g i = 1)
    {Φ : ℕ → ℝ → ℝ} {mΦ : E → ℝ} {R D : ℕ → E → ℝ}
    (hcv : ∀ n, IsCondVarVersion P X₀ (fun ω ↦ Φ n (Y₀ ω)) (fun x ↦ mΦ x + R n x) (D n))
    {χ : E} {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀)
    (hmΦ_cont : ContinuousAt mΦ χ)
    (hD_lower : ∃ cD > 0, ∀ᶠ n in atTop, cD ≤ D n χ)
    (hR_var : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, ‖x - χ‖ ≤ δ → (R n x - R n χ) ^ 2 ≤ ε * D n χ)
    (hR_chi : (fun n ↦ R n χ ^ 2 / D n χ) =O[atTop] (fun _ ↦ (1 : ℝ))) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) *
        Var[fun ω ↦ ∑ k : Fin n,
          biasReducedKernelWeight K C g (h₀ n) n X χ k ω * (mΦ (X k ω) + R n (X k ω)); P])
      atTop (𝓝 0) := by
  have hC_pos : ∀ i, 0 < C i := fun i ↦ zero_lt_one.trans_le (hC i)
  let Cmax : ℝ := Finset.univ.sup' ⟨⟨0, hB⟩, Finset.mem_univ _⟩ C
  have hCmax : ∀ i, C i ≤ Cmax := fun i ↦ Finset.le_sup' C (Finset.mem_univ i)
  have hCmax_pos : 0 < Cmax := (hC_pos ⟨0, hB⟩).trans_le (hCmax ⟨0, hB⟩)
  obtain ⟨cD, hcD_pos, hD_ev⟩ := hD_lower
  obtain ⟨CR, hCR_ev⟩ := hR_chi.bound
  let cB : ℝ := K 1 ^ 2 / (8 * (K 0 ^ 2 + K 0 * K 1 / 6))
  have hcB_pos : 0 < cB :=
    div_pos (sq_pos_of_pos hK.2.2.1) (by have := hK.pos_zero; have := hK.2.2.1; positivity)
  obtain ⟨_, hexp1, _⟩ := tendsto_poly_mul_exp_neg_atTop hcB_pos hb.2.2.2
  have hX_id : ∀ k, IdentDistrib (X k) X₀ P P := fun k ↦ (hid k).comp measurable_fst
  let Mg_sq : ℝ := ∑ i : Fin B, g i ^ 2
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K_rat : ℝ := 32 * (B : ℝ) * Mg_sq * (K 0 ^ 2 / K 1 ^ 2) + 1
  have hK_rat_pos : 0 < K_rat := by dsimp [K_rat]; positivity
  let η : ℝ := ε / (2 * K_rat)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hm_loc⟩ := Metric.continuousAt_iff.mp hmΦ_cont
    (Real.sqrt (cD * (η / 2))) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨δ₂, hδ₂_pos, hR_loc⟩ := hR_var (η / 2) (half_pos hη_pos)
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  let C_exp : ℝ := 2 * (B : ℝ) * Mg_sq * (8 * η + 2 * (mΦ χ ^ 2 / cD + |CR|))
  have hexp_lim : Tendsto (fun n : ℕ ↦
      C_exp * (((n : ℝ) * smallBallProb P X₀ χ (h₀ n)) *
        Real.exp (-(cB * ((n : ℝ) * smallBallProb P X₀ χ (h₀ n)))))) atTop (𝓝 0) := by
    simpa using hexp1.const_mul C_exp
  filter_upwards [hb.eventually_smallBallProb_pos, hD_ev, hCR_ev, hR_loc,
    (tendsto_order.mp hexp_lim).2 (ε / 2) (half_pos hε),
    eventually_atTop.mpr (Metric.tendsto_atTop.mp hb.2.1 (δ / (2 * Cmax)) (by positivity))]
    with n ⟨hn1, hL⟩ hDn_pos hCR_n hRn_loc hexp_lt hh_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < D n χ := hcD_pos.trans_le hDn_pos
  have hh₀ : 0 < h₀ n := hb.1 n
  have hCh_lt : Cmax * h₀ n < δ := by
    have hd : dist (h₀ n) 0 < δ / (2 * Cmax) := hh_lt
    rw [Real.dist_eq, sub_zero, abs_of_pos hh₀, div_mul_eq_div_div, lt_div_iff₀' hCmax_pos] at hd
    exact hd.trans (half_lt_self hδ_pos)
  let m_n : E → ℝ := fun x ↦ mΦ x + R n x
  let d_n : E → ℝ := fun x ↦ m_n x - m_n χ
  have hd_meas : Measurable d_n := (hcv n).1.2.1.sub measurable_const
  let M_d : ℝ := Real.sqrt (2 * η * D n χ)
  have hM_d_nn : 0 ≤ M_d := Real.sqrt_nonneg _
  have hM_d_sq : M_d ^ 2 = 2 * η * D n χ := Real.sq_sqrt (by positivity)
  have hd_ball : ∀ x : E, ‖x - χ‖ ≤ Cmax * h₀ n → |d_n x| ≤ M_d := fun x hx ↦ by
    have hdist1 : dist x χ < δ₁ := by
      rw [dist_eq_norm]; exact (hx.trans_lt hCh_lt).trans_le (min_le_left _ _)
    have hm1 : |mΦ x - mΦ χ| < Real.sqrt (cD * (η / 2)) := by
      simpa [Real.dist_eq] using hm_loc hdist1
    have hm1_sq : (mΦ x - mΦ χ) ^ 2 ≤ (η / 2) * D n χ := by
      have hsq : (mΦ x - mΦ χ) ^ 2 ≤ cD * (η / 2) := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hm1.le 2).trans_eq (Real.sq_sqrt (by positivity))
      exact hsq.trans (by rw [mul_comm cD]; exact mul_le_mul_of_nonneg_left hDn_pos (by positivity))
    have hR1_sq : (R n x - R n χ) ^ 2 ≤ (η / 2) * D n χ :=
      hRn_loc x ((hx.trans hCh_lt.le).trans (min_le_right _ _))
    have hdeq : d_n x = (mΦ x - mΦ χ) + (R n x - R n χ) := by dsimp [d_n, m_n]; ring
    have hd_sq : d_n x ^ 2 ≤ 2 * η * D n χ := by
      rw [hdeq]; nlinarith only [hm1_sq, hR1_sq, sq_nonneg ((mΦ x - mΦ χ) - (R n x - R n χ))]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hd_sq
  let M_m : ℝ := 2 * (mΦ χ ^ 2 / cD + |CR|) * D n χ
  have hM_m_nn : 0 ≤ M_m := by positivity
  have hmχ_sq : m_n χ ^ 2 ≤ M_m := by
    have hRχ : R n χ ^ 2 ≤ |CR| * D n χ := by
      rw [Real.norm_eq_abs, norm_one, mul_one,
        abs_of_nonneg (div_nonneg (sq_nonneg _) hD_pos.le), div_le_iff₀ hD_pos] at hCR_n
      exact hCR_n.trans (mul_le_mul_of_nonneg_right (le_abs_self CR) hD_pos.le)
    have hmχ : mΦ χ ^ 2 ≤ (mΦ χ ^ 2 / cD) * D n χ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcD_pos]
      exact mul_le_mul_of_nonneg_left hDn_pos (sq_nonneg _)
    dsimp [m_n, M_m]; nlinarith only [hmχ, hRχ, sq_nonneg (mΦ χ - R n χ)]
  let μ_i : Fin B → ℝ := fun i ↦ ∫ ω', K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P
  let ν_i : Fin B → ℝ := fun i ↦ ∫ ω', d_n (X₀ ω') * K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P
  let β_i : Fin B → ℝ := fun i ↦ ν_i i / μ_i i
  let c_n : ℝ := m_n χ + ∑ i : Fin B, g i * β_i i
  let A_fn : Ω → ℝ := fun ω ↦
    ∑ k : Fin n, biasReducedKernelWeight K C g (h₀ n) n X χ k ω * m_n (X k ω)
  have hm0_L2 : MemLp (m_n ∘ X₀) 2 P := ((hcv n).2.1.condExp one_le_two).ae_eq (hcv n).1.2.2
  have hA_L2 : MemLp A_fn 2 P := by
    refine memLp_finsetSum Finset.univ fun k _ ↦ ?_
    have hmk : MemLp (fun ω ↦ m_n (X k ω)) 2 P :=
      ((hid k).comp ((hcv n).1.2.1.comp measurable_fst)).symm.memLp_snd hm0_L2
    have hw_m := measurable_biasReducedKernelWeight hK.measurable C g (h₀ n) n hX_meas χ k
    exact hmk.of_le_mul (hw_m.aestronglyMeasurable.mul hmk.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (abs_biasReducedKernelWeight_le hK.nonneg C g (h₀ n) n X χ k ω) (abs_nonneg _))
  have hvar_le : Var[A_fn; P] ≤ ∫ ω, (A_fn ω - c_n) ^ 2 ∂P :=
    variance_le_integral_sub_sq hA_L2 c_n
  let S_i : Fin B → Ω → ℝ := fun i ω ↦ ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀ n))
  let A_i : Fin B → Ω → ℝ := fun i ω ↦
    if S_i i ω = 0 then 0
    else (∑ k : Fin n, d_n (X k ω) * K (‖X k ω - χ‖ / (C i * h₀ n))) / S_i i ω
  let r_i : Fin B → Ω → ℝ := fun i ω ↦
    (A_i i ω - β_i i) - (if S_i i ω = 0 then m_n χ else 0)
  have hA_decomp : ∀ ω, A_fn ω - c_n = ∑ i : Fin B, g i * r_i i ω := fun ω ↦ by
    have h1 : A_fn ω = ∑ i : Fin B, g i *
        (A_i i ω + if S_i i ω = 0 then 0 else m_n χ) := by
      dsimp only [A_fn]
      simp_rw [biasReducedKernelWeight_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [A_i, S_i, d_n]
      by_cases h0 : ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀ n)) = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        simp_rw [mul_assoc, div_mul_eq_mul_div]
        rw [← Finset.mul_sum, ← Finset.sum_div]
        congr 1
        have hnum : (∑ x : Fin n, K (‖X x ω - χ‖ / (C i * h₀ n)) * m_n (X x ω)) =
            (∑ k : Fin n, (m_n (X k ω) - m_n χ) * K (‖X k ω - χ‖ / (C i * h₀ n))) +
              m_n χ * ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀ n)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hnum, add_div, mul_div_cancel_right₀ _ h0]
    have hc : c_n = ∑ i : Fin B, g i * (m_n χ + β_i i) := by
      dsimp [c_n]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hg_sum, one_mul]
    rw [h1, hc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [r_i]; split_ifs <;> ring
  have hX_fin_indep : iIndepFun (fun l : Fin n ↦ X l) P :=
    (hindep.precomp Fin.val_injective).comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
  have hbranch : ∀ i : Fin B, Integrable (fun ω ↦ r_i i ω ^ 2) P ∧
      ∫ ω, r_i i ω ^ 2 ∂P ≤
        (32 * (K 0 ^ 2 / K 1 ^ 2) * η * D n χ) / ((n : ℝ) * smallBallProb P X₀ χ (h₀ n)) +
          (2 * (8 * η + 2 * (mΦ χ ^ 2 / cD + |CR|)) * D n χ) *
            Real.exp (-(cB * ((n : ℝ) * smallBallProb P X₀ χ (h₀ n)))) := fun i ↦ by
    obtain ⟨hint, hbd⟩ := condMean_single_branch_r_sq_le hn_pos hX_meas hX_fin_indep hX₀ hX_id
      hK hh₀ (hC i) hL hd_meas hM_d_nn
      (fun x hx ↦ hd_ball x (hx.trans (mul_le_mul_of_nonneg_right (hCmax i) hh₀.le)))
      hM_m_nn hmχ_sq
    refine ⟨hint, hbd.trans_eq ?_⟩
    rw [hM_d_sq]; dsimp only [M_m, cB]; ring
  have hr_int : ∀ i : Fin B, Integrable (fun ω ↦ r_i i ω ^ 2) P := fun i ↦ (hbranch i).1
  have hri_bound : ∀ i : Fin B, ∫ ω, r_i i ω ^ 2 ∂P ≤
      (32 * (K 0 ^ 2 / K 1 ^ 2) * η * D n χ) / ((n : ℝ) * smallBallProb P X₀ χ (h₀ n)) +
        (2 * (8 * η + 2 * (mΦ χ ^ 2 / cD + |CR|)) * D n χ) *
          Real.exp (-(cB * ((n : ℝ) * smallBallProb P X₀ χ (h₀ n)))) := fun i ↦ (hbranch i).2
  have htot_int : ∫ ω, (A_fn ω - c_n) ^ 2 ∂P ≤
      (B : ℝ) * ∑ i : Fin B, g i ^ 2 * ∫ ω, r_i i ω ^ 2 ∂P := by
    simp_rw [hA_decomp]
    have hsum_int : Integrable (fun ω ↦ (∑ i : Fin B, g i * r_i i ω) ^ 2) P :=
      (hA_L2.sub (memLp_const c_n)).integrable_sq.congr
        (.of_forall fun ω ↦ by dsimp only [Pi.sub_apply]; rw [hA_decomp ω])
    calc ∫ ω, (∑ i : Fin B, g i * r_i i ω) ^ 2 ∂P
        ≤ ∫ ω, ((B : ℝ) * ∑ i : Fin B, g i ^ 2 * r_i i ω ^ 2) ∂P :=
          integral_mono hsum_int
            ((integrable_finsetSum Finset.univ fun i _ ↦ (hr_int i).const_mul (g i ^ 2))
              |>.const_mul (B : ℝ))
            fun ω ↦ (sum_sq_fin_le _).trans_eq (by simp_rw [mul_pow])
      _ = (B : ℝ) * ∑ i : Fin B, g i ^ 2 * ∫ ω, r_i i ω ^ 2 ∂P := by
          rw [integral_const_mul,
            integral_finsetSum Finset.univ fun i _ ↦ (hr_int i).const_mul (g i ^ 2)]
          exact congrArg ((B : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (by positivity) (variance_nonneg _ P))]
  have hsum_ri_le : (B : ℝ) * ∑ i : Fin B, g i ^ 2 * ∫ ω, r_i i ω ^ 2 ∂P ≤
      (B : ℝ) * Mg_sq *
        ((32 * (K 0 ^ 2 / K 1 ^ 2) * η * D n χ) / ((n : ℝ) * smallBallProb P X₀ χ (h₀ n)) +
          (2 * (8 * η + 2 * (mΦ χ ^ 2 / cD + |CR|)) * D n χ) *
            Real.exp (-(cB * ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))))) := by
    dsimp [Mg_sq]
    rw [mul_assoc (B : ℝ), Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hri_bound i) (sq_nonneg _))
      (Nat.cast_nonneg B)
  have hscaled_le : ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) * Var[A_fn; P] ≤
      (32 * (B : ℝ) * Mg_sq * (K 0 ^ 2 / K 1 ^ 2)) * η +
        C_exp * (((n : ℝ) * smallBallProb P X₀ χ (h₀ n)) *
          Real.exp (-(cB * ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))))) := by
    calc ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) * Var[A_fn; P]
        ≤ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) *
            ((B : ℝ) * Mg_sq *
              ((32 * (K 0 ^ 2 / K 1 ^ 2) * η * D n χ) / ((n : ℝ) * smallBallProb P X₀ χ (h₀ n)) +
                (2 * (8 * η + 2 * (mΦ χ ^ 2 / cD + |CR|)) * D n χ) *
                   Real.exp (-(cB * ((n : ℝ) * smallBallProb P X₀ χ (h₀ n)))))) :=
          mul_le_mul_of_nonneg_left (hvar_le.trans (htot_int.trans hsum_ri_le)) (by positivity)
      _ = (32 * (B : ℝ) * Mg_sq * (K 0 ^ 2 / K 1 ^ 2)) * η +
            C_exp * (((n : ℝ) * smallBallProb P X₀ χ (h₀ n)) *
              Real.exp (-(cB * ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))))) := by
          dsimp only [C_exp]
          have hD_ne : D n χ ≠ 0 := hD_pos.ne'
          have hL_ne : smallBallProb P X₀ χ (h₀ n) ≠ 0 := hL.ne'
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp
  have hterm1_lt : (32 * (B : ℝ) * Mg_sq * (K 0 ^ 2 / K 1 ^ 2)) * η < ε / 2 := by
    have hlt_K : 32 * (B : ℝ) * Mg_sq * (K 0 ^ 2 / K 1 ^ 2) < K_rat := by
      dsimp only [K_rat]; linarith
    calc (32 * (B : ℝ) * Mg_sq * (K 0 ^ 2 / K 1 ^ 2)) * η
        < K_rat * η := mul_lt_mul_of_pos_right hlt_K hη_pos
      _ = ε / 2 := by have := hK_rat_pos.ne'; dsimp only [η]; field_simp
  linarith only [hscaled_le, hterm1_lt, hexp_lt]

end Helpers

/-! ### 2. General Asymptotic Variance Theorem (`\label{TheoVar}`) -/

section MainVariance

/-- **Asymptotic Variance of Bias-Reduced Functional Kernel Estimators**
(`\label{TheoVar}`, compiled Theorem 3.8 / Appendix Theorem 3.7):
For any constant weight vector $g \in \mathbb{R}^B$ with $\sum_{i=1}^B g_i = 1$ (covering both
$g_{\cdot, 1}$ and $g_{\cdot, 2}$), under assumptions $A_0$--$A_4$, $A_6$, and $A_7$,
$$\mathrm{Var}\!\left(\sum_{i=1}^B g_i \widehat{m}_{\Phi_n, C_i h_0(n)}(\chi)\right) =
  \frac{D_{\Phi, n}(\chi)}{n L_\chi(h_0(n))} \Gamma +
  o\!\left(\frac{D_{\Phi, n}(\chi)}{n L_\chi(h_0(n))}\right),$$
where $\Gamma = \mathrm{asymNormVarFactor}\ K\,\tau_0\,C\,g$ incorporates the corrected
cross-bandwidth small-ball kernel moment $M_{2, i_1, i_2, \chi}^{\mathrm{corr}}$. -/
theorem variance_biasReducedEst {B : ℕ} {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {C g : Fin B → ℝ}
    (hC : ∀ i, 1 ≤ C i) (hg_sum : ∑ i : Fin B, g i = 1)
    {Φ : ℕ → ℝ → ℝ} (hΦ_meas : ∀ n, Measurable (Φ n))
    {mΦ : E → ℝ} {R D : ℕ → E → ℝ}
    (hcv : ∀ n, IsCondVarVersion P X₀ (fun ω ↦ Φ n (Y₀ ω)) (fun x ↦ mΦ x + R n x) (D n))
    {χ : E} {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    (hmΦ_cont : ContinuousAt mΦ χ)
    (hD_lower : ∃ cD > 0, ∀ᶠ n in atTop, cD ≤ D n χ)
    (hD_cont : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, ‖x - χ‖ ≤ δ → |D n x - D n χ| ≤ ε * D n χ)
    (hR_var : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, ‖x - χ‖ ≤ δ → (R n x - R n χ) ^ 2 ≤ ε * D n χ)
    (hR_chi : (fun n ↦ R n χ ^ 2 / D n χ) =O[atTop] (fun _ ↦ (1 : ℝ))) :
    ∃ r_var : ℕ → ℝ,
      (∀ n, Var[fun ω ↦ ∑ i : Fin B,
          g i * functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω; P] =
        (D n χ / ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))) *
          asymNormVarFactor K τ₀ C g + r_var n) ∧
      r_var =o[atTop] (fun n : ℕ ↦ D n χ / ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))) := by
  have hB : 0 < B := Nat.pos_of_ne_zero (by rintro rfl; simp at hg_sum)
  let V : ℕ → ℝ := fun n ↦
    Var[fun ω ↦ ∑ i : Fin B, g i * functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω; P]
  let scale : ℕ → ℝ := fun n ↦ D n χ / ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))
  let r_var : ℕ → ℝ := fun n ↦ V n - scale n * asymNormVarFactor K τ₀ C g
  refine ⟨r_var, fun n ↦ by dsimp only [r_var, V, scale]; ring, ?_⟩
  have ht1 := condMean_var_tendsto_zero hB hX_meas hindep hX₀ hid hK hC hg_sum hcv hb
    hmΦ_cont hD_lower hR_var hR_chi
  have ht2 := condVar_term_tendsto (g := g) hB hX_meas hY_meas hindep hX₀ hid hK hC
    (fun n ↦ (hcv n).2.2.2.1) hb hτ hD_lower hD_cont
  have htot : Tendsto (fun n : ℕ ↦ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) * V n)
      atTop (𝓝 (asymNormVarFactor K τ₀ C g)) := by
    have hsum := ht1.add ht2
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hb.eventually_smallBallProb_pos] with n ⟨hn1, _⟩
    simp only [hn1, ↓reduceDIte]
    rw [← mul_add]
    congr 1
    dsimp only [V]
    simp_rw [sum_g_mul_functionalKernelEst_eq_sum_weight]
    exact (variance_sum_weight_mul_eq hX_meas hY_meas hindep hX₀ hY₀ hid hK (hΦ_meas n)
      (hcv n) C g (h₀ n) χ hn1).symm
  obtain ⟨cD, hcD_pos, hD_ev⟩ := hD_lower
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hdiff : Tendsto (fun n : ℕ ↦
        ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) * V n -
          asymNormVarFactor K τ₀ C g) atTop (𝓝 0) := by
      simpa using htot.sub_const (asymNormVarFactor K τ₀ C g)
    refine hdiff.congr' ?_
    filter_upwards [hb.eventually_smallBallProb_pos, hD_ev] with n ⟨hn1, hL⟩ hDn_pos
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hD_pos : 0 < D n χ := hcD_pos.trans_le hDn_pos
    dsimp only [r_var, scale]
    have hsc_ne : D n χ / ((n : ℝ) * smallBallProb P X₀ χ (h₀ n)) ≠ 0 :=
      (div_pos hD_pos (mul_pos hn_pos hL)).ne'
    rw [sub_div, mul_div_cancel_left₀ _ hsc_ne, div_eq_mul_inv (V n), inv_div, mul_comm (V n)]
  · filter_upwards [hb.eventually_smallBallProb_pos, hD_ev] with n ⟨hn1, hL⟩ hDn_pos hsc0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hD_pos : 0 < D n χ := hcD_pos.trans_le hDn_pos
    exact absurd hsc0 (div_pos hD_pos (mul_pos hn_pos hL)).ne'

/-- Instantiation of Theorem `\label{TheoVar}` ($j = 1$) for the one-parameter OLS bias-reduced
functional estimator `biasReducedFunctionalEst K C (oneParamWeight C) (h₀ n) (Φ n) n X Y χ`. -/
theorem variance_biasReducedFunctionalEst {B : ℕ} (hB : 2 ≤ B) {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {C : Fin B → ℝ}
    (hC_mono : StrictMono C) (hC0 : 1 ≤ C ⟨0, by omega⟩)
    {Φ : ℕ → ℝ → ℝ} (hΦ_meas : ∀ n, Measurable (Φ n))
    {mΦ : E → ℝ} {R D : ℕ → E → ℝ}
    (hcv : ∀ n, IsCondVarVersion P X₀ (fun ω ↦ Φ n (Y₀ ω)) (fun x ↦ mΦ x + R n x) (D n))
    {χ : E} {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    (hmΦ_cont : ContinuousAt mΦ χ)
    (hD_lower : ∃ cD > 0, ∀ᶠ n in atTop, cD ≤ D n χ)
    (hD_cont : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, ‖x - χ‖ ≤ δ → |D n x - D n χ| ≤ ε * D n χ)
    (hR_var : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, ‖x - χ‖ ≤ δ → (R n x - R n χ) ^ 2 ≤ ε * D n χ)
    (hR_chi : (fun n ↦ R n χ ^ 2 / D n χ) =O[atTop] (fun _ ↦ (1 : ℝ))) :
    ∃ r_var : ℕ → ℝ,
      (∀ n, Var[fun ω ↦ biasReducedFunctionalEst K C (oneParamWeight C) (h₀ n)
          (Φ n) n X Y χ ω; P] =
        (D n χ / ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))) *
          asymNormVarFactor K τ₀ C (oneParamWeight C) + r_var n) ∧
      r_var =o[atTop] (fun n : ℕ ↦ D n χ / ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))) := by
  have hC : ∀ i : Fin B, 1 ≤ C i := fun i ↦
    hC0.trans (hC_mono.monotone (show (⟨0, by omega⟩ : Fin B) ≤ i from
      Fin.mk_le_mk.mpr (Nat.zero_le i.1)))
  have hC_ne : ∃ i j : Fin B, C i ≠ C j :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, (hC_mono (by simp : (⟨0, by omega⟩ : Fin B) < ⟨1, by omega⟩)).ne⟩
  simpa only [biasReducedFunctionalEst_apply] using
    variance_biasReducedEst hX_meas hY_meas hindep hX₀ hY₀ hid hK hC
      (sum_oneParamWeight_eq_one hC_ne) hΦ_meas hcv hb hτ hmΦ_cont hD_lower hD_cont hR_var hR_chi

/-- Instantiation of Theorem `\label{TheoVar}` ($j = 2$) for the two-parameter OLS weights
`twoParamWeight C C'`. -/
theorem variance_biasReducedTwoParamWeightEst {B : ℕ} {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {C C' : Fin B → ℝ}
    (hC : ∀ i, 1 ≤ C i)
    (hUnit : IsUnit ((twoParamSqDesignMatrix C C')ᵀ * twoParamSqDesignMatrix C C'))
    {Φ : ℕ → ℝ → ℝ} (hΦ_meas : ∀ n, Measurable (Φ n))
    {mΦ : E → ℝ} {R D : ℕ → E → ℝ}
    (hcv : ∀ n, IsCondVarVersion P X₀ (fun ω ↦ Φ n (Y₀ ω)) (fun x ↦ mΦ x + R n x) (D n))
    {χ : E} {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    (hmΦ_cont : ContinuousAt mΦ χ)
    (hD_lower : ∃ cD > 0, ∀ᶠ n in atTop, cD ≤ D n χ)
    (hD_cont : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, ‖x - χ‖ ≤ δ → |D n x - D n χ| ≤ ε * D n χ)
    (hR_var : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, ‖x - χ‖ ≤ δ → (R n x - R n χ) ^ 2 ≤ ε * D n χ)
    (hR_chi : (fun n ↦ R n χ ^ 2 / D n χ) =O[atTop] (fun _ ↦ (1 : ℝ))) :
    ∃ r_var : ℕ → ℝ,
      (∀ n, Var[fun ω ↦ biasReducedFunctionalEst K C (twoParamWeight C C') (h₀ n)
          (Φ n) n X Y χ ω; P] =
        (D n χ / ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))) *
          asymNormVarFactor K τ₀ C (twoParamWeight C C') + r_var n) ∧
      r_var =o[atTop] (fun n : ℕ ↦ D n χ / ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))) := by
  simpa only [biasReducedFunctionalEst_apply] using
    variance_biasReducedEst hX_meas hY_meas hindep hX₀ hY₀ hid hK hC
      (sum_twoParamWeight_eq_one hUnit) hΦ_meas hcv hb hτ hmΦ_cont hD_lower hD_cont hR_var hR_chi

/-- Specialization of Theorem `\label{TheoVar}` to functional regression $\widehat{r}_B(\chi)$
with conditional variance $D_{\mathrm{reg}}(\chi) = \sigma_\varepsilon^2(\chi)$ (line 469). -/
theorem variance_biasReducedRegEst {B : ℕ} {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {C g : Fin B → ℝ}
    (hC : ∀ i, 1 ≤ C i) (hg_sum : ∑ i : Fin B, g i = 1)
    {r σsq : E → ℝ} (hcv : IsCondVarVersion P X₀ Y₀ r σsq)
    {χ : E} {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    (hr_cont : ContinuousAt r χ) (hσ_pos : 0 < σsq χ) (hσ_cont : ContinuousAt σsq χ) :
    ∃ r_var : ℕ → ℝ,
      (∀ n, Var[fun ω ↦ biasReducedRegEst K C g (h₀ n) n X Y χ ω; P] =
        (σsq χ / ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))) *
          asymNormVarFactor K τ₀ C g + r_var n) ∧
      r_var =o[atTop] (fun n : ℕ ↦ σsq χ / ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))) := by
  have hD_cont : ∀ ε > 0, ∃ δ > 0, ∀ᶠ _ : ℕ in atTop,
      ∀ x, ‖x - χ‖ ≤ δ → |σsq x - σsq χ| ≤ ε * σsq χ := fun ε hε ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hσ_cont (ε * σsq χ) (mul_pos hε hσ_pos)
    refine ⟨δ / 2, half_pos hδ, .of_forall fun _ x hx ↦ ?_⟩
    simpa [Real.dist_eq] using
      (hball (by rw [dist_eq_norm]; exact hx.trans_lt (half_lt_self hδ))).le
  simpa only [biasReducedRegEst_apply, biasReducedFunctionalEst_apply] using
    variance_biasReducedEst (Φ := fun _ ↦ id) (mΦ := r) (R := fun _ _ ↦ 0) (D := fun _ ↦ σsq)
      hX_meas hY_meas hindep hX₀ hY₀ hid hK hC hg_sum (fun _ ↦ measurable_id)
      (fun _ ↦ by simpa using hcv) hb hτ hr_cont ⟨σsq χ, hσ_pos, .of_forall fun _ ↦ le_rfl⟩
      hD_cont (fun _ hε ↦ ⟨1, zero_lt_one, .of_forall fun _ _ _ ↦ by
        simp only [sub_self, zero_pow two_ne_zero]; positivity⟩)
      ((Asymptotics.isBigO_zero _ _).congr' (.of_forall fun _ ↦ by simp) EventuallyEq.rfl)

/-- Specialization of Theorem `\label{TheoVar}` to conditional CDF estimation
$\widehat{F}_{Y, B}^{\mathcal{X}}(\chi, y)$ with conditional variance
$F_Y^{\mathcal{X}}(\chi, y) (1 - F_Y^{\mathcal{X}}(\chi, y))$ (line 469). -/
theorem variance_biasReducedCdfEst {B : ℕ} {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {C g : Fin B → ℝ}
    (hC : ∀ i, 1 ≤ C i) (hg_sum : ∑ i : Fin B, g i = 1)
    {y : ℝ} {F : E → ℝ}
    (hcv : IsCondVarVersion P X₀ ((Set.Iic y).indicator 1 ∘ Y₀) F (fun x ↦ F x * (1 - F x)))
    {χ : E} {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    (hF_cont : ContinuousAt F χ) (hF_var_pos : 0 < F χ * (1 - F χ)) :
    ∃ r_var : ℕ → ℝ,
      (∀ n, Var[fun ω ↦ biasReducedCdfEst K C g (h₀ n) n X Y χ y ω; P] =
        ((F χ * (1 - F χ)) / ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))) *
          asymNormVarFactor K τ₀ C g + r_var n) ∧
      r_var =o[atTop]
        (fun n : ℕ ↦ (F χ * (1 - F χ)) / ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))) := by
  let D₀ : E → ℝ := fun x ↦ F x * (1 - F x)
  have hD₀_cont : ContinuousAt D₀ χ := hF_cont.mul (continuousAt_const.sub hF_cont)
  have hD_cont : ∀ ε > 0, ∃ δ > 0, ∀ᶠ _ : ℕ in atTop,
      ∀ x, ‖x - χ‖ ≤ δ → |D₀ x - D₀ χ| ≤ ε * D₀ χ := fun ε hε ↦ by
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.mp hD₀_cont (ε * D₀ χ) (mul_pos hε hF_var_pos)
    refine ⟨δ / 2, half_pos hδ, .of_forall fun _ x hx ↦ ?_⟩
    simpa [Real.dist_eq] using
      (hball (by rw [dist_eq_norm]; exact hx.trans_lt (half_lt_self hδ))).le
  simpa only [biasReducedCdfEst_apply, biasReducedFunctionalEst_apply, cdfKernelEst_apply, D₀] using
    variance_biasReducedEst (Φ := fun _ ↦ (Set.Iic y).indicator 1) (mΦ := F)
      (R := fun _ _ ↦ 0) (D := fun _ ↦ D₀) hX_meas hY_meas hindep hX₀ hY₀ hid hK hC hg_sum
      (fun _ ↦ measurable_const.indicator measurableSet_Iic)
      (fun _ ↦ by simpa [D₀, Function.comp_def] using hcv) hb hτ hF_cont
      ⟨D₀ χ, hF_var_pos, .of_forall fun _ ↦ le_rfl⟩ hD_cont
      (fun _ hε ↦ ⟨1, zero_lt_one, .of_forall fun _ _ _ ↦ by
        simp only [sub_self, zero_pow two_ne_zero]; positivity⟩)
      ((Asymptotics.isBigO_zero _ _).congr' (.of_forall fun _ ↦ by simp) EventuallyEq.rfl)

/-- Specialization of Theorem `\label{TheoVar}` to double-kernel conditional density estimation
$\widehat{f}_{Y, B}^{\mathcal{X}}(\chi, y)$ (line 469). -/
theorem variance_biasReducedDensEst {B : ℕ} {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K K₀ : ℝ → ℝ} (hK : IsOneSidedKernel K) (hK₀ : IsSecondOrderSymmKernel K₀)
    {C g : Fin B → ℝ} (hC : ∀ i, 1 ≤ C i) (hg_sum : ∑ i : Fin B, g i = 1)
    {f : E → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hcd : ProbabilityTheory.IsCondDensity P (MeasurableSpace.comap X₀ inferInstance) Y₀
      (fun ω u ↦ f (X₀ ω) u))
    {χ : E} {y δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hf_smooth : ∀ x ∈ Metric.closedBall χ δ, ContDiffOn ℝ 2 (f x) (Metric.ball y (2 * δ)))
    (hf_d2_bdd : ∀ x ∈ Metric.closedBall χ δ,
      ∀ u ∈ Metric.closedBall y δ, |iteratedDeriv 2 (f x) u| ≤ M)
    (hf_d2_cont : ContinuousAt (fun p : E × ℝ ↦ iteratedDeriv 2 (f p.1) p.2) (χ, y))
    (hf_cont : ContinuousAt (fun x ↦ f x y) χ)
    {h₀ b : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀)
    (hb₀ : ∀ n, 0 < b n) (hb_lim : Tendsto b atTop (𝓝 0))
    {D : ℕ → E → ℝ}
    (hcv : ∀ n, IsCondVarVersion P X₀
      (fun ω ↦ (b n)⁻¹ * K₀ ((y - Y₀ ω) / b n))
      (fun x ↦ ∫ u, (b n)⁻¹ * K₀ ((y - u) / b n) * f x u) (D n))
    {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    (hD_lower : ∃ cD > 0, ∀ᶠ n in atTop, cD ≤ D n χ)
    (hD_cont : ∀ ε > 0, ∃ δ₀ > 0, ∀ᶠ n in atTop,
      ∀ x, ‖x - χ‖ ≤ δ₀ → |D n x - D n χ| ≤ ε * D n χ) :
    ∃ r_var : ℕ → ℝ,
      (∀ n, Var[fun ω ↦ biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y χ y ω; P] =
        (D n χ / ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))) *
          asymNormVarFactor K τ₀ C g + r_var n) ∧
      r_var =o[atTop] (fun n : ℕ ↦ D n χ / ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))) := by
  obtain ⟨R, rem₂, hΦ_meas, _, _, hRχ, hrem₂_o, hR_loc', hR_def⟩ :=
    condDensity_secondOrder_setup (P := P) (X₀ := X₀) hY₀ hK₀ hf_meas hcd hδ hM
      hf_smooth hf_d2_bdd hf_d2_cont hb₀ hb_lim
  obtain ⟨cD, hcD_pos, hD_ev⟩ := hD_lower
  have hcv' : ∀ n, IsCondVarVersion P X₀
      (fun ω ↦ (b n)⁻¹ * K₀ ((y - Y₀ ω) / b n))
      (fun x ↦ f x y + R (b n) x) (D n) := fun n ↦ by
    have hm_eq : (fun x ↦ f x y + R (b n) x) =
        fun x ↦ ∫ u, (b n)⁻¹ * K₀ ((y - u) / b n) * f x u := by
      ext x; rw [hR_def (b n) x]; ring
    rw [hm_eq]; exact hcv n
  have hR_var : ∀ ε > 0, ∃ δ₀ > 0, ∀ᶠ n in atTop,
      ∀ x, ‖x - χ‖ ≤ δ₀ → (R (b n) x - R (b n) χ) ^ 2 ≤ ε * D n χ := fun ε hε ↦ by
    obtain ⟨δ₀, hδ₀, hloc⟩ := hR_loc' 1 zero_lt_one
    refine ⟨δ₀, hδ₀, ?_⟩
    have hb4_zero : Tendsto (fun n ↦ b n ^ 4) atTop (𝓝 0) := by
      simpa using hb_lim.pow 4
    filter_upwards [hloc, hD_ev,
      (tendsto_order.mp hb4_zero).2 (ε * cD) (mul_pos hε hcD_pos)] with n hn_loc hDn hb4 x hx
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hn_loc x hx) 2
    rw [sq_abs] at h1
    calc (R (b n) x - R (b n) χ) ^ 2 ≤ (1 * b n ^ 2) ^ 2 := h1
      _ = b n ^ 4 := by ring
      _ ≤ ε * cD := hb4.le
      _ ≤ ε * D n χ := mul_le_mul_of_nonneg_left hDn hε.le
  have hR_chi : (fun n ↦ R (b n) χ ^ 2 / D n χ) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    let c₂ : ℝ := (1 / 2) * iteratedDeriv 2 (f χ) y * ∫ v, v ^ 2 * K₀ v
    have hR_O : (fun n ↦ R (b n) χ) =O[atTop] (fun n ↦ b n ^ 2) := by
      have hsum_O := hrem₂_o.isBigO.add
        ((Asymptotics.isBigO_refl (fun n ↦ b n ^ 2) atTop).const_mul_left c₂)
      exact hsum_O.congr'
        (.of_forall fun n ↦ by dsimp only [Pi.add_apply, c₂]; rw [hRχ (b n)]; ring)
        EventuallyEq.rfl
    have hR_zero : Tendsto (fun n ↦ R (b n) χ) atTop (𝓝 0) :=
      hR_O.trans_tendsto (by simpa using hb_lim.pow 2)
    have hR2_zero : Tendsto (fun n ↦ R (b n) χ ^ 2) atTop (𝓝 0) := by
      simpa using hR_zero.pow 2
    refine Asymptotics.IsBigO.of_bound (cD⁻¹) ?_
    filter_upwards [hD_ev, (tendsto_order.mp hR2_zero).2 1 zero_lt_one] with n hDn hR2
    have hD_pos : 0 < D n χ := hcD_pos.trans_le hDn
    rw [Real.norm_eq_abs, norm_one, mul_one,
      abs_of_nonneg (div_nonneg (sq_nonneg _) hD_pos.le)]
    calc R (b n) χ ^ 2 / D n χ ≤ 1 / cD :=
          div_le_div₀ zero_le_one hR2.le hcD_pos hDn
      _ = cD⁻¹ := one_div cD
  simpa only [biasReducedDensEst_apply, biasReducedFunctionalEst_apply, densKernelEst_apply] using
    variance_biasReducedEst (Φ := fun n u ↦ (b n)⁻¹ * K₀ ((y - u) / b n))
      (mΦ := fun x ↦ f x y) (R := fun n ↦ R (b n)) (D := D)
      hX_meas hY_meas hindep hX₀ hY₀ hid hK hC hg_sum (fun n ↦ hΦ_meas (b n) (hb₀ n))
      hcv' hb hτ hf_cont ⟨cD, hcD_pos, hD_ev⟩ hD_cont hR_var hR_chi

end MainVariance

end Papers.arxiv_2511_16389
