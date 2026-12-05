module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Asymptotics of the maximum
   likelihood estimator of the location parameter of Pearson Type VII distribution",
   arXiv:2511.03535, https://arxiv.org/abs/2511.03535v2, DOI:
   https://doi.org/10.1007/s13171-026-00438-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03535.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Expected-Loss Asymptotics and Empirical-Loss Tail Bounds

Formalizes the asymptotic expansion of the expected negative log-likelihood `F_m` and its
exponential `exp(F_m)`, together with exponential and polynomial tail bounds for the empirical
negative log-likelihood `L_n` at single points, on outer half-lines and complements of balls,
and at the origin.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2511_03535

/-! ### 1. Private Analytic, Monotonicity, and Concentration Helpers -/

section PrivateHelpers

private lemma log_one_add_sq_sub_abs_le (x t : ℝ) :
    |Real.log (1 + (x - t) ^ 2) - Real.log (1 + t ^ 2)| ≤ Real.log (2 * (1 + x ^ 2)) := by
  have h1 : 0 < 1 + (x - t) ^ 2 := by positivity
  have h2 : 0 < 1 + t ^ 2 := by positivity
  have h3 : 0 < 2 * (1 + x ^ 2) := by positivity
  have hup : 1 + (x - t) ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + t ^ 2) := by
    nlinarith [sq_nonneg (x + t), sq_nonneg (x * t)]
  have hlo : 1 + t ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + (x - t) ^ 2) := by
    nlinarith [sq_nonneg (2 * x - t), sq_nonneg (x * (x - t))]
  rw [abs_le]
  constructor
  · have h := Real.log_le_log h2 hlo
    rw [Real.log_mul h3.ne' h1.ne'] at h; linarith
  · have h := Real.log_le_log h1 hup
    rw [Real.log_mul h3.ne' h2.ne'] at h; linarith

private lemma log_le_rpow_div {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    Real.log u ≤ u ^ ε / ε := by
  have h1 : Real.log (u ^ ε) ≤ u ^ ε - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu ε)
  rw [Real.log_rpow hu] at h1
  rw [le_div_iff₀ hε]; linarith

private lemma half_rpow_one_sub_two_m {m t : ℝ} (ht : 0 < t) :
    (t / 2) ^ (1 - 2 * m) = (2 : ℝ) ^ (2 * m - 1) * t ^ (-(4 * lambdaM m)) := by
  rw [Real.div_rpow ht.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le,
    show -(1 - 2 * m) = 2 * m - 1 by ring,
    show 1 - 2 * m = -(4 * lambdaM m) by rw [lambdaM_apply]; ring, mul_comm]

private lemma exp_le_one_add_add_half_sq_mul_exp_max (u : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Real.exp (lam * u) ≤
      1 + lam * u + lam ^ 2 / 2 * u ^ 2 * Real.exp (lam * max u 0) := by
  set s : ℝ := lam * u
  rw [show lam * max u 0 = max s 0 by rw [mul_max_of_nonneg _ _ hlam, mul_zero],
    show lam ^ 2 / 2 * u ^ 2 = s ^ 2 / 2 by ring]
  by_cases hs : s ≤ 0
  · rw [max_eq_right hs, Real.exp_zero, mul_one]
    let h : ℝ → ℝ := fun x ↦ 1 + x + x ^ 2 / 2 - Real.exp x
    have hh_deriv : ∀ x : ℝ, HasDerivAt h (1 + x - Real.exp x) x := fun x ↦ by
      convert (((hasDerivAt_id' x).const_add 1).fun_add
        ((hasDerivAt_pow 2 x).div_const 2)).fun_sub (Real.hasDerivAt_exp x) using 1; ring
    have hh_anti : Antitone h := antitone_of_deriv_nonpos
      (fun x ↦ (hh_deriv x).differentiableAt)
      (fun x ↦ by rw [(hh_deriv x).deriv]; linarith [Real.add_one_le_exp x])
    have h0 : h 0 ≤ h s := hh_anti hs
    simp [h] at h0; linarith
  · push Not at hs
    rw [max_eq_left hs.le]
    let g1 : ℝ → ℝ := fun x ↦ 1 + (x + x ^ 2 / 2 - 1) * Real.exp x
    have hg1_deriv : ∀ x : ℝ, HasDerivAt g1 ((2 * x + x ^ 2 / 2) * Real.exp x) x := fun x ↦ by
      have hp : HasDerivAt (fun y ↦ y + y ^ 2 / 2 - 1) (1 + x) x := by
        convert (((hasDerivAt_id' x).fun_add
          ((hasDerivAt_pow 2 x).div_const 2)).sub_const 1) using 1; ring
      convert (hp.fun_mul (Real.hasDerivAt_exp x)).const_add 1 using 1; ring
    have hg1_mono : MonotoneOn g1 (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hg1_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg1_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hg1_deriv x).deriv]
        have hx0 : 0 ≤ x := le_of_lt hx; positivity)
    let g : ℝ → ℝ := fun x ↦ 1 + x + x ^ 2 / 2 * Real.exp x - Real.exp x
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (g1 x) x := fun x ↦ by
      have hp : HasDerivAt (fun y ↦ y ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
      have h1 := (((hasDerivAt_id' x).const_add 1).fun_add
        (hp.fun_mul (Real.hasDerivAt_exp x))).fun_sub (Real.hasDerivAt_exp x)
      convert h1 using 1; dsimp [g1]; ring
    have hg_mono : MonotoneOn g (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hg_deriv x).deriv]
        simpa [g1] using hg1_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx.le)
    have h0 : g 0 ≤ g s := hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.le) hs.le
    simp [g] at h0; linarith

private lemma expectedScore_neg_of_pos {m : ℝ} (hm : 1 / 2 < m) {t : ℝ} (ht : 0 < t) :
    expectedScore m t < 0 := by
  rw [expectedScore_apply, integral_pearsonVIIMeasure_eq]
  simp_rw [smul_eq_mul]
  let g : ℝ → ℝ := fun u ↦ pearsonVIIPDFReal m 0 1 (u + t) * (u / (1 + u ^ 2))
  have hg_cont : Continuous g :=
    ((continuous_pearsonVIIPDFReal m 0 1).comp (continuous_id.add continuous_const)).mul
      (continuous_id.div (by fun_prop) fun u ↦ by positivity)
  have hg_int : Integrable g := by
    refine Integrable.mono' ((integrable_pearsonVIIPDFReal m 0 1).comp_add_right t)
      hg_cont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pearsonVIIPDFReal_nonneg _ _ _ _)]
    have hbd : |u / (1 + u ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + u ^ 2), div_le_one (by positivity)]
      nlinarith [sq_nonneg (|u| - 1), sq_abs u]
    nlinarith [pearsonVIIPDFReal_nonneg m 0 1 (u + t)]
  have htrans : ∫ x, pearsonVIIPDFReal m 0 1 x * scoreKernel x t = ∫ u, g u := by
    rw [← integral_add_right_eq_self (fun x ↦ pearsonVIIPDFReal m 0 1 x * scoreKernel x t) t]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by
      simp only [g, scoreKernel_apply, add_sub_cancel_right])
  have hpair : ∫ u, g u = (1 / 2) * ∫ u, (g u + g (-u)) := by
    rw [integral_add hg_int hg_int.comp_neg, integral_neg_eq_self g]; ring
  have hsymm : ∀ u : ℝ, g u + g (-u) =
      (u / (1 + u ^ 2)) * (pearsonVIIPDFReal m 0 1 (u + t) - pearsonVIIPDFReal m 0 1 (-u + t)) :=
    fun u ↦ by simp only [g, even_two.neg_pow]; ring
  have hnonpos : ∀ u : ℝ, g u + g (-u) ≤ 0 := fun u ↦ by
    rw [hsymm u]
    have hpdf : ∀ a b : ℝ, a ^ 2 ≤ b ^ 2 →
        pearsonVIIPDFReal m 0 1 b ≤ pearsonVIIPDFReal m 0 1 a := fun a b hab ↦ by
      simp only [pearsonVIIPDFReal_of_pos hm zero_lt_one, sub_zero, div_one]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
        (pearsonVIIConst_pos hm).le
    rcases le_total 0 u with hu | hu
    · have := hpdf (-u + t) (u + t) (by nlinarith)
      have : 0 ≤ u / (1 + u ^ 2) := div_nonneg hu (by positivity); nlinarith
    · have := hpdf (u + t) (-u + t) (by nlinarith)
      have : u / (1 + u ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu (by positivity); nlinarith
  have hstrict : 0 < ∫ u, -(g u + g (-u)) := by
    have h1_pos : 0 < -(g 1 + g (-1)) := by
      rw [hsymm 1]
      have hlt : pearsonVIIPDFReal m 0 1 (1 + t) < pearsonVIIPDFReal m 0 1 (-1 + t) := by
        simp only [pearsonVIIPDFReal_of_pos hm zero_lt_one, sub_zero, div_one]
        exact mul_lt_mul_of_pos_left
          (Real.rpow_lt_rpow_of_neg (by positivity) (by nlinarith) (by linarith))
          (pearsonVIIConst_pos hm)
      have hpos : (0 : ℝ) < 1 / (1 + (1 : ℝ) ^ 2) := by norm_num
      nlinarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (((hg_cont.add (hg_cont.comp continuous_neg)).neg.tendsto 1).eventually
        (lt_mem_nhds (half_lt_self h1_pos)))
    have hle : ∫ _u in Icc (1 - δ / 2) (1 + δ / 2), (-(g 1 + g (-1)) / 2) ≤
        ∫ u, -(g u + g (-u)) :=
      (setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hg_int.add hg_int.comp_neg).neg.integrableOn measurableSet_Icc fun u hu ↦
        (hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])).le).trans
        (setIntegral_le_integral (hg_int.add hg_int.comp_neg).neg
          (Eventually.of_forall fun u ↦ neg_nonneg.mpr (hnonpos u)))
    have hs_pos : 0 < ∫ _u in Icc (1 - δ / 2) (1 + δ / 2), (-(g 1 + g (-1)) / 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), show (1 + δ / 2) - (1 - δ / 2) = δ by ring]
      positivity
    linarith
  rw [htrans, hpair]; rw [integral_neg] at hstrict; linarith

private lemma strictMonoOn_expectedLoss_Ici {m : ℝ} (hm : 1 / 2 < m) :
    StrictMonoOn (expectedLoss m) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_expectedLoss hm t).continuousAt).continuousOn
    fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hasDerivAt_expectedLoss hm t).deriv]
      linarith [expectedScore_neg_of_pos hm ht]

private lemma expectedLoss_nonneg (m t : ℝ) : 0 ≤ expectedLoss m t := by
  rw [expectedLoss_apply]
  exact integral_nonneg fun x ↦ Real.log_nonneg (by nlinarith [sq_nonneg (x - t)])

private lemma exp_chebyshev_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = μ)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) {lam : ℝ} (hlam : 0 < lam)
    (hint : Integrable (fun x ↦ Real.exp (lam * ψ x)) μ) (a : ℝ) (n : ℕ) :
    P.real {ω | (n : ℝ) * a ≤ ∑ i ∈ Finset.range n, ψ (X i ω)} ≤
      (Real.exp (-lam * a) * ∫ x, Real.exp (lam * ψ x) ∂μ) ^ n := by
  let Y : ℕ → Ω → ℝ≥0∞ := fun i ω ↦ ENNReal.ofReal (Real.exp (lam * ψ (X i ω)))
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp
      (measurable_const.mul hψ)).comp (hX i))
  have hY_ind : iIndepFun Y P :=
    hInd.comp (fun _ x ↦ ENNReal.ofReal (Real.exp (lam * ψ x)))
      (fun _ ↦ ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul hψ)))
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam * ((n : ℝ) * a)))
  have hsub : {ω | (n : ℝ) * a ≤ ∑ i ∈ Finset.range n, ψ (X i ω)} ⊆
      {ω | c ≤ ∏ i ∈ Finset.range n, Y i ω} := fun ω hω ↦ by
    change c ≤ ∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (lam * ψ (X i ω)))
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le),
      ← Real.exp_sum, ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam.le))
  have hmarkov : c * P {ω | (n : ℝ) * a ≤ ∑ i ∈ Finset.range n, ψ (X i ω)} ≤
      ∫⁻ ω, ∏ i ∈ Finset.range n, Y i ω ∂P :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
      (mul_meas_ge_le_lintegral₀
        (Finset.measurable_prod (Finset.range n) fun i _ ↦ hY_meas i).aemeasurable c)
  have hprod : ∫⁻ ω, ∏ i ∈ Finset.range n, Y i ω ∂P =
      ENNReal.ofReal ((∫ x, Real.exp (lam * ψ x) ∂μ) ^ n) := by
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n) Y hY_ind hY_meas]
    have hfac : ∀ i : ℕ, ∫⁻ ω, Y i ω ∂P = ENNReal.ofReal (∫ x, Real.exp (lam * ψ x) ∂μ) :=
      fun i ↦ by
        have hcomp : ∫⁻ ω, Y i ω ∂P =
            ∫⁻ x, ENNReal.ofReal (Real.exp (lam * ψ x)) ∂(P.map (X i)) :=
          (lintegral_map (f := fun x ↦ ENNReal.ofReal (Real.exp (lam * ψ x)))
            (ENNReal.measurable_ofReal.comp
              (Real.continuous_exp.measurable.comp (measurable_const.mul hψ))) (hX i)).symm
        rw [hcomp, hlaw i, ← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    simp_rw [hfac, Finset.prod_const, Finset.card_range]
    rw [ENNReal.ofReal_pow (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  rw [hprod] at hmarkov
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (pow_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) n)] at htoReal
  have hdiv : P.real {ω | (n : ℝ) * a ≤ ∑ i ∈ Finset.range n, ψ (X i ω)} ≤
      (Real.exp (lam * ((n : ℝ) * a)))⁻¹ * (∫ x, Real.exp (lam * ψ x) ∂μ) ^ n := by
    rw [Measure.real_def]; exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr htoReal
  refine hdiv.trans_eq ?_
  rw [← Real.exp_neg, show -(lam * ((n : ℝ) * a)) = (n : ℝ) * (-lam * a) by ring,
    Real.exp_nat_mul, ← mul_pow]

private lemma measureReal_iUnion_le_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : ℕ → Set Ω} {f : ℕ → ℝ}
    (hbd : ∀ k, P.real (A k) ≤ f k) (hf : Summable f) :
    P.real (⋃ k : ℕ, A k) ≤ ∑' k : ℕ, f k := by
  have hle : P (⋃ k : ℕ, A k) ≤ ∑' k : ℕ, ENNReal.ofReal (f k) :=
    (measure_iUnion_le A).trans (tsum_le_tsum fun k ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (A k))]
      exact ENNReal.ofReal_le_ofReal (hbd k))
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ measureReal_nonneg.trans (hbd k)
  rw [(ENNReal.ofReal_tsum_of_nonneg hf_nn hf).symm] at hle
  rw [Measure.real_def]
  exact ((ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mpr hle).trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg hf_nn))

private lemma empNegLogLik_inf_Ici_subset_iUnion {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ)
    {r δ a : ℝ} (hδ : 0 < δ) :
    {ω | ∃ t : ℝ, r ≤ t ∧ empNegLogLik X n t ω < a} ⊆
      ⋃ k : ℕ, {ω | empNegLogLik X n (r + ((k : ℝ) + 1) * δ) ω ≤ a + δ} := by
  rintro ω ⟨t, hrt, hlt⟩
  let k : ℕ := ⌊(t - r) / δ⌋₊
  refine mem_iUnion.mpr ⟨k, ?_⟩
  have h1 : r + (k : ℝ) * δ ≤ t := by
    have := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (by linarith : 0 ≤ t - r) hδ.le))
    linarith
  have h2 : t < r + ((k : ℝ) + 1) * δ := by
    have := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((t - r) / δ)); linarith
  have hdist : |r + ((k : ℝ) + 1) * δ - t| ≤ δ := by rw [abs_le]; constructor <;> linarith
  have hlip := (abs_le.mp (abs_empNegLogLik_sub_le X n (r + ((k : ℝ) + 1) * δ) t ω)).2
  change empNegLogLik X n (r + ((k : ℝ) + 1) * δ) ω ≤ a + δ; linarith

private lemma tsum_shift_rpow_neg_le {r δ p : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hp : 1 < p) :
    Summable (fun k : ℕ ↦ (r + ((k : ℝ) + 1) * δ) ^ (-p)) ∧
      ∑' k : ℕ, (r + ((k : ℝ) + 1) * δ) ^ (-p) ≤ r ^ (1 - p) / (δ * (p - 1)) := by
  let g : ℝ → ℝ := fun x ↦ x ^ (1 - p) / (p - 1)
  have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g (-(x ^ (-p))) x := fun x hx ↦ by
    convert ((hasDerivAt_id' x).rpow_const (p := 1 - p) (Or.inl hx.ne')).div_const (p - 1)
      using 1
    have hp1 : p - 1 ≠ 0 := by linarith
    rw [show 1 - p - 1 = -p by ring]; field_simp [hp1]; ring
  have hstep : ∀ k : ℕ, (r + ((k : ℝ) + 1) * δ) ^ (-p) ≤
      (g (r + (k : ℝ) * δ) - g (r + ((k : ℝ) + 1) * δ)) / δ := fun k ↦ by
    set a : ℝ := r + (k : ℝ) * δ
    set b : ℝ := r + ((k : ℝ) + 1) * δ
    have ha : 0 < a := by positivity
    obtain ⟨c, ⟨hac, hcb⟩, hc⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ -(x ^ (-p)))
      (show a < b by dsimp [a, b]; linarith)
      (fun x hx ↦ (hg_deriv x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hg_deriv x (lt_trans ha hx.1))
    have hle : b ^ (-p) ≤ c ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (lt_trans ha hac) hcb.le (by linarith)
    rw [show b - a = δ by dsimp [a, b]; ring] at hc
    have hneg : (g a - g b) / δ = -((g b - g a) / δ) := by ring
    linarith
  have hpartial : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, (r + ((k : ℝ) + 1) * δ) ^ (-p) ≤ r ^ (1 - p) / (δ * (p - 1)) :=
    fun M ↦ by
      calc ∑ k ∈ Finset.range M, (r + ((k : ℝ) + 1) * δ) ^ (-p)
          ≤ (∑ k ∈ Finset.range M, (g (r + (k : ℝ) * δ) - g (r + ((k : ℝ) + 1) * δ))) / δ := by
            rw [Finset.sum_div]; exact Finset.sum_le_sum fun k _ ↦ hstep k
        _ = (g (r + (0 : ℕ) * δ) - g (r + (M : ℕ) * δ)) / δ := by
            congr 1; simpa [Nat.cast_add, Nat.cast_one] using
              Finset.sum_range_sub' (fun k : ℕ ↦ g (r + (k : ℝ) * δ)) M
        _ ≤ g r / δ := by
            simp only [Nat.cast_zero, zero_mul, add_zero]
            have hM : 0 ≤ g (r + (M : ℕ) * δ) :=
              div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith)
            exact div_le_div_of_nonneg_right (by linarith) hδ.le
        _ = r ^ (1 - p) / (δ * (p - 1)) := by dsimp [g]; rw [div_div, mul_comm]
  have hnn : ∀ k : ℕ, 0 ≤ (r + ((k : ℝ) + 1) * δ) ^ (-p) := fun _ ↦
    Real.rpow_nonneg (by positivity) _
  exact ⟨summable_of_sum_range_le hnn hpartial, Real.tsum_le_of_sum_range_le hnn hpartial⟩

private lemma empNegLogLik_neg_sample {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    empNegLogLik X n t ω = empNegLogLik (fun i ω ↦ -X i ω) n (-t) ω := by
  simp only [empNegLogLik_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [show (-X i ω - -t) ^ 2 = (X i ω - t) ^ 2 by ring]

private lemma continuous_log_one_add_sq_sub (t : ℝ) :
    Continuous fun x : ℝ ↦ Real.log (1 + (x - t) ^ 2) :=
  Continuous.log (by fun_prop) fun x ↦ (by positivity : (0 : ℝ) < 1 + (x - t) ^ 2).ne'

private lemma map_neg_pearsonVIIMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) (i : ℕ) :
    P.map (fun ω ↦ -X i ω) = pearsonVIIMeasure m 0 1 := by
  change P.map (Neg.neg ∘ X i) = pearsonVIIMeasure m 0 1
  rw [← Measure.map_map measurable_neg (hX i), hlaw i, pearsonVIIMeasure_map_neg]

private lemma empNegLogLik_le_eq_sum_ge {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (t b c : ℝ) :
    {ω | empNegLogLik X n t ω ≤ b} =
      {ω | (n : ℝ) * (c - b) ≤ ∑ i ∈ Finset.range n, (c - Real.log (1 + (X i ω - t) ^ 2))} := by
  ext ω
  simp only [mem_ofPred_eq, empNegLogLik_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  constructor <;> intro h
  · have h1 := mul_le_mul_of_nonneg_left h hn0.le
    rw [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul] at h1; linarith
  · rw [inv_mul_le_iff₀ hn0]; linarith

private lemma empNegLogLik_zero_ge_eq_sum_ge {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (b c : ℝ) :
    {ω | b ≤ empNegLogLik X n 0 ω} =
      {ω | (n : ℝ) * (b - c) ≤ ∑ i ∈ Finset.range n, (Real.log (1 + X i ω ^ 2) - c)} := by
  ext ω
  simp only [mem_ofPred_eq, empNegLogLik_apply, sub_zero, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  constructor <;> intro h
  · have h1 := mul_le_mul_of_nonneg_left h hn0.le
    rw [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul] at h1; linarith
  · rw [le_inv_mul_iff₀ hn0]; linarith

end PrivateHelpers

/-! ### 2. Asymptotics of the Expected Loss `F_m` and `exp(F_m)` -/

section ExpectedLossAsymptotics

/-- Asymptotic expansion `F_m(t) - log(1 + t^2) → 0` as `t → ∞`. -/
theorem expectedLoss_sub_log_tendsto_zero {m : ℝ} (hm : 1 / 2 < m) :
    Tendsto (fun t ↦ expectedLoss m t - Real.log (1 + t ^ 2)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (pearsonVIIMeasure m 0 1) :=
    isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
  have hrew : ∀ t : ℝ, expectedLoss m t - Real.log (1 + t ^ 2) =
      ∫ x, (Real.log (1 + (x - t) ^ 2) - Real.log (1 + t ^ 2)) ∂pearsonVIIMeasure m 0 1 :=
    fun t ↦ by
      rw [expectedLoss_apply, integral_sub (integrable_log_one_add_sq_pearsonVIIMeasure hm t)
        (integrable_const _), integral_const, probReal_univ, one_smul]
  simp_rw [hrew]
  have hlog0 : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) (pearsonVIIMeasure m 0 1) := by
    simpa using integrable_log_one_add_sq_pearsonVIIMeasure hm 0
  have hbound_int : Integrable (fun x ↦ Real.log (2 * (1 + x ^ 2)))
      (pearsonVIIMeasure m 0 1) := by
    rw [show (fun x : ℝ ↦ Real.log (2 * (1 + x ^ 2))) = fun x ↦ Real.log 2 + Real.log (1 + x ^ 2)
      from funext fun x ↦ Real.log_mul two_ne_zero (by positivity)]
    exact (integrable_const _).add hlog0
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := pearsonVIIMeasure m 0 1) (l := atTop)
    (F := fun t x ↦ Real.log (1 + (x - t) ^ 2) - Real.log (1 + t ^ 2))
    (f := fun _ ↦ (0 : ℝ)) (bound := fun x ↦ Real.log (2 * (1 + x ^ 2)))
    (Eventually.of_forall fun t ↦
      ((Continuous.log (by fun_prop) fun x ↦ (by positivity : (0 : ℝ) < 1 + (x - t) ^ 2).ne').sub
        continuous_const).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact log_one_add_sq_sub_abs_le x t)
    hbound_int
    (Eventually.of_forall fun x ↦ by
      simp_rw [show ∀ t : ℝ, Real.log (1 + (x - t) ^ 2) - Real.log (1 + t ^ 2) =
        Real.log ((1 + (x - t) ^ 2) / (1 + t ^ 2)) from
        fun t ↦ (Real.log_div (by positivity) (by positivity)).symm]
      have hrat : Tendsto (fun t : ℝ ↦ (1 + (x - t) ^ 2) / (1 + t ^ 2)) atTop (𝓝 1) := by
        have hev : ∀ᶠ t : ℝ in atTop,
            ((1 + x ^ 2) * t⁻¹ ^ 2 - 2 * x * t⁻¹ + 1) / (t⁻¹ ^ 2 + 1) =
              (1 + (x - t) ^ 2) / (1 + t ^ 2) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          field_simp [ht.ne']; ring
        have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
        have hdiv := (((((hinv.pow 2).const_mul (1 + x ^ 2)).sub (hinv.const_mul (2 * x))).add
          (tendsto_const_nhds (x := (1 : ℝ)))).div
          ((hinv.pow 2).add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)).congr
            (f₂ := fun t : ℝ ↦ ((1 + x ^ 2) * t⁻¹ ^ 2 - 2 * x * t⁻¹ + 1) / (t⁻¹ ^ 2 + 1))
            fun _ ↦ rfl
        exact Tendsto.congr' hev (by simpa using hdiv)
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hrat)
  simpa using hlim

/-- Asymptotic equivalence `exp(F_m(t)) / t^2 → 1` as `t → ∞`. -/
theorem expExpectedLoss_div_sq_tendsto_one {m : ℝ} (hm : 1 / 2 < m) :
    Tendsto (fun t ↦ expExpectedLoss m t / t ^ 2) atTop (𝓝 1) := by
  have hev : ∀ᶠ t : ℝ in atTop,
      Real.exp (expectedLoss m t - Real.log (1 + t ^ 2)) * (t⁻¹ ^ 2 + 1) =
        expExpectedLoss m t / t ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [expExpectedLoss_apply, Real.exp_sub, Real.exp_log (by positivity)]
    field_simp [ht.ne']
  refine Tendsto.congr' hev ?_
  have h1 : Tendsto (fun t ↦ Real.exp (expectedLoss m t - Real.log (1 + t ^ 2))) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp (expectedLoss_sub_log_tendsto_zero hm)
    simpa [Function.comp_def, Real.exp_zero] using h
  have h2 : Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 + 1) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.pow 2).add (tendsto_const_nhds (x := (1 : ℝ)))
  simpa using h1.mul h2

private lemma exists_bound_expectedLoss_sub_log {m : ℝ} (hm : 1 / 2 < m) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ t : ℝ, 0 ≤ t → |expectedLoss m t - Real.log (1 + t ^ 2)| ≤ C₀ := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((expectedLoss_sub_log_tendsto_zero hm).eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  let R : ℝ := max T 0
  have hcont : Continuous (fun t ↦ |expectedLoss m t - Real.log (1 + t ^ 2)|) :=
    ((continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_expectedLoss hm t).continuousAt).sub
      (Continuous.log (by fun_prop) fun t ↦ (by positivity : (0 : ℝ) < 1 + t ^ 2).ne')).abs
  obtain ⟨t₀, _, ht₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_isMaxOn
    ⟨0, left_mem_Icc.mpr (le_max_right T 0)⟩ hcont.continuousOn
  refine ⟨max 1 |expectedLoss m t₀ - Real.log (1 + t₀ ^ 2)|,
    le_trans zero_le_one (le_max_left _ _), fun t ht ↦ ?_⟩
  by_cases hle : t ≤ R
  · exact (ht₀ ⟨ht, hle⟩).trans (le_max_right _ _)
  · push Not at hle
    have hlt := hT t (le_trans (le_max_left T 0) hle.le)
    rw [Real.dist_eq, sub_zero] at hlt
    exact hlt.le.trans (le_max_left _ _)

end ExpectedLossAsymptotics

/-! ### 3. Exponential Tail Bounds for the Empirical Negative Log-Likelihood -/

section ExponentialTailBounds

/-- Uniform quadratic-exponential constant `c_{m,3} ≥ 1` governing pointwise and outer-region
exponential tail bounds for `empNegLogLik`. -/
def cM3 (m : ℝ) : ℝ :=
  max 1 (⨆ t : {t : ℝ // 0 ≤ t},
    (1 / 2) * ∫ x, (expectedLoss m t.1 - Real.log (1 + (x - t.1) ^ 2)) ^ 2 *
      Real.exp (lambdaM m * max (expectedLoss m t.1 - Real.log (1 + (x - t.1) ^ 2)) 0)
      ∂pearsonVIIMeasure m 0 1)

theorem cM3_def :
    cM3 = fun m ↦ max 1 (⨆ t : {t : ℝ // 0 ≤ t},
      (1 / 2) * ∫ x, (expectedLoss m t.1 - Real.log (1 + (x - t.1) ^ 2)) ^ 2 *
        Real.exp (lambdaM m * max (expectedLoss m t.1 - Real.log (1 + (x - t.1) ^ 2)) 0)
        ∂pearsonVIIMeasure m 0 1) := by rfl

/-- The constant `cM3 m` satisfies `1 ≤ cM3 m`. -/
theorem one_le_cM3 (m : ℝ) : 1 ≤ cM3 m := by rw [cM3_def]; exact le_max_left 1 _

/-- Positivity of `cM3 m`. -/
theorem cM3_pos (m : ℝ) : 0 < cM3 m := lt_of_lt_of_le zero_lt_one (one_le_cM3 m)

private lemma cM3_bddAbove_and_integrable {m : ℝ} (hm : 1 / 2 < m) :
    (∀ t : ℝ, 0 ≤ t →
      Integrable (fun x ↦ (expectedLoss m t - Real.log (1 + (x - t) ^ 2)) ^ 2 *
        Real.exp (lambdaM m * max (expectedLoss m t - Real.log (1 + (x - t) ^ 2)) 0))
        (pearsonVIIMeasure m 0 1)) ∧
    BddAbove (range fun t : {t : ℝ // 0 ≤ t} ↦
      (1 / 2) * ∫ x, (expectedLoss m t.1 - Real.log (1 + (x - t.1) ^ 2)) ^ 2 *
        Real.exp (lambdaM m * max (expectedLoss m t.1 - Real.log (1 + (x - t.1) ^ 2)) 0)
        ∂pearsonVIIMeasure m 0 1) := by
  have : IsProbabilityMeasure (pearsonVIIMeasure m 0 1) :=
    isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
  have hlam : 0 < lambdaM m := by rw [lambdaM_apply]; linarith
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_bound_expectedLoss_sub_log hm
  let c₄ : ℝ := C₀ + Real.log 4
  have hc₄_nn : 0 ≤ c₄ := add_nonneg hC₀_nn (Real.log_nonneg (by norm_num))
  let g : ℝ → ℝ := fun x ↦ (C₀ + Real.log (2 * (1 + x ^ 2))) ^ 2
  have hg_int : Integrable g (pearsonVIIMeasure m 0 1) := by
    have hlogsq : Integrable (fun x : ℝ ↦ (Real.log (1 + x ^ 2)) ^ 2)
        (pearsonVIIMeasure m 0 1) := by
      simpa using integrable_log_one_add_sq_sq_pearsonVIIMeasure hm 0
    refine ((integrable_const (2 * (C₀ + Real.log 2) ^ 2)).add (hlogsq.const_mul 2)).mono'
      (((continuous_const.add (Continuous.log (by fun_prop) fun x ↦
        (by positivity : (0 : ℝ) < 2 * (1 + x ^ 2)).ne')).pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp [g]; rw [Real.log_mul two_ne_zero (by positivity)]
    nlinarith [sq_nonneg ((C₀ + Real.log 2) - Real.log (1 + x ^ 2))]
  let dom : ℝ → ℝ → ℝ := fun t x ↦ g x * Real.exp (lambdaM m * c₄) +
    (Ioi (t / 2)).indicator
      (fun _ ↦ expectedLoss m t ^ 2 * Real.exp (lambdaM m * expectedLoss m t)) x
  have hdom : ∀ t : ℝ, Integrable (dom t) (pearsonVIIMeasure m 0 1) := fun t ↦
    (hg_int.mul_const _).add ((integrable_const _).indicator measurableSet_Ioi)
  have hpt : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ,
      (expectedLoss m t - Real.log (1 + (x - t) ^ 2)) ^ 2 *
        Real.exp (lambdaM m * max (expectedLoss m t - Real.log (1 + (x - t) ^ 2)) 0) ≤
        dom t x := by
    intro t ht x
    set Ψ : ℝ := expectedLoss m t - Real.log (1 + (x - t) ^ 2)
    have hΨ_abs : |Ψ| ≤ C₀ + Real.log (2 * (1 + x ^ 2)) := by
      rw [show Ψ = (expectedLoss m t - Real.log (1 + t ^ 2)) -
        (Real.log (1 + (x - t) ^ 2) - Real.log (1 + t ^ 2)) by ring]
      exact (abs_sub _ _).trans (add_le_add (hC₀ t ht) (log_one_add_sq_sub_abs_le x t))
    have hΨ_sq : Ψ ^ 2 ≤ g x := by
      rw [← sq_abs Ψ]; exact pow_le_pow_left₀ (abs_nonneg Ψ) hΨ_abs 2
    have hind_nn : 0 ≤ (Ioi (t / 2)).indicator
        (fun _ ↦ expectedLoss m t ^ 2 * Real.exp (lambdaM m * expectedLoss m t)) x :=
      Set.indicator_nonneg (fun _ _ ↦ by positivity) x
    by_cases hle : Ψ ≤ 0
    · rw [max_eq_right hle, mul_zero, Real.exp_zero, mul_one]
      have hexp1 : 1 ≤ Real.exp (lambdaM m * c₄) := Real.one_le_exp (mul_nonneg hlam.le hc₄_nn)
      dsimp only [dom]; nlinarith [sq_nonneg (C₀ + Real.log (2 * (1 + x ^ 2)))]
    · push Not at hle
      rw [max_eq_left hle.le]
      by_cases hx : x ≤ t / 2
      · have hlog4 : Real.log (1 + t ^ 2) - Real.log 4 ≤ Real.log (1 + (x - t) ^ 2) := by
          rw [← Real.log_div (by positivity) (by norm_num)]
          exact Real.log_le_log (by positivity) (by nlinarith)
        have hΨ_c₄ : Ψ ≤ c₄ := by
          have := (abs_le.mp (hC₀ t ht)).2; dsimp [Ψ, c₄]; linarith
        have h1 := mul_le_mul hΨ_sq
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hΨ_c₄ hlam.le))
          (Real.exp_pos _).le (sq_nonneg _)
        dsimp only [dom]; linarith
      · push Not at hx
        have hΨ_F : Ψ ≤ expectedLoss m t := by
          have := Real.log_nonneg (by nlinarith [sq_nonneg (x - t)] : 1 ≤ 1 + (x - t) ^ 2)
          dsimp [Ψ]; linarith
        have h1 := mul_le_mul (pow_le_pow_left₀ hle.le hΨ_F 2)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hΨ_F hlam.le))
          (Real.exp_pos _).le (sq_nonneg _)
        have h2 : 0 ≤ g x * Real.exp (lambdaM m * c₄) :=
          mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
        dsimp only [dom]; rw [Set.indicator_of_mem hx]; linarith
  have hint : ∀ t : ℝ, 0 ≤ t →
      Integrable (fun x ↦ (expectedLoss m t - Real.log (1 + (x - t) ^ 2)) ^ 2 *
        Real.exp (lambdaM m * max (expectedLoss m t - Real.log (1 + (x - t) ^ 2)) 0))
        (pearsonVIIMeasure m 0 1) := fun t ht ↦ by
    have hΨ_cont : Continuous (fun x ↦ expectedLoss m t - Real.log (1 + (x - t) ^ 2)) :=
      continuous_const.sub (continuous_log_one_add_sq_sub t)
    refine (hdom t).mono' ((hΨ_cont.pow 2).mul (Real.continuous_exp.comp
      (continuous_const.mul (hΨ_cont.max continuous_const)))).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact hpt t ht x
  refine ⟨hint, ?_⟩
  have hcont_F :
      Continuous (fun t ↦ expectedLoss m t ^ 2 * Real.exp (lambdaM m * expectedLoss m t)) :=
    let hF := continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_expectedLoss hm t).continuousAt
    (hF.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul hF))
  obtain ⟨t₁, _, ht₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_isMaxOn
    ⟨0, by norm_num⟩ hcont_F.continuousOn
  let B₁ : ℝ := expectedLoss m t₁ ^ 2 * Real.exp (lambdaM m * expectedLoss m t₁)
  let B₂ : ℝ := (2 * C₀ ^ 2 + 8 * (2 : ℝ) ^ lambdaM m / lambdaM m ^ 2) *
    (Real.exp (lambdaM m * C₀) * (2 : ℝ) ^ lambdaM m) *
    (pearsonVIIConst m / (2 * m - 1) * (2 : ℝ) ^ (2 * m - 1))
  refine ⟨(1 / 2) * ((∫ x, g x ∂pearsonVIIMeasure m 0 1) * Real.exp (lambdaM m * c₄) +
    max B₁ B₂), ?_⟩
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  have hint_le : ∫ x, (expectedLoss m t - Real.log (1 + (x - t) ^ 2)) ^ 2 *
      Real.exp (lambdaM m * max (expectedLoss m t - Real.log (1 + (x - t) ^ 2)) 0)
      ∂pearsonVIIMeasure m 0 1 ≤
      (∫ x, g x ∂pearsonVIIMeasure m 0 1) * Real.exp (lambdaM m * c₄) +
        expectedLoss m t ^ 2 * Real.exp (lambdaM m * expectedLoss m t) *
          (pearsonVIIMeasure m 0 1).real (Ioi (t / 2)) := by
    have h1 := integral_mono (hint t ht) (hdom t) (hpt t ht)
    dsimp only [dom] at h1
    rw [integral_add (hg_int.mul_const _) ((integrable_const _).indicator measurableSet_Ioi),
      integral_mul_const, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
      mul_comm ((pearsonVIIMeasure m 0 1).real (Ioi (t / 2)))] at h1
    exact h1
  have htail : expectedLoss m t ^ 2 * Real.exp (lambdaM m * expectedLoss m t) *
      (pearsonVIIMeasure m 0 1).real (Ioi (t / 2)) ≤ max B₁ B₂ := by
    by_cases ht2 : t ≤ 2
    · have hprob : (pearsonVIIMeasure m 0 1).real (Ioi (t / 2)) ≤ 1 :=
        (measureReal_mono (subset_univ (Ioi (t / 2)))).trans_eq probReal_univ
      exact (mul_le_mul_of_nonneg_left hprob (by positivity)).trans
        (by rw [mul_one]; exact (ht₁ ⟨ht, ht2⟩).trans (le_max_left _ _))
    · push Not at ht2
      have ht_pos : 0 < t := by linarith
      have hF_le : expectedLoss m t ≤ C₀ + Real.log (2 * t ^ 2) := by
        have h1 := (abs_le.mp (hC₀ t ht)).2
        have h2 := Real.log_le_log (by positivity) (by nlinarith : 1 + t ^ 2 ≤ 2 * t ^ 2)
        linarith
      have hlog_sq : Real.log (2 * t ^ 2) ^ 2 ≤
          4 * (2 : ℝ) ^ lambdaM m / lambdaM m ^ 2 * t ^ (2 * lambdaM m) := by
        have hsq := pow_le_pow_left₀ (Real.log_nonneg (by nlinarith))
          (log_le_rpow_div (by positivity : (0 : ℝ) < 2 * t ^ 2)
            (by positivity : 0 < lambdaM m / 2)) 2
        have hrhs : ((2 * t ^ 2) ^ (lambdaM m / 2) / (lambdaM m / 2)) ^ 2 =
            4 * (2 : ℝ) ^ lambdaM m / lambdaM m ^ 2 * t ^ (2 * lambdaM m) := by
          rw [div_pow, ← Real.rpow_natCast ((2 * t ^ 2) ^ (lambdaM m / 2)) 2,
            ← Real.rpow_mul (by positivity),
            show lambdaM m / 2 * (2 : ℕ) = lambdaM m by push_cast; ring,
            Real.mul_rpow two_pos.le (sq_nonneg t), ← Real.rpow_natCast t 2,
            ← Real.rpow_mul ht_pos.le]; push_cast; field_simp [hlam.ne']; ring
        linarith
      have hF_sq : expectedLoss m t ^ 2 ≤
          (2 * C₀ ^ 2 + 8 * (2 : ℝ) ^ lambdaM m / lambdaM m ^ 2) * t ^ (2 * lambdaM m) := by
        have h1p : (1 : ℝ) ≤ t ^ (2 * lambdaM m) :=
          Real.one_le_rpow (by linarith) (by positivity)
        have h1 : expectedLoss m t ^ 2 ≤ 2 * C₀ ^ 2 + 2 * Real.log (2 * t ^ 2) ^ 2 := by
          have := pow_le_pow_left₀ (expectedLoss_nonneg m t) hF_le 2
          nlinarith [sq_nonneg (C₀ - Real.log (2 * t ^ 2))]
        have h2 : 2 * C₀ ^ 2 ≤ 2 * C₀ ^ 2 * t ^ (2 * lambdaM m) := by nlinarith
        calc expectedLoss m t ^ 2
            ≤ 2 * C₀ ^ 2 * t ^ (2 * lambdaM m) +
                2 * (4 * (2 : ℝ) ^ lambdaM m / lambdaM m ^ 2 * t ^ (2 * lambdaM m)) := by
              linarith
          _ = _ := by ring
      have hexp_F : Real.exp (lambdaM m * expectedLoss m t) ≤
          (Real.exp (lambdaM m * C₀) * (2 : ℝ) ^ lambdaM m) * t ^ (2 * lambdaM m) := by
        calc Real.exp (lambdaM m * expectedLoss m t)
            ≤ Real.exp (lambdaM m * (C₀ + Real.log (2 * t ^ 2))) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hF_le hlam.le)
          _ = Real.exp (lambdaM m * C₀) * (2 * t ^ 2) ^ lambdaM m := by
              rw [mul_add, Real.exp_add, mul_comm (lambdaM m) (Real.log (2 * t ^ 2)),
                ← Real.rpow_def_of_pos (by positivity)]
          _ = (Real.exp (lambdaM m * C₀) * (2 : ℝ) ^ lambdaM m) * t ^ (2 * lambdaM m) := by
              rw [Real.mul_rpow two_pos.le (sq_nonneg t), ← Real.rpow_natCast t 2,
                ← Real.rpow_mul ht_pos.le]; push_cast; ring
      have hmeas : (pearsonVIIMeasure m 0 1).real (Ioi (t / 2)) ≤
          (pearsonVIIConst m / (2 * m - 1) * (2 : ℝ) ^ (2 * m - 1)) * t ^ (-(4 * lambdaM m)) := by
        have hioi := pearsonVIIMeasure_Ioi_le hm (by linarith : 0 < t / 2)
        rw [half_rpow_one_sub_two_m ht_pos] at hioi; linarith
      have hprod := mul_le_mul (mul_le_mul hF_sq hexp_F (Real.exp_pos _).le (by positivity))
        hmeas measureReal_nonneg (by positivity)
      have hcancel : t ^ (2 * lambdaM m) * t ^ (2 * lambdaM m) * t ^ (-(4 * lambdaM m)) = 1 := by
        rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos,
          show 2 * lambdaM m + 2 * lambdaM m + -(4 * lambdaM m) = 0 by ring, Real.rpow_zero]
      exact (hprod.trans_eq (by
        calc _ = B₂ * (t ^ (2 * lambdaM m) * t ^ (2 * lambdaM m) * t ^ (-(4 * lambdaM m))) := by
              dsimp [B₂]; ring
          _ = B₂ := by rw [hcancel, mul_one])).trans (le_max_right _ _)
  linarith

private lemma mgf_psi_le_exp_sq_cM3 {m : ℝ} (hm : 1 / 2 < m) {t : ℝ} (ht : 0 ≤ t)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ lambdaM m) :
    ∫ x, Real.exp (lam * (expectedLoss m t - Real.log (1 + (x - t) ^ 2)))
      ∂pearsonVIIMeasure m 0 1 ≤ Real.exp (lam ^ 2 * cM3 m) := by
  have : IsProbabilityMeasure (pearsonVIIMeasure m 0 1) :=
    isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
  obtain ⟨hint_sq, hbdd⟩ := cM3_bddAbove_and_integrable hm
  let Ψ : ℝ → ℝ := fun x ↦ expectedLoss m t - Real.log (1 + (x - t) ^ 2)
  have hΨ_int : Integrable Ψ (pearsonVIIMeasure m 0 1) :=
    (integrable_const _).sub (integrable_log_one_add_sq_pearsonVIIMeasure hm t)
  have hΨ_mean : ∫ x, Ψ x ∂pearsonVIIMeasure m 0 1 = 0 := by
    dsimp [Ψ]
    rw [integral_sub (integrable_const _) (integrable_log_one_add_sq_pearsonVIIMeasure hm t),
      integral_const, probReal_univ, one_smul, ← expectedLoss_apply, sub_self]
  have hexp_int : Integrable (fun x ↦ Real.exp (lam * Ψ x)) (pearsonVIIMeasure m 0 1) :=
    Integrable.of_bound (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub (continuous_log_one_add_sq_sub t)))).aestronglyMeasurable
      (Real.exp (lam * expectedLoss m t)) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hlam0)
        have := Real.log_nonneg (by nlinarith [sq_nonneg (x - t)] : 1 ≤ 1 + (x - t) ^ 2)
        dsimp [Ψ]; linarith)
  have hpt : ∀ x : ℝ, Real.exp (lam * Ψ x) ≤
      (1 + lam * Ψ x) + lam ^ 2 * ((1 / 2) * (Ψ x ^ 2 * Real.exp (lambdaM m * max (Ψ x) 0))) :=
    fun x ↦ by
      have h1 := exp_le_one_add_add_half_sq_mul_exp_max (Ψ x) hlam0
      have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hlam (le_max_right (Ψ x) 0)))
        (by positivity : 0 ≤ lam ^ 2 / 2 * Ψ x ^ 2)
      linarith
  have hint_l : Integrable (fun x ↦ 1 + lam * Ψ x) (pearsonVIIMeasure m 0 1) :=
    (integrable_const _).add (hΨ_int.const_mul lam)
  have hint_r : Integrable
      (fun x ↦ lam ^ 2 * ((1 / 2) * (Ψ x ^ 2 * Real.exp (lambdaM m * max (Ψ x) 0))))
      (pearsonVIIMeasure m 0 1) := ((hint_sq t ht).const_mul (1 / 2)).const_mul (lam ^ 2)
  have hint_le := integral_mono hexp_int (hint_l.add hint_r) hpt
  dsimp only [Pi.add_apply] at hint_le
  rw [integral_add hint_l hint_r, integral_add (integrable_const _) (hΨ_int.const_mul lam),
    integral_const, probReal_univ, one_smul, integral_const_mul, hΨ_mean, mul_zero, add_zero,
    integral_const_mul, integral_const_mul] at hint_le
  have hsup : (1 / 2) * ∫ x, Ψ x ^ 2 * Real.exp (lambdaM m * max (Ψ x) 0)
      ∂pearsonVIIMeasure m 0 1 ≤ cM3 m := by
    rw [cM3_def]; exact (le_ciSup hbdd ⟨t, ht⟩).trans (le_max_right 1 _)
  exact hint_le.trans (by nlinarith [sq_nonneg lam, Real.add_one_le_exp (lam ^ 2 * cM3 m)])

/-- Pointwise exponential tail bound for `empNegLogLik` at `|t| > r` (Lemma
`lem:pre-interporation-tail`). -/
theorem empNegLogLik_pointwise_exp_tail {m : ℝ} (hm : 1 / 2 < m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ_lt : δ < min (lambdaM m) (deltaM m r))
    {t : ℝ} (ht : r < |t|) {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | empNegLogLik X n t ω ≤ expectedLoss m 0 + δ} ≤
      Real.exp (-(δ / cM3 m) * (expectedLoss m t - expectedLoss m 0 - 2 * δ) * (n : ℝ)) := by
  have hpos_case : ∀ {Y : ℕ → Ω → ℝ}, (∀ i, Measurable (Y i)) → iIndepFun Y P →
      (∀ i, P.map (Y i) = pearsonVIIMeasure m 0 1) → ∀ {s : ℝ}, 0 ≤ s →
        P.real {ω | empNegLogLik Y n s ω ≤ expectedLoss m 0 + δ} ≤
          Real.exp (-(δ / cM3 m) * (expectedLoss m s - expectedLoss m 0 - 2 * δ) * (n : ℝ)) := by
    intro Y hY hIndY hlawY s hs
    have hc_pos : 0 < cM3 m := cM3_pos m
    set lam : ℝ := δ / cM3 m
    have hlam_pos : 0 < lam := div_pos hδ hc_pos
    have hlam_le : lam ≤ lambdaM m :=
      ((div_le_div_of_nonneg_left hδ.le zero_lt_one (one_le_cM3 m)).trans_eq (div_one δ)).trans
        (lt_of_lt_of_le hδ_lt (min_le_left _ _)).le
    let ψ : ℝ → ℝ := fun x ↦ expectedLoss m s - Real.log (1 + (x - s) ^ 2)
    have hψ_meas : Measurable ψ :=
      (continuous_const.sub (continuous_log_one_add_sq_sub s)).measurable
    have hψ_exp_int : Integrable (fun x ↦ Real.exp (lam * ψ x)) (pearsonVIIMeasure m 0 1) := by
      have : IsProbabilityMeasure (pearsonVIIMeasure m 0 1) :=
        isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
      refine Integrable.of_bound (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub (continuous_log_one_add_sq_sub s)))).aestronglyMeasurable
        (Real.exp (lam * expectedLoss m s)) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hlam_pos.le)
          have := Real.log_nonneg (by nlinarith [sq_nonneg (x - s)] : 1 ≤ 1 + (x - s) ^ 2)
          dsimp [ψ]; linarith)
    rw [empNegLogLik_le_eq_sum_ge Y hn s (expectedLoss m 0 + δ) (expectedLoss m s),
      show expectedLoss m s - (expectedLoss m 0 + δ) =
        expectedLoss m s - expectedLoss m 0 - δ by ring]
    have hcheb := exp_chebyshev_iid hY hIndY hlawY hψ_meas hlam_pos hψ_exp_int
      (expectedLoss m s - expectedLoss m 0 - δ) n
    have hmgf := mgf_psi_le_exp_sq_cM3 hm hs hlam_pos.le hlam_le
    calc P.real {ω | (n : ℝ) * (expectedLoss m s - expectedLoss m 0 - δ) ≤
            ∑ i ∈ Finset.range n, ψ (Y i ω)}
        ≤ (Real.exp (-lam * (expectedLoss m s - expectedLoss m 0 - δ)) *
            Real.exp (lam ^ 2 * cM3 m)) ^ n :=
          hcheb.trans (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
            (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
            (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le) n)
      _ = Real.exp (-(δ / cM3 m) * (expectedLoss m s - expectedLoss m 0 - 2 * δ) * (n : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1
          dsimp [lam]; field_simp [hc_pos.ne']; ring
  rcases lt_or_gt_of_ne (abs_pos.mp (hr.trans ht)) with ht_neg | ht_pos
  · simp_rw [empNegLogLik_neg_sample X n t]
    rw [← expectedLoss_neg m t]
    exact hpos_case (fun i ↦ (hX i).neg)
      (hInd.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg))
      (map_neg_pearsonVIIMeasure hX hlaw) (neg_nonneg.mpr ht_neg.le)
  · exact hpos_case hX hInd hlaw ht_pos.le

/-- Equivalence between `sInf` of `empNegLogLik` over a nonempty set and existential
witnessing. -/
theorem csInf_empNegLogLik_lt_iff {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    {S : Set ℝ} (hS : S.Nonempty) (a : ℝ) :
    sInf ((fun t ↦ empNegLogLik X n t ω) '' S) < a ↔
      ∃ t ∈ S, empNegLogLik X n t ω < a := by
  have hbdd : BddBelow ((fun t ↦ empNegLogLik X n t ω) '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    dsimp only; rw [empNegLogLik_apply]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ Real.log_nonneg (by nlinarith [sq_nonneg (X i ω - t)]))
  rw [csInf_lt_iff hbdd (hS.image _)]
  simp only [mem_image, exists_exists_and_eq_and]

/-- One-sided outer-region exponential tail bound for `empNegLogLik` on `[r, ∞)`. -/
theorem empNegLogLik_inf_Ici_exp_tail {m : ℝ} (hm : 1 / 2 < m) {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hδ_lt : δ < lambdaMOfR m r) :
    ∃ N : ℕ, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
      ∀ n : ℕ, N ≤ n →
        P.real {ω | ∃ t : ℝ, r ≤ t ∧ empNegLogLik X n t ω < expectedLoss m 0 + δ} ≤
          Real.exp (-(δ ^ 2 / (8 * cM3 m)) * (n : ℝ)) := by
  have h2δ_lt : 2 * δ < min (lambdaM m) (deltaM m r) := by
    rw [lambdaMOfR_apply] at hδ_lt; linarith
  have hc_pos : 0 < cM3 m := cM3_pos m
  set α : ℝ := 2 * δ / cM3 m
  have hα_pos : 0 < α := div_pos (by linarith) hc_pos
  have hgrowth : Tendsto (fun k : ℕ ↦
      expectedLoss m (r + ((k : ℝ) + 1) * δ) - expectedLoss m r - Real.log ((k : ℝ) + 2))
      atTop atTop := by
    have ht_atTop : Tendsto (fun k : ℕ ↦ r + ((k : ℝ) + 1) * δ) atTop atTop :=
      tendsto_const_nhds.add_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hδ)
    have hlog_atTop : Tendsto (fun k : ℕ ↦
        Real.log (1 + (r + ((k : ℝ) + 1) * δ) ^ 2) - Real.log ((k : ℝ) + 2)) atTop atTop := by
      have hge : ∀ᶠ k : ℕ in atTop,
          Real.log (δ ^ 2 / 4 * ((k : ℝ) + 2)) ≤
            Real.log (1 + (r + ((k : ℝ) + 1) * δ) ^ 2) - Real.log ((k : ℝ) + 2) := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        rw [← Real.log_div (by positivity) (by positivity)]
        refine Real.log_le_log (by positivity) ?_
        rw [le_div_iff₀ (by positivity)]
        have hlin : δ / 2 * ((k : ℝ) + 2) ≤ r + ((k : ℝ) + 1) * δ := by nlinarith
        have hsq := pow_le_pow_left₀ (by positivity) hlin 2
        nlinarith
      exact tendsto_atTop_mono' atTop hge (Real.tendsto_log_atTop.comp
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          (by positivity)))
    exact (((expectedLoss_sub_log_tendsto_zero hm).comp ht_atTop).add_atTop hlog_atTop).atTop_add
      (tendsto_const_nhds (x := -expectedLoss m r)) |>.congr fun k ↦ by
        simp only [Function.comp_def]; ring
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hgrowth.eventually_ge_atTop 0)
  have hK_log : ∀ k : ℕ, K ≤ k →
      Real.log ((k : ℝ) + 2) ≤ expectedLoss m (r + ((k : ℝ) + 1) * δ) - expectedLoss m r :=
    fun k hk ↦ by linarith [hK k hk]
  have hgap : 0 < expectedLoss m (r + δ) - expectedLoss m r := by
    have := strictMonoOn_expectedLoss_Ici hm (a := r) (b := r + δ)
      (mem_Ici.mpr hr.le) (mem_Ici.mpr (by linarith)) (by linarith)
    linarith
  have hhead_lim : Tendsto (fun n : ℕ ↦
      (K : ℝ) * Real.exp (-α * (expectedLoss m (r + δ) - expectedLoss m r) * (n : ℝ)))
      atTop (𝓝 0) := by
    have hexp : Tendsto (fun n : ℕ ↦
        Real.exp (-α * (expectedLoss m (r + δ) - expectedLoss m r) * (n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by nlinarith))
    simpa using hexp.const_mul (K : ℝ)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hhead_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let N : ℕ := max (max N₁ 1) (Nat.ceil (3 / α))
  refine ⟨N, fun {Ω} _ {P} _ {X} hX hInd hlaw n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right N₁ 1) (le_max_left _ _)) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ 1) (le_max_left _ _)) hn
  have hαn : 3 ≤ α * (n : ℝ) := by
    have hceil : 3 / α ≤ (n : ℝ) :=
      (Nat.le_ceil (3 / α)).trans (by exact_mod_cast (le_trans (le_max_right _ _) hn))
    linarith [(div_le_iff₀ hα_pos).mp hceil]
  let A : ℕ → Set Ω := fun k ↦
    {ω | empNegLogLik X n (r + ((k : ℝ) + 1) * δ) ω ≤ expectedLoss m 0 + 2 * δ}
  have hsub : {ω | ∃ t : ℝ, r ≤ t ∧ empNegLogLik X n t ω < expectedLoss m 0 + δ} ⊆
      ⋃ k : ℕ, A k := by
    simpa [A, add_assoc, two_mul] using
      empNegLogLik_inf_Ici_subset_iUnion X n (r := r) (a := expectedLoss m 0 + δ) hδ
  let f : ℕ → ℝ := fun k ↦
    Real.exp (-α * (expectedLoss m (r + ((k : ℝ) + 1) * δ) - expectedLoss m r) * (n : ℝ))
  have hf_le : ∀ k : ℕ, P.real (A k) ≤
      Real.exp (-(δ ^ 2 / (8 * cM3 m)) * (n : ℝ)) * f k := fun k ↦ by
    have htk : r < |r + ((k : ℝ) + 1) * δ| := by rw [abs_of_pos (by positivity)]; nlinarith
    have hpt := empNegLogLik_pointwise_exp_tail hm hX hInd hlaw hr (by linarith) h2δ_lt htk hn1
    have hsplit : -(2 * δ / cM3 m) *
        (expectedLoss m (r + ((k : ℝ) + 1) * δ) - expectedLoss m 0 - 2 * (2 * δ)) * (n : ℝ) =
        (-α * (expectedLoss m r - expectedLoss m 0 - 4 * δ) * (n : ℝ)) +
          (-α * (expectedLoss m (r + ((k : ℝ) + 1) * δ) - expectedLoss m r) * (n : ℝ)) := by
      dsimp [α]; ring
    have hfront : -α * (expectedLoss m r - expectedLoss m 0 - 4 * δ) * (n : ℝ) ≤
        -(δ ^ 2 / (8 * cM3 m)) * (n : ℝ) := by
      have hδr : 2 * δ < deltaM m r := lt_of_lt_of_le h2δ_lt (min_le_right _ _)
      rw [deltaM_apply] at hδr
      have hmul : δ ^ 2 / (8 * cM3 m) ≤ α * (expectedLoss m r - expectedLoss m 0 - 4 * δ) := by
        have h4 : (0 : ℝ) ≤ δ ^ 2 / cM3 m := by positivity
        have h5 : (2 * δ / cM3 m) * (4 * δ) = 64 * (δ ^ 2 / (8 * cM3 m)) := by ring
        nlinarith [mul_le_mul_of_nonneg_left
          (by linarith : 4 * δ ≤ expectedLoss m r - expectedLoss m 0 - 4 * δ) hα_pos.le]
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
    exact hpt.trans (by
      rw [hsplit, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hfront) (Real.exp_pos _).le)
  obtain ⟨hp_summ, hp_tsum⟩ := tsum_shift_rpow_neg_le (r := 1) (δ := 1) (p := α * (n : ℝ))
    zero_lt_one zero_lt_one (by linarith)
  have hf_tail_bd : ∀ k : ℕ, K ≤ k →
      f k ≤ (1 + ((k : ℝ) + 1) * 1) ^ (-(α * (n : ℝ))) := fun k hk ↦ by
    have hlog := hK_log k hk
    have h1 : f k ≤ Real.exp (-(α * (n : ℝ)) * Real.log ((k : ℝ) + 2)) :=
      Real.exp_le_exp.mpr (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith)
    rwa [show (1 : ℝ) + ((k : ℝ) + 1) * 1 = (k : ℝ) + 2 by ring,
      Real.rpow_def_of_pos (by positivity), mul_comm]
  have hf_summable : Summable f := by
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
      (hp_summ.add (summable_of_ne_finset_zero (s := Finset.range K)
        (f := fun k ↦ if k < K then f k else 0) fun k hk ↦ by
          simp [Finset.mem_range.not.mp hk]))
    by_cases hk : k < K
    · simp only [hk, ↓reduceIte]
      have hnn := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ((k : ℝ) + 1) * 1) (-(α * n))
      linarith
    · simp only [hk, ↓reduceIte, add_zero]; exact hf_tail_bd k (not_lt.mp hk)
  have hf_sum_le_one : ∑' k : ℕ, f k ≤ 1 := by
    have hsplit_sum := hf_summable.sum_add_tsum_nat_add K
    have hhead : ∑ k ∈ Finset.range K, f k ≤ 1 / 2 := by
      have hterm : ∀ k ∈ Finset.range K,
          f k ≤ Real.exp (-α * (expectedLoss m (r + δ) - expectedLoss m r) * (n : ℝ)) :=
        fun k _ ↦ Real.exp_le_exp.mpr (by
          have hmono := (strictMonoOn_expectedLoss_Ici hm).monotoneOn
            (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by positivity))
            (by nlinarith : r + δ ≤ r + ((k : ℝ) + 1) * δ)
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith)
      exact ((Finset.sum_le_sum hterm).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])).trans (hN₁ n hnN₁)
    have htail_sum : ∑' k : ℕ, f (k + K) ≤ 1 / 2 := by
      have hle : ∑' k : ℕ, f (k + K) ≤ ∑' k : ℕ, (1 + ((k : ℝ) + 1) * 1) ^ (-(α * (n : ℝ))) :=
        (((summable_nat_add_iff K).mpr hf_summable).tsum_le_tsum
          (fun k ↦ hf_tail_bd (k + K) (Nat.le_add_left K k))
          ((summable_nat_add_iff K).mpr hp_summ)).trans (by
            have hpart := hp_summ.sum_add_tsum_nat_add K
            have hnn : 0 ≤ ∑ k ∈ Finset.range K, (1 + ((k : ℝ) + 1) * 1) ^ (-(α * (n : ℝ))) :=
              Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
            linarith)
      have hdiv : (1 : ℝ) ^ (1 - α * (n : ℝ)) / (1 * (α * (n : ℝ) - 1)) ≤ 1 / 2 := by
        rw [Real.one_rpow, one_mul, div_le_iff₀ (by linarith)]; linarith
      exact (hle.trans hp_tsum).trans hdiv
    linarith
  calc P.real {ω | ∃ t : ℝ, r ≤ t ∧ empNegLogLik X n t ω < expectedLoss m 0 + δ}
      ≤ ∑' k : ℕ, (Real.exp (-(δ ^ 2 / (8 * cM3 m)) * (n : ℝ)) * f k) :=
        (measureReal_mono hsub).trans (measureReal_iUnion_le_tsum hf_le (hf_summable.mul_left _))
    _ = Real.exp (-(δ ^ 2 / (8 * cM3 m)) * (n : ℝ)) * ∑' k : ℕ, f k := tsum_mul_left
    _ ≤ Real.exp (-(δ ^ 2 / (8 * cM3 m)) * (n : ℝ)) := by
        simpa using mul_le_mul_of_nonneg_left hf_sum_le_one (Real.exp_pos _).le

/-- Two-sided outer-region exponential tail bound for `empNegLogLik` on `{t | r ≤ |t|}` (Lemma
`lem:interpolation-tail`). -/
theorem empNegLogLik_inf_exp_tail {m : ℝ} (hm : 1 / 2 < m) {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hδ_lt : δ < lambdaMOfR m r) :
    ∃ N : ℕ, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
      ∀ n : ℕ, N ≤ n →
        P.real {ω | ∃ t : ℝ, r ≤ |t| ∧ empNegLogLik X n t ω < expectedLoss m 0 + δ} ≤
          2 * Real.exp (-(δ ^ 2 / (8 * cM3 m)) * (n : ℝ)) := by
  obtain ⟨N, hN⟩ := empNegLogLik_inf_Ici_exp_tail hm hr hδ hδ_lt
  refine ⟨N, fun {Ω} _ {P} _ {X} hX hInd hlaw n hn ↦ ?_⟩
  let Y : ℕ → Ω → ℝ := fun i ω ↦ -X i ω
  let S₁ : Set Ω := {ω | ∃ t : ℝ, r ≤ t ∧ empNegLogLik X n t ω < expectedLoss m 0 + δ}
  let S₂ : Set Ω := {ω | ∃ t : ℝ, r ≤ t ∧ empNegLogLik Y n t ω < expectedLoss m 0 + δ}
  have hsub : {ω | ∃ t : ℝ, r ≤ |t| ∧ empNegLogLik X n t ω < expectedLoss m 0 + δ} ⊆ S₁ ∪ S₂ := by
    rintro ω ⟨t, hrt, hlt⟩
    rcases le_total 0 t with ht0 | ht0
    · exact Or.inl ⟨t, by rwa [abs_of_nonneg ht0] at hrt, hlt⟩
    · exact Or.inr ⟨-t, by rwa [abs_of_nonpos ht0] at hrt,
        by rwa [← empNegLogLik_neg_sample X n t ω]⟩
  have h1 := hN hX hInd hlaw n hn
  have h2 := hN (X := Y) (fun i ↦ (hX i).neg)
    (hInd.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg))
    (map_neg_pearsonVIIMeasure hX hlaw) n hn
  have hu1 : P.real {ω | ∃ t : ℝ, r ≤ |t| ∧ empNegLogLik X n t ω < expectedLoss m 0 + δ} ≤
      P.real (S₁ ∪ S₂) := measureReal_mono hsub
  have hu2 : P.real (S₁ ∪ S₂) ≤ P.real S₁ + P.real S₂ := measureReal_union_le S₁ S₂
  linarith

/-- Origin exponential-moment constant `c_{m,7}` for upper-tail bounds on `empNegLogLik` at
`0`. -/
def cM7 (m : ℝ) : ℝ :=
  ∫ x, (Real.log (1 + x ^ 2) - expectedLoss m 0) ^ 2 *
    Real.exp (lambdaM m * |Real.log (1 + x ^ 2) - expectedLoss m 0|)
    ∂pearsonVIIMeasure m 0 1

theorem cM7_def :
    cM7 = fun m ↦ ∫ x, (Real.log (1 + x ^ 2) - expectedLoss m 0) ^ 2 *
      Real.exp (lambdaM m * |Real.log (1 + x ^ 2) - expectedLoss m 0|)
      ∂pearsonVIIMeasure m 0 1 := by rfl

private lemma integrable_cM7_integrand {m : ℝ} (hm : 1 / 2 < m) :
    Integrable (fun x ↦ (Real.log (1 + x ^ 2) - expectedLoss m 0) ^ 2 *
      Real.exp (lambdaM m * |Real.log (1 + x ^ 2) - expectedLoss m 0|))
      (pearsonVIIMeasure m 0 1) := by
  have hlam : 0 < lambdaM m := by rw [lambdaM_apply]; linarith
  have hdom_base : Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ (3 / 2 * lambdaM m))
      (pearsonVIIMeasure m 0 1) := by
    simpa using integrable_one_add_sq_rpow_pearsonVIIMeasure hm
      (by rw [lambdaM_apply]; linarith : 3 / 2 * lambdaM m < m - 1 / 2) 0
  set K : ℝ := (2 * (16 / lambdaM m ^ 2) + 2 * expectedLoss m 0 ^ 2) *
    Real.exp (lambdaM m * |expectedLoss m 0|)
  refine (hdom_base.const_mul K).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · have hcont : Continuous (fun x : ℝ ↦ Real.log (1 + x ^ 2) - expectedLoss m 0) :=
      (by simpa using continuous_log_one_add_sq_sub 0 :
        Continuous fun x : ℝ ↦ Real.log (1 + x ^ 2)).sub continuous_const
    exact ((hcont.pow 2).mul (Real.continuous_exp.comp
      (continuous_const.mul hcont.abs))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have h1x : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
    have hlog_nn : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg h1x
    have hlog_sq : Real.log (1 + x ^ 2) ^ 2 ≤
        16 / lambdaM m ^ 2 * (1 + x ^ 2) ^ (lambdaM m / 2) := by
      have hsq := pow_le_pow_left₀ hlog_nn
        (log_le_rpow_div (by positivity) (by positivity : 0 < lambdaM m / 4)) 2
      have hrhs : ((1 + x ^ 2) ^ (lambdaM m / 4) / (lambdaM m / 4)) ^ 2 =
          16 / lambdaM m ^ 2 * (1 + x ^ 2) ^ (lambdaM m / 2) := by
        rw [div_pow, ← Real.rpow_natCast ((1 + x ^ 2) ^ (lambdaM m / 4)) 2,
          ← Real.rpow_mul (by positivity),
          show lambdaM m / 4 * (2 : ℕ) = lambdaM m / 2 by push_cast; ring]
        field_simp [hlam.ne']; ring
      linarith
    have h1_le : (1 : ℝ) ≤ (1 + x ^ 2) ^ (lambdaM m / 2) :=
      Real.one_le_rpow h1x (by positivity)
    have hsq_le : (Real.log (1 + x ^ 2) - expectedLoss m 0) ^ 2 ≤
        (2 * (16 / lambdaM m ^ 2) + 2 * expectedLoss m 0 ^ 2) *
          (1 + x ^ 2) ^ (lambdaM m / 2) := by
      have h1 : (Real.log (1 + x ^ 2) - expectedLoss m 0) ^ 2 ≤
          2 * Real.log (1 + x ^ 2) ^ 2 + 2 * expectedLoss m 0 ^ 2 := by
        nlinarith [sq_nonneg (Real.log (1 + x ^ 2) + expectedLoss m 0)]
      have h2 : 2 * expectedLoss m 0 ^ 2 ≤
          2 * expectedLoss m 0 ^ 2 * (1 + x ^ 2) ^ (lambdaM m / 2) := by nlinarith
      linarith
    have hexp_le : Real.exp (lambdaM m * |Real.log (1 + x ^ 2) - expectedLoss m 0|) ≤
        Real.exp (lambdaM m * |expectedLoss m 0|) * (1 + x ^ 2) ^ lambdaM m := by
      have habs : |Real.log (1 + x ^ 2) - expectedLoss m 0| ≤
          |expectedLoss m 0| + Real.log (1 + x ^ 2) :=
        (abs_sub (Real.log (1 + x ^ 2)) (expectedLoss m 0)).trans_eq
          (by rw [abs_of_nonneg hlog_nn, add_comm])
      calc Real.exp (lambdaM m * |Real.log (1 + x ^ 2) - expectedLoss m 0|)
          ≤ Real.exp (lambdaM m * (|expectedLoss m 0| + Real.log (1 + x ^ 2))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hlam.le)
        _ = Real.exp (lambdaM m * |expectedLoss m 0|) * (1 + x ^ 2) ^ lambdaM m := by
            rw [mul_add, Real.exp_add, mul_comm (lambdaM m) (Real.log (1 + x ^ 2)),
              ← Real.rpow_def_of_pos (by positivity)]
    have hpow : (1 + x ^ 2) ^ (lambdaM m / 2) * (1 + x ^ 2) ^ lambdaM m =
        (1 + x ^ 2) ^ (3 / 2 * lambdaM m) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    exact (mul_le_mul hsq_le hexp_le (Real.exp_pos _).le (by positivity)).trans_eq
      (by rw [← hpow]; dsimp [K]; ring)

/-- Positivity of `cM7 m` for `m > 1 / 2`. -/
theorem cM7_pos {m : ℝ} (hm : 1 / 2 < m) : 0 < cM7 m := by
  rw [cM7_def]
  have hlam : 0 < lambdaM m := by rw [lambdaM_apply]; linarith
  let a : ℝ := Real.sqrt (Real.exp (expectedLoss m 0 + 1))
  have hge1 : ∀ x ∈ Icc a (a + 1),
      (1 : ℝ) ≤ (Real.log (1 + x ^ 2) - expectedLoss m 0) ^ 2 *
        Real.exp (lambdaM m * |Real.log (1 + x ^ 2) - expectedLoss m 0|) := fun x hx ↦ by
    have hx_sq : Real.exp (expectedLoss m 0 + 1) ≤ x ^ 2 := by
      rw [← Real.sq_sqrt (Real.exp_pos _).le]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx.1 2
    have hlog : expectedLoss m 0 + 1 ≤ Real.log (1 + x ^ 2) := by
      rw [← Real.log_exp (expectedLoss m 0 + 1)]
      exact Real.log_le_log (Real.exp_pos _) (by linarith)
    have hexp : 1 ≤ Real.exp (lambdaM m * |Real.log (1 + x ^ 2) - expectedLoss m 0|) :=
      Real.one_le_exp (mul_nonneg hlam.le (abs_nonneg _))
    nlinarith
  have hle : (pearsonVIIMeasure m 0 1).real (Icc a (a + 1)) ≤
      ∫ x, (Real.log (1 + x ^ 2) - expectedLoss m 0) ^ 2 *
        Real.exp (lambdaM m * |Real.log (1 + x ^ 2) - expectedLoss m 0|)
        ∂pearsonVIIMeasure m 0 1 := by
    rw [← mul_one ((pearsonVIIMeasure m 0 1).real (Icc a (a + 1))),
      ← smul_eq_mul, ← setIntegral_const (μ := pearsonVIIMeasure m 0 1) (s := Icc a (a + 1))]
    exact (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
      (integrable_cM7_integrand hm).integrableOn measurableSet_Icc hge1).trans
      (setIntegral_le_integral (integrable_cM7_integrand hm)
        (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
  exact lt_of_lt_of_le (pearsonVIIMeasure_Icc_pos hm (by linarith)) hle

/-- Exponential upper-tail bound for `empNegLogLik` at the origin (Lemma `lem:origin-small`). -/
theorem empNegLogLik_zero_exp_tail {m : ℝ} (hm : 1 / 2 < m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ_lt : δ < cM7 m * lambdaM m) {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | expectedLoss m 0 + δ ≤ empNegLogLik X n 0 ω} ≤
      Real.exp (-(n : ℝ) * δ ^ 2 / (2 * cM7 m)) := by
  have : IsProbabilityMeasure (pearsonVIIMeasure m 0 1) :=
    isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
  have hc7 : 0 < cM7 m := cM7_pos hm
  set lam : ℝ := δ / cM7 m
  have hlam_pos : 0 < lam := div_pos hδ hc7
  have hlam_le : lam ≤ lambdaM m := (div_le_iff₀ hc7).mpr (by linarith)
  let ψ : ℝ → ℝ := fun x ↦ Real.log (1 + x ^ 2) - expectedLoss m 0
  have hlog0 : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) (pearsonVIIMeasure m 0 1) := by
    simpa using integrable_log_one_add_sq_pearsonVIIMeasure hm 0
  have hψ_meas : Measurable ψ :=
    ((Continuous.log (by fun_prop) fun x ↦ (by positivity : (0 : ℝ) < 1 + x ^ 2).ne').sub
      continuous_const).measurable
  have hψ_int : Integrable ψ (pearsonVIIMeasure m 0 1) := hlog0.sub (integrable_const _)
  have hψ_mean : ∫ x, ψ x ∂pearsonVIIMeasure m 0 1 = 0 := by
    dsimp [ψ]
    rw [integral_sub hlog0 (integrable_const _), integral_const, probReal_univ, one_smul]
    have h0 : expectedLoss m 0 = ∫ x, Real.log (1 + x ^ 2) ∂pearsonVIIMeasure m 0 1 := by
      simp [expectedLoss_apply]
    linarith
  have hpt : ∀ x : ℝ, Real.exp (lam * ψ x) ≤
      (1 + lam * ψ x) + lam ^ 2 / 2 * (ψ x ^ 2 * Real.exp (lambdaM m * |ψ x|)) := fun x ↦ by
    have h1 := exp_le_one_add_add_half_sq_mul_exp_max (ψ x) hlam_pos.le
    have h2 : Real.exp (lam * max (ψ x) 0) ≤ Real.exp (lambdaM m * |ψ x|) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hlam_le (le_max_right _ _)).trans
        (mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _))
          (hlam_pos.le.trans hlam_le)))
    have h3 : lam ^ 2 / 2 * ψ x ^ 2 * Real.exp (lam * max (ψ x) 0) ≤
        lam ^ 2 / 2 * (ψ x ^ 2 * Real.exp (lambdaM m * |ψ x|)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (by positivity)
    linarith
  have hint_l : Integrable (fun x ↦ 1 + lam * ψ x) (pearsonVIIMeasure m 0 1) :=
    (integrable_const _).add (hψ_int.const_mul lam)
  have hint_r : Integrable (fun x ↦ lam ^ 2 / 2 * (ψ x ^ 2 * Real.exp (lambdaM m * |ψ x|)))
      (pearsonVIIMeasure m 0 1) := (integrable_cM7_integrand hm).const_mul (lam ^ 2 / 2)
  have hrhs_int : Integrable (fun x ↦ (1 + lam * ψ x) +
      lam ^ 2 / 2 * (ψ x ^ 2 * Real.exp (lambdaM m * |ψ x|))) (pearsonVIIMeasure m 0 1) :=
    hint_l.add hint_r
  have hexp_int : Integrable (fun x ↦ Real.exp (lam * ψ x)) (pearsonVIIMeasure m 0 1) :=
    hrhs_int.mono' (Real.continuous_exp.comp (continuous_const.mul
      ((by simpa using continuous_log_one_add_sq_sub 0 :
        Continuous fun x : ℝ ↦ Real.log (1 + x ^ 2)).sub continuous_const))).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt x)
  have hmgf : ∫ x, Real.exp (lam * ψ x) ∂pearsonVIIMeasure m 0 1 ≤
      Real.exp (lam ^ 2 / 2 * cM7 m) := by
    have h1 := integral_mono hexp_int hrhs_int hpt
    rw [integral_add hint_l hint_r, integral_add (integrable_const _) (hψ_int.const_mul lam),
      integral_const, probReal_univ, one_smul, integral_const_mul, hψ_mean, mul_zero, add_zero,
      integral_const_mul,
      show ∫ x, ψ x ^ 2 * Real.exp (lambdaM m * |ψ x|) ∂pearsonVIIMeasure m 0 1 = cM7 m by
        rw [cM7_def]] at h1
    exact h1.trans (by linarith [Real.add_one_le_exp (lam ^ 2 / 2 * cM7 m)])
  rw [empNegLogLik_zero_ge_eq_sum_ge X hn (expectedLoss m 0 + δ) (expectedLoss m 0),
    show expectedLoss m 0 + δ - expectedLoss m 0 = δ by ring]
  have hcheb := exp_chebyshev_iid hX hInd hlaw hψ_meas hlam_pos hexp_int δ n
  calc P.real {ω | (n : ℝ) * δ ≤ ∑ i ∈ Finset.range n, ψ (X i ω)}
      ≤ (Real.exp (-lam * δ) * Real.exp (lam ^ 2 / 2 * cM7 m)) ^ n :=
        hcheb.trans (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
          (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
          (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le) n)
    _ = Real.exp (-(n : ℝ) * δ ^ 2 / (2 * cM7 m)) := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1
        dsimp [lam]; field_simp [hc7.ne']; ring

end ExponentialTailBounds

/-! ### 4. Polynomial Tail Bounds for the Empirical Negative Log-Likelihood -/

section PolynomialTailBounds

/-- Sharper pointwise polynomial tail bound for `empNegLogLik` with exponent
`-(3 / 2) * n * lambdaM m`. -/
theorem empNegLogLik_pointwise_poly_tail_sharp {m : ℝ} (hm : 1 / 2 < m) :
    ∃ r₃ : ℝ, 0 < r₃ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
        ∀ {t : ℝ}, r₃ ≤ t → ∀ n : ℕ, 1 ≤ n →
          P.real {ω | empNegLogLik X n t ω ≤
              expectedLoss m 0 + (expectedLoss m t - expectedLoss m 0) / 2} ≤
            t ^ (-(3 / 2) * (n : ℝ) * lambdaM m) := by
  have : IsProbabilityMeasure (pearsonVIIMeasure m 0 1) :=
    isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
  have hlam : 0 < lambdaM m := by rw [lambdaM_apply]; linarith
  set α : ℝ := 2 * lambdaM m
  have hα : 0 < α := by positivity
  obtain ⟨C₀, _, hC₀⟩ := exists_bound_expectedLoss_sub_log hm
  let C₁ : ℝ := (pearsonVIIConst m / (2 * m - 1) + 1) * (2 : ℝ) ^ (2 * m - 1)
  let C₂ : ℝ := Real.exp (α * ((Real.log 2 + C₀ + expectedLoss m 0) / 2))
  let r₃ : ℝ := max 1 ((C₁ * C₂) ^ (2 / lambdaM m))
  have hr₃_ge1 : 1 ≤ r₃ := le_max_left 1 _
  refine ⟨r₃, lt_of_lt_of_le zero_lt_one hr₃_ge1,
    fun {Ω} _ {P} _ {X} hX hInd hlaw {t} ht n hn ↦ ?_⟩
  have ht1 : 1 ≤ t := hr₃_ge1.trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have ht2_pos : 0 < t / 2 := by linarith
  let ψ : ℝ → ℝ := fun x ↦ 0 - Real.log (1 + (x - t) ^ 2)
  have hψ_meas : Measurable ψ :=
    (continuous_const.sub (continuous_log_one_add_sq_sub t)).measurable
  have hexp_eq : ∀ x : ℝ, Real.exp (α * ψ x) = (1 + (x - t) ^ 2) ^ (-α) := fun x ↦ by
    dsimp [ψ]; rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
  have hexp_int : Integrable (fun x ↦ Real.exp (α * ψ x)) (pearsonVIIMeasure m 0 1) :=
    Integrable.of_bound
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub (continuous_log_one_add_sq_sub t)))).aestronglyMeasurable
      1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hexp_eq]
        exact Real.rpow_le_one_of_one_le_of_nonpos
          (by nlinarith [sq_nonneg (x - t)]) (by linarith))
  rw [empNegLogLik_le_eq_sum_ge X hn t _ 0,
    show 0 - (expectedLoss m 0 + (expectedLoss m t - expectedLoss m 0) / 2) =
      -(expectedLoss m t + expectedLoss m 0) / 2 by ring]
  have hcheb := exp_chebyshev_iid hX hInd hlaw hψ_meas hα hexp_int
    (-(expectedLoss m t + expectedLoss m 0) / 2) n
  have hint_le : ∫ x, Real.exp (α * ψ x) ∂pearsonVIIMeasure m 0 1 ≤
      C₁ * t ^ (-(4 * lambdaM m)) := by
    have hpt : ∀ x : ℝ, Real.exp (α * ψ x) ≤
        (Ioi (t / 2)).indicator (fun _ ↦ (1 : ℝ)) x + (t / 2) ^ (1 - 2 * m) := fun x ↦ by
      rw [hexp_eq]
      by_cases hx : x ∈ Ioi (t / 2)
      · rw [Set.indicator_of_mem hx]
        have h1 : (1 + (x - t) ^ 2) ^ (-α) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg (x - t)]) (by linarith)
        have h2 : 0 ≤ (t / 2) ^ (1 - 2 * m) := Real.rpow_nonneg ht2_pos.le _
        linarith
      · rw [Set.indicator_of_notMem hx, zero_add]
        have hx' : x ≤ t / 2 := not_lt.mp hx
        have h1 : (1 + (x - t) ^ 2) ^ (-α) ≤ ((t / 2) ^ 2) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
        rw [← Real.rpow_natCast (t / 2) 2, ← Real.rpow_mul ht2_pos.le,
          show (2 : ℕ) * -α = 1 - 2 * m by dsimp [α]; rw [lambdaM_apply]; norm_num; ring] at h1
        exact h1
    have h1 := integral_mono hexp_int
      (((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).add (integrable_const _)) hpt
    dsimp only [Pi.add_apply] at h1
    rw [integral_add ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
      (integrable_const _), integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
      mul_one, integral_const, probReal_univ, one_smul] at h1
    have hioi := pearsonVIIMeasure_Ioi_le hm ht2_pos
    calc ∫ x, Real.exp (α * ψ x) ∂pearsonVIIMeasure m 0 1
        ≤ (pearsonVIIConst m / (2 * m - 1) + 1) * (t / 2) ^ (1 - 2 * m) := by linarith
      _ = C₁ * t ^ (-(4 * lambdaM m)) := by rw [half_rpow_one_sub_two_m ht_pos]; dsimp [C₁]; ring
  have hexp_front : Real.exp (-α * (-(expectedLoss m t + expectedLoss m 0) / 2)) ≤
      C₂ * t ^ (2 * lambdaM m) := by
    have hF_le : expectedLoss m t ≤ Real.log 2 + 2 * Real.log t + C₀ := by
      have h1 := (abs_le.mp (hC₀ t ht_pos.le)).2
      have h2 := Real.log_le_log (by positivity) (by nlinarith : 1 + t ^ 2 ≤ 2 * t ^ 2)
      rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow] at h2
      push_cast at h2; linarith
    calc Real.exp (-α * (-(expectedLoss m t + expectedLoss m 0) / 2))
        ≤ Real.exp (α * ((Real.log 2 + C₀ + expectedLoss m 0) / 2) + α * Real.log t) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = C₂ * t ^ (2 * lambdaM m) := by
          rw [Real.exp_add, mul_comm α (Real.log t), ← Real.rpow_def_of_pos ht_pos]
  have hbase : Real.exp (-α * (-(expectedLoss m t + expectedLoss m 0) / 2)) *
      ∫ x, Real.exp (α * ψ x) ∂pearsonVIIMeasure m 0 1 ≤ t ^ (-(3 / 2) * lambdaM m) := by
    have h1 : 0 < pearsonVIIConst m / (2 * m - 1) :=
      div_pos (pearsonVIIConst_pos hm) (by linarith)
    have hC12 : C₁ * C₂ ≤ t ^ (lambdaM m / 2) := by
      have hpow := Real.rpow_le_rpow (by positivity) ((le_max_right 1 _).trans ht)
        (by positivity : 0 ≤ lambdaM m / 2)
      rwa [← Real.rpow_mul (by positivity),
        show 2 / lambdaM m * (lambdaM m / 2) = 1 by field_simp [hlam.ne'], Real.rpow_one] at hpow
    have hmul := mul_le_mul hexp_front hint_le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (by positivity)
    calc Real.exp (-α * (-(expectedLoss m t + expectedLoss m 0) / 2)) *
          ∫ x, Real.exp (α * ψ x) ∂pearsonVIIMeasure m 0 1
        ≤ (C₁ * C₂) * (t ^ (2 * lambdaM m) * t ^ (-(4 * lambdaM m))) := by linarith
      _ ≤ t ^ (lambdaM m / 2) * (t ^ (2 * lambdaM m) * t ^ (-(4 * lambdaM m))) :=
          mul_le_mul_of_nonneg_right hC12 (by positivity)
      _ = t ^ (-(3 / 2) * lambdaM m) := by
          rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; congr 1; ring
  calc P.real {ω | (n : ℝ) * (-(expectedLoss m t + expectedLoss m 0) / 2) ≤
          ∑ i ∈ Finset.range n, ψ (X i ω)}
      ≤ (t ^ (-(3 / 2) * lambdaM m)) ^ n :=
        hcheb.trans (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
          (integral_nonneg fun _ ↦ (Real.exp_pos _).le)) hbase n)
    _ = t ^ (-(3 / 2) * (n : ℝ) * lambdaM m) := by
        rw [← Real.rpow_natCast (t ^ (-(3 / 2) * lambdaM m)) n, ← Real.rpow_mul ht_pos.le]
        congr 1; ring

/-- Pointwise polynomial tail bound for `empNegLogLik` (Lemma `lem:pre-interporation-tail-2`). -/
theorem empNegLogLik_pointwise_poly_tail {m : ℝ} (hm : 1 / 2 < m) :
    ∃ r₃ : ℝ, 0 < r₃ ∧ ∃ c₁₁ : ℝ, 0 < c₁₁ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
        ∀ {t : ℝ}, r₃ ≤ t → ∀ n : ℕ, 1 ≤ n →
          P.real {ω | empNegLogLik X n t ω ≤
              expectedLoss m 0 + (expectedLoss m t - expectedLoss m 0) / 2} ≤
            c₁₁ * t ^ (-(n : ℝ) * lambdaM m) := by
  obtain ⟨r₃, _, hr₃⟩ := empNegLogLik_pointwise_poly_tail_sharp hm
  have hlam : 0 < lambdaM m := by rw [lambdaM_apply]; linarith
  refine ⟨max r₃ 1, lt_of_lt_of_le zero_lt_one (le_max_right r₃ 1), 1, zero_lt_one,
    fun {Ω} _ {P} _ {X} hX hInd hlaw {t} ht n hn ↦ ?_⟩
  rw [one_mul]
  exact (hr₃ hX hInd hlaw ((le_max_left r₃ 1).trans ht) n hn).trans
    (Real.rpow_le_rpow_of_exponent_le ((le_max_right r₃ 1).trans ht)
      (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith))

/-- Sharper outer-region polynomial tail bound for `empNegLogLik` on `[r, ∞)` with leading
constant `1 / 4` and exponent `-n * lambdaM m`. -/
theorem empNegLogLik_inf_poly_tail_sharp {m : ℝ} (hm : 1 / 2 < m) :
    ∃ r₄ : ℝ, 0 < r₄ ∧ ∃ N₁ : ℕ, 1 ≤ N₁ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
        ∀ {r : ℝ}, r₄ ≤ r → ∀ n : ℕ, N₁ ≤ n →
          P.real {ω | ∃ t : ℝ, r ≤ t ∧ empNegLogLik X n t ω < expectedLoss m 0 + deltaM m r} ≤
            (1 / 4) * r ^ (-(n : ℝ) * lambdaM m) := by
  obtain ⟨r₃, _, hr₃⟩ := empNegLogLik_pointwise_poly_tail_sharp hm
  have hlam : 0 < lambdaM m := by rw [lambdaM_apply]; linarith
  have hdelta_atTop : Tendsto (deltaM m) atTop atTop := by
    have hlog : Tendsto (fun r : ℝ ↦ Real.log (1 + r ^ 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun r ↦ by
        dsimp only [id_eq]; nlinarith [sq_nonneg (r - 1)]) tendsto_id)
    have hF : Tendsto (expectedLoss m) atTop atTop :=
      ((expectedLoss_sub_log_tendsto_zero hm).add_atTop hlog).congr fun r ↦ by ring
    exact ((hF.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)).congr
      fun r ↦ (deltaM_apply m r).symm
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hdelta_atTop.eventually_ge_atTop 1)
  let r₄ : ℝ := max (max r₃ 4) R₁
  let N₁ : ℕ := max 1 (Nat.ceil (4 / lambdaM m))
  refine ⟨r₄, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4)
    ((le_max_right r₃ 4).trans (le_max_left _ _)), N₁, le_max_left 1 _,
    fun {Ω} _ {P} _ {X} hX hInd hlaw {r} hr n hn ↦ ?_⟩
  have hr_r₃ : r₃ ≤ r := ((le_max_left r₃ 4).trans (le_max_left _ _)).trans hr
  have hr4 : 4 ≤ r := ((le_max_right r₃ 4).trans (le_max_left _ _)).trans hr
  have hr_pos : 0 < r := by linarith
  have hδ1 : 1 ≤ deltaM m r := hR₁ r ((le_max_right _ _).trans hr)
  have hδ_pos : 0 < deltaM m r := lt_of_lt_of_le zero_lt_one hδ1
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hn_lam : 4 ≤ (n : ℝ) * lambdaM m :=
    (div_le_iff₀ hlam).mp ((Nat.le_ceil (4 / lambdaM m)).trans
      (by exact_mod_cast ((le_max_right 1 _).trans hn)))
  set δ : ℝ := deltaM m r
  set p : ℝ := (3 / 2) * (n : ℝ) * lambdaM m
  let A : ℕ → Set Ω := fun k ↦
    {ω | empNegLogLik X n (r + ((k : ℝ) + 1) * δ) ω ≤ expectedLoss m 0 + 2 * δ}
  have hsub : {ω | ∃ t : ℝ, r ≤ t ∧ empNegLogLik X n t ω < expectedLoss m 0 + δ} ⊆
      ⋃ k : ℕ, A k := by
    simpa [A, add_assoc, two_mul] using
      empNegLogLik_inf_Ici_subset_iUnion X n (r := r) (a := expectedLoss m 0 + δ) hδ_pos
  have hterm : ∀ k : ℕ, P.real (A k) ≤ (r + ((k : ℝ) + 1) * δ) ^ (-p) := fun k ↦ by
    set tk : ℝ := r + ((k : ℝ) + 1) * δ
    have hrtk : r ≤ tk := by dsimp [tk]; nlinarith
    have hmono := (strictMonoOn_expectedLoss_Ici hm).monotoneOn
      (mem_Ici.mpr hr_pos.le) (mem_Ici.mpr (hr_pos.le.trans hrtk)) hrtk
    have h2δ : 2 * δ ≤ (expectedLoss m tk - expectedLoss m 0) / 2 := by
      dsimp [δ]; rw [deltaM_apply]; linarith
    have hsubA : A k ⊆ {ω | empNegLogLik X n tk ω ≤
        expectedLoss m 0 + (expectedLoss m tk - expectedLoss m 0) / 2} := fun ω hω ↦ by
      dsimp only [A, mem_ofPred_eq] at hω
      exact le_trans hω (by linarith)
    rw [show -p = -(3 / 2) * (n : ℝ) * lambdaM m by dsimp [p]; ring]
    exact (measureReal_mono hsubA).trans (hr₃ hX hInd hlaw (hr_r₃.trans hrtk) n hn1)
  obtain ⟨hsumm, htsum⟩ := tsum_shift_rpow_neg_le hr_pos hδ_pos
    (show 1 < p by change 1 < (3 / 2) * (n : ℝ) * lambdaM m; linarith)
  calc P.real {ω | ∃ t : ℝ, r ≤ t ∧ empNegLogLik X n t ω < expectedLoss m 0 + deltaM m r}
      ≤ r ^ (1 - p) / (δ * (p - 1)) :=
        ((measureReal_mono hsub).trans (measureReal_iUnion_le_tsum hterm hsumm)).trans htsum
    _ ≤ r ^ (1 - p) := div_le_self (Real.rpow_nonneg hr_pos.le _) (by dsimp [p]; nlinarith)
    _ ≤ r ^ (-(n : ℝ) * lambdaM m - 1) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [p]; linarith)
    _ = r ^ (-(1 : ℝ)) * r ^ (-(n : ℝ) * lambdaM m) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
    _ ≤ (1 / 4) * r ^ (-(n : ℝ) * lambdaM m) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr_pos.le _)
        rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hr4

/-- Outer-region polynomial tail bound for `empNegLogLik` on `[r, ∞)` (Lemma
`lem:interpolation-tail-2`). -/
theorem empNegLogLik_inf_poly_tail {m : ℝ} (hm : 1 / 2 < m) :
    ∃ r₄ : ℝ, 0 < r₄ ∧ ∃ c₁₂ : ℝ, 0 < c₁₂ ∧ ∃ N₁ : ℕ, 1 ≤ N₁ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
        ∀ {r : ℝ}, r₄ ≤ r → ∀ n : ℕ, N₁ ≤ n →
          P.real {ω | ∃ t : ℝ, r ≤ t ∧ empNegLogLik X n t ω < expectedLoss m 0 + deltaM m r} ≤
            c₁₂ * r ^ (-(n : ℝ) * lambdaM m / 2) := by
  obtain ⟨r₄, _, N₁, hN₁, hr₄⟩ := empNegLogLik_inf_poly_tail_sharp hm
  have hlam : 0 < lambdaM m := by rw [lambdaM_apply]; linarith
  refine ⟨max r₄ 1, lt_of_lt_of_le zero_lt_one (le_max_right r₄ 1), 1 / 4, by norm_num, N₁, hN₁,
    fun {Ω} _ {P} _ {X} hX hInd hlaw {r} hr n hn ↦ ?_⟩
  exact (hr₄ hX hInd hlaw ((le_max_left r₄ 1).trans hr) n hn).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      ((le_max_right r₄ 1).trans hr) (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith))
      (by norm_num))

/-- Sharper polynomial upper-tail bound for `empNegLogLik` at the origin with leading factor
`1 / 4` and exact exponent `cMPrime m`. -/
theorem empNegLogLik_zero_poly_tail_quarter {m : ℝ} (hm : 1 / 2 < m) :
    ∃ r₅ : ℝ, 0 < r₅ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
        ∀ {r : ℝ}, r₅ ≤ r → ∀ n : ℕ, 1 ≤ n →
          P.real {ω | expectedLoss m 0 + deltaM m r ≤ empNegLogLik X n 0 ω} ≤
            (1 / 4) * r ^ (-(n : ℝ) * cMPrime m) := by
  have : IsProbabilityMeasure (pearsonVIIMeasure m 0 1) :=
    isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
  have hlam : 0 < lambdaM m := by rw [lambdaM_apply]; linarith
  have hlam'_pos : 0 < lambdaMPrime m := by
    rw [lambdaMPrime_apply]; exact lt_min zero_lt_one (by linarith)
  have hlam'_le1 : lambdaMPrime m ≤ 1 := by rw [lambdaMPrime_apply]; exact min_le_left _ _
  have hlam'_le : lambdaMPrime m ≤ lambdaM m := by
    rw [lambdaMPrime_apply, lambdaM_apply, show (2 * m - 1) / 4 = (m - 1 / 2) / 2 by ring]
    exact min_le_right _ _
  have hc'_pos : 0 < cMPrime m := by rw [cMPrime_apply]; nlinarith
  have hc'_lt : cMPrime m < lambdaM m := by rw [cMPrime_apply]; nlinarith
  set α : ℝ := cMPrime m + lambdaM m
  have hα_pos : 0 < α := by positivity
  have hint_rpow : Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ α) (pearsonVIIMeasure m 0 1) := by
    simpa using integrable_one_add_sq_rpow_pearsonVIIMeasure hm
      (by have : m - 1 / 2 = 2 * lambdaM m := by rw [lambdaM_apply]; ring
          linarith : α < m - 1 / 2) 0
  set M : ℝ := ∫ x, (1 + x ^ 2) ^ α ∂pearsonVIIMeasure m 0 1
  have hM_pos : 0 < M := by
    have hconst : (1 : ℝ) = ∫ _x, (1 : ℝ) ∂pearsonVIIMeasure m 0 1 := by
      rw [integral_const, probReal_univ, one_smul]
    have h1 : (1 : ℝ) ≤ M := hconst.trans_le
      (integral_mono (integrable_const _) hint_rpow
        fun x ↦ Real.one_le_rpow (by nlinarith [sq_nonneg x]) hα_pos.le)
    linarith
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((expectedLoss_sub_log_tendsto_zero hm).eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  let K : ℝ := M * Real.exp (-α * ((3 / 4) * expectedLoss m 0 - 1 / 4))
  set η : ℝ := (lambdaM m - cMPrime m) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let r₅ : ℝ := max (max R₀ 1) ((4 * K) ^ (1 / η))
  have hr₅_ge1 : 1 ≤ r₅ := (le_max_right R₀ 1).trans (le_max_left _ _)
  refine ⟨r₅, lt_of_lt_of_le zero_lt_one hr₅_ge1,
    fun {Ω} _ {P} _ {X} hX hInd hlaw {r} hr n hn ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (hr₅_ge1.trans hr)
  let ψ : ℝ → ℝ := fun x ↦ Real.log (1 + x ^ 2) - 0
  have hψ_meas : Measurable ψ :=
    ((by simpa using continuous_log_one_add_sq_sub 0 :
      Continuous fun x : ℝ ↦ Real.log (1 + x ^ 2)).sub continuous_const).measurable
  have hexp_eq : ∀ x : ℝ, Real.exp (α * ψ x) = (1 + x ^ 2) ^ α := fun x ↦ by
    dsimp [ψ]; rw [sub_zero, Real.rpow_def_of_pos (by positivity), mul_comm]
  have hexp_int : Integrable (fun x ↦ Real.exp (α * ψ x)) (pearsonVIIMeasure m 0 1) := by
    simpa [hexp_eq] using hint_rpow
  rw [empNegLogLik_zero_ge_eq_sum_ge X hn (expectedLoss m 0 + deltaM m r) 0, sub_zero]
  have hcheb := exp_chebyshev_iid hX hInd hlaw hψ_meas hα_pos hexp_int
    (expectedLoss m 0 + deltaM m r) n
  have hF_ge : 2 * Real.log r - 1 ≤ expectedLoss m r := by
    have hball := hR₀ r (((le_max_left R₀ 1).trans (le_max_left _ _)).trans hr)
    rw [Real.dist_eq, sub_zero, abs_lt] at hball
    have hlog : 2 * Real.log r ≤ Real.log (1 + r ^ 2) := by
      rw [show 2 * Real.log r = Real.log (r ^ 2) by rw [Real.log_pow]; push_cast; ring]
      exact Real.log_le_log (by positivity) (by linarith)
    linarith
  have hthresh : (3 / 4) * expectedLoss m 0 - 1 / 4 + (1 / 2) * Real.log r ≤
      expectedLoss m 0 + deltaM m r := by rw [deltaM_apply]; linarith
  have hbase : Real.exp (-α * (expectedLoss m 0 + deltaM m r)) *
      ∫ x, Real.exp (α * ψ x) ∂pearsonVIIMeasure m 0 1 ≤ (1 / 4) * r ^ (-cMPrime m) := by
    rw [show ∫ x, Real.exp (α * ψ x) ∂pearsonVIIMeasure m 0 1 = M by simp_rw [hexp_eq]; rfl]
    have h1 : Real.exp (-α * (expectedLoss m 0 + deltaM m r)) * M ≤ K * r ^ (-(α / 2)) := by
      calc Real.exp (-α * (expectedLoss m 0 + deltaM m r)) * M
          ≤ Real.exp (-α * ((3 / 4) * expectedLoss m 0 - 1 / 4 + (1 / 2) * Real.log r)) * M :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hM_pos.le
        _ = K * Real.exp (Real.log r * (-(α / 2))) := by
            rw [mul_add, Real.exp_add,
              show -α * (1 / 2 * Real.log r) = Real.log r * (-(α / 2)) by ring]
            dsimp [K]; ring
        _ = K * r ^ (-(α / 2)) := by rw [← Real.rpow_def_of_pos hr_pos]
    have h4K : 4 * K ≤ r ^ η := by
      have hpow := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hr) hη_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hη_pos.ne', Real.rpow_one] at hpow
    have hK_le : K * r ^ (-η) ≤ 1 / 4 := by
      rw [Real.rpow_neg hr_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hr_pos _)]
      linarith
    have hdecomp : K * r ^ (-(α / 2)) = (K * r ^ (-η)) * r ^ (-cMPrime m) := by
      rw [mul_assoc K (r ^ (-η)) (r ^ (-cMPrime m)), ← Real.rpow_add hr_pos]
      congr 2; dsimp [α, η]; ring
    exact (h1.trans_eq hdecomp).trans
      (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hr_pos.le _))
  calc P.real {ω | (n : ℝ) * (expectedLoss m 0 + deltaM m r) ≤
          ∑ i ∈ Finset.range n, ψ (X i ω)}
      ≤ ((1 / 4) * r ^ (-cMPrime m)) ^ n :=
        hcheb.trans (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
          (integral_nonneg fun _ ↦ (Real.exp_pos _).le)) hbase n)
    _ = (1 / 4 : ℝ) ^ n * r ^ (-(n : ℝ) * cMPrime m) := by
        rw [mul_pow, ← Real.rpow_natCast (r ^ (-cMPrime m)) n, ← Real.rpow_mul hr_pos.le]
        congr 2; ring
    _ ≤ (1 / 4) * r ^ (-(n : ℝ) * cMPrime m) :=
        mul_le_mul_of_nonneg_right
          (by simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hn)
          (Real.rpow_nonneg hr_pos.le _)

/-- Polynomial upper-tail bound for `empNegLogLik` at the origin with exact exponent `cMPrime m`
(Lemma `lem:origin-small-2`). -/
theorem empNegLogLik_zero_poly_tail {m : ℝ} (hm : 1 / 2 < m) :
    ∃ r₅ : ℝ, 0 < r₅ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
        ∀ {r : ℝ}, r₅ < r → ∀ n : ℕ, 1 ≤ n →
          P.real {ω | expectedLoss m 0 + deltaM m r ≤ empNegLogLik X n 0 ω} ≤
            r ^ (-(n : ℝ) * cMPrime m) := by
  obtain ⟨r₅, hr₅_pos, hr₅⟩ := empNegLogLik_zero_poly_tail_quarter hm
  refine ⟨r₅, hr₅_pos, fun {Ω} _ {P} _ {X} hX hInd hlaw {r} hr n hn ↦ ?_⟩
  have hq := hr₅ hX hInd hlaw hr.le n hn
  have hnn : 0 ≤ r ^ (-(n : ℝ) * cMPrime m) := Real.rpow_nonneg (hr₅_pos.trans hr).le _
  linarith

end PolynomialTailBounds

end Papers.arxiv_2511_03535

end
