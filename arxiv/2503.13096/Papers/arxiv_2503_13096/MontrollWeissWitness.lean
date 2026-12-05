module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cypres Verbeeck and Nikolaos Sfakianakis,
"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic Systems",
arXiv:2503.13096 (v1), https://arxiv.org/abs/2503.13096. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv-2503.13096/README.md.
-/

public import Papers.arxiv_2503_13096.MontrollWeiss

import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Compound-Exponential Erlang Witness for the Montroll–Weiss Equation

Constructs an explicit, closed-form continuous-time random walk
(`exists_ctrw_montrollWeiss_witness`) with unit-rate exponential initial, jump, and
waiting-time densities
$p_0 = w = \eta = \mathbf{1}_{(0, \infty)} \mathrm{e}^{-\cdot}$, Erlang arrival flux
$j(x, t) = \sum_{n=0}^\infty \mathrm{erlangPDF}_{n+1}(x)\,\mathrm{erlangPDF}_n(t)$, and master
probability density
$p(x, t) = \sum_{n=0}^\infty \mathrm{erlangPDF}_n(x)\,\mathrm{erlangPDF}_n(t)$, verifying that all
standing hypotheses of `Papers.«arxiv-2503.13096».fourierLaplace_eq_montrollWeissTransform` in
Section 2.2 of Verbeeck and Sfakianakis (`arXiv:2503.13096v1`) hold jointly on genuine probability
densities for every $k \in \mathbb{R}$ and $\mathrm{Re}(s) > 0$.

## Main declarations

* `Papers.«arxiv-2503.13096».exists_ctrw_montrollWeiss_witness`: joint non-vacuity witness for
  `fourierLaplace_eq_montrollWeissTransform`.

## Source correspondence

* `\label{massprob}`–`\label{MontrollWeiss}` (`ex_article.tex`, lines 281–389):
  `exists_ctrw_montrollWeiss_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_13096

open Filter MeasureTheory Set
open scoped Convolution ENNReal NNReal Nat Topology

private lemma norm_cexp_neg_I_mul_mul' (k x : ℝ) :
    ‖Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ)))‖ = 1 := by
  rw [show -(Complex.I * (k : ℂ) * (x : ℂ)) = -Complex.I * ((k * x : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp]
  simp

private def erlangPDF (n : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then x ^ n / (n ! : ℝ) * Real.exp (-x) else 0

private lemma erlangPDF_nonneg (n : ℕ) (x : ℝ) : 0 ≤ erlangPDF n x := by
  dsimp only [erlangPDF]; split_ifs <;> positivity

private lemma measurable_erlangPDF (n : ℕ) : Measurable (erlangPDF n) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma hasSum_erlangPDF {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ erlangPDF n x) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp x).mul_right (Real.exp (-x))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  exact h.congr fun n ↦ by simp [erlangPDF, hx]

private lemma summable_erlangPDF (x : ℝ) : Summable (fun n : ℕ ↦ erlangPDF n x) := by
  by_cases hx : 0 < x
  · exact (hasSum_erlangPDF hx).summable
  · exact summable_zero.congr fun n ↦ by simp [erlangPDF, hx]

private lemma erlangPDF_le_one (n : ℕ) (x : ℝ) : erlangPDF n x ≤ 1 := by
  by_cases hx : 0 < x
  · rw [← (hasSum_erlangPDF hx).tsum_eq]
    exact Summable.le_tsum (hasSum_erlangPDF hx).summable n fun m _ ↦ erlangPDF_nonneg m x
  · simp [erlangPDF, hx]

private lemma erlangPDF_conv (n : ℕ) (v : ℝ) :
    (∫ u : ℝ, erlangPDF n (v - u) * erlangPDF 0 u) = erlangPDF (n + 1) v := by
  by_cases hv : 0 < v
  · have hind : (fun u : ℝ ↦ erlangPDF n (v - u) * erlangPDF 0 u) =
        Set.indicator (Ioo 0 v) (fun u ↦ Real.exp (-v) / (n ! : ℝ) * (v - u) ^ n) := by
      ext u
      by_cases hmem : u ∈ Ioo 0 v
      · rw [Set.indicator_of_mem hmem]
        have hu : 0 < u := hmem.1
        have hvu : 0 < v - u := sub_pos.mpr hmem.2
        dsimp only [erlangPDF]
        simp only [hu, hvu, ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          one_mul]
        rw [mul_assoc, ← Real.exp_add, show -(v - u) + -u = -v by ring]; ring
      · rw [Set.indicator_of_notMem hmem]
        by_cases hu : 0 < u
        · have hvu : ¬ 0 < v - u := fun hsub ↦ hmem ⟨hu, sub_pos.mp hsub⟩
          simp [erlangPDF, hu, hvu]
        · simp [erlangPDF, hu]
    rw [hind, integral_indicator measurableSet_Ioo, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv.le]
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) v,
        HasDerivAt (fun s : ℝ ↦ -(v - s) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) ((v - u) ^ n) u :=
      fun u _ ↦ by
        have h1 := (((hasDerivAt_const u v).sub (hasDerivAt_id u)).pow (n + 1)).neg.div_const
          ((n + 1 : ℕ) : ℝ)
        exact h1.congr_deriv (by
          dsimp only [Pi.sub_apply, id_eq]
          rw [Nat.add_sub_cancel]
          have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          field_simp [hne]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 v)]
    simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, neg_zero, zero_div, sub_zero, zero_sub, erlangPDF, hv, ↓reduceIte,
      Nat.factorial_succ, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  · have h0 : ∀ u : ℝ, erlangPDF n (v - u) * erlangPDF 0 u = 0 := fun u ↦ by
      dsimp only [erlangPDF]
      by_cases hu : 0 < u
      · have hvu : ¬ 0 < v - u := by linarith [not_lt.mp hv]
        simp [hu, hvu]
      · simp [hu]
    simp_rw [h0]; simp [erlangPDF, hv]

private lemma integrable_erlangPDF_zero : Integrable (erlangPDF 0) volume := by
  have heq : erlangPDF 0 = Set.indicator (Ioi 0) (fun x ↦ Real.exp (-x)) := by
    ext x; simp [erlangPDF, Set.indicator]
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ioi 0) volume := by
    simpa using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr zero_lt_one) 0
  exact heq ▸ hint.integrable_indicator measurableSet_Ioi

private lemma integral_Ioi_exp_neg (a : ℝ) :
    (∫ x in Ioi a, Real.exp (-x)) = Real.exp (-a) := by
  have hd : ∀ x ∈ Ici a, HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-x)) x :=
    fun x _ ↦ (((hasDerivAt_neg x).exp).neg).congr_deriv (by ring)
  have ht : Tendsto (fun u : ℝ ↦ -Real.exp (-u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  linarith [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ ↦ (Real.exp_pos _).le) ht]

private lemma integral_erlangPDF_zero : (∫ x : ℝ, erlangPDF 0 x) = 1 := by
  have heq : erlangPDF 0 = Set.indicator (Ioi 0) (fun x ↦ Real.exp (-x)) := by
    ext x; simp [erlangPDF, Set.indicator]
  rw [heq, integral_indicator measurableSet_Ioi, integral_Ioi_exp_neg 0, neg_zero, Real.exp_zero]

private lemma integrable_erlangPDF_mul_zero (m : ℕ) (w : ℝ) :
    Integrable (fun u : ℝ ↦ erlangPDF m (w - u) * erlangPDF 0 u) volume :=
  integrable_erlangPDF_zero.mono'
    (((measurable_erlangPDF m).comp (measurable_const.sub measurable_id)).mul
      (measurable_erlangPDF 0)).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (erlangPDF_nonneg _ _) (erlangPDF_nonneg _ _))]
      exact mul_le_of_le_one_left (erlangPDF_nonneg _ _) (erlangPDF_le_one _ _))

private lemma integrable_and_integral_erlangPDF (n : ℕ) :
    Integrable (erlangPDF n) volume ∧ ∫ x : ℝ, erlangPDF n x = 1 := by
  induction n with
  | zero => exact ⟨integrable_erlangPDF_zero, integral_erlangPDF_zero⟩
  | succ n ih =>
    have hconv_eq : ∀ v : ℝ, (erlangPDF n ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] erlangPDF 0) v =
        erlangPDF (n + 1) v := fun v ↦ by
      rw [convolution_mul_swap, erlangPDF_conv n v]
    have hconv_int : Integrable (erlangPDF n ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] erlangPDF 0)
        volume :=
      ih.1.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) integrable_erlangPDF_zero
    refine ⟨hconv_int.congr (ae_of_all _ hconv_eq), ?_⟩
    rw [← integral_congr_ae (ae_of_all _ hconv_eq),
      integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ) ih.1 integrable_erlangPDF_zero,
      ContinuousLinearMap.mul_apply', ih.2, integral_erlangPDF_zero, one_mul]

private lemma integrable_and_integral_tsum_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} (hF_meas : ∀ n, Measurable (F n)) (hF_int : ∀ n, Integrable (F n) μ)
    (hF_nn : ∀ n a, 0 ≤ F n a) (hpt : ∀ a, Summable (fun n ↦ F n a))
    (hsum : Summable (fun n ↦ ∫ a, F n a ∂μ)) :
    Measurable (fun a ↦ ∑' n, F n a) ∧ Integrable (fun a ↦ ∑' n, F n a) μ ∧
      ∫ a, (∑' n, F n a) ∂μ = ∑' n, ∫ a, F n a ∂μ := by
  have hm : Measurable (fun a ↦ ∑' n, F n a) :=
    measurable_of_tendsto_metrizable (fun _ ↦ Finset.measurable_sum _ fun n _ ↦ hF_meas n)
      (tendsto_pi_nhds.mpr fun a ↦ (hpt a).hasSum.tendsto_sum_nat)
  have hsum_norm : Summable (fun n ↦ ∫ a, ‖F n a‖ ∂μ) :=
    hsum.congr fun n ↦ integral_congr_ae
      (ae_of_all _ fun a ↦ (Real.norm_of_nonneg (hF_nn n a)).symm)
  have hint : Integrable (fun a ↦ ∑' n, F n a) μ := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hen : ∀ a : α, ‖∑' n, F n a‖ₑ = ∑' n, ENNReal.ofReal (F n a) := fun a ↦ by
      rw [Real.eNorm_eq_ofReal (tsum_nonneg fun n ↦ hF_nn n a),
        ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hF_nn n a) (hpt a)]
    simp_rw [hen]
    rw [lintegral_tsum fun n ↦ (hF_meas n).ennreal_ofReal.aemeasurable]
    have hterm : ∀ n, (∫⁻ a, ENNReal.ofReal (F n a) ∂μ) = ENNReal.ofReal (∫ a, F n a ∂μ) :=
      fun n ↦ (ofReal_integral_eq_lintegral_ofReal (hF_int n) (ae_of_all _ (hF_nn n))).symm
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg (hF_nn n)) hsum]
    exact ENNReal.ofReal_lt_top
  exact ⟨hm, hint, (integral_tsum_of_summable_integral_norm hF_int hsum_norm).symm⟩

private def erlangFlux (x t : ℝ) : ℝ := ∑' n : ℕ, erlangPDF (n + 1) x * erlangPDF n t

private def erlangMaster (x t : ℝ) : ℝ := ∑' n : ℕ, erlangPDF n x * erlangPDF n t

private lemma summable_erlang_pair (f : ℕ → ℕ) (x t : ℝ) :
    Summable (fun n : ℕ ↦ erlangPDF (f n) x * erlangPDF n t) :=
  (summable_erlangPDF t).of_nonneg_of_le (fun _ ↦ mul_nonneg (erlangPDF_nonneg _ _)
    (erlangPDF_nonneg _ _)) fun _ ↦ mul_le_of_le_one_left (erlangPDF_nonneg _ _)
    (erlangPDF_le_one _ _)

private lemma measurable_erlangFlux : Measurable (Function.uncurry erlangFlux) :=
  measurable_of_tendsto_metrizable
    (fun _ ↦ Finset.measurable_sum _ fun n _ ↦
      ((measurable_erlangPDF (n + 1)).comp measurable_fst).mul
        ((measurable_erlangPDF n).comp measurable_snd))
    (tendsto_pi_nhds.mpr fun p ↦
      (summable_erlang_pair (fun n ↦ n + 1) p.1 p.2).hasSum.tendsto_sum_nat)

private lemma erlangFlux_nonneg (x t : ℝ) : 0 ≤ erlangFlux x t :=
  tsum_nonneg fun _ ↦ mul_nonneg (erlangPDF_nonneg _ _) (erlangPDF_nonneg _ _)

private lemma integrable_and_integral_erlangFlux_fst (t : ℝ) :
    Integrable (fun x ↦ erlangFlux x t) volume ∧
      ∫ x : ℝ, erlangFlux x t = ∑' n : ℕ, erlangPDF n t := by
  have h := integrable_and_integral_tsum_nonneg (μ := volume)
    (F := fun n x ↦ erlangPDF (n + 1) x * erlangPDF n t)
    (fun n ↦ (measurable_erlangPDF (n + 1)).mul_const _)
    (fun n ↦ (integrable_and_integral_erlangPDF (n + 1)).1.mul_const _)
    (fun _ _ ↦ mul_nonneg (erlangPDF_nonneg _ _) (erlangPDF_nonneg _ _))
    (fun x ↦ summable_erlang_pair (fun n ↦ n + 1) x t)
    ((summable_erlangPDF t).congr fun n ↦ by
      rw [integral_mul_const, (integrable_and_integral_erlangPDF (n + 1)).2, one_mul])
  refine ⟨h.2.1, h.2.2.trans (tsum_congr fun n ↦ ?_)⟩
  rw [integral_mul_const, (integrable_and_integral_erlangPDF (n + 1)).2, one_mul]

private lemma lintegral_erlangFlux_fst_le_one (t : ℝ) :
    (∫⁻ x : ℝ, ‖erlangFlux x t‖ₑ) ≤ 1 := by
  have h := integrable_and_integral_erlangFlux_fst t
  have hen : ∀ x : ℝ, ‖erlangFlux x t‖ₑ = ENNReal.ofReal (erlangFlux x t) := fun x ↦
    Real.eNorm_eq_ofReal (erlangFlux_nonneg x t)
  simp_rw [hen]
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ fun x ↦ erlangFlux_nonneg x t),
    h.2, ENNReal.ofReal_le_one]
  by_cases ht : 0 < t
  · exact (hasSum_erlangPDF ht).tsum_eq.le
  · have h0 : ∀ n, erlangPDF n t = 0 := fun n ↦ by simp [erlangPDF, ht]
    simp [h0]

/-- **Joint non-vacuity witness for `fourierLaplace_eq_montrollWeissTransform`**: the unit-rate
exponential CTRW ($p_0 = w = \eta = \mathbf{1}_{(0, \infty)} e^{-\cdot}$, Erlang arrival flux
$j(x, t) = \sum_{n=0}^\infty \mathrm{erlangPDF}_{n+1}(x)\,\mathrm{erlangPDF}_n(t)$, and master
density $p(x, t) = \sum_{n=0}^\infty \mathrm{erlangPDF}_n(x)\,\mathrm{erlangPDF}_n(t)$) satisfies
every standing hypothesis of `fourierLaplace_eq_montrollWeissTransform` jointly for all
$k \in \mathbb{R}$ and $\mathrm{Re}(s) > 0$. -/
theorem exists_ctrw_montrollWeiss_witness :
    ∃ (p₀ w η : ℝ → ℝ) (j p : ℝ → ℝ → ℝ),
      (∀ x, 0 ≤ p₀ x) ∧ Integrable p₀ volume ∧ (∫ x : ℝ, p₀ x = 1) ∧
      (∀ y, 0 ≤ w y) ∧ Integrable w volume ∧ (∫ y : ℝ, w y = 1) ∧
      (∀ τ > 0, 0 ≤ η τ) ∧ IntegrableOn η (Ioi 0) volume ∧ (∫ τ in Ioi (0 : ℝ), η τ = 1) ∧
      (∀ t > 0, ∀ x : ℝ, p x t = ctrwMasterRHS p₀ (fun y τ ↦ w y * η τ) j x t) ∧
      (∀ t > 0, ∀ x : ℝ, j x t = ctrwFluxRHS p₀ (fun y τ ↦ w y * η τ) j x t) ∧
      (∀ k : ℝ, ∀ s : ℂ, 0 < s.re →
        fourierLaplace p k s = montrollWeissTransform p₀ w η k s) := by
  let e₀ : ℝ → ℝ := erlangPDF 0
  have he₀_int : Integrable e₀ volume := integrable_erlangPDF_zero
  have he₀_one : ∫ x : ℝ, e₀ x = 1 := integral_erlangPDF_zero
  have he₀_Ioi_int : IntegrableOn e₀ (Ioi 0) volume := he₀_int.integrableOn
  have he₀_Ioi_one : ∫ τ in Ioi (0 : ℝ), e₀ τ = 1 := by
    rw [← he₀_one]
    have hind : Set.indicator (Ioi 0) e₀ = e₀ := by
      ext τ; by_cases hτ : 0 < τ <;> simp [Set.indicator, e₀, erlangPDF, hτ]
    rw [← integral_indicator measurableSet_Ioi, hind]
  have hsurv : ∀ τ > (0 : ℝ), survivalProb (fun y u ↦ e₀ y * e₀ u) τ = e₀ τ := fun τ hτ ↦ by
    rw [survivalProb_mul he₀_one]
    have heq : EqOn e₀ (fun u ↦ Real.exp (-u)) (Ioi τ) := fun u (hu : τ < u) ↦ by
      have hpos : 0 < u := hτ.trans hu
      simp [e₀, erlangPDF, hpos]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_Ioi_exp_neg τ]
    simp [e₀, erlangPDF, hτ]
  have hconv_Ioo : ∀ (n : ℕ) {t : ℝ}, 0 < t →
      (∫ τ in Ioo 0 t, erlangPDF n (t - τ) * e₀ τ) = erlangPDF (n + 1) t := fun n {t} ht ↦ by
    rw [← erlangPDF_conv n t, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    by_cases hmem : τ ∈ Ioo 0 t
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      by_cases h1 : 0 < τ
      · have h2 : ¬ 0 < t - τ := fun hsub ↦ hmem ⟨h1, sub_pos.mp hsub⟩
        simp [erlangPDF, h2]
      · simp [erlangPDF, h1]
  have hp_eq : ∀ t > 0, ∀ x : ℝ,
      erlangMaster x t = ctrwMasterRHS e₀ (fun y τ ↦ e₀ y * e₀ τ) erlangFlux x t :=
    fun t ht x ↦ by
      rw [ctrwMasterRHS_def, hsurv t ht]
      have hcongr : EqOn (fun τ ↦ erlangFlux x (t - τ) * survivalProb (fun y u ↦ e₀ y * e₀ u) τ)
          (fun τ ↦ ∑' n : ℕ, erlangPDF (n + 1) x * (erlangPDF n (t - τ) * e₀ τ)) (Ioo 0 t) :=
        fun τ hτ ↦ by
          dsimp only; rw [hsurv τ hτ.1]; dsimp only [erlangFlux]; rw [← tsum_mul_right]
          exact tsum_congr fun _ ↦ mul_assoc _ _ _
      have hts := integrable_and_integral_tsum_nonneg (μ := volume.restrict (Ioo 0 t))
        (F := fun n τ ↦ erlangPDF (n + 1) x * (erlangPDF n (t - τ) * e₀ τ))
        (fun n ↦ measurable_const.mul
          (((measurable_erlangPDF n).comp (measurable_const.sub measurable_id)).mul
            (measurable_erlangPDF 0)))
        (fun n ↦ (integrable_erlangPDF_mul_zero n t).integrableOn.const_mul _)
        (fun _ _ ↦ mul_nonneg (erlangPDF_nonneg _ _)
          (mul_nonneg (erlangPDF_nonneg _ _) (erlangPDF_nonneg _ _)))
        (fun τ ↦ ((summable_erlang_pair (fun n ↦ n + 1) x (t - τ)).mul_right (e₀ τ)).congr
          fun _ ↦ mul_assoc _ _ _)
        (by
          have hs : Summable (fun n : ℕ ↦ erlangPDF (n + 1) x * erlangPDF (n + 1) t) :=
            (summable_erlang_pair id x t).comp_injective Nat.succ_injective
          exact hs.congr fun n ↦ by rw [integral_const_mul, hconv_Ioo n ht])
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, hts.2.2]
      have hterm : (∑' n : ℕ, ∫ τ in Ioo 0 t,
          erlangPDF (n + 1) x * (erlangPDF n (t - τ) * e₀ τ)) =
          ∑' n : ℕ, erlangPDF (n + 1) x * erlangPDF (n + 1) t :=
        tsum_congr fun n ↦ by rw [integral_const_mul, hconv_Ioo n ht]
      rw [hterm]; dsimp only [erlangMaster, e₀]
      exact Summable.tsum_eq_zero_add (summable_erlang_pair id x t)
  have hj_eq : ∀ t > 0, ∀ x : ℝ,
      erlangFlux x t = ctrwFluxRHS e₀ (fun y τ ↦ e₀ y * e₀ τ) erlangFlux x t := fun t ht x ↦ by
    rw [ctrwFluxRHS_def]
    have hfirst : (∫ z : ℝ, e₀ (x - z) * (e₀ z * e₀ t)) = erlangPDF 1 x * e₀ t := by
      simp_rw [← mul_assoc, integral_mul_const, e₀, erlangPDF_conv 0 x]
    have hinner_z : ∀ τ : ℝ, (∫ z : ℝ, erlangFlux (x - z) (t - τ) * (e₀ z * e₀ τ)) =
        ∑' n : ℕ, erlangPDF (n + 2) x * (erlangPDF n (t - τ) * e₀ τ) := fun τ ↦ by
      have heq_z : (fun z : ℝ ↦ erlangFlux (x - z) (t - τ) * (e₀ z * e₀ τ)) =
          fun z : ℝ ↦ ∑' n : ℕ,
            (erlangPDF (n + 1) (x - z) * e₀ z) * (erlangPDF n (t - τ) * e₀ τ) := by
        ext z; dsimp only [erlangFlux]; rw [← tsum_mul_right]
        exact tsum_congr fun _ ↦ by ring
      have hts_z := integrable_and_integral_tsum_nonneg (μ := volume)
        (F := fun n z ↦ (erlangPDF (n + 1) (x - z) * e₀ z) * (erlangPDF n (t - τ) * e₀ τ))
        (fun n ↦ (((measurable_erlangPDF (n + 1)).comp (measurable_const.sub measurable_id)).mul
          (measurable_erlangPDF 0)).mul_const _)
        (fun n ↦ (integrable_erlangPDF_mul_zero (n + 1) x).mul_const _)
        (fun _ _ ↦ mul_nonneg (mul_nonneg (erlangPDF_nonneg _ _) (erlangPDF_nonneg _ _))
          (mul_nonneg (erlangPDF_nonneg _ _) (erlangPDF_nonneg _ _)))
        (fun z ↦ ((summable_erlang_pair (fun n ↦ n + 1) (x - z) (t - τ)).mul_right
          (e₀ z * e₀ τ)).congr fun _ ↦ by ring)
        (by
          refine ((summable_erlangPDF (t - τ)).mul_right (e₀ τ)).of_nonneg_of_le
            (fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg
              (mul_nonneg (erlangPDF_nonneg _ _) (erlangPDF_nonneg _ _))
              (mul_nonneg (erlangPDF_nonneg _ _) (erlangPDF_nonneg _ _))) fun n ↦ ?_
          rw [integral_mul_const, show e₀ = erlangPDF 0 from rfl, erlangPDF_conv (n + 1) x]
          exact mul_le_of_le_one_left (mul_nonneg (erlangPDF_nonneg _ _) (erlangPDF_nonneg _ _))
            (erlangPDF_le_one _ _))
      rw [heq_z, hts_z.2.2]
      exact tsum_congr fun n ↦ by
        rw [integral_mul_const, show e₀ = erlangPDF 0 from rfl, erlangPDF_conv (n + 1) x]
    simp_rw [hfirst, hinner_z]
    have hts_τ := integrable_and_integral_tsum_nonneg (μ := volume.restrict (Ioo 0 t))
      (F := fun n τ ↦ erlangPDF (n + 2) x * (erlangPDF n (t - τ) * e₀ τ))
      (fun n ↦ measurable_const.mul
        (((measurable_erlangPDF n).comp (measurable_const.sub measurable_id)).mul
          (measurable_erlangPDF 0)))
      (fun n ↦ (integrable_erlangPDF_mul_zero n t).integrableOn.const_mul _)
      (fun _ _ ↦ mul_nonneg (erlangPDF_nonneg _ _)
        (mul_nonneg (erlangPDF_nonneg _ _) (erlangPDF_nonneg _ _)))
      (fun τ ↦ ((summable_erlang_pair (fun n ↦ n + 2) x (t - τ)).mul_right (e₀ τ)).congr
        fun _ ↦ mul_assoc _ _ _)
      (by
        have hs : Summable (fun n : ℕ ↦ erlangPDF (n + 2) x * erlangPDF (n + 1) t) :=
          (summable_erlang_pair (fun n ↦ n + 1) x t).comp_injective Nat.succ_injective
        exact hs.congr fun n ↦ by rw [integral_const_mul, hconv_Ioo n ht])
    rw [hts_τ.2.2]
    have hterm : (∑' n : ℕ, ∫ τ in Ioo 0 t,
        erlangPDF (n + 2) x * (erlangPDF n (t - τ) * e₀ τ)) =
        ∑' n : ℕ, erlangPDF (n + 2) x * erlangPDF (n + 1) t :=
      tsum_congr fun n ↦ by rw [integral_const_mul, hconv_Ioo n ht]
    rw [hterm]; dsimp only [erlangFlux, e₀]
    exact Summable.tsum_eq_zero_add (summable_erlang_pair (fun n ↦ n + 1) x t)
  have hjψ : ∀ t > 0, Integrable
      (fun q : ℝ × ℝ ↦ erlangFlux q.1 (t - q.2) * survivalProb (fun y τ ↦ e₀ y * e₀ τ) q.2)
      (volume.prod (volume.restrict (Ioo 0 t))) := fun t _ ↦ by
    have hcongr : (fun q : ℝ × ℝ ↦ erlangFlux q.1 (t - q.2) *
        survivalProb (fun y τ ↦ e₀ y * e₀ τ) q.2) =ᵐ[volume.prod (volume.restrict (Ioo 0 t))]
        fun q : ℝ × ℝ ↦ erlangFlux q.1 (t - q.2) * e₀ q.2 := by
      have hae : ∀ᵐ q : ℝ × ℝ ∂volume.prod (volume.restrict (Ioo 0 t)), q.2 ∈ Ioo 0 t := by
        rw [ae_iff, show {q : ℝ × ℝ | q.2 ∉ Ioo 0 t} = univ ×ˢ (Ioo 0 t)ᶜ by ext q; simp,
          Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo.compl,
          compl_inter_self, measure_empty, mul_zero]
      filter_upwards [hae] with q hq; rw [hsurv q.2 hq.1]
    refine Integrable.congr ?_ hcongr.symm
    have hm : Measurable (fun q : ℝ × ℝ ↦ erlangFlux q.1 (t - q.2) * e₀ q.2) :=
      (measurable_erlangFlux.comp (measurable_fst.prodMk
        (measurable_const.sub measurable_snd))).mul ((measurable_erlangPDF 0).comp measurable_snd)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm.eNorm.aemeasurable]
    have hle_τ : ∀ τ ∈ Ioo 0 t,
        (∫⁻ x : ℝ, ‖erlangFlux x (t - τ) * e₀ τ‖ₑ) ≤ ‖e₀ τ‖ₑ := fun τ _ ↦ by
      have hm_x : Measurable (fun x : ℝ ↦ ‖erlangFlux x (t - τ)‖ₑ) :=
        (measurable_erlangFlux.comp (measurable_id.prodMk measurable_const)).eNorm
      simp_rw [eNorm_mul]
      rw [lintegral_mul_const _ hm_x]
      exact mul_le_of_le_one_left' (lintegral_erlangFlux_fst_le_one (t - τ))
    exact (setLIntegral_mono' measurableSet_Ioo hle_τ).trans_lt he₀_int.integrableOn.2
  have hI2 : ∀ t > 0, Integrable
      (fun q : ℝ × (ℝ × ℝ) ↦ erlangFlux (q.1 - q.2.2) (t - q.2.1) * (e₀ q.2.2 * e₀ q.2.1))
      (volume.prod ((volume.restrict (Ioo 0 t)).prod volume)) := fun t _ ↦ by
    have hm : Measurable (fun q : ℝ × (ℝ × ℝ) ↦
        erlangFlux (q.1 - q.2.2) (t - q.2.1) * (e₀ q.2.2 * e₀ q.2.1)) :=
      (measurable_erlangFlux.comp ((measurable_fst.sub (measurable_snd.comp measurable_snd)).prodMk
        (measurable_const.sub (measurable_fst.comp measurable_snd)))).mul
        (((measurable_erlangPDF 0).comp (measurable_snd.comp measurable_snd)).mul
          ((measurable_erlangPDF 0).comp (measurable_fst.comp measurable_snd)))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm.eNorm.aemeasurable]
    have hle : ∀ r : ℝ × ℝ,
        (∫⁻ x : ℝ, ‖erlangFlux (x - r.2) (t - r.1) * (e₀ r.2 * e₀ r.1)‖ₑ) ≤
          ‖e₀ r.2 * e₀ r.1‖ₑ := fun r ↦ by
      have hm_x : Measurable (fun x : ℝ ↦ ‖erlangFlux (x - r.2) (t - r.1)‖ₑ) :=
        (measurable_erlangFlux.comp
          ((measurable_id.sub measurable_const).prodMk measurable_const)).eNorm
      simp_rw [eNorm_mul]
      rw [lintegral_mul_const _ hm_x,
        lintegral_sub_right_eq_self (fun x ↦ ‖erlangFlux x (t - r.1)‖ₑ) r.2]
      exact mul_le_of_le_one_left' (lintegral_erlangFlux_fst_le_one (t - r.1))
    have hprod_e : Integrable (fun r : ℝ × ℝ ↦ e₀ r.2 * e₀ r.1)
        ((volume.restrict (Ioo 0 t)).prod volume) :=
      (he₀_int.integrableOn.mul_prod he₀_int).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
    exact (lintegral_mono hle).trans_lt hprod_e.2
  refine ⟨e₀, e₀, e₀, erlangFlux, erlangMaster, erlangPDF_nonneg 0, he₀_int, he₀_one,
    erlangPDF_nonneg 0, he₀_int, he₀_one, fun τ _ ↦ erlangPDF_nonneg 0 τ, he₀_Ioi_int,
    he₀_Ioi_one, hp_eq, hj_eq, fun k s hs ↦ ?_⟩
  have hLj : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * angularFourier (fun x ↦ (erlangFlux x t : ℂ)) k)
      (Ioi 0) := by
    have hsm_F : AEStronglyMeasurable
        (fun t : ℝ ↦ angularFourier (fun x ↦ (erlangFlux x t : ℂ)) k)
        (volume.restrict (Ioi 0)) := by
      have hm2 : StronglyMeasurable (fun p : ℝ × ℝ ↦
          Complex.exp (-(Complex.I * (k : ℂ) * (p.1 : ℂ))) * (erlangFlux p.1 p.2 : ℂ)) :=
        ((Continuous.measurable (by fun_prop)).mul
          (Complex.measurable_ofReal.comp measurable_erlangFlux)).stronglyMeasurable
      simpa only [angularFourier_def] using hm2.integral_prod_left.aestronglyMeasurable
    have hreal : IntegrableOn (fun t : ℝ ↦ Real.exp (-s.re * t)) (Ioi 0) volume := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
    refine hreal.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hsm_F) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hFour_le : ‖angularFourier (fun x ↦ (erlangFlux x t : ℂ)) k‖ ≤ 1 := by
      rw [angularFourier_def]
      refine (norm_integral_le_integral_norm _).trans ?_
      have heq_n : (fun x : ℝ ↦
          ‖Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * (erlangFlux x t : ℂ)‖) =
          fun x : ℝ ↦ erlangFlux x t := by
        ext x
        rw [norm_mul, norm_cexp_neg_I_mul_mul', one_mul, Complex.norm_real,
          Real.norm_of_nonneg (erlangFlux_nonneg x t)]
      rw [heq_n, (integrable_and_integral_erlangFlux_fst t).2, (hasSum_erlangPDF ht).tsum_eq]
    rw [norm_mul, Complex.norm_exp,
      show (-s * (t : ℂ)).re = -s.re * t by simp [Complex.mul_re]]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hFour_le
  have hne : angularFourier (fun x ↦ (e₀ x : ℂ)) k *
      PaleyWiener.oneSidedLaplace (fun τ ↦ (e₀ τ : ℂ)) s ≠ 1 := fun h1 ↦
    one_sub_angularFourier_mul_oneSidedLaplace_ne_zero hs (erlangPDF_nonneg 0) he₀_one
      (fun τ _ ↦ erlangPDF_nonneg 0 τ) he₀_Ioi_int he₀_Ioi_one k (sub_eq_zero.mpr h1.symm)
  exact fourierLaplace_eq_montrollWeissTransform hs hp_eq hj_eq he₀_int he₀_int he₀_one
    he₀_Ioi_int he₀_Ioi_one hjψ hI2 hLj hne

end Papers.arxiv_2503_13096
