module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Makin, "On a necessary condition
   of convergence of spectral expansions corresponding to the Dirac operators",
   arXiv:2506.17102, https://arxiv.org/abs/2506.17102v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2506_17102.Operator

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Asymptotic Fundamental Solution Matrices $Y_\pm(x, \lambda)$ and $Z_\mp(x, \lambda)$

Formalization of Section 2 of Alexander Makin, *"On a necessary condition of convergence of spectral
expansions corresponding to the Dirac operators"* (`arXiv:2506.17102v1`), lines 195–240:

* Half-plane exterior spectral domains `omegaPlus` ($\Omega_+$) and `omegaMinus` ($\Omega_-$).
* Uniform Riemann–Lebesgue lemma on $[0, \pi]$ for $f \in L_1(0, \pi)$
  (`uniform_riemann_lebesgue_exp_two_mul_I`, `uniform_riemann_lebesgue_exp_neg_two_mul_I`).
* Asymptotic fundamental solution matrices $Y_\pm(x, \lambda)$ (`DiracAsymptoticFundMat`,
  `exists_diracAsymptoticFundMat_plus`, `exists_diracAsymptoticFundMat_minus`) and adjoint matrices
  $Z_\mp(x, \lambda)$ (`exists_adjointDiracAsymptoticFundMat_plus`,
  `exists_adjointDiracAsymptoticFundMat_minus`) constructed via `ContractingWith.exists_fixedPoint`
  on $C([0, \pi], \mathbb{C})$, with uniform $o(1)$ remainder decay `(3)`–`(3*)`, $W_1^1[0, \pi]$
  membership (`DiracAsymptoticFundMat.rem_memW11`), uniform weighted $W_1^1[0, \pi]$ bounds,
  columnwise `IsDiracACSolution` / `DiracAsymptoticFundMat.col_isAdjointDiracACSolution` membership,
  and nonvanishing Wronskian on $[0, \pi]$.
-/

public section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2506_17102

/-! ### Spectral domains $\Omega_+$ and $\Omega_-$ -/

/-- Upper-half exterior spectral domain
$\Omega_+ = \{\lambda \in \mathbb{C} : \mathrm{Im}\lambda > -r,\ |\lambda| > \lambda_0\}$. -/
def omegaPlus (r lam0 : ℝ) : Set ℂ :=
  {lam | -r < Complex.im lam ∧ lam0 < ‖lam‖}

/-- Membership characterization for `omegaPlus`. -/
@[simp] theorem mem_omegaPlus_iff (r lam0 : ℝ) (lam : ℂ) :
    lam ∈ omegaPlus r lam0 ↔ -r < Complex.im lam ∧ lam0 < ‖lam‖ :=
  Iff.rfl

/-- Lower-half exterior spectral domain
$\Omega_- = \{\lambda \in \mathbb{C} : \mathrm{Im}\lambda < r,\ |\lambda| > \lambda_0\}$. -/
def omegaMinus (r lam0 : ℝ) : Set ℂ :=
  {lam | Complex.im lam < r ∧ lam0 < ‖lam‖}

/-- Membership characterization for `omegaMinus`. -/
@[simp] theorem mem_omegaMinus_iff (r lam0 : ℝ) (lam : ℂ) :
    lam ∈ omegaMinus r lam0 ↔ Complex.im lam < r ∧ lam0 < ‖lam‖ :=
  Iff.rfl

/-- Negation maps `omegaMinus r lam0` onto `omegaPlus r lam0`. -/
theorem neg_mem_omegaPlus_iff {r lam0 : ℝ} {lam : ℂ} :
    -lam ∈ omegaPlus r lam0 ↔ lam ∈ omegaMinus r lam0 := by
  simp only [mem_omegaPlus_iff, mem_omegaMinus_iff, Complex.neg_im, norm_neg]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- Complex conjugation maps `omegaPlus r lam0` onto `omegaMinus r lam0`. -/
theorem star_mem_omegaMinus_iff {r lam0 : ℝ} {lam : ℂ} :
    star lam ∈ omegaMinus r lam0 ↔ lam ∈ omegaPlus r lam0 := by
  simp only [mem_omegaMinus_iff, mem_omegaPlus_iff, Complex.star_def, Complex.conj_im]
  rw [Complex.norm_conj]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- Complex conjugation maps `omegaMinus r lam0` onto `omegaPlus r lam0`. -/
theorem star_mem_omegaPlus_iff {r lam0 : ℝ} {lam : ℂ} :
    star lam ∈ omegaPlus r lam0 ↔ lam ∈ omegaMinus r lam0 := by
  simpa only [star_star] using
    (star_mem_omegaMinus_iff (r := r) (lam0 := lam0) (lam := star lam)).symm

/-! ### Uniform Riemann–Lebesgue lemma on $[0, \pi]$ -/

private lemma norm_exp_two_mul_I_le {lam : ℂ} {r d : ℝ}
    (hr : 0 < r) (him : -r < Complex.im lam) (hd0 : 0 ≤ d) (hd : d ≤ Real.pi) :
    ‖Complex.exp (2 * Complex.I * lam * (d : ℂ))‖ ≤ Real.exp (2 * r * Real.pi) := by
  rw [Complex.norm_exp]
  have hre : (2 * Complex.I * lam * (d : ℂ)).re = -2 * Complex.im lam * d := by
    simp [Complex.mul_re]
  rw [hre]
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma norm_integral_exp_two_mul_I_le_of_l1 {g : ℝ → ℂ} {lam : ℂ} {r x s : ℝ}
    (hg : IntegrableOn g (Icc 0 Real.pi)) (hr : 0 < r) (him : -r < Complex.im lam)
    (hx0 : 0 ≤ x) (hxs : x ≤ s) (hs : s ≤ Real.pi) :
    ‖∫ t in x..s, g t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))‖ ≤
      Real.exp (2 * r * Real.pi) * ∫ t in (0 : ℝ)..Real.pi, ‖g t‖ := by
  have hsub : Icc x s ⊆ Icc 0 Real.pi := Icc_subset_Icc hx0 hs
  have hg_xs : IntervalIntegrable g volume x s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxs).mpr (hg.mono_set hsub)
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))) := by
    fun_prop
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ g t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))) volume x s :=
    hg_xs.mul_continuousOn hcont.continuousOn
  have hdom : IntervalIntegrable (fun t : ℝ ↦ ‖g t‖ * Real.exp (2 * r * Real.pi)) volume x s :=
    hg_xs.norm.mul_const _
  calc ‖∫ t in x..s, g t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))‖
    _ ≤ ∫ t in x..s, ‖g t‖ * Real.exp (2 * r * Real.pi) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hxs ?_ hdom
        filter_upwards with t ht
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_exp_two_mul_I_le hr him (sub_nonneg.mpr ht.1.le) (by linarith [ht.2]))
          (norm_nonneg _)
    _ = (∫ t in x..s, ‖g t‖) * Real.exp (2 * r * Real.pi) := intervalIntegral.integral_mul_const _ _
    _ ≤ (∫ t in (0 : ℝ)..Real.pi, ‖g t‖) * Real.exp (2 * r * Real.pi) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        rw [intervalIntegral.integral_of_le hxs, intervalIntegral.integral_of_le Real.pi_pos.le,
          ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
        exact setIntegral_mono_set hg.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hsub.eventuallySubset
    _ = Real.exp (2 * r * Real.pi) * ∫ t in (0 : ℝ)..Real.pi, ‖g t‖ := mul_comm _ _

private lemma norm_integral_c1_exp_two_mul_I_le {p p' : ℝ → ℂ}
    (hp : ∀ t, HasDerivAt p (p' t) t) (hp' : Continuous p')
    {r M0 M1 : ℝ} (hr : 0 < r) (hM0 : ∀ t ∈ Icc 0 Real.pi, ‖p t‖ ≤ M0)
    (hM1 : ∀ t ∈ Icc 0 Real.pi, ‖p' t‖ ≤ M1)
    {lam : ℂ} (him : -r < Complex.im lam) (hlam : lam ≠ 0)
    {x s : ℝ} (hx0 : 0 ≤ x) (hxs : x ≤ s) (hs : s ≤ Real.pi) :
    ‖∫ t in x..s, p t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))‖ ≤
      (M0 * Real.exp (2 * r * Real.pi) + M0 + Real.pi * M1 * Real.exp (2 * r * Real.pi)) /
        (2 * ‖lam‖) := by
  let c : ℂ := 2 * Complex.I * lam
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hlam
  have hc_norm : ‖c‖ = 2 * ‖lam‖ := by simp [c]
  let E : ℝ → ℂ := fun t ↦ Complex.exp (c * ((t - x : ℝ) : ℂ))
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (c * E t) t := by
    intro t
    have h1 : HasDerivAt (fun τ : ℝ ↦ c * ((τ - x : ℝ) : ℂ)) (c * 1) t :=
      ((hasDerivAt_id t |>.sub_const x).ofReal_comp).const_mul c
    simpa [E, mul_comm c] using h1.cexp
  let F : ℝ → ℂ := fun t ↦ (p t * E t) / c
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (p t * E t + (p' t * E t) / c) t := by
    intro t
    have hmul := (hp t).mul (hE_deriv t)
    have hdiv := hmul.div_const c
    refine hdiv.congr_deriv ?_
    field_simp [hc]
    ring
  have hp_cont : Continuous p := continuous_iff_continuousAt.mpr fun t ↦ (hp t).continuousAt
  have hE_cont : Continuous E := continuous_iff_continuousAt.mpr fun t ↦ (hE_deriv t).continuousAt
  have hcont_rhs : Continuous (fun t : ℝ ↦ p t * E t + (p' t * E t) / c) :=
    (hp_cont.mul hE_cont).add ((hp'.mul hE_cont).div_const c)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hF_deriv t) (hcont_rhs.intervalIntegrable x s)
  have hint_pE : Continuous (fun t : ℝ ↦ p t * E t) := hp_cont.mul hE_cont
  have hint_p'E : Continuous (fun t : ℝ ↦ (p' t * E t) / c) := (hp'.mul hE_cont).div_const c
  rw [intervalIntegral.integral_add (hint_pE.intervalIntegrable x s)
    (hint_p'E.intervalIntegrable x s)] at hftc
  have heq : (∫ t in x..s, p t * E t) = F s - F x - ∫ t in x..s, (p' t * E t) / c :=
    eq_sub_of_add_eq hftc
  have hEs : ‖E s‖ ≤ Real.exp (2 * r * Real.pi) :=
    norm_exp_two_mul_I_le hr him (sub_nonneg.mpr hxs) (by linarith)
  have hEx : E x = 1 := by simp [E]
  have hFs : ‖F s‖ ≤ M0 * Real.exp (2 * r * Real.pi) / (2 * ‖lam‖) := by
    simp only [F, norm_div, hc_norm, norm_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (hM0 s ⟨hx0.trans hxs, hs⟩) hEs (norm_nonneg _)
        ((norm_nonneg _).trans (hM0 s ⟨hx0.trans hxs, hs⟩)))
      (by positivity)
  have hFx : ‖F x‖ ≤ M0 / (2 * ‖lam‖) := by
    simp only [F, hEx, mul_one, norm_div, hc_norm]
    exact div_le_div_of_nonneg_right (hM0 x ⟨hx0, hxs.trans hs⟩) (by positivity)
  have hrem : ‖∫ t in x..s, (p' t * E t) / c‖ ≤
      (Real.pi * M1 * Real.exp (2 * r * Real.pi)) / (2 * ‖lam‖) := by
    have hdom : IntervalIntegrable (fun _ : ℝ ↦ M1 * Real.exp (2 * r * Real.pi) / (2 * ‖lam‖))
        volume x s := intervalIntegrable_const
    calc ‖∫ t in x..s, (p' t * E t) / c‖
      _ ≤ ∫ _ : ℝ in x..s, M1 * Real.exp (2 * r * Real.pi) / (2 * ‖lam‖) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hxs ?_ hdom
          filter_upwards with t ht
          have ht_Icc : t ∈ Icc 0 Real.pi := ⟨hx0.trans ht.1.le, ht.2.trans hs⟩
          simp only [norm_div, hc_norm, norm_mul]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (hM1 t ht_Icc)
            (norm_exp_two_mul_I_le hr him (sub_nonneg.mpr ht.1.le) (by linarith [ht.2]))
            (norm_nonneg _) ((norm_nonneg _).trans (hM1 t ht_Icc))
      _ = (s - x) * (M1 * Real.exp (2 * r * Real.pi) / (2 * ‖lam‖)) := by
          simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ Real.pi * (M1 * Real.exp (2 * r * Real.pi) / (2 * ‖lam‖)) := by
          have hM1_nn : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 (left_mem_Icc.mpr Real.pi_pos.le))
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Real.pi * M1 * Real.exp (2 * r * Real.pi)) / (2 * ‖lam‖) := by ring
  change ‖∫ t in x..s, p t * E t‖ ≤ _
  rw [heq]
  calc ‖F s - F x - ∫ t in x..s, (p' t * E t) / c‖
    _ ≤ ‖F s - F x‖ + ‖∫ t in x..s, (p' t * E t) / c‖ := norm_sub_le _ _
    _ ≤ ‖F s‖ + ‖F x‖ + ‖∫ t in x..s, (p' t * E t) / c‖ := by linarith [norm_sub_le (F s) (F x)]
    _ ≤ M0 * Real.exp (2 * r * Real.pi) / (2 * ‖lam‖) + M0 / (2 * ‖lam‖) +
          (Real.pi * M1 * Real.exp (2 * r * Real.pi)) / (2 * ‖lam‖) := by linarith
    _ = (M0 * Real.exp (2 * r * Real.pi) + M0 + Real.pi * M1 * Real.exp (2 * r * Real.pi)) /
          (2 * ‖lam‖) := by ring

private lemma exists_poly_approx_on_Icc {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 Real.pi))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p p' : ℝ → ℂ), (∀ t, HasDerivAt p (p' t) t) ∧ Continuous p' ∧
      ∀ t ∈ Icc 0 Real.pi, ‖g t - p t‖ < δ := by
  have hre : ContinuousOn (fun t ↦ (g t).re) (Icc 0 Real.pi) :=
    Complex.continuous_re.comp_continuousOn hg
  have him : ContinuousOn (fun t ↦ (g t).im) (Icc 0 Real.pi) :=
    Complex.continuous_im.comp_continuousOn hg
  obtain ⟨p₁, hp₁⟩ := exists_polynomial_near_of_continuousOn 0 Real.pi _ hre (δ / 2) (half_pos hδ)
  obtain ⟨p₂, hp₂⟩ := exists_polynomial_near_of_continuousOn 0 Real.pi _ him (δ / 2) (half_pos hδ)
  refine ⟨fun t ↦ ((p₁.eval t : ℝ) : ℂ) + Complex.I * ((p₂.eval t : ℝ) : ℂ),
    fun t ↦ (((Polynomial.derivative p₁).eval t : ℝ) : ℂ) +
      Complex.I * (((Polynomial.derivative p₂).eval t : ℝ) : ℂ),
    fun t ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · have hd1 : HasDerivAt (fun τ : ℝ ↦ ((p₁.eval τ : ℝ) : ℂ))
        ((((Polynomial.derivative p₁).eval t : ℝ) : ℂ)) t :=
      (Polynomial.hasDerivAt p₁ t).ofReal_comp
    have hd2 : HasDerivAt (fun τ : ℝ ↦ Complex.I * ((p₂.eval τ : ℝ) : ℂ))
        (Complex.I * (((Polynomial.derivative p₂).eval t : ℝ) : ℂ)) t :=
      (Polynomial.hasDerivAt p₂ t).ofReal_comp.const_mul Complex.I
    exact hd1.add hd2
  · exact (Complex.continuous_ofReal.comp (Polynomial.derivative p₁).continuous).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (Polynomial.derivative p₂).continuous))
  · have hdiff : g t - (((p₁.eval t : ℝ) : ℂ) + Complex.I * ((p₂.eval t : ℝ) : ℂ)) =
        (((g t).re - p₁.eval t : ℝ) : ℂ) + Complex.I * (((g t).im - p₂.eval t : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [sub_eq_add_neg]
    rw [hdiff]
    calc ‖(((g t).re - p₁.eval t : ℝ) : ℂ) + Complex.I * (((g t).im - p₂.eval t : ℝ) : ℂ)‖
      _ ≤ ‖(((g t).re - p₁.eval t : ℝ) : ℂ)‖ +
            ‖Complex.I * (((g t).im - p₂.eval t : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |(g t).re - p₁.eval t| + |(g t).im - p₂.eval t| := by
          simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul]
      _ = |p₁.eval t - (g t).re| + |p₂.eval t - (g t).im| := by
          rw [abs_sub_comm (g t).re, abs_sub_comm (g t).im]
      _ < δ / 2 + δ / 2 := add_lt_add (hp₁ t ht) (hp₂ t ht)
      _ = δ := add_halves δ

/-- **Uniform Riemann–Lebesgue lemma on $[0, \pi]$
(upper half-plane $\mathrm{Im}\lambda > -r$).**
For any $f \in L_1(0, \pi)$, $r > 0$, and $\varepsilon > 0$, there exists $R > 0$ such that
$\left\|\int_x^s f(t) e^{2i\lambda(t - x)}\,dt\right\| < \varepsilon$ uniformly for all
$\lambda \in \mathbb{C}$ with $\mathrm{Im}\lambda > -r$ and $|\lambda| > R$, and all
$0 \le x \le s \le \pi$. -/
theorem uniform_riemann_lebesgue_exp_two_mul_I {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioo 0 Real.pi)) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ lam : ℂ, -r < Complex.im lam → R < ‖lam‖ →
      ∀ x s : ℝ, 0 ≤ x → x ≤ s → s ≤ Real.pi →
        ‖∫ t in x..s, f t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))‖ < ε := by
  have hf_Icc : IntegrableOn f (Icc 0 Real.pi) := by
    simpa [IntegrableOn, diracMeasure_eq_restrict_Icc] using hf
  have hC_pos : 0 < Real.exp (2 * r * Real.pi) := Real.exp_pos _
  let δ : ℝ := ε / (3 * Real.exp (2 * r * Real.pi))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hf_ind : Integrable ((Icc (0 : ℝ) Real.pi).indicator f) volume :=
    hf_Icc.integrable_indicator measurableSet_Icc
  obtain ⟨g, _, hg_le, hg_cont, hg_int⟩ := hf_ind.exists_hasCompactSupport_integral_sub_le hδ
  have hfg_int : ∫ t in (0 : ℝ)..Real.pi, ‖f t - g t‖ ≤ δ := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    calc ∫ t in Ioc (0 : ℝ) Real.pi, ‖f t - g t‖
      _ = ∫ t in Icc (0 : ℝ) Real.pi, ‖(Icc (0 : ℝ) Real.pi).indicator f t - g t‖ := by
          rw [← integral_Icc_eq_integral_Ioc]
          refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
          simp [indicator_of_mem ht]
      _ ≤ ∫ t, ‖(Icc (0 : ℝ) Real.pi).indicator f t - g t‖ ∂volume :=
          setIntegral_le_integral (hf_ind.sub hg_int).norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
      _ ≤ δ := hg_le
  obtain ⟨p, p', hp_deriv, hp'_cont, hgp⟩ :=
    exists_poly_approx_on_Icc hg_cont.continuousOn (div_pos hδ Real.pi_pos)
  have hp_cont : Continuous p := continuous_iff_continuousAt.mpr fun t ↦ (hp_deriv t).continuousAt
  have hgp_int : ∫ t in (0 : ℝ)..Real.pi, ‖g t - p t‖ ≤ δ := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    have hdom : IntegrableOn (fun _ : ℝ ↦ δ / Real.pi) (Ioc 0 Real.pi) :=
      integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    calc ∫ t in Ioc (0 : ℝ) Real.pi, ‖g t - p t‖
      _ ≤ ∫ _ : ℝ in Ioc (0 : ℝ) Real.pi, δ / Real.pi := by
          refine setIntegral_mono_on (hg_cont.sub hp_cont).norm.integrableOn_Ioc hdom
            measurableSet_Ioc fun t ht ↦ le_of_lt (hgp t (Ioc_subset_Icc_self ht))
      _ = δ := by
          simp only [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
          exact mul_div_cancel₀ _ Real.pi_pos.ne'
  obtain ⟨M0, hM0⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_bound_of_continuousOn hp_cont.continuousOn
  obtain ⟨M1, hM1⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_bound_of_continuousOn hp'_cont.continuousOn
  let N : ℝ :=
    max 0 (M0 * Real.exp (2 * r * Real.pi) + M0 + Real.pi * M1 * Real.exp (2 * r * Real.pi))
  let R : ℝ := max 1 (N / (2 * (ε / 3)))
  refine ⟨R, by positivity, fun lam him hlam x s hx0 hxs hs ↦ ?_⟩
  have hlam_pos : 0 < ‖lam‖ := lt_trans (by positivity) hlam
  have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp hlam_pos.ne'
  have hsub : Icc x s ⊆ Icc 0 Real.pi := Icc_subset_Icc hx0 hs
  have hcont_exp : Continuous
      (fun t : ℝ ↦ Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))) := by fun_prop
  have hint_fn (u : ℝ → ℂ) (hu : IntegrableOn u (Icc 0 Real.pi)) :
      IntervalIntegrable
        (fun t : ℝ ↦ u t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))) volume x s :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hxs).mpr (hu.mono_set hsub)).mul_continuousOn
      hcont_exp.continuousOn
  have hsplit : (∫ t in x..s, f t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))) =
      (∫ t in x..s, (f t - g t) * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))) +
      (∫ t in x..s, (g t - p t) * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))) +
      (∫ t in x..s, p t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))) := by
    rw [← intervalIntegral.integral_add
        (hint_fn (fun t ↦ f t - g t) (hf_Icc.sub hg_int.integrableOn))
        (hint_fn (fun t ↦ g t - p t) (hg_int.integrableOn.sub hp_cont.integrableOn_Icc)),
      ← intervalIntegral.integral_add
        ((hint_fn (fun t ↦ f t - g t) (hf_Icc.sub hg_int.integrableOn)).add
          (hint_fn (fun t ↦ g t - p t) (hg_int.integrableOn.sub hp_cont.integrableOn_Icc)))
        (hint_fn p hp_cont.integrableOn_Icc)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have hb1 : ‖∫ t in x..s, (f t - g t) * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))‖ ≤
      ε / 3 := by
    calc ‖∫ t in x..s, (f t - g t) * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))‖
      _ ≤ Real.exp (2 * r * Real.pi) * ∫ t in (0 : ℝ)..Real.pi, ‖f t - g t‖ :=
          norm_integral_exp_two_mul_I_le_of_l1 (hf_Icc.sub hg_int.integrableOn) hr him hx0 hxs hs
      _ ≤ Real.exp (2 * r * Real.pi) * δ := mul_le_mul_of_nonneg_left hfg_int hC_pos.le
      _ = ε / 3 := by dsimp [δ]; field_simp [hC_pos.ne']
  have hb2 : ‖∫ t in x..s, (g t - p t) * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))‖ ≤
      ε / 3 := by
    calc ‖∫ t in x..s, (g t - p t) * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))‖
      _ ≤ Real.exp (2 * r * Real.pi) * ∫ t in (0 : ℝ)..Real.pi, ‖g t - p t‖ :=
          norm_integral_exp_two_mul_I_le_of_l1
            (hg_int.integrableOn.sub hp_cont.integrableOn_Icc) hr him hx0 hxs hs
      _ ≤ Real.exp (2 * r * Real.pi) * δ := mul_le_mul_of_nonneg_left hgp_int hC_pos.le
      _ = ε / 3 := by dsimp [δ]; field_simp [hC_pos.ne']
  have hb3 : ‖∫ t in x..s, p t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))‖ <
      ε / 3 := by
    have h1 := norm_integral_c1_exp_two_mul_I_le hp_deriv hp'_cont hr hM0 hM1 him hlam_ne hx0 hxs hs
    have h2 : (M0 * Real.exp (2 * r * Real.pi) + M0 + Real.pi * M1 * Real.exp (2 * r * Real.pi)) /
        (2 * ‖lam‖) ≤ N / (2 * ‖lam‖) :=
      div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    have h3 : N / (2 * ‖lam‖) < ε / 3 := by
      rw [div_lt_iff₀ (by positivity)]
      have hR : N / (2 * (ε / 3)) < ‖lam‖ := lt_of_le_of_lt (le_max_right _ _) hlam
      rw [div_lt_iff₀ (by positivity)] at hR
      linarith
    exact lt_of_le_of_lt (h1.trans h2) h3
  rw [hsplit]
  have h12 := norm_add_le
    (∫ t in x..s, (f t - g t) * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ)))
    (∫ t in x..s, (g t - p t) * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ)))
  have h123 := norm_add_le
    ((∫ t in x..s, (f t - g t) * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))) +
     (∫ t in x..s, (g t - p t) * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))))
    (∫ t in x..s, p t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ)))
  linarith

/-- **Uniform Riemann–Lebesgue lemma on $[0, \pi]$ (reflected kernel $e^{-2i\lambda(t - x)}$ for
$0 \le s \le x \le \pi$ and $\mathrm{Im}\lambda > -r$).** -/
theorem uniform_riemann_lebesgue_exp_neg_two_mul_I {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioo 0 Real.pi)) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ lam : ℂ, -r < Complex.im lam → R < ‖lam‖ →
      ∀ s x : ℝ, 0 ≤ s → s ≤ x → x ≤ Real.pi →
        ‖∫ t in s..x, f t * Complex.exp (-2 * Complex.I * lam * ((t - x : ℝ) : ℂ))‖ < ε := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ Real.pi - u)
      (volume.restrict (Ioo 0 Real.pi)) (volume.restrict (Ioo 0 Real.pi)) := by
    have hpre : (fun u : ℝ ↦ Real.pi - u) ⁻¹' Ioo 0 Real.pi = Ioo 0 Real.pi := by
      ext u; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) Real.pi).restrict_preimage
      (s := Ioo 0 Real.pi) measurableSet_Ioo
    rwa [hpre] at h
  have hf_refl : IntegrableOn (fun u ↦ f (Real.pi - u)) (Ioo 0 Real.pi) :=
    hmp.integrable_comp_of_integrable hf
  obtain ⟨R, hR, hbound⟩ := uniform_riemann_lebesgue_exp_two_mul_I hf_refl hr hε
  refine ⟨R, hR, fun lam him hlam s x hs0 hsx hx ↦ ?_⟩
  have hcomp : (∫ t in s..x, f t * Complex.exp (-2 * Complex.I * lam * ((t - x : ℝ) : ℂ))) =
      ∫ u in (Real.pi - x)..(Real.pi - s),
        f (Real.pi - u) * Complex.exp (2 * Complex.I * lam * ((u - (Real.pi - x) : ℝ) : ℂ)) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun t ↦ f t * Complex.exp (-2 * Complex.I * lam * ((t - x : ℝ) : ℂ))) Real.pi
      (a := Real.pi - x) (b := Real.pi - s)
    simp only [sub_sub_cancel] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    congr 2
    push_cast
    ring
  rw [hcomp]
  exact hbound lam him hlam (Real.pi - x) (Real.pi - s)
    (by linarith) (by linarith) (by linarith)

/-! ### Asymptotic fundamental solution matrices $Y_\pm(x, \lambda)$ and $Z_\mp(x, \lambda)$ -/

/-- Asymptotic fundamental solution matrix $Y_\pm(x, \lambda)$ of the Dirac system `(1)` on
$\Omega_+$ (`isPlus = true`) or $\Omega_-$ (`isPlus = false`), satisfying `(2)`–`(3)`:
$$
Y_\pm(x, \lambda) = \begin{pmatrix}
(1 + b_{\pm,11}(x, \lambda)) e^{i\lambda x} & b_{\pm,12}(x, \lambda) e^{-i\lambda x} \\
b_{\pm,21}(x, \lambda) e^{i\lambda x} & (1 + b_{\pm,22}(x, \lambda)) e^{-i\lambda x}
\end{pmatrix}
$$
with $b_{\pm,jk}(x, \lambda) = o(1)$ uniformly in $x \in [0, \pi]$ as $|\lambda| \to \infty$ in
$\Omega_\pm$, each $b_{\pm,jk}(\cdot, \lambda) \in W_1^1[0, \pi]$ with uniformly bounded weighted
$W_1^1[0, \pi]$ norm, each column solving `IsDiracACSolution P Q lam`, and nonvanishing Wronskian
on $[0, \pi]$. -/
structure DiracAsymptoticFundMat (P Q : ℝ → ℂ) (r lam0 : ℝ) (isPlus : Bool) : Type where
  /-- Matrix entries $Y_{\pm,jk}(x, \lambda)$ for $j, k \in \{0, 1\}$. -/
  mat : ℂ → Fin 2 → Fin 2 → ℝ → ℂ
  /-- Asymptotic remainder functions $b_{\pm,jk}(x, \lambda)$ for $j, k \in \{0, 1\}$. -/
  rem : ℂ → Fin 2 → Fin 2 → ℝ → ℂ
  /-- Representation of the $(0, 0)$ entry. -/
  mat_eq_zero_zero : ∀ lam x,
    mat lam 0 0 x = (1 + rem lam 0 0 x) * Complex.exp (Complex.I * lam * x)
  /-- Representation of the $(0, 1)$ entry. -/
  mat_eq_zero_one : ∀ lam x, mat lam 0 1 x = rem lam 0 1 x * Complex.exp (-Complex.I * lam * x)
  /-- Representation of the $(1, 0)$ entry. -/
  mat_eq_one_zero : ∀ lam x, mat lam 1 0 x = rem lam 1 0 x * Complex.exp (Complex.I * lam * x)
  /-- Representation of the $(1, 1)$ entry. -/
  mat_eq_one_one : ∀ lam x, mat lam 1 1 x = (1 + rem lam 1 1 x) * Complex.exp (-Complex.I * lam * x)
  /-- Absolute continuity of each remainder $b_{\pm,jk}(\cdot, \lambda)$ on $[0, \pi]$. -/
  rem_ac : ∀ lam ∈ (if isPlus then omegaPlus r lam0 else omegaMinus r lam0), ∀ j k,
    AbsolutelyContinuousOnInterval (rem lam j k) 0 Real.pi
  /-- Continuity of each remainder $b_{\pm,jk}(\cdot, \lambda)$ on $[0, \pi]$. -/
  rem_continuousOn : ∀ lam ∈ (if isPlus then omegaPlus r lam0 else omegaMinus r lam0), ∀ j k,
    ContinuousOn (rem lam j k) (Icc 0 Real.pi)
  /-- Uniform $o(1)$ decay of $b_{\pm,jk}(x, \lambda)$ on $[0, \pi]$ as $|\lambda| \to \infty$. -/
  rem_tendsto_zero : ∀ ε > 0, ∃ R ≥ lam0,
    ∀ lam ∈ (if isPlus then omegaPlus r lam0 else omegaMinus r lam0), R < ‖lam‖ →
      ∀ j k, ∀ x ∈ Icc 0 Real.pi, ‖rem lam j k x‖ < ε
  /-- Uniform weighted $W_1^1[0, \pi]$ bound on the remainders $b_{\pm,jk}(\cdot, \lambda)$. -/
  rem_weighted_w11Norm_lt : ∃ c₀ > 0,
    ∀ lam ∈ (if isPlus then omegaPlus r lam0 else omegaMinus r lam0), ∀ j k,
      (∫ x in (0 : ℝ)..Real.pi, ‖rem lam j k x‖) +
        (1 / (1 + ‖lam‖)) * (∫ x in (0 : ℝ)..Real.pi, ‖deriv (rem lam j k) x‖) < c₀
  /-- Each column $k \in \{0, 1\}$ is an AC solution of the Dirac system `(1)`. -/
  col_isDiracACSolution : ∀ lam ∈ (if isPlus then omegaPlus r lam0 else omegaMinus r lam0),
    ∀ k : Fin 2, IsDiracACSolution P Q lam (fun j x ↦ mat lam j k x)
  /-- Nonvanishing Wronskian $\det Y_\pm(x, \lambda) \ne 0$ on $[0, \pi]$. -/
  wronskian_ne_zero : ∀ lam ∈ (if isPlus then omegaPlus r lam0 else omegaMinus r lam0),
    ∀ x ∈ Icc 0 Real.pi,
      mat lam 0 0 x * mat lam 1 1 x - mat lam 1 0 x * mat lam 0 1 x ≠ 0

/-- Every remainder entry $b_{\pm,jk}(\cdot, \lambda)$ belongs to $W_1^1[0, \pi]$. -/
theorem DiracAsymptoticFundMat.rem_memW11 {P Q : ℝ → ℂ} {r lam0 : ℝ} {isPlus : Bool}
    (F : DiracAsymptoticFundMat P Q r lam0 isPlus)
    {lam : ℂ} (hlam : lam ∈ (if isPlus then omegaPlus r lam0 else omegaMinus r lam0))
    (j k : Fin 2) :
    MemW11 (ofContinuousOn1 (F.rem lam j k) (F.rem_continuousOn lam hlam j k)) :=
  memW11_ofContinuousOn1 (F.rem_ac lam hlam j k)

/-- Each column of $Z_\mp(x, \lambda) = Y_\mp^{(\bar Q, \bar P)}(x, \bar\lambda)$ is an AC
solution of the formally adjoint Dirac system `(1*)` for $\lambda \in \Omega_\pm$. -/
theorem DiracAsymptoticFundMat.col_isAdjointDiracACSolution {P Q : ℝ → ℂ} {r lam0 : ℝ}
    {isPlus : Bool} (Z : DiracAsymptoticFundMat (star ∘ Q) (star ∘ P) r lam0 (!isPlus))
    {lam : ℂ} (hlam : lam ∈ (if isPlus then omegaPlus r lam0 else omegaMinus r lam0))
    (k : Fin 2) :
    IsAdjointDiracACSolution P Q lam (fun j x ↦ Z.mat (star lam) j k x) := by
  have hstar : star lam ∈ (if !isPlus then omegaPlus r lam0 else omegaMinus r lam0) := by
    cases isPlus <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      star_mem_omegaMinus_iff, star_mem_omegaPlus_iff] at hlam ⊢ <;> exact hlam
  exact Z.col_isDiracACSolution (star lam) hstar k

/-! #### Volterra integral operators and fixed-point construction on $\Omega_+$ -/

section VolterraConstruction

private noncomputable def extIcc (u : C(Icc (0 : ℝ) Real.pi, ℂ)) : ℝ → ℂ :=
  IccExtend Real.pi_pos.le u

private lemma continuous_extIcc (u : C(Icc (0 : ℝ) Real.pi, ℂ)) : Continuous (extIcc u) :=
  Continuous.Icc_extend' u.continuous

private lemma extIcc_of_mem (u : C(Icc (0 : ℝ) Real.pi, ℂ)) {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    extIcc u x = u ⟨x, hx⟩ :=
  IccExtend_of_mem Real.pi_pos.le u hx

private lemma norm_extIcc_le (u : C(Icc (0 : ℝ) Real.pi, ℂ)) {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    ‖extIcc u x‖ ≤ ‖u‖ := by
  rw [extIcc_of_mem u hx]
  exact ContinuousMap.norm_coe_le_norm u ⟨x, hx⟩

private lemma norm_extIcc_sub_le (u₁ u₂ : C(Icc (0 : ℝ) Real.pi, ℂ)) {x : ℝ}
    (hx : x ∈ Icc 0 Real.pi) :
    ‖extIcc u₁ x - extIcc u₂ x‖ ≤ dist u₁ u₂ := by
  rw [extIcc_of_mem u₁ hx, extIcc_of_mem u₂ hx, ← dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : Icc (0 : ℝ) Real.pi)

private lemma integrableOn_mul_continuous_Icc {p w : ℝ → ℂ}
    (hp : IntegrableOn p (Icc 0 Real.pi)) (hw : Continuous w) :
    IntegrableOn (fun s ↦ p s * w s) (Icc 0 Real.pi) := by
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_bound_of_continuousOn hw.continuousOn
  refine (hp.norm.mul_const (max M 0)).mono'
    (hp.aestronglyMeasurable.mul (hw.aestronglyMeasurable.mono_measure Measure.restrict_le_self))
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma intervalIntegrable_Icc {g : ℝ → ℂ} (hg : IntegrableOn g (Icc 0 Real.pi))
    {a b : ℝ} (ha : a ∈ Icc 0 Real.pi) (hb : b ∈ Icc 0 Real.pi) (hab : a ≤ b) :
    IntervalIntegrable g volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hg.mono_set (Icc_subset_Icc ha.1 hb.2))

private lemma ibp_ac_intervalIntegral {F G f' g' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hF : AbsolutelyContinuousOnInterval F a b) (hG : AbsolutelyContinuousOnInterval G a b)
    (hf' : IntegrableOn f' (Icc a b)) (hg' : IntegrableOn g' (Icc a b))
    (hFd : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt F (f' t) t)
    (hGd : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt G (g' t) t) :
    (∫ t in a..b, f' t * G t) + (∫ t in a..b, F t * g' t) = F b * G b - F a * G a := by
  have hFc : ContinuousOn F (Icc a b) := by simpa [uIcc_of_le hab] using hF.continuousOn
  have hGc : ContinuousOn G (Icc a b) := by simpa [uIcc_of_le hab] using hG.continuousOn
  have hf'G : IntegrableOn (fun t ↦ f' t * G t) (Icc a b) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hGc
    refine (hf'.norm.mul_const (max M 0)).mono'
      (hf'.aestronglyMeasurable.mul (hGc.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _)
  have hFg' : IntegrableOn (fun t ↦ F t * g' t) (Icc a b) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc
    refine (hg'.norm.mul_const (max M 0)).mono'
      ((hFc.aestronglyMeasurable measurableSet_Icc).mul hg'.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _)
  have hsum_int : IntegrableOn (fun t ↦ f' t * G t + F t * g' t) (Icc a b) := hf'G.add hFg'
  have hprod_ac : AbsolutelyContinuousOnInterval (fun t ↦ F t * G t) a b := hF.smul hG
  have hprod_d : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun t ↦ F t * G t) (f' t * G t + F t * g' t) t := by
    filter_upwards [hFd, hGd] with t h1 h2
    exact h1.mul h2
  have heq := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hsum_int).mp ⟨hprod_ac, hprod_d⟩) b (right_mem_Icc.mpr hab)
  have hi1 : IntervalIntegrable (fun t ↦ f' t * G t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf'G
  have hi2 : IntervalIntegrable (fun t ↦ F t * g' t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hFg'
  rw [← intervalIntegral.integral_add hi1 hi2]
  linear_combination -heq

private noncomputable def primInt (p : ℝ → ℂ) (w : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..x, (Icc (0 : ℝ) Real.pi).indicator (fun t ↦ p t * w t) s

private lemma primInt_eq_integral {p w : ℝ → ℂ} {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    primInt p w x = ∫ s in (0 : ℝ)..x, p s * w s := by
  dsimp [primInt]
  rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  exact indicator_of_mem (⟨hs.1.le, hs.2.trans hx.2⟩ : s ∈ Icc 0 Real.pi) _

private lemma continuous_primInt {p w : ℝ → ℂ} (hp : IntegrableOn p (Icc 0 Real.pi))
    (hw : Continuous w) :
    Continuous (primInt p w) := by
  have hint : Integrable ((Icc (0 : ℝ) Real.pi).indicator (fun t ↦ p t * w t)) volume :=
    (integrableOn_mul_continuous_Icc hp hw).integrable_indicator measurableSet_Icc
  exact intervalIntegral.continuous_primitive (fun a b ↦ hint.intervalIntegrable) 0

private lemma primInt_sub {p w₁ w₂ : ℝ → ℂ} (hp : IntegrableOn p (Icc 0 Real.pi))
    (hw₁ : Continuous w₁) (hw₂ : Continuous w₂) {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    primInt p (fun s ↦ w₁ s - w₂ s) x = primInt p w₁ x - primInt p w₂ x := by
  rw [primInt_eq_integral hx, primInt_eq_integral hx, primInt_eq_integral hx]
  have hia (w : ℝ → ℂ) (hw : Continuous w) : IntervalIntegrable (fun s ↦ p s * w s) volume 0 x :=
    intervalIntegrable_Icc (integrableOn_mul_continuous_Icc hp hw)
      (left_mem_Icc.mpr Real.pi_pos.le) hx hx.1
  rw [← intervalIntegral.integral_sub (hia w₁ hw₁) (hia w₂ hw₂)]
  exact intervalIntegral.integral_congr fun s _ ↦ by ring

private lemma ac_and_ae_deriv_primInt {p w : ℝ → ℂ} (hp : IntegrableOn p (Icc 0 Real.pi))
    (hw : Continuous w) :
    AbsolutelyContinuousOnInterval (primInt p w) 0 Real.pi ∧
      ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi), HasDerivAt (primInt p w) (p x * w x) x :=
  (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    Real.pi_pos.le (integrableOn_mul_continuous_Icc hp hw)).mpr fun x hx ↦ by
      rw [primInt_eq_integral hx, primInt_eq_integral (left_mem_Icc.mpr Real.pi_pos.le)]
      simp

private lemma norm_primInt_le {p w : ℝ → ℂ} (hp : IntegrableOn p (Icc 0 Real.pi))
    (hw : Continuous w) {M : ℝ} (hM : 0 ≤ M) (hwM : ∀ s ∈ Icc 0 Real.pi, ‖w s‖ ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    ‖primInt p w x‖ ≤ (∫ s in (0 : ℝ)..Real.pi, ‖p s‖) * M := by
  rw [primInt_eq_integral hx]
  have hsub : Icc 0 x ⊆ Icc 0 Real.pi := Icc_subset_Icc_right hx.2
  have hi : IntervalIntegrable (fun s ↦ p s * w s) volume 0 x :=
    intervalIntegrable_Icc (integrableOn_mul_continuous_Icc hp hw)
      (left_mem_Icc.mpr Real.pi_pos.le) hx hx.1
  have hdom : IntervalIntegrable (fun s ↦ ‖p s‖ * M) volume 0 x :=
    (intervalIntegrable_Icc hp (left_mem_Icc.mpr Real.pi_pos.le) hx hx.1).norm.mul_const M
  calc ‖∫ s in (0 : ℝ)..x, p s * w s‖
    _ ≤ ∫ s in (0 : ℝ)..x, ‖p s‖ * M := by
        refine intervalIntegral.norm_integral_le_of_norm_le hx.1 ?_ hdom
        filter_upwards with s hs
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hwM s ⟨hs.1.le, hs.2.trans hx.2⟩) (norm_nonneg _)
    _ = (∫ s in (0 : ℝ)..x, ‖p s‖) * M := intervalIntegral.integral_mul_const _ _
    _ ≤ (∫ s in (0 : ℝ)..Real.pi, ‖p s‖) * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM
        rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le Real.pi_pos.le,
          ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
        exact setIntegral_mono_set hp.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hsub.eventuallySubset

private noncomputable def op1Raw (P Q : ℝ → ℂ) (lam : ℂ)
    (u : C(Icc (0 : ℝ) Real.pi, ℂ)) (x : ℝ) : ℂ :=
  -Complex.I * Complex.exp (-2 * Complex.I * lam * (x : ℂ)) *
    ∫ t in x..Real.pi, Q t * Complex.exp (2 * Complex.I * lam * (t : ℂ)) *
      (1 - Complex.I * primInt P (extIcc u) t)

private noncomputable def op2Raw (P Q : ℝ → ℂ) (lam : ℂ)
    (u : C(Icc (0 : ℝ) Real.pi, ℂ)) (x : ℝ) : ℂ :=
  -Complex.I * Complex.exp (2 * Complex.I * lam * (x : ℂ)) *
    ∫ t in (0 : ℝ)..x, P t * Complex.exp (-2 * Complex.I * lam * (t : ℂ)) *
      (1 + Complex.I * primInt Q (extIcc u) t)

private lemma exp_mul_integral_shift {p w : ℝ → ℂ}
    (hp : IntegrableOn p (Icc 0 Real.pi)) (hw : Continuous w) (c : ℂ)
    {a b y : ℝ} (ha : a ∈ Icc 0 Real.pi) (hb : b ∈ Icc 0 Real.pi) (hab : a ≤ b) :
    Complex.exp (-c * (y : ℂ)) * ∫ t in a..b, p t * Complex.exp (c * (t : ℂ)) * w t =
      ∫ t in a..b, p t * Complex.exp (c * ((t - y : ℝ) : ℂ)) * w t := by
  have hcw : Continuous (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) * w t) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (c * (t : ℂ))).mul hw
  have hi : IntervalIntegrable (fun t ↦ p t * Complex.exp (c * (t : ℂ)) * w t) volume a b :=
    (intervalIntegrable_Icc (integrableOn_mul_continuous_Icc hp hcw) ha hb hab).congr
      fun _ _ ↦ by ring
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  calc Complex.exp (-c * (y : ℂ)) * (p t * Complex.exp (c * (t : ℂ)) * w t)
    _ = p t * (Complex.exp (-c * (y : ℂ)) * Complex.exp (c * (t : ℂ))) * w t := by ring
    _ = p t * Complex.exp (-c * (y : ℂ) + c * (t : ℂ)) * w t := by rw [← Complex.exp_add]
    _ = p t * Complex.exp (c * ((t - y : ℝ) : ℂ)) * w t := by congr 3; push_cast; ring

private lemma op1Raw_eq_integral_shift {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Icc 0 Real.pi)) (hQ : IntegrableOn Q (Icc 0 Real.pi))
    (lam : ℂ) (u : C(Icc (0 : ℝ) Real.pi, ℂ)) {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    op1Raw P Q lam u x =
      -Complex.I * ∫ t in x..Real.pi,
        Q t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ)) *
          (1 - Complex.I * primInt P (extIcc u) t) := by
  dsimp [op1Raw]; rw [mul_assoc]; congr 1
  have h := exp_mul_integral_shift (w := fun t ↦ 1 - Complex.I * primInt P (extIcc u) t) (y := x)
    hQ (continuous_const.sub (continuous_const.mul (continuous_primInt hP (continuous_extIcc u))))
    (2 * Complex.I * lam) hx (right_mem_Icc.mpr Real.pi_pos.le) hx.2
  simpa only [neg_mul] using h

private lemma op2Raw_eq_integral_shift {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Icc 0 Real.pi)) (hQ : IntegrableOn Q (Icc 0 Real.pi))
    (lam : ℂ) (u : C(Icc (0 : ℝ) Real.pi, ℂ)) {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    op2Raw P Q lam u x =
      -Complex.I * ∫ t in (0 : ℝ)..x,
        P t * Complex.exp (-2 * Complex.I * lam * ((t - x : ℝ) : ℂ)) *
          (1 + Complex.I * primInt Q (extIcc u) t) := by
  dsimp [op2Raw]; rw [mul_assoc]; congr 1
  have h := exp_mul_integral_shift (w := fun t ↦ 1 + Complex.I * primInt Q (extIcc u) t) (y := x)
    hP (continuous_const.add (continuous_const.mul (continuous_primInt hQ (continuous_extIcc u))))
    (-2 * Complex.I * lam) (left_mem_Icc.mpr Real.pi_pos.le) hx hx.1
  simpa only [neg_mul, neg_neg] using h

private lemma ac_of_everywhere_hasDerivAt {E E' : ℝ → ℂ}
    (hE : ∀ x : ℝ, HasDerivAt E (E' x) x) (hE' : Continuous E') :
    AbsolutelyContinuousOnInterval E 0 Real.pi :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    Real.pi_pos.le hE'.integrableOn_Icc).mpr fun x _ ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hE t) (hE'.intervalIntegrable 0 x)
      rw [hftc]; ring).1

private lemma op1Raw_ac_and_ae_deriv {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Icc 0 Real.pi)) (hQ : IntegrableOn Q (Icc 0 Real.pi))
    (lam : ℂ) (u : C(Icc (0 : ℝ) Real.pi, ℂ)) :
    AbsolutelyContinuousOnInterval (op1Raw P Q lam u) 0 Real.pi ∧
      ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi),
        HasDerivAt (op1Raw P Q lam u)
          (-2 * Complex.I * lam * op1Raw P Q lam u x +
            Complex.I * Q x * (1 - Complex.I * primInt P (extIcc u) x)) x := by
  let g : ℝ → ℂ := fun t ↦ Q t * (Complex.exp (2 * Complex.I * lam * (t : ℂ)) *
    (1 - Complex.I * primInt P (extIcc u) t))
  have hw : Continuous (fun t : ℝ ↦ Complex.exp (2 * Complex.I * lam * (t : ℂ)) *
      (1 - Complex.I * primInt P (extIcc u) t)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (2 * Complex.I * lam * (t : ℂ))).mul
      (continuous_const.sub (continuous_const.mul (continuous_primInt hP (continuous_extIcc u))))
  have hg_int : IntegrableOn g (Icc 0 Real.pi) := integrableOn_mul_continuous_Icc hQ hw
  let J : ℝ → ℂ := fun x ↦ ∫ t in x..Real.pi, g t
  have hJ_eq : ∀ x ∈ Icc 0 Real.pi,
      J x = (∫ t in (0 : ℝ)..Real.pi, g t) - ∫ t in (0 : ℝ)..x, g t := by
    intro x hx
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_Icc hg_int (left_mem_Icc.mpr Real.pi_pos.le) hx hx.1)
      (intervalIntegrable_Icc hg_int hx (right_mem_Icc.mpr Real.pi_pos.le) hx.2)
    exact eq_sub_of_add_eq' hsplit
  have hJ_iff : AbsolutelyContinuousOnInterval J 0 Real.pi ∧
      ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi), HasDerivAt J (-g x) x :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      Real.pi_pos.le hg_int.neg).mpr fun x hx ↦ by
        rw [hJ_eq x hx, hJ_eq 0 (left_mem_Icc.mpr Real.pi_pos.le)]
        simp only [Pi.neg_apply, intervalIntegral.integral_neg, intervalIntegral.integral_same,
          sub_zero]
        ring
  let E : ℝ → ℂ := fun x ↦ -Complex.I * Complex.exp (-2 * Complex.I * lam * (x : ℂ))
  have hE_deriv : ∀ x : ℝ, HasDerivAt E (-2 * Complex.I * lam * E x) x := by
    intro x
    have h1 : HasDerivAt (fun τ : ℝ ↦ -2 * Complex.I * lam * (τ : ℂ))
        (-2 * Complex.I * lam * 1) x :=
      (hasDerivAt_id x).ofReal_comp.const_mul (-2 * Complex.I * lam)
    refine (h1.cexp.const_mul (-Complex.I)).congr_deriv ?_
    dsimp [E]; ring
  have hE_cont : Continuous E := continuous_iff_continuousAt.mpr fun x ↦ (hE_deriv x).continuousAt
  have hE_ac : AbsolutelyContinuousOnInterval E 0 Real.pi :=
    ac_of_everywhere_hasDerivAt hE_deriv (continuous_const.mul hE_cont)
  have hop_eq : op1Raw P Q lam u = fun x ↦ E x * J x := by
    ext x; dsimp [op1Raw, E, J, g]; congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hop_eq]
  refine ⟨hE_ac.smul hJ_iff.1, ?_⟩
  filter_upwards [hJ_iff.2] with x hxJ
  refine ((hE_deriv x).mul hxJ).congr_deriv ?_
  have hexp : Complex.exp (-2 * Complex.I * lam * (x : ℂ)) *
      Complex.exp (2 * Complex.I * lam * (x : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (norm := (dsimp [E, g]; ring))
    Complex.I * Q x * (1 - Complex.I * primInt P (extIcc u) x) * hexp

private lemma op2Raw_ac_and_ae_deriv {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Icc 0 Real.pi)) (hQ : IntegrableOn Q (Icc 0 Real.pi))
    (lam : ℂ) (u : C(Icc (0 : ℝ) Real.pi, ℂ)) :
    AbsolutelyContinuousOnInterval (op2Raw P Q lam u) 0 Real.pi ∧
      ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi),
        HasDerivAt (op2Raw P Q lam u)
          (2 * Complex.I * lam * op2Raw P Q lam u x -
            Complex.I * P x * (1 + Complex.I * primInt Q (extIcc u) x)) x := by
  let g : ℝ → ℂ := fun t ↦ P t * (Complex.exp (-2 * Complex.I * lam * (t : ℂ)) *
    (1 + Complex.I * primInt Q (extIcc u) t))
  have hw : Continuous (fun t : ℝ ↦ Complex.exp (-2 * Complex.I * lam * (t : ℂ)) *
      (1 + Complex.I * primInt Q (extIcc u) t)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-2 * Complex.I * lam * (t : ℂ))).mul
      (continuous_const.add (continuous_const.mul (continuous_primInt hQ (continuous_extIcc u))))
  have hg_int : IntegrableOn g (Icc 0 Real.pi) := integrableOn_mul_continuous_Icc hP hw
  let J : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
  have hJ_iff : AbsolutelyContinuousOnInterval J 0 Real.pi ∧
      ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi), HasDerivAt J (g x) x :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      Real.pi_pos.le hg_int).mpr fun x _ ↦ by simp [J]
  let E : ℝ → ℂ := fun x ↦ -Complex.I * Complex.exp (2 * Complex.I * lam * (x : ℂ))
  have hE_deriv : ∀ x : ℝ, HasDerivAt E (2 * Complex.I * lam * E x) x := fun x ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ 2 * Complex.I * lam * (τ : ℂ))
        (2 * Complex.I * lam * 1) x :=
      (hasDerivAt_id x).ofReal_comp.const_mul (2 * Complex.I * lam)
    refine (h1.cexp.const_mul (-Complex.I)).congr_deriv ?_
    dsimp [E]; ring
  have hE_cont : Continuous E := continuous_iff_continuousAt.mpr fun x ↦ (hE_deriv x).continuousAt
  have hE_ac : AbsolutelyContinuousOnInterval E 0 Real.pi :=
    ac_of_everywhere_hasDerivAt hE_deriv (continuous_const.mul hE_cont)
  have hop_eq : op2Raw P Q lam u = fun x ↦ E x * J x := by
    ext x; dsimp [op2Raw, E, J, g]; congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hop_eq]
  refine ⟨hE_ac.smul hJ_iff.1, ?_⟩
  filter_upwards [hJ_iff.2] with x hxJ
  refine ((hE_deriv x).mul hxJ).congr_deriv ?_
  have hexp : Complex.exp (2 * Complex.I * lam * (x : ℂ)) *
      Complex.exp (-2 * Complex.I * lam * (x : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (norm := (dsimp [E, g]; ring))
    -(Complex.I * P x * (1 + Complex.I * primInt Q (extIcc u) x)) * hexp

private noncomputable def op1 {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Icc 0 Real.pi)) (hQ : IntegrableOn Q (Icc 0 Real.pi))
    (lam : ℂ) (u : C(Icc (0 : ℝ) Real.pi, ℂ)) : C(Icc (0 : ℝ) Real.pi, ℂ) :=
  ⟨fun x ↦ op1Raw P Q lam u x, continuousOn_iff_continuous_domRestrict.mp
    (by simpa [uIcc_of_le Real.pi_pos.le] using
      (op1Raw_ac_and_ae_deriv hP hQ lam u).1.continuousOn)⟩

private noncomputable def op2 {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Icc 0 Real.pi)) (hQ : IntegrableOn Q (Icc 0 Real.pi))
    (lam : ℂ) (u : C(Icc (0 : ℝ) Real.pi, ℂ)) : C(Icc (0 : ℝ) Real.pi, ℂ) :=
  ⟨fun x ↦ op2Raw P Q lam u x, continuousOn_iff_continuous_domRestrict.mp
    (by simpa [uIcc_of_le Real.pi_pos.le] using
      (op2Raw_ac_and_ae_deriv hP hQ lam u).1.continuousOn)⟩

private lemma op1_zero_norm_le {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Icc 0 Real.pi)) (hQ : IntegrableOn Q (Icc 0 Real.pi))
    {lam : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hQ_osc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ Real.pi →
      ‖∫ t in a..b, Q t * Complex.exp (2 * Complex.I * lam * ((t - a : ℝ) : ℂ))‖ ≤ δ) :
    ‖op1 hP hQ lam 0‖ ≤ δ := by
  rw [ContinuousMap.norm_le _ hδ]
  intro x
  change ‖op1Raw P Q lam 0 x‖ ≤ δ
  rw [op1Raw_eq_integral_shift hP hQ lam 0 x.2, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have heq : (∫ t in x..Real.pi,
      Q t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ)) *
        (1 - Complex.I * primInt P (extIcc 0) t)) =
      ∫ t in x..Real.pi, Q t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ)) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp [primInt, extIcc, IccExtend]
  rw [heq]; exact hQ_osc x Real.pi x.2.1 x.2.2 le_rfl

private lemma op2_zero_norm_le {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Icc 0 Real.pi)) (hQ : IntegrableOn Q (Icc 0 Real.pi))
    {lam : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hP_osc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ Real.pi →
      ‖∫ t in a..b, P t * Complex.exp (-2 * Complex.I * lam * ((t - b : ℝ) : ℂ))‖ ≤ δ) :
    ‖op2 hP hQ lam 0‖ ≤ δ := by
  rw [ContinuousMap.norm_le _ hδ]
  intro x
  change ‖op2Raw P Q lam 0 x‖ ≤ δ
  rw [op2Raw_eq_integral_shift hP hQ lam 0 x.2, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have heq : (∫ t in (0 : ℝ)..x,
      P t * Complex.exp (-2 * Complex.I * lam * ((t - x : ℝ) : ℂ)) *
        (1 + Complex.I * primInt Q (extIcc 0) t)) =
      ∫ t in (0 : ℝ)..x, P t * Complex.exp (-2 * Complex.I * lam * ((t - x : ℝ) : ℂ)) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp [primInt, extIcc, IccExtend]
  rw [heq]; exact hP_osc 0 x le_rfl x.2.1 x.2.2

private lemma dist_op1_le {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Icc 0 Real.pi)) (hQ : IntegrableOn Q (Icc 0 Real.pi))
    {lam : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hQ_osc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ Real.pi →
      ‖∫ t in a..b, Q t * Complex.exp (2 * Complex.I * lam * ((t - a : ℝ) : ℂ))‖ ≤ δ)
    (u₁ u₂ : C(Icc (0 : ℝ) Real.pi, ℂ)) :
    dist (op1 hP hQ lam u₁) (op1 hP hQ lam u₂) ≤
      (2 * δ * ∫ s in (0 : ℝ)..Real.pi, ‖P s‖) * dist u₁ u₂ := by
  set L₁ := ∫ s in (0 : ℝ)..Real.pi, ‖P s‖
  have hL₁ : 0 ≤ L₁ := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ norm_nonneg _
  rw [ContinuousMap.dist_le (by positivity)]
  intro x
  rw [dist_eq_norm]
  change ‖op1Raw P Q lam u₁ x - op1Raw P Q lam u₂ x‖ ≤ _
  rw [op1Raw_eq_integral_shift hP hQ lam u₁ x.2, op1Raw_eq_integral_shift hP hQ lam u₂ x.2]
  let w : ℝ → ℂ := fun s ↦ extIcc u₁ s - extIcc u₂ s
  have hw_cont : Continuous w := (continuous_extIcc u₁).sub (continuous_extIcc u₂)
  let F : ℝ → ℂ := primInt P w
  let g' : ℝ → ℂ := fun t ↦ Q t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))
  let G : ℝ → ℂ := fun t ↦ ∫ τ in (x : ℝ)..t, (Icc (0 : ℝ) Real.pi).indicator g' τ
  have hg'_cont : Continuous (fun t : ℝ ↦ Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ))) :=
    by fun_prop
  have hg'_int : IntegrableOn g' (Icc 0 Real.pi) :=
    integrableOn_mul_continuous_Icc hQ hg'_cont
  have hG_eq : ∀ t ∈ Icc (x : ℝ) Real.pi, G t = ∫ τ in (x : ℝ)..t, g' τ := by
    intro t ht
    dsimp [G]
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    exact indicator_of_mem (⟨x.2.1.trans hτ.1.le, hτ.2.trans ht.2⟩ : τ ∈ Icc 0 Real.pi) _
  have hG_ac_d : AbsolutelyContinuousOnInterval G x Real.pi ∧
      ∀ᵐ t ∂volume.restrict (Icc (x : ℝ) Real.pi), HasDerivAt G (g' t) t :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      x.2.2 (hg'_int.mono_set (Icc_subset_Icc_left x.2.1))).mpr fun t ht ↦ by
        rw [hG_eq t ht, hG_eq x ⟨le_rfl, x.2.2⟩, intervalIntegral.integral_same, zero_add]
  have hF_ac_d := ac_and_ae_deriv_primInt hP hw_cont
  have hsub_x : Icc (x : ℝ) Real.pi ⊆ Icc 0 Real.pi := Icc_subset_Icc_left x.2.1
  have hibp := ibp_ac_intervalIntegral x.2.2
    (hF_ac_d.1.mono (by rw [uIcc_of_le x.2.2, uIcc_of_le Real.pi_pos.le]; exact hsub_x))
    hG_ac_d.1
    ((integrableOn_mul_continuous_Icc hP hw_cont).mono_set hsub_x)
    (hg'_int.mono_set hsub_x)
    (ae_restrict_of_ae_restrict_of_subset hsub_x hF_ac_d.2)
    hG_ac_d.2
  have hGx0 : G x = 0 := by simp [G]
  rw [hGx0, mul_zero, sub_zero] at hibp
  have hi (v : C(Icc (0 : ℝ) Real.pi, ℂ)) :
      IntervalIntegrable (fun t ↦ Q t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ)) *
        (1 - Complex.I * primInt P (extIcc v) t)) volume x Real.pi := by
    have h1 : IntervalIntegrable
        (fun t ↦ Q t * (Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ)) *
          (1 - Complex.I * primInt P (extIcc v) t))) volume x Real.pi :=
      intervalIntegrable_Icc (integrableOn_mul_continuous_Icc hQ (hg'_cont.mul
        (continuous_const.sub
          (continuous_const.mul (continuous_primInt hP (continuous_extIcc v))))))
        x.2 (right_mem_Icc.mpr Real.pi_pos.le) x.2.2
    exact h1.congr fun _ _ ↦ by ring
  have hdiff_int : (-Complex.I * ∫ t in x..Real.pi,
      Q t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ)) *
        (1 - Complex.I * primInt P (extIcc u₁) t)) -
    (-Complex.I * ∫ t in x..Real.pi,
      Q t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ)) *
        (1 - Complex.I * primInt P (extIcc u₂) t)) =
      -(F Real.pi * G Real.pi - ∫ t in (x : ℝ)..Real.pi, (P t * w t) * G t) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub (hi u₁) (hi u₂)]
    have hcongr : (∫ t in x..Real.pi,
        (Q t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ)) *
            (1 - Complex.I * primInt P (extIcc u₁) t) -
          Q t * Complex.exp (2 * Complex.I * lam * ((t - x : ℝ) : ℂ)) *
            (1 - Complex.I * primInt P (extIcc u₂) t))) =
        -Complex.I * ∫ t in (x : ℝ)..Real.pi, F t * g' t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le x.2.2] at ht
      dsimp [F, g', w]
      rw [primInt_sub hP (continuous_extIcc u₁) (continuous_extIcc u₂) ⟨x.2.1.trans ht.1, ht.2⟩]
      ring
    rw [hcongr, ← mul_assoc, show -Complex.I * -Complex.I = -1 by simp,
      neg_one_mul, ← eq_sub_of_add_eq' hibp]
  rw [hdiff_int, norm_neg]
  have hG_bound : ∀ t ∈ Icc (x : ℝ) Real.pi, ‖G t‖ ≤ δ := by
    intro t ht
    rw [hG_eq t ht]
    exact hQ_osc x t x.2.1 ht.1 ht.2
  have hF_pi : ‖F Real.pi‖ ≤ L₁ * dist u₁ u₂ :=
    norm_primInt_le hP hw_cont dist_nonneg (fun s hs ↦ norm_extIcc_sub_le u₁ u₂ hs)
      (right_mem_Icc.mpr Real.pi_pos.le)
  have hdom2 : IntervalIntegrable (fun t ↦ ‖P t‖ * (dist u₁ u₂ * δ)) volume x Real.pi :=
    (intervalIntegrable_Icc hP x.2 (right_mem_Icc.mpr Real.pi_pos.le) x.2.2).norm.mul_const _
  have hint2 : ‖∫ t in (x : ℝ)..Real.pi, (P t * w t) * G t‖ ≤ L₁ * (dist u₁ u₂ * δ) := by
    calc ‖∫ t in (x : ℝ)..Real.pi, (P t * w t) * G t‖
      _ ≤ ∫ t in (x : ℝ)..Real.pi, ‖P t‖ * (dist u₁ u₂ * δ) := by
          refine intervalIntegral.norm_integral_le_of_norm_le x.2.2 ?_ hdom2
          filter_upwards with t ht
          have ht_Icc : t ∈ Icc 0 Real.pi := ⟨x.2.1.trans ht.1.le, ht.2⟩
          rw [norm_mul, norm_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (norm_extIcc_sub_le u₁ u₂ ht_Icc) (hG_bound t ⟨ht.1.le, ht.2⟩)
              (norm_nonneg _) dist_nonneg) (norm_nonneg _)
      _ = (∫ t in (x : ℝ)..Real.pi, ‖P t‖) * (dist u₁ u₂ * δ) :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ L₁ * (dist u₁ u₂ * δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [L₁]
          rw [intervalIntegral.integral_of_le x.2.2, intervalIntegral.integral_of_le Real.pi_pos.le,
            ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
          exact setIntegral_mono_set hP.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
            hsub_x.eventuallySubset
  calc ‖F Real.pi * G Real.pi - ∫ t in (x : ℝ)..Real.pi, (P t * w t) * G t‖
    _ ≤ ‖F Real.pi * G Real.pi‖ + ‖∫ t in (x : ℝ)..Real.pi, (P t * w t) * G t‖ := norm_sub_le _ _
    _ = ‖F Real.pi‖ * ‖G Real.pi‖ + ‖∫ t in (x : ℝ)..Real.pi, (P t * w t) * G t‖ := by
        rw [norm_mul]
    _ ≤ (L₁ * dist u₁ u₂) * δ + L₁ * (dist u₁ u₂ * δ) := by
        gcongr
        exact hG_bound Real.pi ⟨x.2.2, le_rfl⟩
    _ = (2 * δ * L₁) * dist u₁ u₂ := by ring

private lemma dist_op2_le {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Icc 0 Real.pi)) (hQ : IntegrableOn Q (Icc 0 Real.pi))
    {lam : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hP_osc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ Real.pi →
      ‖∫ t in a..b, P t * Complex.exp (-2 * Complex.I * lam * ((t - b : ℝ) : ℂ))‖ ≤ δ)
    (u₁ u₂ : C(Icc (0 : ℝ) Real.pi, ℂ)) :
    dist (op2 hP hQ lam u₁) (op2 hP hQ lam u₂) ≤
      (δ * ∫ s in (0 : ℝ)..Real.pi, ‖Q s‖) * dist u₁ u₂ := by
  set L₂ := ∫ s in (0 : ℝ)..Real.pi, ‖Q s‖
  have hL₂ : 0 ≤ L₂ := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ norm_nonneg _
  rw [ContinuousMap.dist_le (by positivity)]
  intro x
  rw [dist_eq_norm]
  change ‖op2Raw P Q lam u₁ x - op2Raw P Q lam u₂ x‖ ≤ _
  rw [op2Raw_eq_integral_shift hP hQ lam u₁ x.2, op2Raw_eq_integral_shift hP hQ lam u₂ x.2]
  let w : ℝ → ℂ := fun s ↦ extIcc u₁ s - extIcc u₂ s
  have hw_cont : Continuous w := (continuous_extIcc u₁).sub (continuous_extIcc u₂)
  let F : ℝ → ℂ := primInt Q w
  let h' : ℝ → ℂ := fun t ↦ P t * Complex.exp (-2 * Complex.I * lam * ((t - x : ℝ) : ℂ))
  let H : ℝ → ℂ := fun t ↦ -∫ τ in t..(x : ℝ), (Icc (0 : ℝ) Real.pi).indicator h' τ
  have hh'_cont : Continuous (fun t : ℝ ↦ Complex.exp (-2 * Complex.I * lam * ((t - x : ℝ) : ℂ))) :=
    by fun_prop
  have hh'_int : IntegrableOn h' (Icc 0 Real.pi) :=
    integrableOn_mul_continuous_Icc hP hh'_cont
  have hH_eq : ∀ t ∈ Icc (0 : ℝ) x, H t = -∫ τ in t..(x : ℝ), h' τ := by
    intro t ht
    dsimp [H]
    rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    exact indicator_of_mem (⟨ht.1.trans hτ.1.le, hτ.2.trans x.2.2⟩ : τ ∈ Icc 0 Real.pi) _
  have hsub_x : Icc (0 : ℝ) x ⊆ Icc 0 Real.pi := Icc_subset_Icc_right x.2.2
  have hH_sub : ∀ t ∈ Icc (0 : ℝ) x,
      H t = (∫ τ in (0 : ℝ)..t, h' τ) - ∫ τ in (0 : ℝ)..(x : ℝ), h' τ := by
    intro t ht
    rw [hH_eq t ht]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_Icc hh'_int (left_mem_Icc.mpr Real.pi_pos.le)
        ⟨ht.1, ht.2.trans x.2.2⟩ ht.1)
      (intervalIntegrable_Icc hh'_int ⟨ht.1, ht.2.trans x.2.2⟩ x.2 ht.2)
    rw [← hsplit]; ring
  have hH_ac_d : AbsolutelyContinuousOnInterval H 0 x ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) x), HasDerivAt H (h' t) t :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      x.2.1 (hh'_int.mono_set hsub_x)).mpr fun t ht ↦ by
        rw [hH_sub t ht, hH_sub 0 ⟨le_rfl, x.2.1⟩, intervalIntegral.integral_same]
        ring
  have hF_ac_d := ac_and_ae_deriv_primInt hQ hw_cont
  have hibp := ibp_ac_intervalIntegral x.2.1
    (hF_ac_d.1.mono (by rw [uIcc_of_le x.2.1, uIcc_of_le Real.pi_pos.le]; exact hsub_x))
    hH_ac_d.1
    ((integrableOn_mul_continuous_Icc hQ hw_cont).mono_set hsub_x)
    (hh'_int.mono_set hsub_x)
    (ae_restrict_of_ae_restrict_of_subset hsub_x hF_ac_d.2)
    hH_ac_d.2
  have hF0 : primInt Q w 0 = 0 := by simp [primInt]
  have hHx : H x = 0 := by simp [H]
  rw [hHx, hF0, mul_zero, zero_mul, sub_self] at hibp
  have hi (v : C(Icc (0 : ℝ) Real.pi, ℂ)) :
      IntervalIntegrable (fun t ↦ P t * Complex.exp (-2 * Complex.I * lam * ((t - x : ℝ) : ℂ)) *
        (1 + Complex.I * primInt Q (extIcc v) t)) volume 0 x := by
    have h1 : IntervalIntegrable
        (fun t ↦ P t * (Complex.exp (-2 * Complex.I * lam * ((t - x : ℝ) : ℂ)) *
          (1 + Complex.I * primInt Q (extIcc v) t))) volume 0 x :=
      intervalIntegrable_Icc (integrableOn_mul_continuous_Icc hP (hh'_cont.mul
        (continuous_const.add
          (continuous_const.mul (continuous_primInt hQ (continuous_extIcc v))))))
        (left_mem_Icc.mpr Real.pi_pos.le) x.2 x.2.1
    exact h1.congr fun _ _ ↦ by ring
  have hdiff_int : (-Complex.I * ∫ t in (0 : ℝ)..x,
      P t * Complex.exp (-2 * Complex.I * lam * ((t - x : ℝ) : ℂ)) *
        (1 + Complex.I * primInt Q (extIcc u₁) t)) -
    (-Complex.I * ∫ t in (0 : ℝ)..x,
      P t * Complex.exp (-2 * Complex.I * lam * ((t - x : ℝ) : ℂ)) *
        (1 + Complex.I * primInt Q (extIcc u₂) t)) =
      -(∫ t in (0 : ℝ)..x, (Q t * w t) * H t) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub (hi u₁) (hi u₂)]
    have hcongr : (∫ t in (0 : ℝ)..x,
        (P t * Complex.exp (-2 * Complex.I * lam * ((t - x : ℝ) : ℂ)) *
            (1 + Complex.I * primInt Q (extIcc u₁) t) -
          P t * Complex.exp (-2 * Complex.I * lam * ((t - x : ℝ) : ℂ)) *
            (1 + Complex.I * primInt Q (extIcc u₂) t))) =
        Complex.I * ∫ t in (0 : ℝ)..x, F t * h' t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le x.2.1] at ht
      dsimp [F, h', w]
      rw [primInt_sub hQ (continuous_extIcc u₁) (continuous_extIcc u₂) ⟨ht.1, ht.2.trans x.2.2⟩]
      ring
    rw [hcongr, ← mul_assoc, show -Complex.I * Complex.I = 1 by simp, one_mul,
      eq_neg_of_add_eq_zero_right hibp]
  rw [hdiff_int, norm_neg]
  have hH_bound : ∀ t ∈ Icc (0 : ℝ) x, ‖H t‖ ≤ δ := by
    intro t ht
    rw [hH_eq t ht, norm_neg]
    exact hP_osc t x ht.1 ht.2 x.2.2
  have hdom2 : IntervalIntegrable (fun t ↦ ‖Q t‖ * (dist u₁ u₂ * δ)) volume 0 x :=
    (intervalIntegrable_Icc hQ (left_mem_Icc.mpr Real.pi_pos.le) x.2 x.2.1).norm.mul_const _
  calc ‖∫ t in (0 : ℝ)..x, (Q t * w t) * H t‖
    _ ≤ ∫ t in (0 : ℝ)..x, ‖Q t‖ * (dist u₁ u₂ * δ) := by
        refine intervalIntegral.norm_integral_le_of_norm_le x.2.1 ?_ hdom2
        filter_upwards with t ht
        have ht_Icc : t ∈ Icc 0 Real.pi := ⟨ht.1.le, ht.2.trans x.2.2⟩
        rw [norm_mul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (norm_extIcc_sub_le u₁ u₂ ht_Icc) (hH_bound t ⟨ht.1.le, ht.2⟩)
            (norm_nonneg _) dist_nonneg) (norm_nonneg _)
    _ = (∫ t in (0 : ℝ)..x, ‖Q t‖) * (dist u₁ u₂ * δ) :=
        intervalIntegral.integral_mul_const _ _
    _ ≤ L₂ * (dist u₁ u₂ * δ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp [L₂]
        rw [intervalIntegral.integral_of_le x.2.1, intervalIntegral.integral_of_le Real.pi_pos.le,
          ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
        exact setIntegral_mono_set hQ.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hsub_x.eventuallySubset
    _ = (δ * L₂) * dist u₁ u₂ := by ring

end VolterraConstruction

/-- **Existence of the asymptotic fundamental solution matrix $Y_+(x, \lambda)$ `(2)`–`(3)` on
$\Omega_+$.** For any $P, Q \in L_1(0, \pi)$ and $r > 0$, there exists $\lambda_0 > 0$ such that
the Dirac system `(1)` admits an asymptotic fundamental solution matrix $Y_+(x, \lambda)$ on
$\Omega_+ = \{\mathrm{Im}\lambda > -r, |\lambda| > \lambda_0\}$. -/
theorem exists_diracAsymptoticFundMat_plus {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Ioo 0 Real.pi)) (hQ : IntegrableOn Q (Ioo 0 Real.pi))
    {r : ℝ} (hr : 0 < r) :
    ∃ lam0 > 0, Nonempty (DiracAsymptoticFundMat P Q r lam0 true) := by
  have hP_Icc : IntegrableOn P (Icc 0 Real.pi) := by
    simpa [IntegrableOn, diracMeasure_eq_restrict_Icc] using hP
  have hQ_Icc : IntegrableOn Q (Icc 0 Real.pi) := by
    simpa [IntegrableOn, diracMeasure_eq_restrict_Icc] using hQ
  set L₁ := ∫ s in (0 : ℝ)..Real.pi, ‖P s‖
  set L₂ := ∫ s in (0 : ℝ)..Real.pi, ‖Q s‖
  have hL₁ : 0 ≤ L₁ := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ norm_nonneg _
  have hL₂ : 0 ≤ L₂ := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ norm_nonneg _
  let δ₀ : ℝ := 1 / (4 * (L₁ + L₂ + 1))
  have hδ₀ : 0 < δ₀ := by positivity
  obtain ⟨R₁, hR₁, hQ_rl₀⟩ := uniform_riemann_lebesgue_exp_two_mul_I hQ hr hδ₀
  obtain ⟨R₂, hR₂, hP_rl₀⟩ := uniform_riemann_lebesgue_exp_neg_two_mul_I hP hr hδ₀
  let lam0 : ℝ := max R₁ R₂
  have hlam0 : 0 < lam0 := lt_of_lt_of_le hR₁ (le_max_left _ _)
  have hcontract (lam : ℂ) (hlam : lam ∈ omegaPlus r lam0) :
      ContractingWith (1 / 2 : ℝ≥0) (op1 hP_Icc hQ_Icc lam) ∧
        ContractingWith (1 / 2 : ℝ≥0) (op2 hP_Icc hQ_Icc lam) := by
    rw [mem_omegaPlus_iff] at hlam
    have hQ_osc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ Real.pi →
        ‖∫ t in a..b, Q t * Complex.exp (2 * Complex.I * lam * ((t - a : ℝ) : ℂ))‖ ≤ δ₀ :=
      fun a b ha hab hb ↦ le_of_lt (hQ_rl₀ lam hlam.1
        (lt_of_le_of_lt (le_max_left _ _) hlam.2) a b ha hab hb)
    have hP_osc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ Real.pi →
        ‖∫ t in a..b, P t * Complex.exp (-2 * Complex.I * lam * ((t - b : ℝ) : ℂ))‖ ≤ δ₀ :=
      fun a b ha hab hb ↦ le_of_lt (hP_rl₀ lam hlam.1
        (lt_of_le_of_lt (le_max_right _ _) hlam.2) a b ha hab hb)
    have hlip1 : 2 * δ₀ * L₁ ≤ (1 / 2 : ℝ≥0) := by
      push_cast; dsimp [δ₀]
      rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith
    have hlip2 : δ₀ * L₂ ≤ (1 / 2 : ℝ≥0) := by
      push_cast; dsimp [δ₀]
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith
    refine ⟨⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦
        (dist_op1_le hP_Icc hQ_Icc hδ₀.le hQ_osc u₁ u₂).trans
          (mul_le_mul_of_nonneg_right hlip1 dist_nonneg)⟩,
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦
        (dist_op2_le hP_Icc hQ_Icc hδ₀.le hP_osc u₁ u₂).trans
          (mul_le_mul_of_nonneg_right hlip2 dist_nonneg)⟩⟩
  classical
  let v₁ : ℂ → C(Icc (0 : ℝ) Real.pi, ℂ) := fun lam ↦
    if h : lam ∈ omegaPlus r lam0 then
      Classical.choose ((hcontract lam h).1.exists_fixedPoint 0 (by simp))
    else 0
  let v₂ : ℂ → C(Icc (0 : ℝ) Real.pi, ℂ) := fun lam ↦
    if h : lam ∈ omegaPlus r lam0 then
      Classical.choose ((hcontract lam h).2.exists_fixedPoint 0 (by simp))
    else 0
  have hv₁_fix : ∀ lam ∈ omegaPlus r lam0, op1 hP_Icc hQ_Icc lam (v₁ lam) = v₁ lam :=
    fun lam hlam ↦ by
      dsimp [v₁]; split_ifs
      exact (Classical.choose_spec ((hcontract lam hlam).1.exists_fixedPoint 0 (by simp))).1
  have hv₂_fix : ∀ lam ∈ omegaPlus r lam0, op2 hP_Icc hQ_Icc lam (v₂ lam) = v₂ lam :=
    fun lam hlam ↦ by
      dsimp [v₂]; split_ifs
      exact (Classical.choose_spec ((hcontract lam hlam).2.exists_fixedPoint 0 (by simp))).1
  let rem : ℂ → Fin 2 → Fin 2 → ℝ → ℂ := fun lam j k x ↦
    match j, k with
    | 0, 0 => -Complex.I * primInt P (extIcc (v₁ lam)) x
    | 0, 1 => op2Raw P Q lam (v₂ lam) x
    | 1, 0 => op1Raw P Q lam (v₁ lam) x
    | 1, 1 => Complex.I * primInt Q (extIcc (v₂ lam)) x
  let mat : ℂ → Fin 2 → Fin 2 → ℝ → ℂ := fun lam j k x ↦
    match j, k with
    | 0, 0 => (1 + rem lam 0 0 x) * Complex.exp (Complex.I * lam * x)
    | 0, 1 => rem lam 0 1 x * Complex.exp (-Complex.I * lam * x)
    | 1, 0 => rem lam 1 0 x * Complex.exp (Complex.I * lam * x)
    | 1, 1 => (1 + rem lam 1 1 x) * Complex.exp (-Complex.I * lam * x)
  have hv_bound : ∀ {lam : ℂ} (hlam : lam ∈ omegaPlus r lam0) {δ : ℝ} (hδ : 0 ≤ δ),
      (∀ a b, 0 ≤ a → a ≤ b → b ≤ Real.pi →
        ‖∫ t in a..b, Q t * Complex.exp (2 * Complex.I * lam * ((t - a : ℝ) : ℂ))‖ ≤ δ) →
      (∀ a b, 0 ≤ a → a ≤ b → b ≤ Real.pi →
        ‖∫ t in a..b, P t * Complex.exp (-2 * Complex.I * lam * ((t - b : ℝ) : ℂ))‖ ≤ δ) →
      ‖v₁ lam‖ ≤ 2 * δ ∧ ‖v₂ lam‖ ≤ 2 * δ := by
    intro lam hlam δ hδ hQ_osc hP_osc
    have hd1 := (hcontract lam hlam).1.2.dist_le_mul (v₁ lam) 0
    have hd2 := (hcontract lam hlam).2.2.dist_le_mul (v₂ lam) 0
    rw [dist_eq_norm, dist_zero_right, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hd1 hd2
    have h1 := (norm_le_insert' (op1 hP_Icc hQ_Icc lam (v₁ lam)) (op1 hP_Icc hQ_Icc lam 0)).trans
      (add_le_add (op1_zero_norm_le hP_Icc hQ_Icc hδ hQ_osc) hd1)
    have h2 := (norm_le_insert' (op2 hP_Icc hQ_Icc lam (v₂ lam)) (op2 hP_Icc hQ_Icc lam 0)).trans
      (add_le_add (op2_zero_norm_le hP_Icc hQ_Icc hδ hP_osc) hd2)
    rw [hv₁_fix lam hlam] at h1
    rw [hv₂_fix lam hlam] at h2
    exact ⟨by linarith, by linarith⟩
  have hrem_unif : ∀ {lam : ℂ} (hlam : lam ∈ omegaPlus r lam0) {δ : ℝ} (hδ : 0 ≤ δ),
      (∀ a b, 0 ≤ a → a ≤ b → b ≤ Real.pi →
        ‖∫ t in a..b, Q t * Complex.exp (2 * Complex.I * lam * ((t - a : ℝ) : ℂ))‖ ≤ δ) →
      (∀ a b, 0 ≤ a → a ≤ b → b ≤ Real.pi →
        ‖∫ t in a..b, P t * Complex.exp (-2 * Complex.I * lam * ((t - b : ℝ) : ℂ))‖ ≤ δ) →
      ∀ j k, ∀ x ∈ Icc 0 Real.pi, ‖rem lam j k x‖ ≤ max 2 (2 * max L₁ L₂) * δ := by
    intro lam hlam δ hδ hQ_osc hP_osc j k x hx
    obtain ⟨hv1, hv2⟩ := hv_bound hlam hδ hQ_osc hP_osc
    have hM1 : 2 ≤ max 2 (2 * max L₁ L₂) := le_max_left _ _
    have hM2 : 2 * L₁ ≤ max 2 (2 * max L₁ L₂) :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two).trans (le_max_right _ _)
    have hM3 : 2 * L₂ ≤ max 2 (2 * max L₁ L₂) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two).trans (le_max_right _ _)
    fin_cases j <;> fin_cases k
    · change ‖-Complex.I * primInt P (extIcc (v₁ lam)) x‖ ≤ _
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact (norm_primInt_le hP_Icc (continuous_extIcc _) (norm_nonneg _)
        (fun s hs ↦ norm_extIcc_le _ hs) hx).trans
        ((mul_le_mul_of_nonneg_left hv1 hL₁).trans (by nlinarith))
    · have heq : rem lam 0 1 x = v₂ lam ⟨x, hx⟩ :=
        congrArg (fun f : C(Icc (0 : ℝ) Real.pi, ℂ) ↦ f ⟨x, hx⟩) (hv₂_fix lam hlam)
      rw [heq]; exact (ContinuousMap.norm_coe_le_norm _ _).trans (hv2.trans (by nlinarith))
    · have heq : rem lam 1 0 x = v₁ lam ⟨x, hx⟩ :=
        congrArg (fun f : C(Icc (0 : ℝ) Real.pi, ℂ) ↦ f ⟨x, hx⟩) (hv₁_fix lam hlam)
      rw [heq]; exact (ContinuousMap.norm_coe_le_norm _ _).trans (hv1.trans (by nlinarith))
    · change ‖Complex.I * primInt Q (extIcc (v₂ lam)) x‖ ≤ _
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (norm_primInt_le hQ_Icc (continuous_extIcc _) (norm_nonneg _)
        (fun s hs ↦ norm_extIcc_le _ hs) hx).trans
        ((mul_le_mul_of_nonneg_left hv2 hL₂).trans (by nlinarith))
  have hrem_ac : ∀ lam ∈ omegaPlus r lam0, ∀ j k,
      AbsolutelyContinuousOnInterval (rem lam j k) 0 Real.pi := fun lam _ j k ↦ by
    fin_cases j <;> fin_cases k
    · exact (ac_and_ae_deriv_primInt hP_Icc (continuous_extIcc _)).1.const_smul (-Complex.I)
    · exact (op2Raw_ac_and_ae_deriv hP_Icc hQ_Icc lam (v₂ lam)).1
    · exact (op1Raw_ac_and_ae_deriv hP_Icc hQ_Icc lam (v₁ lam)).1
    · exact (ac_and_ae_deriv_primInt hQ_Icc (continuous_extIcc _)).1.const_smul Complex.I
  have hrem_deriv : ∀ lam ∈ omegaPlus r lam0,
      (∀ᵐ x ∂volume.restrict (Icc 0 Real.pi),
        HasDerivAt (rem lam 0 0) (-Complex.I * P x * rem lam 1 0 x) x) ∧
      (∀ᵐ x ∂volume.restrict (Icc 0 Real.pi),
        HasDerivAt (rem lam 1 0)
          (-2 * Complex.I * lam * rem lam 1 0 x + Complex.I * Q x * (1 + rem lam 0 0 x)) x) ∧
      (∀ᵐ x ∂volume.restrict (Icc 0 Real.pi),
        HasDerivAt (rem lam 0 1)
          (2 * Complex.I * lam * rem lam 0 1 x - Complex.I * P x * (1 + rem lam 1 1 x)) x) ∧
      (∀ᵐ x ∂volume.restrict (Icc 0 Real.pi),
        HasDerivAt (rem lam 1 1) (Complex.I * Q x * rem lam 0 1 x) x) := by
    intro lam hlam
    have hv1_eq : ∀ x ∈ Icc 0 Real.pi, extIcc (v₁ lam) x = rem lam 1 0 x := fun x hx ↦ by
      rw [extIcc_of_mem _ hx]
      exact (congrArg (fun f : C(Icc (0 : ℝ) Real.pi, ℂ) ↦ f ⟨x, hx⟩) (hv₁_fix lam hlam)).symm
    have hv2_eq : ∀ x ∈ Icc 0 Real.pi, extIcc (v₂ lam) x = rem lam 0 1 x := fun x hx ↦ by
      rw [extIcc_of_mem _ hx]
      exact (congrArg (fun f : C(Icc (0 : ℝ) Real.pi, ℂ) ↦ f ⟨x, hx⟩) (hv₂_fix lam hlam)).symm
    refine ⟨?_, ?_, (op2Raw_ac_and_ae_deriv hP_Icc hQ_Icc lam (v₂ lam)).2, ?_⟩
    · filter_upwards [(ac_and_ae_deriv_primInt hP_Icc (continuous_extIcc (v₁ lam))).2,
        ae_restrict_mem measurableSet_Icc] with x hx hx_Icc
      refine (hx.const_mul (-Complex.I)).congr_deriv ?_; rw [hv1_eq x hx_Icc]; ring
    · filter_upwards [(op1Raw_ac_and_ae_deriv hP_Icc hQ_Icc lam (v₁ lam)).2] with x hx
      refine hx.congr_deriv ?_; dsimp [rem]; ring
    · filter_upwards [(ac_and_ae_deriv_primInt hQ_Icc (continuous_extIcc (v₂ lam))).2,
        ae_restrict_mem measurableSet_Icc] with x hx hx_Icc
      refine (hx.const_mul Complex.I).congr_deriv ?_; rw [hv2_eq x hx_Icc]; ring
  have hcol : ∀ lam ∈ omegaPlus r lam0, ∀ k : Fin 2,
      IsDiracACSolution P Q lam (fun j x ↦ mat lam j k x) := by
    intro lam hlam k
    let eP : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * lam * (x : ℂ))
    let eM : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * lam * (x : ℂ))
    have heP_d (x : ℝ) : HasDerivAt eP (Complex.I * lam * eP x) x :=
      ((hasDerivAt_id x).ofReal_comp.const_mul (Complex.I * lam)).cexp.congr_deriv
        (by dsimp [eP]; ring)
    have heM_d (x : ℝ) : HasDerivAt eM (-Complex.I * lam * eM x) x :=
      ((hasDerivAt_id x).ofReal_comp.const_mul (-Complex.I * lam)).cexp.congr_deriv
        (by dsimp [eM]; ring)
    have heP_ac : AbsolutelyContinuousOnInterval eP 0 Real.pi :=
      ac_of_everywhere_hasDerivAt heP_d
        (continuous_const.mul (continuous_iff_continuousAt.mpr fun x ↦ (heP_d x).continuousAt))
    have heM_ac : AbsolutelyContinuousOnInterval eM 0 Real.pi :=
      ac_of_everywhere_hasDerivAt heM_d
        (continuous_const.mul (continuous_iff_continuousAt.mpr fun x ↦ (heM_d x).continuousAt))
    obtain ⟨hd00, hd10, hd01, hd11⟩ := hrem_deriv lam hlam
    fin_cases k
    · refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact (((LipschitzWith.const (1 : ℂ)).lipschitzOnWith.absolutelyContinuousOnInterval).add
            (hrem_ac lam hlam 0 0)).smul heP_ac
        · exact (hrem_ac lam hlam 1 0).smul heP_ac
      · rw [diracMeasure_eq_restrict_Icc]
        filter_upwards [hd00, hd10] with x hx00 hx10
        have h0 : HasDerivAt (fun t ↦ mat lam 0 0 t)
            ((-Complex.I * P x * rem lam 1 0 x) * eP x +
              (1 + rem lam 0 0 x) * (Complex.I * lam * eP x)) x :=
          (hx00.const_add 1).mul (heP_d x)
        have h1 : HasDerivAt (fun t ↦ mat lam 1 0 t)
            ((-2 * Complex.I * lam * rem lam 1 0 x + Complex.I * Q x * (1 + rem lam 0 0 x)) * eP x +
              rem lam 1 0 x * (Complex.I * lam * eP x)) x :=
          hx10.mul (heP_d x)
        rw [h0.deriv, h1.deriv]
        dsimp only [mat, eP]
        constructor <;> (ring_nf; simp only [Complex.I_sq]; ring)
    · refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact (hrem_ac lam hlam 0 1).smul heM_ac
        · exact (((LipschitzWith.const (1 : ℂ)).lipschitzOnWith.absolutelyContinuousOnInterval).add
            (hrem_ac lam hlam 1 1)).smul heM_ac
      · rw [diracMeasure_eq_restrict_Icc]
        filter_upwards [hd01, hd11] with x hx01 hx11
        have h0 : HasDerivAt (fun t ↦ mat lam 0 1 t)
            ((2 * Complex.I * lam * rem lam 0 1 x - Complex.I * P x * (1 + rem lam 1 1 x)) * eM x +
              rem lam 0 1 x * (-Complex.I * lam * eM x)) x :=
          hx01.mul (heM_d x)
        have h1 : HasDerivAt (fun t ↦ mat lam 1 1 t)
            ((Complex.I * Q x * rem lam 0 1 x) * eM x +
              (1 + rem lam 1 1 x) * (-Complex.I * lam * eM x)) x :=
          (hx11.const_add 1).mul (heM_d x)
        rw [h0.deriv, h1.deriv]
        dsimp only [mat, eM]
        constructor <;> (ring_nf; simp only [Complex.I_sq]; ring)
  refine ⟨lam0, hlam0, ⟨{
    mat := mat
    rem := rem
    mat_eq_zero_zero := fun _ _ ↦ rfl
    mat_eq_zero_one := fun _ _ ↦ rfl
    mat_eq_one_zero := fun _ _ ↦ rfl
    mat_eq_one_one := fun _ _ ↦ rfl
    rem_ac := hrem_ac
    rem_continuousOn := fun lam hlam j k ↦ by
      simpa [uIcc_of_le Real.pi_pos.le] using (hrem_ac lam hlam j k).continuousOn
    rem_tendsto_zero := by
      intro ε hε
      let M : ℝ := max 2 (2 * max L₁ L₂)
      have hM : 0 < M := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
      let δ : ℝ := ε / (2 * M)
      have hδ : 0 < δ := div_pos hε (by positivity)
      obtain ⟨R₁', _, hQ_rl⟩ := uniform_riemann_lebesgue_exp_two_mul_I hQ hr hδ
      obtain ⟨R₂', _, hP_rl⟩ := uniform_riemann_lebesgue_exp_neg_two_mul_I hP hr hδ
      refine ⟨max lam0 (max R₁' R₂'), le_max_left _ _, fun lam hlam hR j k x hx ↦ ?_⟩
      have him : -r < Complex.im lam := (mem_omegaPlus_iff r lam0 lam).mp hlam |>.1
      have hR1 : R₁' < ‖lam‖ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right lam0 _)) hR
      have hR2 : R₂' < ‖lam‖ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right lam0 _)) hR
      have hb := hrem_unif hlam hδ.le
        (fun a b ha hab hb ↦ le_of_lt (hQ_rl lam him hR1 a b ha hab hb))
        (fun a b ha hab hb ↦ le_of_lt (hP_rl lam him hR2 a b ha hab hb)) j k x hx
      refine lt_of_le_of_lt hb ?_
      change M * (ε / (2 * M)) < ε
      have : M * (ε / (2 * M)) = ε / 2 := by field_simp [hM.ne']
      linarith
    rem_weighted_w11Norm_lt := by
      let B : ℝ := max 2 (2 * max L₁ L₂) * δ₀
      have hB : 0 < B := by positivity
      let c₀ : ℝ := Real.pi * B + 2 * Real.pi * B + (1 + B) * (L₁ + L₂) + 1
      refine ⟨c₀, by positivity, fun lam hlam j k ↦ ?_⟩
      have him : -r < Complex.im lam := (mem_omegaPlus_iff r lam0 lam).mp hlam |>.1
      have hl : lam0 < ‖lam‖ := (mem_omegaPlus_iff r lam0 lam).mp hlam |>.2
      have hb : ∀ j' k', ∀ x ∈ Icc 0 Real.pi, ‖rem lam j' k' x‖ ≤ B :=
        hrem_unif hlam hδ₀.le
          (fun a b ha hab hb ↦
            le_of_lt (hQ_rl₀ lam him (lt_of_le_of_lt (le_max_left _ _) hl) a b ha hab hb))
          (fun a b ha hab hb ↦
            le_of_lt (hP_rl₀ lam him (lt_of_le_of_lt (le_max_right _ _) hl) a b ha hab hb))
      have hrem_c (j' k' : Fin 2) : ContinuousOn (rem lam j' k') (Icc 0 Real.pi) := by
        simpa [uIcc_of_le Real.pi_pos.le] using (hrem_ac lam hlam j' k').continuousOn
      have hint_rem : ∫ x in (0 : ℝ)..Real.pi, ‖rem lam j k x‖ ≤ Real.pi * B :=
        (intervalIntegral.integral_mono_on Real.pi_pos.le
          ((hrem_c j k).norm.intervalIntegrable_of_Icc Real.pi_pos.le)
          intervalIntegrable_const fun x hx ↦ hb j k x hx).trans_eq
          (by simp [intervalIntegral.integral_const, smul_eq_mul])
      obtain ⟨hd00, hd10, hd01, hd11⟩ := hrem_deriv lam hlam
      let g : Fin 2 → Fin 2 → ℝ → ℂ := fun j' k' x ↦
        match j', k' with
        | 0, 0 => -Complex.I * P x * rem lam 1 0 x
        | 0, 1 => 2 * Complex.I * lam * rem lam 0 1 x - Complex.I * P x * (1 + rem lam 1 1 x)
        | 1, 0 => -2 * Complex.I * lam * rem lam 1 0 x + Complex.I * Q x * (1 + rem lam 0 0 x)
        | 1, 1 => Complex.I * Q x * rem lam 0 1 x
      have hg_deriv : ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi),
          HasDerivAt (rem lam j k) (g j k x) x := by
        fin_cases j <;> fin_cases k <;> assumption
      have hg_int : IntegrableOn (g j k) (Icc 0 Real.pi) := by
        have hmul (p : ℝ → ℂ) (hp : IntegrableOn p (Icc 0 Real.pi)) (w : ℝ → ℂ)
            (hw : ContinuousOn w (Icc 0 Real.pi)) :
            IntegrableOn (fun x ↦ p x * w x) (Icc 0 Real.pi) := by
          obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
          refine (hp.norm.mul_const (max M 0)).mono'
            (hp.aestronglyMeasurable.mul (hw.aestronglyMeasurable measurableSet_Icc)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 0)) (norm_nonneg _)
        have hcg {f₁ f₂ : ℝ → ℂ} (h₁ : IntegrableOn f₁ (Icc 0 Real.pi))
            (heq : ∀ x, f₁ x = f₂ x) : IntegrableOn f₂ (Icc 0 Real.pi) :=
          h₁.congr_fun (fun x _ ↦ heq x) measurableSet_Icc
        fin_cases j <;> fin_cases k
        · exact hcg ((hmul P hP_Icc _ (hrem_c 1 0)).const_mul (-Complex.I))
            fun _ ↦ by dsimp [g]; ring
        · exact hcg (((hrem_c 0 1).integrableOn_Icc.const_mul (2 * Complex.I * lam)).sub
            ((hmul P hP_Icc _ ((continuousOn_const (c := (1 : ℂ))).add (hrem_c 1 1))).const_mul
              Complex.I)) fun _ ↦ by dsimp [g]; ring
        · exact hcg (((hrem_c 1 0).integrableOn_Icc.const_mul (-2 * Complex.I * lam)).add
            ((hmul Q hQ_Icc _ ((continuousOn_const (c := (1 : ℂ))).add (hrem_c 0 0))).const_mul
              Complex.I)) fun _ ↦ by dsimp [g]; ring
        · exact hcg ((hmul Q hQ_Icc _ (hrem_c 0 1)).const_mul Complex.I)
            fun _ ↦ by dsimp [g]; ring
      have hderiv_bound : ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi),
          ‖deriv (rem lam j k) x‖ ≤ 2 * ‖lam‖ * B + (1 + B) * (‖P x‖ + ‖Q x‖) := by
        filter_upwards [hg_deriv, ae_restrict_mem measurableSet_Icc] with x hx hx_Icc
        rw [hx.deriv]
        fin_cases j <;> fin_cases k <;> dsimp [g]
        · rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
          have := mul_le_mul_of_nonneg_left (hb 1 0 x hx_Icc) (norm_nonneg (P x))
          nlinarith [norm_nonneg lam, hB.le, norm_nonneg (P x), norm_nonneg (Q x)]
        · have h1 : ‖2 * Complex.I * lam * rem lam 0 1 x‖ ≤ 2 * ‖lam‖ * B := by
            simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
            exact mul_le_mul_of_nonneg_left (hb 0 1 x hx_Icc) (by positivity)
          have h2 : ‖Complex.I * P x * (1 + rem lam 1 1 x)‖ ≤ ‖P x‖ * (1 + B) := by
            simp only [norm_mul, Complex.norm_I, one_mul]
            exact mul_le_mul_of_nonneg_left
              ((norm_add_le _ _).trans (by simpa using hb 1 1 x hx_Icc)) (norm_nonneg _)
          have := (norm_sub_le _ _).trans (add_le_add h1 h2)
          nlinarith [norm_nonneg (P x), norm_nonneg (Q x)]
        · have h1 : ‖-2 * Complex.I * lam * rem lam 1 0 x‖ ≤ 2 * ‖lam‖ * B := by
            simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
            exact mul_le_mul_of_nonneg_left (hb 1 0 x hx_Icc) (by positivity)
          have h2 : ‖Complex.I * Q x * (1 + rem lam 0 0 x)‖ ≤ ‖Q x‖ * (1 + B) := by
            simp only [norm_mul, Complex.norm_I, one_mul]
            exact mul_le_mul_of_nonneg_left
              ((norm_add_le _ _).trans (by simpa using hb 0 0 x hx_Icc)) (norm_nonneg _)
          have := (norm_add_le _ _).trans (add_le_add h1 h2)
          nlinarith [norm_nonneg (P x), norm_nonneg (Q x)]
        · rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
          have := mul_le_mul_of_nonneg_left (hb 0 1 x hx_Icc) (norm_nonneg (Q x))
          nlinarith [norm_nonneg lam, hB.le, norm_nonneg (P x), norm_nonneg (Q x)]
      have hdom_int : IntervalIntegrable
          (fun x ↦ 2 * ‖lam‖ * B + (1 + B) * (‖P x‖ + ‖Q x‖)) volume 0 Real.pi :=
        intervalIntegrable_const.add (((intervalIntegrable_iff_integrableOn_Icc_of_le
          Real.pi_pos.le).mpr (hP_Icc.norm.add hQ_Icc.norm)).const_mul _)
      have hderiv_ii : IntervalIntegrable (fun x ↦ ‖deriv (rem lam j k) x‖) volume 0 Real.pi :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mpr
          (hg_int.congr_fun_ae (hg_deriv.mono fun x hx ↦ hx.deriv.symm)).norm
      have hint_deriv : ∫ x in (0 : ℝ)..Real.pi, ‖deriv (rem lam j k) x‖ ≤
          2 * ‖lam‖ * (Real.pi * B) + (1 + B) * (L₁ + L₂) := by
        refine (intervalIntegral.integral_mono_ae_restrict Real.pi_pos.le
          hderiv_ii hdom_int hderiv_bound).trans_eq ?_
        have hP_i := (intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mpr hP_Icc
        have hQ_i := (intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mpr hQ_Icc
        rw [intervalIntegral.integral_add intervalIntegrable_const
            ((hP_i.norm.add hQ_i.norm).const_mul _),
          intervalIntegral.integral_const_mul (1 + B),
          intervalIntegral.integral_add hP_i.norm hQ_i.norm]
        simp [intervalIntegral.integral_const, smul_eq_mul, L₁, L₂]
      have hpos : 0 < 1 + ‖lam‖ := by positivity
      have hBL : 0 ≤ (1 + B) * (L₁ + L₂) := by positivity
      have hscale : (1 / (1 + ‖lam‖)) * ∫ x in (0 : ℝ)..Real.pi, ‖deriv (rem lam j k) x‖ ≤
          2 * Real.pi * B + (1 + B) * (L₁ + L₂) := by
        rw [one_div, inv_mul_le_iff₀ hpos]; nlinarith [norm_nonneg lam, Real.pi_pos, hB.le, hBL]
      linarith
    col_isDiracACSolution := hcol
    wronskian_ne_zero := fun lam hlam x hx ↦ by
      have hconst := (hcol lam hlam 0).wronskian_eq_const (hcol lam hlam 1) x hx
      have h0 : mat lam 0 0 0 * mat lam 1 1 0 - mat lam 1 0 0 * mat lam 0 1 0 = 1 := by
        simp [mat, rem, primInt, op2Raw]
      rw [hconst, h0]; exact one_ne_zero
  }⟩⟩

/-- **Existence of the asymptotic fundamental solution matrix $Y_-(x, \lambda)$ `(2)`–`(3)` on
$\Omega_-$.** Obtained from `exists_diracAsymptoticFundMat_plus` for $(Q, P)$ at $-\lambda$ by
swapping components $(1 - j, 1 - k)$. -/
theorem exists_diracAsymptoticFundMat_minus {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Ioo 0 Real.pi)) (hQ : IntegrableOn Q (Ioo 0 Real.pi))
    {r : ℝ} (hr : 0 < r) :
    ∃ lam0 > 0, Nonempty (DiracAsymptoticFundMat P Q r lam0 false) := by
  obtain ⟨lam0, hlam0, ⟨Y⟩⟩ := exists_diracAsymptoticFundMat_plus hQ.neg hP.neg hr
  refine ⟨lam0, hlam0, ⟨{
    mat := fun lam j k x ↦ Y.mat (-lam) (1 - j) (1 - k) x
    rem := fun lam j k x ↦ Y.rem (-lam) (1 - j) (1 - k) x
    mat_eq_zero_zero := fun lam x ↦ by simpa [mul_comm] using Y.mat_eq_one_one (-lam) x
    mat_eq_zero_one := fun lam x ↦ by simpa [mul_comm] using Y.mat_eq_one_zero (-lam) x
    mat_eq_one_zero := fun lam x ↦ by simpa [mul_comm] using Y.mat_eq_zero_one (-lam) x
    mat_eq_one_one := fun lam x ↦ by simpa [mul_comm] using Y.mat_eq_zero_zero (-lam) x
    rem_ac := fun lam hlam j k ↦ Y.rem_ac (-lam) (neg_mem_omegaPlus_iff.mpr hlam) (1 - j) (1 - k)
    rem_continuousOn := fun lam hlam j k ↦
      Y.rem_continuousOn (-lam) (neg_mem_omegaPlus_iff.mpr hlam) (1 - j) (1 - k)
    rem_tendsto_zero := fun ε hε ↦ by
      obtain ⟨R, hR0, hR⟩ := Y.rem_tendsto_zero ε hε
      exact ⟨R, hR0, fun lam hlam hlamR j k x hx ↦
        hR (-lam) (neg_mem_omegaPlus_iff.mpr hlam) (by simpa using hlamR) (1 - j) (1 - k) x hx⟩
    rem_weighted_w11Norm_lt := by
      obtain ⟨c₀, hc₀, hb⟩ := Y.rem_weighted_w11Norm_lt
      exact ⟨c₀, hc₀, fun lam hlam j k ↦ by
        simpa using hb (-lam) (neg_mem_omegaPlus_iff.mpr hlam) (1 - j) (1 - k)⟩
    col_isDiracACSolution := fun lam hlam k ↦ by
      have hsol := Y.col_isDiracACSolution (-lam) (neg_mem_omegaPlus_iff.mpr hlam) (1 - k)
      refine ⟨fun i ↦ hsol.1 (1 - i), ?_⟩
      filter_upwards [hsol.2] with x ⟨h0, h1⟩
      simp only [Pi.neg_apply] at h0 h1
      change -Complex.I * deriv (fun t ↦ Y.mat (-lam) 1 (1 - k) t) x +
          P x * Y.mat (-lam) 0 (1 - k) x = lam * Y.mat (-lam) 1 (1 - k) x ∧
        Complex.I * deriv (fun t ↦ Y.mat (-lam) 0 (1 - k) t) x +
          Q x * Y.mat (-lam) 1 (1 - k) x = lam * Y.mat (-lam) 0 (1 - k) x
      exact ⟨by linear_combination -h1, by linear_combination -h0⟩
    wronskian_ne_zero := fun lam hlam x hx ↦ by
      have hW := Y.wronskian_ne_zero (-lam) (neg_mem_omegaPlus_iff.mpr hlam) x hx
      dsimp only [Fin.reduceSub]
      exact fun heq ↦ hW (by linear_combination heq)
  }⟩⟩

private lemma integrableOn_star_comp {f : ℝ → ℂ} (hf : IntegrableOn f (Ioo 0 Real.pi)) :
    IntegrableOn (star ∘ f) (Ioo 0 Real.pi) :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp hf

/-- **Existence of the adjoint asymptotic fundamental solution matrix $Z_-(x, \lambda)$
`(2*)`–`(3*)` for $\lambda \in \Omega_+$.** -/
theorem exists_adjointDiracAsymptoticFundMat_plus {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Ioo 0 Real.pi)) (hQ : IntegrableOn Q (Ioo 0 Real.pi))
    {r : ℝ} (hr : 0 < r) :
    ∃ lam0 > 0, Nonempty (DiracAsymptoticFundMat (star ∘ Q) (star ∘ P) r lam0 false) :=
  exists_diracAsymptoticFundMat_minus (integrableOn_star_comp hQ) (integrableOn_star_comp hP) hr

/-- **Existence of the adjoint asymptotic fundamental solution matrix $Z_+(x, \lambda)$
`(2*)`–`(3*)` for $\lambda \in \Omega_-$.** -/
theorem exists_adjointDiracAsymptoticFundMat_minus {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Ioo 0 Real.pi)) (hQ : IntegrableOn Q (Ioo 0 Real.pi))
    {r : ℝ} (hr : 0 < r) :
    ∃ lam0 > 0, Nonempty (DiracAsymptoticFundMat (star ∘ Q) (star ∘ P) r lam0 true) :=
  exists_diracAsymptoticFundMat_plus (integrableOn_star_comp hQ) (integrableOn_star_comp hP) hr

end Papers.arxiv_2506_17102

