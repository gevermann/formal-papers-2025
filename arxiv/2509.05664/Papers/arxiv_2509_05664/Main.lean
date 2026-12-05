module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico M. Temme, "Asymptotic analysis of the
   normal inverse Gaussian cumulative distribution", arXiv:2509.05664v2,
   https://arxiv.org/abs/2509.05664. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05664.Asymptotics
public import Papers.arxiv_2509_05664.ContourShift
public import Papers.arxiv_2509_05664.Defs
public import Papers.arxiv_2509_05664.Transformations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# End-to-End Equivalence of the Bessel-$K_1$ CDF and Uniform Asymptotic Expansions

This module bridges the Bessel-$K_1$ integral representation (`ContourShift.lean`) and the
pole-regularized uniform asymptotic decomposition (`Asymptotics.lean`) for Nico M. Temme,
*Asymptotic analysis of the normal inverse Gaussian cumulative distribution* (`arXiv:2509.05664v2`),
proving under standard Lean axioms:

* Global continuity of `nigCDFBessel`, `nigFMinus`, `nigF`, and `nigG`.
* Normalization of the normal inverse Gaussian probability density function:
  `∫ t : ℝ, nigPDFBessel α β μ δ t = 1`.
* Exact equivalence `nigComplementaryBessel x α β μ δ = nigComplementaryElem x α β μ δ` for
  $\xi = x - \mu > 0$ (Eq. (1.4)).
* Global reflection symmetry `nigCDFBessel x α β μ δ = 1 - nigCDFBessel (-x) α (-β) (-μ) δ`
  (Eq. (1.6)).
* End-to-end **Theorem 3.1**:
  `nigCDFBessel x α β μ δ = nigFPlus x α β μ δ + nigFMinus x α β μ δ` for all $x \in \mathbb{R}$,
  and `nigCDFBessel x α β μ δ = nigFPlusIntegral x α β μ δ + nigFMinus x α β μ δ` for $\tau < \nu$.
* Direct **Theorem 4.1** and **Corollary 4.2** uniform
  asymptotic bounds for `nigCDFBessel` and `nigComplementaryBessel`, together with Case-1
  disproofs (`nigW_nigSigmaMinus_ne_cos_of_pi_lt` and `not_thm02_*`/`not_cor01_*`) showing
  necessity of the $\nu + \tau < \pi$ side condition.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_05664

open Complex Filter MeasureTheory Set
open scoped Topology

/-! ### Continuity of `nigCDFBessel`, `nigFMinus`, `nigF`, and `nigG` -/

/-- Continuity of the Bessel-$K_1$ cumulative distribution function $x \mapsto F(x)$ on $\mathbb{R}$
(Eq. (1.1)). -/
theorem continuous_nigCDFBessel {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    Continuous (fun x : ℝ ↦ nigCDFBessel x α β μ δ) := by
  have hint := integrable_nigPDFBessel h
  rw [continuous_iff_continuousAt]
  intro x₀
  have hrew : (fun x : ℝ ↦ nigCDFBessel x α β μ δ) =
      fun x : ℝ ↦ ∫ t : ℝ, (Iic x).indicator (nigPDFBessel α β μ δ) t := by
    ext x; rw [nigCDFBessel_def, integral_indicator measurableSet_Iic]
  rw [hrew]
  refine continuousAt_of_dominated
    (bound := fun t : ℝ ↦ ‖nigPDFBessel α β μ δ t‖)
    (Eventually.of_forall fun x ↦ (hint.indicator measurableSet_Iic).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ Eventually.of_forall fun t ↦ norm_indicator_le_norm_self _ _)
    hint.norm ?_
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ x₀ := by
    rw [ae_iff]
    simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using measure_singleton x₀
  filter_upwards [hae] with t ht
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioi_mem_nhds hlt] with x hx
    rw [indicator_of_mem (mem_Iic.mpr (le_of_lt hx)),
      indicator_of_mem (mem_Iic.mpr (le_of_lt hlt))]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Iio_mem_nhds hgt] with x hx
    rw [indicator_of_notMem (mt mem_Iic.mp (not_le.mpr hx)),
      indicator_of_notMem (mt mem_Iic.mp (not_le.mpr hgt))]

/-- Continuity of the complementary component $x \mapsto F^-(x)$ on $\mathbb{R}$ (Theorem 3.1). -/
theorem continuous_nigFMinus {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    Continuous (fun x : ℝ ↦ nigFMinus x α β μ δ) := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, _, _, hδ⟩
  have hcont_ω : Continuous (fun x : ℝ ↦ nigOmega x μ δ) := by
    simp only [nigOmega_def, nigXi_def]; fun_prop
  have hcont_z : Continuous (fun x : ℝ ↦ nigLargeParam x α μ δ) := by
    simp only [nigLargeParam_def]; exact continuous_const.mul hcont_ω
  have hcont_ν : Continuous (fun x : ℝ ↦ nigNu x μ δ) := by
    simp only [nigNu_def, nigXi_def]
    exact Real.continuous_arccos.comp
      ((continuous_id.sub continuous_const).div hcont_ω (fun _ ↦ ne_of_gt (nigOmega_pos h)))
  have hcont_σp : Continuous (fun x : ℝ ↦ nigSigmaPlus x α β μ δ) := by
    simp only [nigSigmaPlus_def]; fun_prop
  have hcont_r : Continuous (fun x : ℝ ↦ -((nigSigmaMinus x α β μ δ) ^ 2).re) := by
    have hre : (fun x : ℝ ↦ -((nigSigmaMinus x α β μ δ) ^ 2).re) =
        fun x : ℝ ↦ Real.sin ((nigNu x μ δ + nigTau α β) / 2) ^ 2 := by
      ext x; rw [nigSigmaMinus_sq_re, neg_neg]
    rw [hre]; fun_prop
  have hr_pos : ∀ x : ℝ, 0 < -((nigSigmaMinus x α β μ δ) ^ 2).re := fun x ↦ by
    rw [nigSigmaMinus_sq_re, neg_neg]
    have hν := nigNu_mem_Ioo (x := x) h; have hτ := nigTau_mem_Ioo h
    exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hν.1, hτ.1])
      (by linarith [hν.2, hτ.2]))
  have hcont_U : Continuous (fun x : ℝ ↦
      nigIntegralU (nigSigmaMinus x α β μ δ) (nigLargeParam x α μ δ)) := by
    simp_rw [nigIntegralU_def]
    rw [continuous_iff_continuousAt]; intro x₀
    let r₀ := -((nigSigmaMinus x₀ α β μ δ) ^ 2).re
    have hr₀ : 0 < r₀ := hr_pos x₀
    have hnhds : ∀ᶠ x in 𝓝 x₀, r₀ / 2 < -((nigSigmaMinus x α β μ δ) ^ 2).re :=
      hcont_r.continuousAt.eventually (Ioi_mem_nhds (by linarith))
    refine continuousAt_of_dominated
      (bound := fun σ ↦ (r₀ / 2)⁻¹ * Real.exp (-(2 * α * δ) * σ ^ 2))
      (hnhds.mono fun x hx ↦ ?_)
      (hnhds.mono fun x hx ↦ Eventually.of_forall fun σ ↦ ?_)
      ((integrable_exp_neg_mul_sq (by positivity : 0 < 2 * α * δ)).const_mul _)
      (Eventually.of_forall fun σ ↦ ?_)
    · have hden : ∀ σ : ℝ,
          0 < (σ ^ 2 - ((nigSigmaMinus x α β μ δ) ^ 2).re) * Real.sqrt (1 + σ ^ 2) := fun σ ↦
        mul_pos (by linarith [sq_nonneg σ, hr_pos x]) (Real.sqrt_pos.mpr (by positivity))
      exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).div
        (((continuous_pow 2).sub continuous_const).mul
          (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))))
        (fun σ ↦ ne_of_gt (hden σ))).aestronglyMeasurable
    · have hden : 0 < (σ ^ 2 - ((nigSigmaMinus x α β μ δ) ^ 2).re) * Real.sqrt (1 + σ ^ 2) :=
        mul_pos (by linarith [sq_nonneg σ, hr_pos x]) (Real.sqrt_pos.mpr (by positivity))
      have hsq : 1 ≤ Real.sqrt (1 + σ ^ 2) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg σ]))
      have hz_ge : 2 * α * δ ≤ nigLargeParam x α μ δ := by
        rw [nigLargeParam_def, nigOmega_def]
        have hδle : δ ≤ Real.sqrt (nigXi x μ ^ 2 + δ ^ 2) := (Real.sqrt_sq (le_of_lt hδ)).symm
          |>.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg (nigXi x μ)]))
        nlinarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hden,
        mul_comm _ (Real.exp _), ← div_eq_mul_inv]
      exact div_le_div₀ (le_of_lt (Real.exp_pos _))
        (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg σ]))
        (by positivity) (by nlinarith [sq_nonneg σ, hr_pos x])
    · have hden₀ :
          (σ ^ 2 - ((nigSigmaMinus x₀ α β μ δ) ^ 2).re) * Real.sqrt (1 + σ ^ 2) ≠ 0 :=
        ne_of_gt (mul_pos (by linarith [sq_nonneg σ, hr₀]) (Real.sqrt_pos.mpr (by positivity)))
      have hsub : Continuous (fun x : ℝ ↦ σ ^ 2 - ((nigSigmaMinus x α β μ δ) ^ 2).re) := by
        have h1 : Continuous (fun x : ℝ ↦ σ ^ 2 + -((nigSigmaMinus x α β μ δ) ^ 2).re) :=
          continuous_const.add hcont_r
        exact h1.congr fun x ↦ (sub_eq_add_neg _ _).symm
      exact ((Real.continuous_exp.comp ((hcont_z.neg).mul continuous_const)).continuousAt).div
        ((hsub.mul continuous_const).continuousAt) hden₀
  simp only [nigFMinus_def]
  exact (((Real.continuous_exp.comp (hcont_z.mul
    (Complex.continuous_re.comp (hcont_σp.pow 2)))).div_const _).mul
    (Real.continuous_sin.comp (hcont_ν.add continuous_const))).mul hcont_U

/-- Continuity of $x \mapsto F(x) = F^+(x) + F^-(x)$ on $\mathbb{R}$. -/
theorem continuous_nigF {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    Continuous (fun x : ℝ ↦ nigF x α β μ δ) := by
  simp only [nigF_def]; exact (continuous_nigFPlus h).add (continuous_nigFMinus h)

/-- Continuity of $x \mapsto G(x) = 1 - F(x)$ on $\mathbb{R}$. -/
theorem continuous_nigG {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    Continuous (fun x : ℝ ↦ nigG x α β μ δ) := by
  simp only [nigG_def]; exact continuous_const.sub (continuous_nigF h)

/-! ### Global equivalence of Bessel-$K_1$ and pole-regularized representations -/

/-- For $\xi = x - \mu > 0$ and $\tau \ne \nu$, `nigComplementaryElem` equals `nigG`. -/
theorem nigComplementaryElem_eq_nigG {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hξ : 0 < nigXi x μ) (hne : nigTau α β ≠ nigNu x μ δ) :
    nigComplementaryElem x α β μ δ = nigG x α β μ δ := by
  apply Complex.ofReal_injective
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [nigComplementaryElem_eq_one_sub_nigShiftedIntegralF h hξ hlt,
      nigShiftedIntegralF_eq_nigF h hlt, nigG_def]
    push_cast; ring
  · rw [nigComplementaryElem_eq_nigShiftedIntegralG h hξ hgt,
      nigShiftedIntegralG_eq_nigG h hgt]

/-- For all $x \ge \mu$, the upper tail integral of `nigPDFBessel` equals `nigG`. -/
theorem integral_Ioi_nigPDFBessel_eq_nigG {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hξ : 0 ≤ nigXi x μ) :
    (∫ t in Ioi x, nigPDFBessel α β μ δ t) = nigG x α β μ δ := by
  have hint := integrable_nigPDFBessel h
  have hIoi_eq : ∀ y : ℝ, (∫ t in Ioi y, nigPDFBessel α β μ δ t) =
      (∫ t : ℝ, nigPDFBessel α β μ δ t) - nigCDFBessel y α β μ δ := fun y ↦ by
    have hsum := intervalIntegral.integral_Iic_add_Ioi (b := y)
      hint.integrableOn hint.integrableOn
    rw [← nigCDFBessel_def] at hsum; linarith
  have hcontL : Continuous (fun y : ℝ ↦ ∫ t in Ioi y, nigPDFBessel α β μ δ t) := by
    simp_rw [hIoi_eq]; exact continuous_const.sub (continuous_nigCDFBessel h)
  have hseq : ∀ n : ℕ, ∃ y : ℝ, x < y ∧ y < x + 1 / ((n : ℝ) + 1) ∧
      y ≠ nigTransitionPoint α β μ δ := fun n ↦ by
    have hpos3 : (0 : ℝ) < 1 / (3 * ((n : ℝ) + 1)) := by positivity
    have hpos2 : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    have h32 : (1 : ℝ) / (3 * ((n : ℝ) + 1)) < 1 / (2 * ((n : ℝ) + 1)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have h21 : (1 : ℝ) / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    by_cases heq : x + 1 / (2 * ((n : ℝ) + 1)) = nigTransitionPoint α β μ δ
    · exact ⟨x + 1 / (3 * ((n : ℝ) + 1)), by linarith, by linarith, by linarith⟩
    · exact ⟨x + 1 / (2 * ((n : ℝ) + 1)), by linarith, by linarith, heq⟩
  choose y hy_gt hy_lt hy_ne using hseq
  have hy_tendsto : Tendsto y atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ le_of_lt (hy_gt n)) (fun n ↦ le_of_lt (hy_lt n))
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have heq_n : ∀ n : ℕ, (∫ t in Ioi (y n), nigPDFBessel α β μ δ t) = nigG (y n) α β μ δ :=
    fun n ↦ by
      have hξy : 0 < nigXi (y n) μ := by rw [nigXi_def] at hξ ⊢; linarith [hy_gt n]
      have hne : nigTau α β ≠ nigNu (y n) μ δ := fun heq ↦
        hy_ne n ((nigTau_eq_nigNu_iff h).mp heq)
      rw [integral_Ioi_nigPDFBessel_eq_nigComplementaryElem h hξy,
        nigComplementaryElem_eq_nigG h hξy hne]
  exact tendsto_nhds_unique ((hcontL.tendsto x).comp hy_tendsto)
    (((continuous_nigG h).tendsto x).comp hy_tendsto |>.congr fun n ↦ (heq_n n).symm)

private lemma validNIGParams_neg {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    ValidNIGParams α (-β) (-μ) δ := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, hβ1, hβ2, hδ⟩
  exact (validNIGParams_iff ..).mpr ⟨hα, by linarith, by linarith, hδ⟩

/-- For all $x \le \mu$, `nigCDFBessel` equals `nigF`. -/
theorem nigCDFBessel_eq_nigF_of_xi_le_zero {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hξ : nigXi x μ ≤ 0) :
    nigCDFBessel x α β μ δ = nigF x α β μ δ := by
  have hneg := validNIGParams_neg h
  have hξneg : 0 ≤ nigXi (-x) (-μ) := by rw [nigXi_def] at hξ ⊢; linarith
  have hpdf_neg : ∀ t : ℝ, nigPDFBessel α β μ δ (-t) = nigPDFBessel α (-β) (-μ) δ t := fun t ↦ by
    rw [nigPDFBessel_def, nigPDFBessel_def]
    have hγ : nigGamma α (-β) = nigGamma α β := by simp
    rw [hγ, show -t - μ = -(t - -μ) by ring, neg_sq,
      show β * -(t - -μ) = -β * (t - -μ) by ring]
  have h1 := integral_comp_neg_Ioi (-x) (nigPDFBessel α β μ δ)
  simp only [neg_neg, hpdf_neg] at h1
  rw [nigCDFBessel_def, ← h1, integral_Ioi_nigPDFBessel_eq_nigG hneg hξneg, nigG_neg_eq_nigF]

/-- Normalization of the normal inverse Gaussian probability density function:
$\int_{-\infty}^\infty f_{\mathrm{NIG}}(t; \alpha, \beta, \mu, \delta)\,dt = 1$ (Eq. (1.1)). -/
theorem integral_nigPDFBessel_eq_one {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    (∫ t : ℝ, nigPDFBessel α β μ δ t) = 1 := by
  have hint := integrable_nigPDFBessel h
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := μ) hint.integrableOn hint.integrableOn
  have hξ0 : nigXi μ μ = 0 := by simp
  rw [← nigCDFBessel_def, nigCDFBessel_eq_nigF_of_xi_le_zero h (le_of_eq hξ0),
    integral_Ioi_nigPDFBessel_eq_nigG h (le_of_eq hξ0.symm), nigG_def] at hsum
  linarith

/-- Global identity: the Bessel-$K_1$ CDF `nigCDFBessel` equals `nigF = nigFPlus + nigFMinus`
for all $x \in \mathbb{R}$ under `ValidNIGParams` (Eq. (1.1), Theorem 3.1, Observations 3–5). -/
theorem nigCDFBessel_eq_nigF {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigCDFBessel x α β μ δ = nigF x α β μ δ := by
  by_cases hle : nigXi x μ ≤ 0
  · exact nigCDFBessel_eq_nigF_of_xi_le_zero h hle
  · have hint := integrable_nigPDFBessel h
    have hsum := intervalIntegral.integral_Iic_add_Ioi (b := x) hint.integrableOn hint.integrableOn
    rw [integral_nigPDFBessel_eq_one h, ← nigCDFBessel_def,
      integral_Ioi_nigPDFBessel_eq_nigG h (le_of_lt (not_le.mp hle)), nigG_def] at hsum
    linarith

/-- Global identity: the complementary Bessel-$K_1$ CDF `nigComplementaryBessel` equals `nigG`
for all $x \in \mathbb{R}$ under `ValidNIGParams` (Eq. (1.2) and Corollary 4.2). -/
theorem nigComplementaryBessel_eq_nigG {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigComplementaryBessel x α β μ δ = nigG x α β μ δ := by
  rw [nigComplementaryBessel_def, nigG_def, nigCDFBessel_eq_nigF h]

/-- **Eq. (1.4)**: for $\xi = x - \mu > 0$, the complementary Bessel-$K_1$
CDF equals the elementary-function integral `nigComplementaryElem`. -/
theorem nigComplementaryBessel_eq_nigComplementaryElem {x α β μ δ : ℝ}
    (h : ValidNIGParams α β μ δ) (hξ : 0 < nigXi x μ) :
    nigComplementaryBessel x α β μ δ = nigComplementaryElem x α β μ δ := by
  have hint := integrable_nigPDFBessel h
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := x) hint.integrableOn hint.integrableOn
  rw [integral_nigPDFBessel_eq_one h, ← nigCDFBessel_def,
    integral_Ioi_nigPDFBessel_eq_nigComplementaryElem h hξ] at hsum
  rw [nigComplementaryBessel_def]; linarith

/-- **Eq. (1.6)**: reflection symmetry
$F(x; \alpha, \beta, \mu, \delta) = 1 - F(-x; \alpha, -\beta, -\mu, \delta) =
G(-x; \alpha, -\beta, -\mu, \delta)$ for the Bessel-$K_1$ CDF. -/
theorem nigCDFBessel_eq_one_sub_neg {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigCDFBessel x α β μ δ = 1 - nigCDFBessel (-x) α (-β) (-μ) δ := by
  rw [nigCDFBessel_eq_nigF h, nigCDFBessel_eq_nigF (validNIGParams_neg h),
    ← nigG_def, nigG_neg_eq_nigF]

/-! ### End-to-end Theorem 3.1, Theorem 4.1, and Corollary 4.2 for `nigCDFBessel` -/

/-- **Theorem 3.1** (`\label{thm:thm01}`, Eq. (3.10)): global decomposition of the Bessel-$K_1$ CDF
as $F(x; \alpha, \beta, \mu, \delta) = F^+(x; \alpha, \beta, \mu, \delta) +
F^-(x; \alpha, \beta, \mu, \delta)$ for all $x \in \mathbb{R}$. -/
theorem thm01_nigCDFBessel_eq_add {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigCDFBessel x α β μ δ = nigFPlus x α β μ δ + nigFMinus x α β μ δ := by
  rw [nigCDFBessel_eq_nigF h, nigF_def]

/-- **Theorem 3.1** (`\label{thm:thm01}`, Eq. (3.10)): integral decomposition of the Bessel-$K_1$
CDF in terms of $U(\sigma_\pm, z)$ for $\tau < \nu$ ($x < x_0$). -/
theorem thm01_nigCDFBessel_eq_integral_add {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hlt : nigTau α β < nigNu x μ δ) :
    nigCDFBessel x α β μ δ = nigFPlusIntegral x α β μ δ + nigFMinus x α β μ δ := by
  rw [thm01_nigCDFBessel_eq_add h, nigFPlusIntegral_eq_nigFPlus h hlt]

/-- **Theorem 4.1** (`\label{thm:thm02}`, Eq. (4.14)): uniform asymptotic expansion of $F^-$ on the
Theorem 3.1 domain $\xi > 0$ ($\nu \in (0, \pi / 2)$), where $\nu + \tau < \pi$ is automatic. -/
theorem thm02_uniform_asymp_FMinus_of_xi_pos (N : ℕ) :
    ∃ C ≥ 0, ∀ x α β μ δ : ℝ, ValidNIGParams α β μ δ →
      0 < nigXi x μ → 1 ≤ nigLargeParam x α μ δ → ‖nigSigmaMinus x α β μ δ‖ ≤ 1 / 2 →
      |nigFMinus x α β μ δ - nigUniformAsympFMinus N x α β μ δ| ≤
        C * Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) /
          (Real.sqrt (Real.pi * nigLargeParam x α μ δ) * (nigLargeParam x α μ δ) ^ N) := by
  obtain ⟨C, hC, hbd⟩ := thm02_uniform_asymp_FMinus N
  exact ⟨C, hC, fun x α β μ δ h hξ hz1 hnorm ↦ hbd x α β μ δ h
    (nigNu_add_nigTau_lt_pi_of_xi_pos_of_norm_le_half h hξ hnorm) hz1 hnorm⟩

/-- **Theorem 4.1** (`\label{thm:thm02}`, Eq. (4.15)): simplified uniform asymptotic
expansion of $F^-$ on the Theorem 3.1 domain $\xi > 0$. -/
theorem thm02_uniform_asymp_FMinusSimplified_of_xi_pos (N : ℕ) :
    ∃ C ≥ 0, ∀ x α β μ δ : ℝ, ValidNIGParams α β μ δ →
      0 < nigXi x μ → 1 ≤ nigLargeParam x α μ δ → ‖nigSigmaMinus x α β μ δ‖ ≤ 1 / 2 →
      |nigFMinus x α β μ δ - nigUniformAsympFMinusSimplified N x α β μ δ| ≤
        C * Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) /
          (Real.sqrt (Real.pi * nigLargeParam x α μ δ) * (nigLargeParam x α μ δ) ^ N) := by
  obtain ⟨C, hC, hbd⟩ := thm02_uniform_asymp_FMinusSimplified N
  exact ⟨C, hC, fun x α β μ δ h hξ hz1 hnorm ↦ hbd x α β μ δ h
    (nigNu_add_nigTau_lt_pi_of_xi_pos_of_norm_le_half h hξ hnorm) hz1 hnorm⟩

/-- Combined **Theorem 4.1** for the Bessel-$K_1$ CDF `nigCDFBessel` under
`ValidNIGParams`, $\nu + \tau < \pi$, $z \ge 1$, and $\|\sigma_\pm\| \le 1 / 2$. -/
theorem thm02_uniform_asymp_nigCDFBessel (N : ℕ) :
    ∃ C ≥ 0, ∀ x α β μ δ : ℝ, ValidNIGParams α β μ δ →
      nigNu x μ δ + nigTau α β < Real.pi → 1 ≤ nigLargeParam x α μ δ →
      ‖nigSigmaPlus x α β μ δ‖ ≤ 1 / 2 → ‖nigSigmaMinus x α β μ δ‖ ≤ 1 / 2 →
      |nigCDFBessel x α β μ δ -
          (nigUniformAsympFPlusSimplified N x α β μ δ +
            nigUniformAsympFMinusSimplified N x α β μ δ)| ≤
        C * Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) /
          (Real.sqrt (Real.pi * nigLargeParam x α μ δ) * (nigLargeParam x α μ δ) ^ N) := by
  obtain ⟨Cp, hCp, hbdp⟩ := thm02_uniform_asymp_FPlusSimplified N
  obtain ⟨Cm, hCm, hbdm⟩ := thm02_uniform_asymp_FMinusSimplified N
  refine ⟨Cp + Cm, by positivity, fun x α β μ δ h hsum hz1 hnp hnm ↦ ?_⟩
  rw [thm01_nigCDFBessel_eq_add h,
    show nigFPlus x α β μ δ + nigFMinus x α β μ δ -
        (nigUniformAsympFPlusSimplified N x α β μ δ +
          nigUniformAsympFMinusSimplified N x α β μ δ) =
      (nigFPlus x α β μ δ - nigUniformAsympFPlusSimplified N x α β μ δ) +
        (nigFMinus x α β μ δ - nigUniformAsympFMinusSimplified N x α β μ δ) by ring]
  have htri := abs_add_le
    (nigFPlus x α β μ δ - nigUniformAsympFPlusSimplified N x α β μ δ)
    (nigFMinus x α β μ δ - nigUniformAsympFMinusSimplified N x α β μ δ)
  have hp := hbdp x α β μ δ h hz1 hnp
  have hm := hbdm x α β μ δ h hsum hz1 hnm
  calc _ ≤ _ := htri
    _ ≤ _ := add_le_add hp hm
    _ = _ := by ring

/-- Combined **Corollary 4.2** for the complementary Bessel-$K_1$ CDF
`nigComplementaryBessel` under `ValidNIGParams`, $\nu + \tau < \pi$, $z \ge 1$, and
$\|\sigma_\pm\| \le 1 / 2$. -/
theorem cor01_uniform_asymp_nigComplementaryBessel (N : ℕ) :
    ∃ C ≥ 0, ∀ x α β μ δ : ℝ, ValidNIGParams α β μ δ →
      nigNu x μ δ + nigTau α β < Real.pi → 1 ≤ nigLargeParam x α μ δ →
      ‖nigSigmaPlus x α β μ δ‖ ≤ 1 / 2 → ‖nigSigmaMinus x α β μ δ‖ ≤ 1 / 2 →
      |nigComplementaryBessel x α β μ δ -
          (nigUniformAsympGPlus N x α β μ δ -
            nigUniformAsympFMinusSimplified N x α β μ δ)| ≤
        C * Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) /
          (Real.sqrt (Real.pi * nigLargeParam x α μ δ) * (nigLargeParam x α μ δ) ^ N) := by
  obtain ⟨Cp, hCp, hbdp⟩ := cor01_uniform_asymp_GPlus N
  obtain ⟨Cm, hCm, hbdm⟩ := thm02_uniform_asymp_FMinusSimplified N
  refine ⟨Cp + Cm, by positivity, fun x α β μ δ h hsum hz1 hnp hnm ↦ ?_⟩
  rw [nigComplementaryBessel_eq_nigG h, cor01_nigG_eq_sub,
    show nigGPlus x α β μ δ - nigFMinus x α β μ δ -
        (nigUniformAsympGPlus N x α β μ δ - nigUniformAsympFMinusSimplified N x α β μ δ) =
      (nigGPlus x α β μ δ - nigUniformAsympGPlus N x α β μ δ) -
        (nigFMinus x α β μ δ - nigUniformAsympFMinusSimplified N x α β μ δ) by ring]
  have htri := abs_sub
    (nigGPlus x α β μ δ - nigUniformAsympGPlus N x α β μ δ)
    (nigFMinus x α β μ δ - nigUniformAsympFMinusSimplified N x α β μ δ)
  have hp := hbdp x α β μ δ h hz1 hnp
  have hm := hbdm x α β μ δ h hsum hz1 hnm
  calc _ ≤ _ := htri
    _ ≤ _ := add_le_add hp hm
    _ = _ := by ring

/-- Universal counterexample to the literal Faddeeva sign in Eq. (4.5) (`\label{eq:asy07}`,
`NIG03arXivRev1_.tex:378-380`): for every purely imaginary pole $\rho$ with $\mathrm{Im}\,\rho < 0$
and every $z > 0$, $V(\rho, z) \ne \frac{\pi}{i\rho} w(\rho\sqrt{z})$. -/
theorem nigIntegralV_ne_faddeevaW_literal_of_im_neg {ρ : ℂ} {z : ℝ} (hre : ρ.re = 0)
    (him : ρ.im < 0) (hz : 0 < z) :
    ((nigIntegralV ρ z : ℝ) : ℂ) ≠
      Real.pi / (Complex.I * ρ) * faddeevaW (ρ * (Real.sqrt z : ℂ)) := by
  intro heq
  let c : ℝ := -ρ.im
  have hc : 0 < c := by dsimp only [c]; linarith
  have hsqz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have hρ : ρ = (-(c : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre, c]
  have h1 := nigIntegralV_eq_erfc hre him hz
  rw [h1, faddeevaW_def] at heq
  have hIρ : Complex.I * ρ = (c : ℂ) := by rw [hρ]; apply Complex.ext <;> simp
  have hIre : (Complex.I * ρ).re = c := by simp [c]
  have hsq : -(ρ * (Real.sqrt z : ℂ)) ^ 2 = ((-z * (ρ ^ 2).re : ℝ) : ℂ) := by
    rw [hρ, mul_pow, mul_pow, neg_sq, Complex.I_sq, ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hz)]
    apply Complex.ext
    · simp [sq]; ring
    · simp [sq]
  have harg : -Complex.I * (ρ * (Real.sqrt z : ℂ)) = ((-(c * Real.sqrt z) : ℝ) : ℂ) := by
    rw [hρ]; apply Complex.ext <;> simp
  rw [hIre, hIρ, hsq, harg, Complex.erf_ofReal,
    show (1 : ℂ) - (TauCeti.Real.erf (-(c * Real.sqrt z)) : ℂ) =
      (TauCeti.Real.erfc (-(c * Real.sqrt z)) : ℂ) by
      rw [TauCeti.Real.erfc_def]; push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul] at heq
  have hre_eq := Complex.ofReal_injective heq
  have hfac : 0 < Real.pi / c * Real.exp (-z * (ρ ^ 2).re) :=
    mul_pos (div_pos Real.pi_pos hc) (Real.exp_pos _)
  have hlt : -(c * Real.sqrt z) < c * Real.sqrt z := by nlinarith [mul_pos hc hsqz]
  exact ne_of_lt (TauCeti.Real.strictAnti_erfc hlt)
    (mul_left_cancel₀ (ne_of_gt hfac) (by linarith))

/-! ### Case-1 Counterexamples for Theorem 4.1 and Corollary 4.2 without $\nu + \tau < \pi$ -/

private lemma exists_pi_lt_asymp_witness (z : ℝ) (hz : 4 ≤ z) :
    ∃ x α β μ δ : ℝ, ValidNIGParams α β μ δ ∧ nigLargeParam x α μ δ = z ∧
      nigNu x μ δ = nigTau α β ∧ Real.pi < nigNu x μ δ + nigTau α β ∧
      nigSigmaPlus x α β μ δ = 0 ∧ ‖nigSigmaMinus x α β μ δ‖ ≤ 1 / 2 ∧
      nigFPlus x α β μ δ = 1 / 2 ∧ nigUniformAsympFPlusSimplified 0 x α β μ δ = 1 / 2 ∧
      nigUniformAsympGPlus 0 x α β μ δ = 1 / 2 ∧ nigFMinus x α β μ δ ≤ 0 ∧
      nigUniformAsympFMinusSimplified 0 x α β μ δ =
        1 / 2 * Real.exp 1 * TauCeti.Real.erfc 1 := by
  let u : ℝ := 1 / Real.sqrt z
  let c : ℝ := Real.sqrt (1 - u ^ 2)
  have hz_pos : 0 < z := by linarith
  have hsqz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
  have hsqz_ge : 2 ≤ Real.sqrt z := (Real.le_sqrt (by norm_num) hz_pos.le).mpr (by linarith)
  have hu_pos : 0 < u := div_pos one_pos hsqz
  have hu_le : u ≤ 1 / 2 := by
    simpa only [u, one_div] using inv_anti₀ (by norm_num) hsqz_ge
  have h1mu_pos : 0 < 1 - u ^ 2 := by nlinarith
  have hc_pos : 0 < c := Real.sqrt_pos.mpr h1mu_pos
  have hc_sq : c ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1mu_pos.le
  have hc_lt : c < 1 := by nlinarith [sq_pos_of_pos hu_pos]
  have hvalid : ValidNIGParams (z / 2) (-(z / 2) * c) 0 u :=
    (validNIGParams_iff ..).mpr ⟨by linarith, by nlinarith, by nlinarith, hu_pos⟩
  have hω : nigOmega (-c) 0 u = 1 := by
    rw [nigOmega_def, nigXi_def]; simp only [sub_zero, neg_sq]
    rw [hc_sq, show 1 - u ^ 2 + u ^ 2 = 1 by ring, Real.sqrt_one]
  have hlarge : nigLargeParam (-c) (z / 2) 0 u = z := by rw [nigLargeParam_def, hω]; ring
  have hν_eq : nigNu (-c) 0 u = Real.arccos (-c) := by rw [nigNu_def, nigXi_def, hω]; simp
  have hτ_eq : nigTau (z / 2) (-(z / 2) * c) = Real.arccos (-c) := by
    rw [nigTau_def, show -(z / 2) * c / (z / 2) = -c by
      field_simp [show (z / 2 : ℝ) ≠ 0 by linarith]]
  have hντ : nigNu (-c) 0 u = nigTau (z / 2) (-(z / 2) * c) := hν_eq.trans hτ_eq.symm
  have hsum_gt : Real.pi < nigNu (-c) 0 u + nigTau (z / 2) (-(z / 2) * c) := by
    rw [hν_eq, hτ_eq, Real.arccos_neg]; linarith [Real.arccos_lt_pi_div_two.mpr hc_pos]
  have hsin_arccos : Real.sin (Real.arccos (-c)) = u := by
    rw [Real.sin_arccos, neg_sq, hc_sq, show 1 - (1 - u ^ 2) = u ^ 2 by ring,
      Real.sqrt_sq hu_pos.le]
  have hσp : nigSigmaPlus (-c) (z / 2) (-(z / 2) * c) 0 u = 0 := by
    rw [nigSigmaPlus_def, hντ, sub_self, zero_div, Real.sin_zero]; simp
  have hσm_norm : ‖nigSigmaMinus (-c) (z / 2) (-(z / 2) * c) 0 u‖ ≤ 1 / 2 := by
    rw [nigSigmaMinus_def, ← hντ,
      show (nigNu (-c) 0 u + nigNu (-c) 0 u) / 2 = nigNu (-c) 0 u by ring,
      hν_eq, hsin_arccos, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hu_pos]
    exact hu_le
  have hζp : nigZetaPlus (-c) (z / 2) (-(z / 2) * c) 0 u = 0 := by
    rw [nigZetaPlus_def, hντ, sub_self, zero_div, Real.sin_zero, zero_mul]
  have hFp : nigFPlus (-c) (z / 2) (-(z / 2) * c) 0 u = 1 / 2 := by
    rw [nigFPlus_def, hζp, TauCeti.Real.erfc_zero, hντ, sub_self, Real.sin_zero]; ring
  have hFps : nigUniformAsympFPlusSimplified 0 (-c) (z / 2) (-(z / 2) * c) 0 u = 1 / 2 := by
    rw [nigUniformAsympFPlusSimplified_def]; dsimp only
    rw [hζp, TauCeti.Real.erfc_zero, Finset.range_zero, Finset.sum_empty]; ring
  have hGps : nigUniformAsympGPlus 0 (-c) (z / 2) (-(z / 2) * c) 0 u = 1 / 2 := by
    rw [nigUniformAsympGPlus_def]; dsimp only
    rw [hζp, neg_zero, TauCeti.Real.erfc_zero, Finset.range_zero, Finset.sum_empty]; ring
  have hsin_neg : Real.sin (nigNu (-c) 0 u + nigTau (z / 2) (-(z / 2) * c)) < 0 := by
    have hν := nigNu_mem_Ioo (x := -c) hvalid; have hτ := nigTau_mem_Ioo hvalid
    have hpos := Real.sin_pos_of_pos_of_lt_pi
      (by linarith [hν.2, hτ.2] :
        0 < 2 * Real.pi - (nigNu (-c) 0 u + nigTau (z / 2) (-(z / 2) * c)))
      (by linarith [hsum_gt])
    rw [Real.sin_two_pi_sub] at hpos; linarith
  have hU_nonneg : 0 ≤ nigIntegralU (nigSigmaMinus (-c) (z / 2) (-(z / 2) * c) 0 u)
      (nigLargeParam (-c) (z / 2) 0 u) := by
    rw [nigIntegralU_def]; refine MeasureTheory.integral_nonneg fun σ ↦ ?_
    have hre : ((nigSigmaMinus (-c) (z / 2) (-(z / 2) * c) 0 u) ^ 2).re ≤ 0 := by
      rw [nigSigmaMinus_sq_re]; exact neg_nonpos.mpr (sq_nonneg _)
    exact div_nonneg (Real.exp_pos _).le
      (mul_nonneg (by linarith [sq_nonneg σ]) (Real.sqrt_nonneg _))
  have hFm : nigFMinus (-c) (z / 2) (-(z / 2) * c) 0 u ≤ 0 := by
    rw [nigFMinus_def]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Real.exp_pos _).le (by positivity)) hsin_neg.le)
      hU_nonneg
  have hζm : nigZetaMinus (-c) (z / 2) (-(z / 2) * c) 0 u = 1 := by
    rw [nigZetaMinus_def, ← hντ,
      show (nigNu (-c) 0 u + nigNu (-c) 0 u) / 2 = nigNu (-c) 0 u by ring,
      hν_eq, hsin_arccos, hlarge]
    dsimp only [u]; field_simp [ne_of_gt hsqz]
  have hγδ : 2 * nigGamma (z / 2) (-(z / 2) * c) * u = 1 := by
    rw [two_mul_nigGamma_mul_delta_eq_nigZetaMinus_sq_sub_nigZetaPlus_sq (x := -c) hvalid,
      hζm, hζp]; norm_num
  have hFms : nigUniformAsympFMinusSimplified 0 (-c) (z / 2) (-(z / 2) * c) 0 u =
      1 / 2 * Real.exp 1 * TauCeti.Real.erfc 1 := by
    rw [nigUniformAsympFMinusSimplified_def]; dsimp only
    rw [hγδ, hζm, Finset.range_zero, Finset.sum_empty]; ring
  exact ⟨-c, z / 2, -(z / 2) * c, 0, u, hvalid, hlarge, hντ, hsum_gt, hσp, hσm_norm,
    hFp, hFps, hGps, hFm, hFms⟩

private lemma pi_lt_asymp_counterexample_gap {C : ℝ} (hC : 0 ≤ C) (Z₀ : ℝ) :
    ∃ x α β μ δ : ℝ, ValidNIGParams α β μ δ ∧ Z₀ ≤ nigLargeParam x α μ δ ∧
      ‖nigSigmaPlus x α β μ δ‖ ≤ 1 / 2 ∧ ‖nigSigmaMinus x α β μ δ‖ ≤ 1 / 2 ∧
      nigFPlus x α β μ δ = 1 / 2 ∧ nigUniformAsympFPlusSimplified 0 x α β μ δ = 1 / 2 ∧
      nigUniformAsympGPlus 0 x α β μ δ = 1 / 2 ∧
      C * Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) /
          (Real.sqrt (Real.pi * nigLargeParam x α μ δ) * (nigLargeParam x α μ δ) ^ 0) <
        |nigFMinus x α β μ δ - nigUniformAsympFMinusSimplified 0 x α β μ δ| := by
  let K : ℝ := 1 / 2 * Real.exp 1 * TauCeti.Real.erfc 1
  have hK : 0 < K := mul_pos (mul_pos (by norm_num) (Real.exp_pos 1)) (TauCeti.Real.erfc_pos 1)
  let z : ℝ := max 4 (max Z₀ ((C / K + 1) ^ 2 / Real.pi))
  have hz4 : 4 ≤ z := le_max_left _ _
  have hzZ : Z₀ ≤ z := (le_max_left _ _).trans (le_max_right _ _)
  have hpi_z : (C / K + 1) ^ 2 ≤ Real.pi * z := by
    have hzK : (C / K + 1) ^ 2 / Real.pi ≤ z := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ Real.pi_pos] at hzK; linarith
  have hsqrt_ge : C / K + 1 ≤ Real.sqrt (Real.pi * z) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr hpi_z
  obtain ⟨x, α, β, μ, δ, hvalid, hlarge, _, _, hσp, hσm, hFp, hFps, hGps, hFm, hFms⟩ :=
    exists_pi_lt_asymp_witness z hz4
  have hrhs : C * Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) /
      (Real.sqrt (Real.pi * nigLargeParam x α μ δ) * (nigLargeParam x α μ δ) ^ 0) < K := by
    rw [hlarge, hσp]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.zero_re,
      mul_zero, Real.exp_zero, mul_one, pow_zero]
    have h1 : K * (C / K + 1) ≤ K * Real.sqrt (Real.pi * z) :=
      mul_le_mul_of_nonneg_left hsqrt_ge hK.le
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hK), mul_one] at h1
    exact (div_lt_iff₀ (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by linarith)))).mpr
      (by linarith)
  have hlhs : K ≤ |nigFMinus x α β μ δ - nigUniformAsympFMinusSimplified 0 x α β μ δ| := by
    rw [hFms, abs_of_nonpos (by linarith : nigFMinus x α β μ δ - K ≤ 0)]; linarith
  refine ⟨x, α, β, μ, δ, hvalid, hlarge ▸ hzZ, ?_, hσm, hFp, hFps, hGps, hrhs.trans_le hlhs⟩
  rw [hσp, norm_zero]; norm_num

/-- Non-vacuity of the parameter regime `ValidNIGParams`, $1 \le z$, $\|\sigma_\pm\| \le 1 / 2$,
and $\pi < \nu + \tau$ (`NIG03arXivRev1_.tex:444-490, 529, 548`, `arXiv:2509.05664v2`). -/
theorem exists_validNIGParams_norm_le_half_pi_lt :
    ∃ x α β μ δ : ℝ, ValidNIGParams α β μ δ ∧
      1 ≤ nigLargeParam x α μ δ ∧ ‖nigSigmaPlus x α β μ δ‖ ≤ 1 / 2 ∧
      ‖nigSigmaMinus x α β μ δ‖ ≤ 1 / 2 ∧ Real.pi < nigNu x μ δ + nigTau α β := by
  obtain ⟨x, α, β, μ, δ, hvalid, hlarge, _, hsum, hσp, hσm, _⟩ :=
    exists_pi_lt_asymp_witness 4 le_rfl
  refine ⟨x, α, β, μ, δ, hvalid, by linarith, ?_, hσm, hsum⟩
  rw [hσp, norm_zero]; norm_num

/-- Counterexample to the literal identity $w(\sigma_-) = \cos(\frac{1}{2}(\nu + \tau))$ when
$\nu + \tau > \pi$ (`NIG03arXivRev1_.tex:444-490, 529, 548`, `arXiv:2509.05664v2`). -/
theorem nigW_nigSigmaMinus_ne_cos_of_pi_lt {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hgt : Real.pi < nigNu x μ δ + nigTau α β) :
    nigW (nigSigmaMinus x α β μ δ) ≠ Real.cos ((nigNu x μ δ + nigTau α β) / 2) := by
  have hν := nigNu_mem_Ioo (x := x) h
  have hτ := nigTau_mem_Ioo h
  have hpos : 0 < Real.cos (Real.pi - (nigNu x μ δ + nigTau α β) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hν.2, hτ.2, Real.pi_pos], by linarith⟩
  rw [Real.cos_pi_sub] at hpos
  rw [nigW_nigSigmaMinus_eq_abs, abs_of_neg (by linarith)]
  linarith

/-- Disproof of Theorem 4.1 (Eq. (4.15)) for $F^-$ without the $\nu + \tau < \pi$ condition
(`NIG03arXivRev1_.tex:444-490, 529, 548`, `arXiv:2509.05664v2`). -/
theorem not_thm02_uniform_asymp_FMinusSimplified_without_nu_add_tau_lt_pi (Z₀ : ℝ) :
    ¬ ∃ C ≥ 0, ∀ x α β μ δ : ℝ, ValidNIGParams α β μ δ →
      Z₀ ≤ nigLargeParam x α μ δ → ‖nigSigmaMinus x α β μ δ‖ ≤ 1 / 2 →
      |nigFMinus x α β μ δ - nigUniformAsympFMinusSimplified 0 x α β μ δ| ≤
        C * Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) /
          (Real.sqrt (Real.pi * nigLargeParam x α μ δ) * (nigLargeParam x α μ δ) ^ 0) := by
  rintro ⟨C, hC, hbd⟩
  obtain ⟨x, α, β, μ, δ, hvalid, hz, _, hnm, _, _, _, hgap⟩ :=
    pi_lt_asymp_counterexample_gap hC Z₀
  linarith [hbd x α β μ δ hvalid hz hnm]

/-- Disproof of Theorem 4.1 (Eq. (4.14)) for $F^-$ without the $\nu + \tau < \pi$ condition
(`NIG03arXivRev1_.tex:444-490, 529, 548`, `arXiv:2509.05664v2`). -/
theorem not_thm02_uniform_asymp_FMinus_without_nu_add_tau_lt_pi (Z₀ : ℝ) :
    ¬ ∃ C ≥ 0, ∀ x α β μ δ : ℝ, ValidNIGParams α β μ δ →
      Z₀ ≤ nigLargeParam x α μ δ → ‖nigSigmaMinus x α β μ δ‖ ≤ 1 / 2 →
      |nigFMinus x α β μ δ - nigUniformAsympFMinus 0 x α β μ δ| ≤
        C * Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) /
          (Real.sqrt (Real.pi * nigLargeParam x α μ δ) * (nigLargeParam x α μ δ) ^ 0) := by
  rintro ⟨C, hC, hbd⟩
  refine not_thm02_uniform_asymp_FMinusSimplified_without_nu_add_tau_lt_pi Z₀
    ⟨C, hC, fun x α β μ δ hvalid hz hnm ↦ ?_⟩
  rw [← nigUniformAsympFMinus_eq_simplified 0 hvalid]
  exact hbd x α β μ δ hvalid hz hnm

/-- Disproof of combined Theorem 4.1 for `nigCDFBessel` without the
$\nu + \tau < \pi$ condition (`NIG03arXivRev1_.tex:444-490, 529, 548`, `arXiv:2509.05664v2`). -/
theorem not_thm02_uniform_asymp_nigCDFBessel_without_nu_add_tau_lt_pi (Z₀ : ℝ) :
    ¬ ∃ C ≥ 0, ∀ x α β μ δ : ℝ, ValidNIGParams α β μ δ →
      Z₀ ≤ nigLargeParam x α μ δ → ‖nigSigmaPlus x α β μ δ‖ ≤ 1 / 2 →
      ‖nigSigmaMinus x α β μ δ‖ ≤ 1 / 2 →
      |nigCDFBessel x α β μ δ -
          (nigUniformAsympFPlusSimplified 0 x α β μ δ +
            nigUniformAsympFMinusSimplified 0 x α β μ δ)| ≤
        C * Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) /
          (Real.sqrt (Real.pi * nigLargeParam x α μ δ) * (nigLargeParam x α μ δ) ^ 0) := by
  rintro ⟨C, hC, hbd⟩
  obtain ⟨x, α, β, μ, δ, hvalid, hz, hnp, hnm, hFp, hFps, _, hgap⟩ :=
    pi_lt_asymp_counterexample_gap hC Z₀
  have hle := hbd x α β μ δ hvalid hz hnp hnm
  rw [thm01_nigCDFBessel_eq_add hvalid, hFp, hFps,
    show (1 / 2 + nigFMinus x α β μ δ) -
        (1 / 2 + nigUniformAsympFMinusSimplified 0 x α β μ δ) =
      nigFMinus x α β μ δ - nigUniformAsympFMinusSimplified 0 x α β μ δ by ring] at hle
  linarith

/-- Disproof of combined Corollary 4.2 for `nigComplementaryBessel` without
the $\nu + \tau < \pi$ condition (`NIG03arXivRev1_.tex:444-490, 529, 548`, `arXiv:2509.05664v2`). -/
theorem not_cor01_uniform_asymp_nigComplementaryBessel_without_nu_add_tau_lt_pi (Z₀ : ℝ) :
    ¬ ∃ C ≥ 0, ∀ x α β μ δ : ℝ, ValidNIGParams α β μ δ →
      Z₀ ≤ nigLargeParam x α μ δ → ‖nigSigmaPlus x α β μ δ‖ ≤ 1 / 2 →
      ‖nigSigmaMinus x α β μ δ‖ ≤ 1 / 2 →
      |nigComplementaryBessel x α β μ δ -
          (nigUniformAsympGPlus 0 x α β μ δ -
            nigUniformAsympFMinusSimplified 0 x α β μ δ)| ≤
        C * Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) /
          (Real.sqrt (Real.pi * nigLargeParam x α μ δ) * (nigLargeParam x α μ δ) ^ 0) := by
  rintro ⟨C, hC, hbd⟩
  obtain ⟨x, α, β, μ, δ, hvalid, hz, hnp, hnm, hFp, _, hGps, hgap⟩ :=
    pi_lt_asymp_counterexample_gap hC Z₀
  have hle := hbd x α β μ δ hvalid hz hnp hnm
  rw [nigComplementaryBessel_eq_nigG hvalid, cor01_nigG_eq_sub, nigGPlus_def, hFp, hGps,
    show (1 - 1 / 2 - nigFMinus x α β μ δ) -
        (1 / 2 - nigUniformAsympFMinusSimplified 0 x α β μ δ) =
      -(nigFMinus x α β μ δ - nigUniformAsympFMinusSimplified 0 x α β μ δ) by ring,
    abs_neg] at hle
  linarith

end Papers.arxiv_2509_05664
end
end
