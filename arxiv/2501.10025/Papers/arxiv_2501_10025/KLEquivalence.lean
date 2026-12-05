module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liu, Matey Neykov, "Robust density
   estimation over star-shaped density classes", arXiv:2501.10025,
   https://arxiv.org/abs/2501.10025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10025.Defs
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Topological Equivalence of KL Divergence, Squared Hellinger, and Squared $L_2$ Metric

Formalizes Definition `def:KL-divergence`, Lemma `lemma2 in shrotriya` (KL-$L_2$ equivalence
on $\mathcal{F}_B^{[\alpha,\beta]}$ via the integral representation of $h(\gamma)$), the
Hellinger-$L_2$ equivalence noted in Remark `main.tex:598-600`, and the log-likelihood second-moment
bound needed for Bernstein concentration in the upper bound.

## Main declarations

- `hRatio`, `hRatio_eq_integral`, `hRatio_pos`, `hRatio_anti`, `klLowerConst`, `klLowerConst_pos`,
  `klLowerConst_lt_inv_alpha`.
- `integrable_densityKL_integrand`, `klDiv_densityMeasure_ne_top`, `toReal_klDiv_densityMeasure_eq`.
- `kl_l2_lower`, `kl_l2_upper`, `kl_l2_equivalence`.
- `hellingerSq_densityMeasure_eq`, `hellingerSq_l2_lower`, `hellingerSq_l2_upper`.
- `integral_mul_sq_log_div_le`.

## Source correspondence

Formalizes Section 2 (`main.tex:241-266`) and Remark (`main.tex:598-600`) of `arXiv:2501.10025`:
- `def:KL-divergence` (`main.tex:243-249`): `InformationTheory.densityKLDiv`,
  `toReal_klDiv_densityMeasure_eq`.
- `lemma2 in shrotriya` (`main.tex:252-266`): `hRatio`, `klLowerConst`, `kl_l2_lower`,
  `kl_l2_upper`, `kl_l2_equivalence`.
- Remark (`main.tex:598-600`): `hellingerSq_l2_lower`, `hellingerSq_l2_upper`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2501_10025

/-! ### 1. The Scalar Function `h(γ)` and Lower Constant `c(α, β)` -/

/-- Auxiliary function $h(\gamma) = \frac{\gamma - 1 - \log\gamma}{(\gamma - 1)^2}$ for
$\gamma \neq 1$, and $h(1) = 1/2$ (`main.tex:259-264`). -/
@[expose] noncomputable def hRatio (γ : ℝ) : ℝ :=
  if γ = 1 then (1 / 2 : ℝ) else (γ - 1 - Real.log γ) / (γ - 1) ^ 2

lemma hRatio_def (γ : ℝ) :
    hRatio γ = if γ = 1 then (1 / 2 : ℝ) else (γ - 1 - Real.log γ) / (γ - 1) ^ 2 := by rfl

@[simp]
theorem hRatio_one : hRatio 1 = (1 / 2 : ℝ) := by simp [hRatio_def]

theorem hRatio_of_ne_one {γ : ℝ} (hγ : γ ≠ 1) :
    hRatio γ = (γ - 1 - Real.log γ) / (γ - 1) ^ 2 := by
  simp [hRatio_def, hγ]

/-- Integral representation $h(\gamma) = \int_0^1 \frac{u}{(1 - u) + u \gamma} \, du$ for all
$\gamma > 0$. -/
theorem hRatio_eq_integral {γ : ℝ} (hγ : 0 < γ) :
    hRatio γ = ∫ u in (0 : ℝ)..1, u / ((1 - u) + u * γ) := by
  rcases eq_or_ne γ 1 with rfl | hne
  · simp only [hRatio_one]
    have heq : (fun u : ℝ ↦ u / ((1 - u) + u * 1)) = fun u ↦ u := by ext u; simp
    rw [heq, integral_id]
    norm_num
  · let a : ℝ := γ - 1
    have ha : a ≠ 0 := sub_ne_zero.mpr hne
    have hpos : ∀ u ∈ Set.uIcc (0 : ℝ) 1, 0 < (1 - u) + u * γ := fun u hu ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu
      rcases hu with ⟨hu0, hu1⟩
      by_cases hu' : u = 0
      · subst hu'; norm_num
      · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu')
        have h1u : 0 ≤ 1 - u := by linarith
        linarith [mul_pos hu_pos hγ]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ t / a - Real.log (1 + a * t) / a ^ 2)
          (u / ((1 - u) + u * γ)) u := fun u hu ↦ by
      have h1au : 1 + a * u ≠ 0 := by
        have h := (hpos u hu).ne'
        rwa [show (1 - u) + u * γ = 1 + a * u by simp only [a]; ring] at h
      have hd1 : HasDerivAt (fun t : ℝ ↦ t / a) (1 / a) u := (hasDerivAt_id' u).div_const a
      have hd2 : HasDerivAt (fun t : ℝ ↦ 1 + a * t) a u := by
        simpa using ((hasDerivAt_id' u).const_mul a).const_add (1 : ℝ)
      have hd3 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + a * t) / a ^ 2)
          (a / (1 + a * u) / a ^ 2) u := (hd2.log h1au).div_const (a ^ 2)
      have hre : (1 - u) + u * γ = 1 + a * u := by simp only [a]; ring
      rw [hre]
      have hdenom : 1 / a - a / (1 + a * u) / a ^ 2 = u / (1 + a * u) := by
        rw [div_div, div_sub_div _ _ ha (mul_ne_zero h1au (pow_ne_zero 2 ha)),
          div_eq_div_iff (mul_ne_zero ha (mul_ne_zero h1au (pow_ne_zero 2 ha))) h1au]
        ring
      exact hdenom ▸ hd1.sub hd3
    have hcont : ContinuousOn (fun u : ℝ ↦ u / ((1 - u) + u * γ)) (Set.uIcc 0 1) :=
      continuousOn_id.div (by fun_prop) fun u hu ↦ (hpos u hu).ne'
    have hint : IntervalIntegrable (fun u : ℝ ↦ u / ((1 - u) + u * γ)) volume 0 1 :=
      hcont.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1a : 1 + a * 1 = γ := by simp [a]
    have h0a : 1 + a * 0 = 1 := by ring
    rw [h1a, h0a, Real.log_one, zero_div, zero_div, sub_zero, sub_zero, hRatio_of_ne_one hne]
    simp only [a]
    field_simp [ha]

/-- Positivity of `hRatio γ` for all `γ > 0`. -/
theorem hRatio_pos {γ : ℝ} (hγ : 0 < γ) : 0 < hRatio γ := by
  rw [hRatio_eq_integral hγ]
  have hcont : ContinuousOn (fun u : ℝ ↦ u / ((1 - u) + u * γ)) (Set.Icc 0 1) :=
    continuousOn_id.div (by fun_prop) fun u hu ↦ by
      by_cases hu0 : u = 0
      · subst hu0; norm_num
      · have : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
        have h1u : 0 ≤ 1 - u := by linarith [hu.2]
        linarith [mul_pos this hγ]
  have hnonneg : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ u / ((1 - u) + u * γ) := fun u hu ↦ by
    refine div_nonneg hu.1.le ?_
    have h1u : 0 ≤ 1 - u := by linarith [hu.2]
    linarith [mul_nonneg hu.1.le hγ.le]
  have hpos1 : (0 : ℝ) < (1 : ℝ) / ((1 - 1) + 1 * γ) := by
    simpa using div_pos one_pos hγ
  exact intervalIntegral.integral_pos zero_lt_one hcont hnonneg ⟨1, ⟨zero_le_one, le_rfl⟩, hpos1⟩

/-- Antitonicity of `hRatio` on `(0, ∞)`. -/
theorem hRatio_anti {γ₁ γ₂ : ℝ} (h1 : 0 < γ₁) (h12 : γ₁ ≤ γ₂) :
    hRatio γ₂ ≤ hRatio γ₁ := by
  have h2 : 0 < γ₂ := lt_of_lt_of_le h1 h12
  rw [hRatio_eq_integral h1, hRatio_eq_integral h2]
  have hcont : ∀ γ > 0, ContinuousOn (fun u : ℝ ↦ u / ((1 - u) + u * γ)) (Set.Icc 0 1) :=
    fun γ hγ ↦ continuousOn_id.div (by fun_prop) fun u hu ↦ by
      by_cases hu0 : u = 0
      · subst hu0; norm_num
      · have : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
        have h1u : 0 ≤ 1 - u := by linarith [hu.2]
        linarith [mul_pos this hγ]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((hcont γ₂ h2).intervalIntegrable_of_Icc zero_le_one)
    ((hcont γ₁ h1).intervalIntegrable_of_Icc zero_le_one) fun u hu ↦ ?_
  have hd1 : 0 < (1 - u) + u * γ₁ := by
    by_cases hu0 : u = 0
    · subst hu0; norm_num
    · have : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have h1u : 0 ≤ 1 - u := by linarith [hu.2]
      linarith [mul_pos this h1]
  exact div_le_div_of_nonneg_left hu.1 hd1 (by nlinarith [hu.1])

theorem hRatio_le_half {γ : ℝ} (hγ : 1 ≤ γ) : hRatio γ ≤ 1 / 2 :=
  (hRatio_anti one_pos hγ).trans_eq hRatio_one

/-- Lower KL-$L_2$ equivalence constant $c(\alpha, \beta) := h(\beta / \alpha) / \beta$
(`main.tex:257`). -/
@[expose] noncomputable def klLowerConst (α β : ℝ) : ℝ :=
  hRatio (β / α) / β

lemma klLowerConst_def (α β : ℝ) : klLowerConst α β = hRatio (β / α) / β := by rfl

theorem klLowerConst_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < klLowerConst α β :=
  div_pos (hRatio_pos (div_pos hβ hα)) hβ

theorem klLowerConst_le_half_div {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    klLowerConst α β ≤ 1 / (2 * β) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have h1 : 1 ≤ β / α := (one_le_div hα).mpr hαβ
  calc
    klLowerConst α β = hRatio (β / α) / β := rfl
    _ ≤ (1 / 2) / β := div_le_div_of_nonneg_right (hRatio_le_half h1) hβ.le
    _ = 1 / (2 * β) := by ring

theorem klLowerConst_lt_inv_alpha {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    klLowerConst α β < 1 / α := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  calc
    klLowerConst α β ≤ 1 / (2 * β) := klLowerConst_le_half_div hα hαβ
    _ ≤ 1 / (2 * α) := div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
    _ < 1 / α := div_lt_div_of_pos_left zero_lt_one hα (by linarith)

/-! ### 2. KL Integrability, `klDiv` Bridge, and Lemma 2 (`lemma2 in shrotriya`) -/

section KLEquiv

variable {B : Type*} [MeasurableSpace B]

/-- For densities `f, g ∈ ambientDensityClass μ α β` (`0 < α ≤ β`), the KL integrand
`x ↦ f x * Real.log (f x / g x)` is `μ`-integrable. -/
theorem integrable_densityKL_integrand {μ : Measure B} [IsFiniteMeasure μ]
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {f g : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β) :
    Integrable (fun x ↦ f x * Real.log (f x / g x)) μ := by
  have hmeas : Measurable (fun x ↦ f x * Real.log (f x / g x)) :=
    hf.1.mul ((hf.1.div hg.1).log)
  let M : ℝ := β * max |Real.log (α / β)| |Real.log (β / α)|
  refine Integrable.of_bound hmeas.aestronglyMeasurable M (ae_of_all _ fun x ↦ ?_)
  have hfx := hf.2.1 x; have hgx := hg.2.1 x
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hratio_lo : α / β ≤ f x / g x := by
    calc
      α / β ≤ α / g x := div_le_div_of_nonneg_left hα.le (lt_of_lt_of_le hα hgx.1) hgx.2
      _ ≤ f x / g x := div_le_div_of_nonneg_right hfx.1 (hα.le.trans hgx.1)
  have hratio_hi : f x / g x ≤ β / α := by
    calc
      f x / g x ≤ β / g x := div_le_div_of_nonneg_right hfx.2 (hα.le.trans hgx.1)
      _ ≤ β / α := div_le_div_of_nonneg_left hβ.le hα hgx.1
  have hlog_lo : Real.log (α / β) ≤ Real.log (f x / g x) :=
    Real.log_le_log (div_pos hα hβ) hratio_lo
  have hlog_hi : Real.log (f x / g x) ≤ Real.log (β / α) :=
    Real.log_le_log (div_pos (lt_of_lt_of_le hα hfx.1) (lt_of_lt_of_le hα hgx.1)) hratio_hi
  have hneg : -|Real.log (α / β)| ≤ Real.log (α / β) := neg_abs_le _
  have hpos : Real.log (β / α) ≤ |Real.log (β / α)| := le_abs_self _
  have hmaxL : |Real.log (α / β)| ≤ max |Real.log (α / β)| |Real.log (β / α)| := le_max_left _ _
  have hmaxR : |Real.log (β / α)| ≤ max |Real.log (α / β)| |Real.log (β / α)| := le_max_right _ _
  have habs_log : |Real.log (f x / g x)| ≤ max |Real.log (α / β)| |Real.log (β / α)| := by
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hα.le.trans hfx.1)]
  exact mul_le_mul hfx.2 habs_log (abs_nonneg _) hβ.le

/-- `klDiv (densityMeasure μ f) (densityMeasure μ g)` is finite on `ambientDensityClass μ α β`
(`0 < α ≤ β`). -/
theorem klDiv_densityMeasure_ne_top {μ : Measure B} [IsFiniteMeasure μ]
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {f g : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β) :
    klDiv (densityMeasure μ f) (densityMeasure μ g) ≠ ∞ :=
  klDiv_withDensity_ne_top hf.1 hg.1 (fun x ↦ hα.le.trans (hf.2.1 x).1)
    (fun x ↦ lt_of_lt_of_le hα (hg.2.1 x).1) (integrable_densityKL_integrand hα hαβ hf hg)

/-- Real-valued `klDiv` equals `InformationTheory.densityKLDiv μ f g` on
`ambientDensityClass μ α β` (`0 < α ≤ β`). -/
theorem toReal_klDiv_densityMeasure_eq {μ : Measure B} [IsFiniteMeasure μ]
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {f g : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β) :
    (klDiv (densityMeasure μ f) (densityMeasure μ g)).toReal = densityKLDiv μ f g := by
  rw [densityMeasure_def, densityMeasure_def]
  have : IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
    rw [← densityMeasure_def]; exact isProbabilityMeasure_densityMeasure hα.le hf
  have : IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
    rw [← densityMeasure_def]; exact isProbabilityMeasure_densityMeasure hα.le hg
  exact toReal_klDiv_withDensity_eq_densityKLDiv hf.1 hg.1 (fun x ↦ hα.le.trans (hf.2.1 x).1)
    (fun x ↦ lt_of_lt_of_le hα (hg.2.1 x).1) (integrable_densityKL_integrand hα hαβ hf hg)

/-- **Upper bound of Lemma 2 in Shrotriya–Neykov (2023)** (`lemma2 in shrotriya`,
`main.tex:252-266`): $d_{\mathrm{KL}}(f \| g) \le \frac{1}{\alpha} \|f - g\|_2^2$. -/
theorem kl_l2_upper {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {f g : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β) :
    densityKLDiv μ f g ≤ (1 / α) * l2Norm μ (f - g) ^ 2 := by
  have hfi := integrable_of_integral_eq_one hf.2.2
  have hgi := integrable_of_integral_eq_one hg.2.2
  have hfg_int : Integrable (fun x ↦ f x - g x) μ := hfi.sub hgi
  have hkl_int := integrable_densityKL_integrand hα hαβ hf hg
  have hsq_int : Integrable (fun x ↦ (f x - g x) ^ 2 / g x) μ := by
    have hmem : MemLp (f - g) 2 μ :=
      (memLp_two_of_mem_ambientDensityClass hα.le hf).sub
        (memLp_two_of_mem_ambientDensityClass hα.le hg)
    refine (hmem.integrable_sq.div_const α).mono'
      ((hf.1.sub hg.1).pow_const 2 |>.div hg.1).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hgx : α ≤ g x := (hg.2.1 x).1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hα.le.trans hgx))]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hα hgx
  have hpt : ∀ x, f x * Real.log (f x / g x) ≤ (f x - g x) + (f x - g x) ^ 2 / g x := fun x ↦ by
    have hfx : 0 < f x := lt_of_lt_of_le hα (hf.2.1 x).1
    have hgx : 0 < g x := lt_of_lt_of_le hα (hg.2.1 x).1
    have hlog : Real.log (f x / g x) ≤ f x / g x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hfx hgx)
    have hmul : f x * Real.log (f x / g x) ≤ f x * (f x / g x - 1) :=
      mul_le_mul_of_nonneg_left hlog hfx.le
    refine hmul.trans_eq ?_
    field_simp [hgx.ne']
    ring
  have hsub0 : ∫ x, (f x - g x) ∂μ = 0 := by
    rw [integral_sub hfi hgi, hf.2.2, hg.2.2, sub_self]
  have hint1 : ∫ x, f x * Real.log (f x / g x) ∂μ ≤
      ∫ x, ((f x - g x) + (f x - g x) ^ 2 / g x) ∂μ :=
    integral_mono hkl_int (hfg_int.add hsq_int) hpt
  rw [integral_add hfg_int hsq_int, hsub0, zero_add] at hint1
  have hsq2 : Integrable (fun x ↦ (1 / α) * (f x - g x) ^ 2) μ :=
    ((memLp_two_of_mem_ambientDensityClass hα.le hf).sub
      (memLp_two_of_mem_ambientDensityClass hα.le hg)).integrable_sq.const_mul (1 / α)
  have hint2 : ∫ x, (f x - g x) ^ 2 / g x ∂μ ≤ ∫ x, (1 / α) * (f x - g x) ^ 2 ∂μ := by
    refine integral_mono hsq_int hsq2 fun x ↦ ?_
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hα (hg.2.1 x).1
  rw [integral_const_mul] at hint2
  calc
    densityKLDiv μ f g = ∫ x, f x * Real.log (f x / g x) ∂μ := densityKLDiv_def μ f g
    _ ≤ ∫ x, (f x - g x) ^ 2 / g x ∂μ := hint1
    _ ≤ (1 / α) * ∫ x, (f x - g x) ^ 2 ∂μ := hint2
    _ = (1 / α) * l2Norm μ (f - g) ^ 2 := by rw [l2Norm_sq]; simp only [Pi.sub_apply]

/-- **Lower bound of Lemma 2 in Shrotriya–Neykov (2023)** (`lemma2 in shrotriya`,
`main.tex:252-266`): $c(\alpha, \beta) \|f - g\|_2^2 \le d_{\mathrm{KL}}(f \| g)$. -/
theorem kl_l2_lower {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {f g : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β) :
    klLowerConst α β * l2Norm μ (f - g) ^ 2 ≤ densityKLDiv μ f g := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hfi := integrable_of_integral_eq_one hf.2.2
  have hgi := integrable_of_integral_eq_one hg.2.2
  have hfg_int : Integrable (fun x ↦ f x - g x) μ := hfi.sub hgi
  have hkl_int := integrable_densityKL_integrand hα hαβ hf hg
  have hsq_int : Integrable (fun x ↦ klLowerConst α β * (f x - g x) ^ 2) μ :=
    ((memLp_two_of_mem_ambientDensityClass hα.le hf).sub
      (memLp_two_of_mem_ambientDensityClass hα.le hg)).integrable_sq.const_mul (klLowerConst α β)
  have hpt : ∀ x, klLowerConst α β * (f x - g x) ^ 2 ≤ f x * Real.log (f x / g x) - (f x - g x) :=
      fun x ↦ by
    have hfx : 0 < f x := lt_of_lt_of_le hα (hf.2.1 x).1
    have hgx : 0 < g x := lt_of_lt_of_le hα (hg.2.1 x).1
    rcases eq_or_ne (f x) (g x) with heq | hne
    · simp [heq]
    · let s : ℝ := g x / f x
      have hs_pos : 0 < s := div_pos hgx hfx
      have hs_ne1 : s ≠ 1 := by
        intro h1; exact hne ((div_eq_one_iff_eq hfx.ne').mp h1).symm
      have hs_le : s ≤ β / α := by
        calc
          g x / f x ≤ β / f x := div_le_div_of_nonneg_right (hg.2.1 x).2 hfx.le
          _ ≤ β / α := div_le_div_of_nonneg_left hβ.le hα (hf.2.1 x).1
      have hh : hRatio (β / α) ≤ hRatio s := hRatio_anti hs_pos hs_le
      have hc_le : klLowerConst α β ≤ hRatio s / f x := by
        calc
          klLowerConst α β = hRatio (β / α) / β := rfl
          _ ≤ hRatio s / β := div_le_div_of_nonneg_right hh hβ.le
          _ ≤ hRatio s / f x := div_le_div_of_nonneg_left (hRatio_pos hs_pos).le hfx (hf.2.1 x).2
      have hmul := mul_le_mul_of_nonneg_right hc_le (sq_nonneg (f x - g x))
      refine hmul.trans_eq ?_
      rw [hRatio_of_ne_one hs_ne1]
      have hlog_inv : Real.log s = -Real.log (f x / g x) := by
        simp only [s, Real.log_div hgx.ne' hfx.ne', Real.log_div hfx.ne' hgx.ne']; ring
      have hs_sub : s - 1 = (g x - f x) / f x := by
        simp only [s]; field_simp [hfx.ne']
      rw [hlog_inv, hs_sub]
      have hfg_ne : g x - f x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      field_simp [hfx.ne', hfg_ne]
      ring
  have hsub0 : ∫ x, (f x - g x) ∂μ = 0 := by
    rw [integral_sub hfi hgi, hf.2.2, hg.2.2, sub_self]
  have hint := integral_mono hsq_int (hkl_int.sub hfg_int) hpt
  simp only [Pi.sub_apply] at hint
  rw [integral_const_mul, integral_sub hkl_int hfg_int, hsub0, sub_zero] at hint
  rw [densityKLDiv_def, l2Norm_sq]
  simpa only [Pi.sub_apply] using hint

/-- **Lemma 2 in Shrotriya–Neykov (2023)** (`lemma2 in shrotriya`, `main.tex:252-266`):
topological equivalence
$c(\alpha,\beta)\|f - g\|_2^2 \le d_{\mathrm{KL}}(f \| g) \le \frac{1}{\alpha}\|f - g\|_2^2$. -/
theorem kl_l2_equivalence {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {f g : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β) :
    klLowerConst α β * l2Norm μ (f - g) ^ 2 ≤ densityKLDiv μ f g ∧
      densityKLDiv μ f g ≤ (1 / α) * l2Norm μ (f - g) ^ 2 :=
  ⟨kl_l2_lower hα hαβ hf hg, kl_l2_upper hα hαβ hf hg⟩

/-! ### 3. Hellinger–$L_2$ Equivalence (`main.tex:598-600`) and Second-Moment Bound -/

/-- Exact formula for squared Hellinger distance of densities `f, g` in `ambientDensityClass`. -/
theorem hellingerSq_densityMeasure_eq {μ : Measure B} [IsFiniteMeasure μ]
    {α β : ℝ} (hα : 0 ≤ α) {f g : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β) :
    hellingerSq (densityMeasure μ f) (densityMeasure μ g) =
      ∫ x, (Real.sqrt (f x) - Real.sqrt (g x)) ^ 2 ∂μ := by
  have hfi := integrable_of_integral_eq_one hf.2.2
  have hgi := integrable_of_integral_eq_one hg.2.2
  rw [densityMeasure_def, densityMeasure_def]
  have : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun x ↦ hα.trans (hf.2.1 x).1)]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun x ↦ hα.trans (hg.2.1 x).1)]
    exact ENNReal.ofReal_lt_top
  rw [hellingerSq_eq_integral_of_ac (withDensity_absolutelyContinuous _ _)
    (withDensity_absolutelyContinuous _ _)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity μ hf.1.ennreal_ofReal,
    Measure.rnDeriv_withDensity μ hg.1.ennreal_ofReal] with x hxP hxQ
  rw [hxP, hxQ, ENNReal.toReal_ofReal (hα.trans (hf.2.1 x).1),
    ENNReal.toReal_ofReal (hα.trans (hg.2.1 x).1)]

/-- Squared Hellinger–$L_2$ equivalence (Remark `main.tex:598-600`):
$\frac{1}{4\beta} \|f - g\|_2^2 \le H^2(P_f, P_g) \le \frac{1}{4\alpha} \|f - g\|_2^2$. -/
theorem hellingerSq_l2_equivalence {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {f g : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β) :
    (1 / (4 * β)) * l2Norm μ (f - g) ^ 2 ≤
        hellingerSq (densityMeasure μ f) (densityMeasure μ g) ∧
      hellingerSq (densityMeasure μ f) (densityMeasure μ g) ≤
        (1 / (4 * α)) * l2Norm μ (f - g) ^ 2 := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  rw [hellingerSq_densityMeasure_eq hα.le hf hg, l2Norm_sq]
  have hmem : MemLp (f - g) 2 μ :=
    (memLp_two_of_mem_ambientDensityClass hα.le hf).sub
      (memLp_two_of_mem_ambientDensityClass hα.le hg)
  have hint_sq : Integrable (fun x ↦ (Real.sqrt (f x) - Real.sqrt (g x)) ^ 2) μ := by
    have hmeas : Measurable (fun x ↦ (Real.sqrt (f x) - Real.sqrt (g x)) ^ 2) :=
      ((hf.1.sqrt.sub hg.1.sqrt).pow_const 2)
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((2 * Real.sqrt β) ^ 2)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have hsf : Real.sqrt (f x) ≤ Real.sqrt β := Real.sqrt_le_sqrt (hf.2.1 x).2
    have hsg : Real.sqrt (g x) ≤ Real.sqrt β := Real.sqrt_le_sqrt (hg.2.1 x).2
    rw [abs_le]
    exact ⟨by linarith [Real.sqrt_nonneg (f x)], by linarith [Real.sqrt_nonneg (g x)]⟩
  have hpt_lo : ∀ x, (1 / (4 * β)) * (f x - g x) ^ 2 ≤ (Real.sqrt (f x) - Real.sqrt (g x)) ^ 2 :=
      fun x ↦ by
    have hfx : 0 ≤ f x := hα.le.trans (hf.2.1 x).1
    have hgx : 0 ≤ g x := hα.le.trans (hg.2.1 x).1
    have hsum_pos : 0 < Real.sqrt (f x) + Real.sqrt (g x) := by
      have : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
      linarith [Real.sqrt_le_sqrt (hf.2.1 x).1, Real.sqrt_le_sqrt (hg.2.1 x).1]
    have hsum_le : Real.sqrt (f x) + Real.sqrt (g x) ≤ 2 * Real.sqrt β := by
      linarith [Real.sqrt_le_sqrt (hf.2.1 x).2, Real.sqrt_le_sqrt (hg.2.1 x).2]
    have hsq : (Real.sqrt (f x) + Real.sqrt (g x)) ^ 2 ≤ 4 * β := by
      calc
        (Real.sqrt (f x) + Real.sqrt (g x)) ^ 2 ≤ (2 * Real.sqrt β) ^ 2 :=
          pow_le_pow_left₀ hsum_pos.le hsum_le 2
        _ = 4 * β := by rw [mul_pow, Real.sq_sqrt hβ.le]; ring
    have hid : (Real.sqrt (f x) - Real.sqrt (g x)) ^ 2 *
        (Real.sqrt (f x) + Real.sqrt (g x)) ^ 2 = (f x - g x) ^ 2 := by
      rw [← mul_pow]
      have hdiff : (Real.sqrt (f x) - Real.sqrt (g x)) * (Real.sqrt (f x) + Real.sqrt (g x)) =
          f x - g x := by
        nlinarith [Real.sq_sqrt hfx, Real.sq_sqrt hgx]
      rw [hdiff]
    rw [← hid, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hpt_hi : ∀ x, (Real.sqrt (f x) - Real.sqrt (g x)) ^ 2 ≤ (1 / (4 * α)) * (f x - g x) ^ 2 :=
      fun x ↦ by
    have hfx : 0 ≤ f x := hα.le.trans (hf.2.1 x).1
    have hgx : 0 ≤ g x := hα.le.trans (hg.2.1 x).1
    have hsum_ge : 2 * Real.sqrt α ≤ Real.sqrt (f x) + Real.sqrt (g x) := by
      linarith [Real.sqrt_le_sqrt (hf.2.1 x).1, Real.sqrt_le_sqrt (hg.2.1 x).1]
    have hsq : 4 * α ≤ (Real.sqrt (f x) + Real.sqrt (g x)) ^ 2 := by
      calc
        4 * α = (2 * Real.sqrt α) ^ 2 := by rw [mul_pow, Real.sq_sqrt hα.le]; ring
        _ ≤ (Real.sqrt (f x) + Real.sqrt (g x)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsum_ge 2
    have hid : (Real.sqrt (f x) - Real.sqrt (g x)) ^ 2 *
        (Real.sqrt (f x) + Real.sqrt (g x)) ^ 2 = (f x - g x) ^ 2 := by
      rw [← mul_pow]
      have hdiff : (Real.sqrt (f x) - Real.sqrt (g x)) * (Real.sqrt (f x) + Real.sqrt (g x)) =
          f x - g x := by
        nlinarith [Real.sq_sqrt hfx, Real.sq_sqrt hgx]
      rw [hdiff]
    rw [← hid, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  refine ⟨?_, ?_⟩
  · calc
      (1 / (4 * β)) * ∫ x, (f x - g x) ^ 2 ∂μ
          = ∫ x, (1 / (4 * β)) * (f x - g x) ^ 2 ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ x, (Real.sqrt (f x) - Real.sqrt (g x)) ^ 2 ∂μ :=
        integral_mono (hmem.integrable_sq.const_mul _) hint_sq hpt_lo
  · calc
      ∫ x, (Real.sqrt (f x) - Real.sqrt (g x)) ^ 2 ∂μ
          ≤ ∫ x, (1 / (4 * α)) * (f x - g x) ^ 2 ∂μ :=
        integral_mono hint_sq (hmem.integrable_sq.const_mul _) hpt_hi
      _ = (1 / (4 * α)) * ∫ x, (f x - g x) ^ 2 ∂μ := integral_const_mul _ _

/-- Second-moment log-likelihood ratio bound used in Bernstein's inequality: for
`f, g, g' ∈ ambientDensityClass μ α β` (`0 < α ≤ β`),
`∫ x, f x * (Real.log (g x / g' x)) ^ 2 ∂μ ≤ (β / α ^ 2) * l2Norm μ (g - g') ^ 2`. -/
theorem integral_mul_sq_log_div_le {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {f g g' : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β)
    (hg' : g' ∈ ambientDensityClass μ α β) :
    ∫ x, f x * (Real.log (g x / g' x)) ^ 2 ∂μ ≤ (β / α ^ 2) * l2Norm μ (g - g') ^ 2 := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hmeas : Measurable (fun x ↦ f x * (Real.log (g x / g' x)) ^ 2) :=
    hf.1.mul (((hg.1.div hg'.1).log).pow_const 2)
  have hint_lhs : Integrable (fun x ↦ f x * (Real.log (g x / g' x)) ^ 2) μ := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (β * (max |Real.log (α / β)| |Real.log (β / α)|) ^ 2) (ae_of_all _ fun x ↦ ?_)
    have hfx := hf.2.1 x; have hgx := hg.2.1 x; have hg'x := hg'.2.1 x
    have hr_lo : α / β ≤ g x / g' x :=
      div_le_div₀ (hα.le.trans hgx.1) hgx.1 (lt_of_lt_of_le hα hg'x.1) hg'x.2
    have hr_hi : g x / g' x ≤ β / α :=
      div_le_div₀ hβ.le hgx.2 hα hg'x.1
    have hneg : -|Real.log (α / β)| ≤ Real.log (α / β) := neg_abs_le _
    have hpos : Real.log (β / α) ≤ |Real.log (β / α)| := le_abs_self _
    have hmaxL : |Real.log (α / β)| ≤ max |Real.log (α / β)| |Real.log (β / α)| := le_max_left _ _
    have hmaxR : |Real.log (β / α)| ≤ max |Real.log (α / β)| |Real.log (β / α)| := le_max_right _ _
    have hlog_abs : |Real.log (g x / g' x)| ≤ max |Real.log (α / β)| |Real.log (β / α)| := by
      rw [abs_le]
      have hg_pos : 0 < g x := lt_of_lt_of_le hα hgx.1
      have hg'_pos : 0 < g' x := lt_of_lt_of_le hα hg'x.1
      have hlo := Real.log_le_log (div_pos hα hβ) hr_lo
      have hhi := Real.log_le_log (div_pos hg_pos hg'_pos) hr_hi
      exact ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hα.le.trans hfx.1) (sq_nonneg _))]
    refine mul_le_mul hfx.2 ?_ (sq_nonneg _) hβ.le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hlog_abs 2
  have hmem : MemLp (g - g') 2 μ :=
    (memLp_two_of_mem_ambientDensityClass hα.le hg).sub
      (memLp_two_of_mem_ambientDensityClass hα.le hg')
  have hint_rhs : Integrable (fun x ↦ (β / α ^ 2) * (g x - g' x) ^ 2) μ :=
    hmem.integrable_sq.const_mul _
  have hpt : ∀ x, f x * (Real.log (g x / g' x)) ^ 2 ≤ (β / α ^ 2) * (g x - g' x) ^ 2 := fun x ↦ by
    have hfx := hf.2.1 x; have hgx := hg.2.1 x; have hg'x := hg'.2.1 x
    have hg_pos : 0 < g x := lt_of_lt_of_le hα hgx.1
    have hg'_pos : 0 < g' x := lt_of_lt_of_le hα hg'x.1
    have hlog_lip : |Real.log (g x / g' x)| ≤ (1 / α) * |g x - g' x| := by
      rw [abs_le]
      have h1 : Real.log (g x / g' x) ≤ (1 / α) * |g x - g' x| := by
        calc
          Real.log (g x / g' x) ≤ g x / g' x - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hg_pos hg'_pos)
          _ = (g x - g' x) / g' x := by field_simp [hg'_pos.ne']
          _ ≤ |g x - g' x| / g' x := div_le_div_of_nonneg_right (le_abs_self _) hg'_pos.le
          _ ≤ |g x - g' x| / α := div_le_div_of_nonneg_left (abs_nonneg _) hα hg'x.1
          _ = (1 / α) * |g x - g' x| := by ring
      have h2 : -(1 / α * |g x - g' x|) ≤ Real.log (g x / g' x) := by
        have hinv : Real.log (g' x / g x) = -Real.log (g x / g' x) := by
          rw [Real.log_div hg'_pos.ne' hg_pos.ne', Real.log_div hg_pos.ne' hg'_pos.ne']; ring
        have h3 : Real.log (g' x / g x) ≤ (1 / α) * |g x - g' x| := by
          calc
            Real.log (g' x / g x) ≤ g' x / g x - 1 :=
              Real.log_le_sub_one_of_pos (div_pos hg'_pos hg_pos)
            _ = (g' x - g x) / g x := by field_simp [hg_pos.ne']
            _ ≤ |g x - g' x| / g x := by
              rw [abs_sub_comm]; exact div_le_div_of_nonneg_right (le_abs_self _) hg_pos.le
            _ ≤ |g x - g' x| / α := div_le_div_of_nonneg_left (abs_nonneg _) hα hgx.1
            _ = (1 / α) * |g x - g' x| := by ring
        linarith
      exact ⟨h2, h1⟩
    have hsq_log : (Real.log (g x / g' x)) ^ 2 ≤ (1 / α ^ 2) * (g x - g' x) ^ 2 := by
      rw [← sq_abs (Real.log (g x / g' x)), ← sq_abs (g x - g' x)]
      calc
        |Real.log (g x / g' x)| ^ 2 ≤ ((1 / α) * |g x - g' x|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hlog_lip 2
        _ = (1 / α ^ 2) * |g x - g' x| ^ 2 := by ring
    calc
      f x * (Real.log (g x / g' x)) ^ 2
          ≤ β * ((1 / α ^ 2) * (g x - g' x) ^ 2) :=
        mul_le_mul hfx.2 hsq_log (sq_nonneg _) hβ.le
      _ = (β / α ^ 2) * (g x - g' x) ^ 2 := by ring
  calc
    ∫ x, f x * (Real.log (g x / g' x)) ^ 2 ∂μ
        ≤ ∫ x, (β / α ^ 2) * (g x - g' x) ^ 2 ∂μ := integral_mono hint_lhs hint_rhs hpt
    _ = (β / α ^ 2) * l2Norm μ (g - g') ^ 2 := by
      rw [integral_const_mul, l2Norm_sq]
      simp only [Pi.sub_apply]

end KLEquiv

end Papers.arxiv_2501_10025
