module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Devraj Duggal, "Weighted
   CKP Inequalities Involving Rényi Divergence Powers", arXiv:2510.26002 (v1),
   https://arxiv.org/abs/2510.26002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Renyi.Monotonicity
public import Papers.arxiv_2510_26002.ERealIntegral

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Rényi Divergence Powers (Tsallis Distances)

Rényi divergence power $T_\alpha(\nu \Vert \mu) = (\alpha - 1)^{-1} [\int f^\alpha\,d\mu - 1]$
for orders $\alpha > 1$, Radon–Nikodym density bridges, exact relations to `renyiDiv`, `chiSqDiv`,
and `klDiv`, monotonicity in the order $\alpha \in (1, \infty)$, and the right limit as
$\alpha \downarrow 1$.

## Main declarations

* `Papers.arxiv_2510_26002.tsallisDiv`: Rényi divergence power $T_\alpha(\nu \Vert \mu)$ in
  `ℝ≥0∞`.
* `Papers.arxiv_2510_26002.isProbDensity_toReal_rnDeriv_of_ac`,
  `Papers.arxiv_2510_26002.memLp_toReal_rnDeriv_of_tsallisDiv_ne_top`: Radon–Nikodym density and
  $L^\alpha(\mu)$ integrability from $T_\alpha(\nu \Vert \mu) < \infty$.
* `Papers.arxiv_2510_26002.tsallisDiv_two`, `Papers.arxiv_2510_26002.renyiDiv_le_tsallisDiv`,
  `Papers.arxiv_2510_26002.klDiv_le_tsallisDiv`,
  `Papers.arxiv_2510_26002.tsallisDiv_le_tsallisDiv`,
  `Papers.arxiv_2510_26002.tendsto_tsallisDiv_nhdsGT_one`: comparisons with $\chi^2$, $D_\alpha$,
  and $D_{\mathrm{KL}}$, order monotonicity on $(1, \infty)$, and the limit $\alpha \downarrow 1$.

## Source correspondence

* `Weighted_CKP_inequalities.tex` (`arXiv:2510.26002v1`),
  Section 2 (equation `(2.1)` and monotonicity/limit properties at lines `204`–`215`, plus
  `T_2 \le T_\alpha` used in Section 9).

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_26002

section TsallisDiv

variable {E : Type*} [MeasurableSpace E]

/-- Rényi divergence power (Tsallis distance) of order $\alpha > 1$:
$T_\alpha(\nu \Vert \mu) = (\alpha - 1)^{-1} (H_\alpha(\nu \Vert \mu) - 1)$ in `ℝ≥0∞`. -/
noncomputable def tsallisDiv (α : ℝ) (ν μ : Measure E) : ℝ≥0∞ :=
  ENNReal.ofReal (α - 1)⁻¹ * (hellingerIntegral α ν μ - 1)

/-- Definitional unfolding of `tsallisDiv`. -/
theorem tsallisDiv_def (α : ℝ) (ν μ : Measure E) :
    tsallisDiv α ν μ = ENNReal.ofReal (α - 1)⁻¹ * (hellingerIntegral α ν μ - 1) := by rfl

/-- Self-divergence vanishes: $T_\alpha(\mu \Vert \mu) = 0$ for any $\sigma$-finite measure $\mu$
with $\mu(E) = 1$ (in particular any probability measure). -/
@[simp, grind =]
theorem tsallisDiv_self (α : ℝ) (μ : Measure E) [IsProbabilityMeasure μ] (hα : 0 ≤ α) :
    tsallisDiv α μ μ = 0 := by
  rw [tsallisDiv_def, hellingerIntegral_self μ hα, measure_univ, tsub_self, mul_zero]

/-- Positive definiteness: for probability measures $\nu, \mu$ and $1 < \alpha$,
$T_\alpha(\nu \Vert \mu) = 0$ if and only if $\nu = \mu$. -/
theorem tsallisDiv_eq_zero_iff {α : ℝ} (hα : 1 < α) {ν μ : Measure E}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    tsallisDiv α ν μ = 0 ↔ ν = μ := by
  have hinv_pos : ENNReal.ofReal (α - 1)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (sub_pos.mpr hα))).ne'
  rw [tsallisDiv_def, mul_eq_zero, or_iff_right hinv_pos, tsub_eq_zero_iff_le]
  exact ⟨fun h ↦ (hellingerIntegral_eq_one_iff (zero_lt_one.trans hα) hα.ne').mp
      (le_antisymm h (one_le_hellingerIntegral hα)),
    fun h ↦ h ▸ by rw [hellingerIntegral_self _ (zero_lt_one.trans hα).le, measure_univ]⟩

/-- Finiteness criterion: for $1 < \alpha$, $T_\alpha(\nu \Vert \mu) \ne \infty$ iff
$H_\alpha(\nu \Vert \mu) \ne \infty$. -/
theorem tsallisDiv_ne_top_iff {α : ℝ} (hα : 1 < α) {ν μ : Measure E} :
    tsallisDiv α ν μ ≠ ∞ ↔ hellingerIntegral α ν μ ≠ ∞ := by
  have hinv_pos : ENNReal.ofReal (α - 1)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (sub_pos.mpr hα))).ne'
  rw [tsallisDiv_def, ne_eq, ENNReal.mul_eq_top]
  simp [hinv_pos, ENNReal.ofReal_ne_top, ENNReal.sub_eq_top_iff]

/-- Finiteness of $T_\alpha(\nu \Vert \mu)$ for $1 < \alpha$ forces $\nu \ll \mu$. -/
theorem ac_of_tsallisDiv_ne_top {α : ℝ} (hα : 1 < α) {ν μ : Measure E}
    (hfin : tsallisDiv α ν μ ≠ ∞) : ν ≪ μ := by
  by_contra hnac
  exact (tsallisDiv_ne_top_iff hα).mp hfin (hellingerIntegral_of_one_lt_of_not_ac hα hnac)

/-- When $\nu$ is not absolutely continuous with respect to $\mu$ and $1 < \alpha$,
$T_\alpha(\nu \Vert \mu) = \infty$. -/
theorem tsallisDiv_of_not_ac {α : ℝ} (hα : 1 < α) {ν μ : Measure E} (h : ¬ ν ≪ μ) :
    tsallisDiv α ν μ = ∞ := by
  by_contra hfin
  exact h (ac_of_tsallisDiv_ne_top hα hfin)

/-- When $1 < \alpha$ and $\nu \ll \mu$, $T_\alpha(\nu \Vert \mu)$ evaluates directly in terms
of the Radon–Nikodym derivative `ν.rnDeriv μ`. -/
theorem tsallisDiv_of_ac {α : ℝ} (hα : 1 < α) {ν μ : Measure E} (h : ν ≪ μ) :
    tsallisDiv α ν μ = ENNReal.ofReal (α - 1)⁻¹ * ((∫⁻ x, ν.rnDeriv μ x ^ α ∂μ) - 1) := by
  rw [tsallisDiv_def, hellingerIntegral_of_one_lt_of_ac hα h]

/-- At order $\alpha = 2$ on probability measures, $T_2(\nu \Vert \mu)$ equals Pearson's
$\chi^2$-divergence `chiSqDiv ν μ`. -/
theorem tsallisDiv_two (ν μ : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    tsallisDiv 2 ν μ = chiSqDiv ν μ := by
  rw [tsallisDiv_def, show (2 : ℝ) - 1 = 1 by norm_num, inv_one, ENNReal.ofReal_one, one_mul,
    hellingerIntegral_two_eq_chiSqDiv_add_one, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]

/-- For probability measures $\nu \ll \mu$, the real Radon–Nikodym derivative
`fun x ↦ (ν.rnDeriv μ x).toReal` is a `μ`-probability density. -/
theorem isProbDensity_toReal_rnDeriv_of_ac {ν μ : Measure E}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ) :
    IsProbDensity μ (fun x ↦ (ν.rnDeriv μ x).toReal) := by
  have hmeas : AEMeasurable (fun x ↦ (ν.rnDeriv μ x).toReal) μ :=
    (Measure.measurable_rnDeriv ν μ).ennreal_toReal.aemeasurable
  have hnn : ∀ᵐ x ∂μ, 0 ≤ (ν.rnDeriv μ x).toReal :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hlint : ∫⁻ x, ENNReal.ofReal (ν.rnDeriv μ x).toReal ∂μ = 1 := by
    have hae : (fun x ↦ ENNReal.ofReal (ν.rnDeriv μ x).toReal) =ᵐ[μ] ν.rnDeriv μ :=
      (Measure.rnDeriv_ne_top ν μ).mono fun _ hx ↦ ENNReal.ofReal_toReal hx
    rw [lintegral_congr_ae hae, Measure.lintegral_rnDeriv hνμ, measure_univ]
  have hint : Integrable (fun x ↦ (ν.rnDeriv μ x).toReal) μ := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    have hae : (fun x ↦ ‖(ν.rnDeriv μ x).toReal‖ₑ) =
        fun x ↦ ENNReal.ofReal (ν.rnDeriv μ x).toReal :=
      funext fun _ ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    simp_rw [HasFiniteIntegral, hae, hlint]
    exact ENNReal.one_lt_top
  refine isProbDensity_iff.mpr ⟨hmeas, hnn, hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable, hlint, ENNReal.toReal_one]

/-- Reconstructing `ν` from `μ.withDensity (fun x ↦ ENNReal.ofReal (ν.rnDeriv μ x).toReal)`
when `ν ≪ μ`, `ν` is finite, and `μ` is `σ`-finite. -/
theorem withDensity_toReal_rnDeriv_eq {ν μ : Measure E} [SigmaFinite μ] [IsFiniteMeasure ν]
    (hνμ : ν ≪ μ) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (ν.rnDeriv μ x).toReal) = ν := by
  have hae : (fun x ↦ ENNReal.ofReal (ν.rnDeriv μ x).toReal) =ᵐ[μ] ν.rnDeriv μ :=
    (Measure.rnDeriv_ne_top ν μ).mono fun _ hx ↦ ENNReal.ofReal_toReal hx
  rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq ν μ hνμ]

/-- When $1 < \alpha$ and $T_\alpha(\nu \Vert \mu) \ne \infty$ on finite measures, the
Radon–Nikodym density `fun x ↦ (ν.rnDeriv μ x).toReal` belongs to $L^\alpha(\mu)$. -/
theorem memLp_toReal_rnDeriv_of_tsallisDiv_ne_top {α : ℝ} (hα : 1 < α) {ν μ : Measure E}
    [IsFiniteMeasure ν] (hfin : tsallisDiv α ν μ ≠ ∞) :
    MemLp (fun x ↦ (ν.rnDeriv μ x).toReal) (ENNReal.ofReal α) μ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hνμ : ν ≪ μ := ac_of_tsallisDiv_ne_top hα hfin
  have hH_top : ∫⁻ x, ν.rnDeriv μ x ^ α ∂μ ≠ ∞ := by
    rw [← hellingerIntegral_of_one_lt_of_ac hα hνμ]
    exact (tsallisDiv_ne_top_iff hα).mp hfin
  have hmeas : AEStronglyMeasurable (fun x ↦ (ν.rnDeriv μ x).toReal) μ :=
    (Measure.measurable_rnDeriv ν μ).ennreal_toReal.aemeasurable.aestronglyMeasurable
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hα0).ne'
    ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hα0.le, lt_top_iff_ne_top]
  have hae : (fun x ↦ ‖(ν.rnDeriv μ x).toReal‖ₑ ^ α) =ᵐ[μ] fun x ↦ ν.rnDeriv μ x ^ α :=
    (Measure.rnDeriv_ne_top ν μ).mono fun x hx ↦ by
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hx]
  rwa [lintegral_congr_ae hae]

/-- Evaluation of `tsallisDiv` for a density measure `μ.withDensity (ENNReal.ofReal ∘ f)`. -/
theorem tsallisDiv_withDensity {α : ℝ} (hα : 1 < α) {μ : Measure E} [SigmaFinite μ]
    {f : E → ℝ} (hf : IsProbDensity μ f) :
    tsallisDiv α (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) μ =
      ENNReal.ofReal (α - 1)⁻¹ * ((∫⁻ x, ENNReal.ofReal (f x ^ α) ∂μ) - 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [tsallisDiv_def, hellingerIntegral_withDensity hf.aemeasurable.ennreal_ofReal hα0]
  congr 2
  exact lintegral_congr_ae (hf.ae_nonneg.mono fun _ hfx ↦ by
    dsimp only; rw [ENNReal.ofReal_rpow_of_nonneg hfx hα0.le])

/-- Real-valued formula for `tsallisDiv` of a probability density $f \in L^\alpha(\mu)$. -/
theorem tsallisDiv_withDensity_of_memLp {α : ℝ} (hα : 1 < α) {μ : Measure E}
    [IsProbabilityMeasure μ] {f : E → ℝ} (hf : IsProbDensity μ f)
    (hf_lp : MemLp f (ENNReal.ofReal α) μ) :
    tsallisDiv α (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) μ =
      ENNReal.ofReal ((α - 1)⁻¹ * ((∫ x, f x ^ α ∂μ) - 1)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hint := integrable_rpow_of_ae_nonneg_memLp hα0 hf.ae_nonneg hf_lp
  have hae_nn : ∀ᵐ x ∂μ, 0 ≤ f x ^ α := hf.ae_nonneg.mono fun _ hfx ↦ Real.rpow_nonneg hfx _
  have h1le : 1 ≤ ∫ x, f x ^ α ∂μ := by
    have hle1 : (1 : ℝ≥0∞) ≤ eLpNorm f (ENNReal.ofReal α) μ :=
      one_le_eLpNorm_of_probDensity hα hf
    have hpow := ENNReal.toReal_mono hf_lp.eLpNorm_ne_top hle1
    rw [ENNReal.toReal_one] at hpow
    have hrpow := Real.one_le_rpow hpow hα0.le
    rw [eLpNorm_toReal_rpow_eq_integral_abs_rpow hα0 hf_lp] at hrpow
    refine hrpow.trans_eq (integral_congr_ae (hf.ae_nonneg.mono fun _ hfx ↦ ?_))
    dsimp only; rw [abs_of_nonneg hfx]
  rw [tsallisDiv_withDensity hα hf, ← ofReal_integral_eq_lintegral_ofReal hint hae_nn,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hα).le)]

private lemma toReal_renyiDiv_ne_top_of_tsallisDiv_ne_top {α : ℝ} (hα : 1 < α)
    {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hfin : tsallisDiv α ν μ ≠ ∞) :
    renyiDiv (ENNReal.ofReal α) ν μ ≠ ∞ := by
  have hH : hellingerIntegral α ν μ ≠ ∞ := (tsallisDiv_ne_top_iff hα).mp hfin
  have hH_ne0 : hellingerIntegral α ν μ ≠ 0 :=
    (zero_lt_one.trans_le (one_le_hellingerIntegral hα)).ne'
  rw [renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne', ENNReal.log_pos_real hH_ne0 hH,
    ← EReal.coe_mul, EReal.real_coe_toENNReal]
  exact ENNReal.ofReal_ne_top

/-- Exponential identity connecting $T_\alpha$ and $D_\alpha$ on probability spaces when
$T_\alpha(\nu \Vert \mu) < \infty$:
$T_\alpha = (\alpha - 1)^{-1} (\exp((\alpha - 1) D_\alpha) - 1)$. -/
theorem tsallisDiv_eq_exp_renyiDiv {α : ℝ} (hα : 1 < α) {ν μ : Measure E}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hfin : tsallisDiv α ν μ ≠ ∞) :
    tsallisDiv α ν μ = ENNReal.ofReal ((α - 1)⁻¹ *
      (Real.exp ((α - 1) * (renyiDiv (ENNReal.ofReal α) ν μ).toReal) - 1)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα0).ne'
  have h1 : ENNReal.ofReal α ≠ 1 :=
    fun h ↦ hα.ne' (by simpa [hα0.le] using congrArg ENNReal.toReal h)
  have hd_fin : renyiDiv (ENNReal.ofReal α) ν μ ≠ ∞ :=
    toReal_renyiDiv_ne_top_of_tsallisDiv_ne_top hα hfin
  have hexp := exp_mul_renyiDiv (μ := ν) (ν := μ) h0 h1 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hα0.le, ← ENNReal.ofReal_toReal hd_fin,
    EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul,
    EReal.exp_coe] at hexp
  rw [tsallisDiv_def, ← hexp, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hα).le)]

/-- Rényi divergence is bounded above by the Rényi divergence power:
$D_\alpha(\nu \Vert \mu) \le T_\alpha(\nu \Vert \mu)$ for $\alpha > 1$. -/
theorem renyiDiv_le_tsallisDiv {α : ℝ} (hα : 1 < α) (ν μ : Measure E)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    renyiDiv (ENNReal.ofReal α) ν μ ≤ tsallisDiv α ν μ := by
  by_cases hfin : tsallisDiv α ν μ = ∞
  · rw [hfin]; exact le_top
  have hd_fin := toReal_renyiDiv_ne_top_of_tsallisDiv_ne_top hα hfin
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rw [tsallisDiv_eq_exp_renyiDiv hα hfin]
  conv_lhs => rw [← ENNReal.ofReal_toReal hd_fin]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : (α - 1) * (renyiDiv (ENNReal.ofReal α) ν μ).toReal ≤
      Real.exp ((α - 1) * (renyiDiv (ENNReal.ofReal α) ν μ).toReal) - 1 := by
    linarith [Real.add_one_le_exp ((α - 1) * (renyiDiv (ENNReal.ofReal α) ν μ).toReal)]
  calc
    (renyiDiv (ENNReal.ofReal α) ν μ).toReal
      = (α - 1)⁻¹ * ((α - 1) * (renyiDiv (ENNReal.ofReal α) ν μ).toReal) := by
        rw [inv_mul_cancel_left₀ hα1.ne']
    _ ≤ (α - 1)⁻¹ * (Real.exp ((α - 1) * (renyiDiv (ENNReal.ofReal α) ν μ).toReal) - 1) :=
        mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hα1.le)

/-- Kullback–Leibler divergence is bounded above by the Rényi divergence power:
$D_{\mathrm{KL}}(\nu \Vert \mu) \le T_\alpha(\nu \Vert \mu)$ for $\alpha > 1$. -/
theorem klDiv_le_tsallisDiv {α : ℝ} (hα : 1 < α) (ν μ : Measure E)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    klDiv ν μ ≤ tsallisDiv α ν μ := by
  rw [← renyiDiv_one]
  exact (renyiDiv_mono (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hα.le)).trans
    (renyiDiv_le_tsallisDiv hα ν μ)

/-- Order monotonicity of the Rényi divergence power: for $1 < \alpha_1 \le \alpha_2$ on
probability spaces, $T_{\alpha_1}(\nu \Vert \mu) \le T_{\alpha_2}(\nu \Vert \mu)$. -/
theorem tsallisDiv_le_tsallisDiv {α₁ α₂ : ℝ} (hα₁ : 1 < α₁) (hα₁₂ : α₁ ≤ α₂)
    (ν μ : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    tsallisDiv α₁ ν μ ≤ tsallisDiv α₂ ν μ := by
  have hα₂ : 1 < α₂ := hα₁.trans_le hα₁₂
  by_cases hfin₂ : tsallisDiv α₂ ν μ = ∞
  · rw [hfin₂]; exact le_top
  have hd₂_fin : renyiDiv (ENNReal.ofReal α₂) ν μ ≠ ∞ :=
    toReal_renyiDiv_ne_top_of_tsallisDiv_ne_top hα₂ hfin₂
  have hd_mono : renyiDiv (ENNReal.ofReal α₁) ν μ ≤ renyiDiv (ENNReal.ofReal α₂) ν μ :=
    renyiDiv_mono (ENNReal.ofReal_le_ofReal hα₁₂)
  have hd₁_fin : renyiDiv (ENNReal.ofReal α₁) ν μ ≠ ∞ :=
    (hd_mono.trans_lt hd₂_fin.lt_top).ne
  have hfin₁ : tsallisDiv α₁ ν μ ≠ ∞ := by
    have h0 : ENNReal.ofReal α₁ ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hα₁)).ne'
    have h1 : ENNReal.ofReal α₁ ≠ 1 := fun h ↦
      hα₁.ne' (by simpa [(zero_lt_one.trans hα₁).le] using congrArg ENNReal.toReal h)
    have hexp := exp_mul_renyiDiv (μ := ν) (ν := μ) h0 h1 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (zero_lt_one.trans hα₁).le, ← ENNReal.ofReal_toReal hd₁_fin,
      EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul,
      EReal.exp_coe] at hexp
    have hH₁ : hellingerIntegral α₁ ν μ ≠ ∞ := fun hH_top ↦ by
      rw [hH_top] at hexp
      exact ENNReal.ofReal_ne_top hexp
    exact (tsallisDiv_ne_top_iff hα₁).mpr hH₁
  rw [tsallisDiv_eq_exp_renyiDiv hα₁ hfin₁, tsallisDiv_eq_exp_renyiDiv hα₂ hfin₂]
  refine ENNReal.ofReal_le_ofReal ?_
  set d₁ := (renyiDiv (ENNReal.ofReal α₁) ν μ).toReal
  set d₂ := (renyiDiv (ENNReal.ofReal α₂) ν μ).toReal
  have hd₁₂ : d₁ ≤ d₂ := ENNReal.toReal_mono hd₂_fin hd_mono
  have hd₁_nn : 0 ≤ d₁ := ENNReal.toReal_nonneg
  have hu₁ : 0 < α₁ - 1 := sub_pos.mpr hα₁
  have hu₂ : 0 < α₂ - 1 := sub_pos.mpr hα₂
  have hslope : (Real.exp ((α₁ - 1) * d₁) - 1) / (α₁ - 1) ≤
      (Real.exp ((α₂ - 1) * d₁) - 1) / (α₂ - 1) := by
    rcases eq_or_lt_of_le hd₁_nn with hd0 | hd_pos
    · simp [← hd0]
    · have hsec := convexOn_exp.secant_mono (a := 0)
        (x := (α₁ - 1) * d₁) (y := (α₂ - 1) * d₁)
        (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
        (mul_pos hu₁ hd_pos).ne' (mul_pos hu₂ hd_pos).ne'
        (mul_le_mul_of_nonneg_right (sub_le_sub_right hα₁₂ 1) hd_pos.le)
      simp only [Real.exp_zero, sub_zero] at hsec
      have hmul := mul_le_mul_of_nonneg_right hsec hd_pos.le
      have h1 : (Real.exp ((α₁ - 1) * d₁) - 1) / ((α₁ - 1) * d₁) * d₁ =
          (Real.exp ((α₁ - 1) * d₁) - 1) / (α₁ - 1) := by field_simp [hu₁.ne', hd_pos.ne']
      have h2 : (Real.exp ((α₂ - 1) * d₁) - 1) / ((α₂ - 1) * d₁) * d₁ =
          (Real.exp ((α₂ - 1) * d₁) - 1) / (α₂ - 1) := by field_simp [hu₂.ne', hd_pos.ne']
      rwa [h1, h2] at hmul
  have hexp_le : (Real.exp ((α₂ - 1) * d₁) - 1) / (α₂ - 1) ≤
      (Real.exp ((α₂ - 1) * d₂) - 1) / (α₂ - 1) :=
    div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd₁₂ hu₂.le)) 1) hu₂.le
  simpa [div_eq_inv_mul] using hslope.trans hexp_le

/-- Right Kullback–Leibler limit: when $T_{\alpha_0}(\nu \Vert \mu) < \infty$ for some
$\alpha_0 > 1$,
$\lim_{\alpha \downarrow 1} T_\alpha(\nu \Vert \mu) = D_{\mathrm{KL}}(\nu \Vert \mu)$. -/
theorem tendsto_tsallisDiv_nhdsGT_one {α₀ : ℝ} (hα₀ : 1 < α₀) {ν μ : Measure E}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hfin₀ : tsallisDiv α₀ ν μ ≠ ∞) :
    Tendsto (fun α : ℝ ↦ tsallisDiv α ν μ) (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (klDiv ν μ)) := by
  have hd₀_fin : renyiDiv (ENNReal.ofReal α₀) ν μ ≠ ∞ :=
    toReal_renyiDiv_ne_top_of_tsallisDiv_ne_top hα₀ hfin₀
  have hkl_fin : klDiv ν μ ≠ ∞ :=
    ((klDiv_le_tsallisDiv hα₀ ν μ).trans_lt hfin₀.lt_top).ne
  have hlim_D := tendsto_renyiDiv_ofReal_nhdsGT_one hα₀ hd₀_fin
  have hlim_D_real : Tendsto (fun α : ℝ ↦ (renyiDiv (ENNReal.ofReal α) ν μ).toReal)
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (klDiv ν μ).toReal) :=
    (ENNReal.continuousAt_toReal hkl_fin).tendsto.comp hlim_D
  have hlim_h : Tendsto (fun α : ℝ ↦ (α - 1) * (renyiDiv (ENNReal.ofReal α) ν μ).toReal)
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 0) := by
    have hsub0 : Tendsto (fun α : ℝ ↦ α - 1) (nhdsWithin 1 (Set.Ioi 1)) (𝓝 0) :=
      ((continuous_id.sub continuous_const).tendsto' 1 0 (sub_self 1)).mono_left
        nhdsWithin_le_nhds
    simpa using hsub0.mul hlim_D_real
  have hlim_exp_ratio : Tendsto (fun h : ℝ ↦ (Real.exp h - 1) / h) (𝓝[≠] 0) (𝓝 1) := by
    have hderiv := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    rw [Real.exp_zero] at hderiv
    refine hderiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp [div_eq_inv_mul]
  have hlim_T : Tendsto (fun α : ℝ ↦
      (α - 1)⁻¹ * (Real.exp ((α - 1) * (renyiDiv (ENNReal.ofReal α) ν μ).toReal) - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (klDiv ν μ).toReal) := by
    have hev : ∀ᶠ α in nhdsWithin (1 : ℝ) (Set.Ioi 1),
        (α - 1)⁻¹ * (Real.exp ((α - 1) * (renyiDiv (ENNReal.ofReal α) ν μ).toReal) - 1) =
          (renyiDiv (ENNReal.ofReal α) ν μ).toReal *
            (if (α - 1) * (renyiDiv (ENNReal.ofReal α) ν μ).toReal = 0 then 1
             else (Real.exp ((α - 1) * (renyiDiv (ENNReal.ofReal α) ν μ).toReal) - 1) /
               ((α - 1) * (renyiDiv (ENNReal.ofReal α) ν μ).toReal)) := by
      filter_upwards [self_mem_nhdsWithin] with α hα
      have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
      by_cases hd : (renyiDiv (ENNReal.ofReal α) ν μ).toReal = 0
      · simp [hd]
      · have hne : (α - 1) * (renyiDiv (ENNReal.ofReal α) ν μ).toReal ≠ 0 := mul_ne_zero hα1 hd
        rw [ite_eq_right hne]; field_simp [hα1, hd]
    rw [tendsto_congr' hev]
    have hcont : ContinuousAt
        (fun h : ℝ ↦ if h = 0 then (1 : ℝ) else (Real.exp h - 1) / h) 0 := by
      rw [continuousAt_iff_punctured_nhds, ite_eq_left rfl]
      exact hlim_exp_ratio.congr'
        (eventually_nhdsWithin_of_forall fun _ hx ↦ (ite_eq_right hx).symm)
    simpa using hlim_D_real.mul (hcont.tendsto.comp hlim_h)
  have hlim_enn : Tendsto (fun α : ℝ ↦ ENNReal.ofReal
      ((α - 1)⁻¹ * (Real.exp ((α - 1) * (renyiDiv (ENNReal.ofReal α) ν μ).toReal) - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (klDiv ν μ)) := by
    rw [← ENNReal.ofReal_toReal hkl_fin]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hlim_T
  refine hlim_enn.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hα₀] with α ⟨hα1, hαlt⟩
  have hfin : tsallisDiv α ν μ ≠ ∞ :=
    ((tsallisDiv_le_tsallisDiv hα1 hαlt.le ν μ).trans_lt hfin₀.lt_top).ne
  exact (tsallisDiv_eq_exp_renyiDiv hα1 hfin).symm

end TsallisDiv

end Papers.arxiv_2510_26002
