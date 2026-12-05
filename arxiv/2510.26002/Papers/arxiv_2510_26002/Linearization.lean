module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Devraj Duggal, "Weighted
   CKP Inequalities Involving Rényi Divergence Powers", arXiv:2510.26002 (v1),
   https://arxiv.org/abs/2510.26002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2510_26002.HolderDensityGeneral
public import Papers.arxiv_2510_26002.TsallisDivergence

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Linearization of Rényi Divergence Power

Variational functional $R f = \int f g\,d\mu - T_\alpha(\nu \Vert \mu)$ on probability densities,
existence and $\mu$-almost-everywhere uniqueness of the maximizer
$f^*(x) = \beta^{1 - \beta} (g(x) - c)_+^{\beta - 1}$ via Young's inequality, necessity of
$g_+ \in L^\beta(\mu)$, Theorems 4.1 and 4.2 characterizing
$\int g\,d\nu \le T_\alpha(\nu \Vert \mu)$, and the repaired Remark bound in equation `(7.2)`
together with a concrete two-point counterexample to the unscaled printed form.

## Main declarations

* `Papers.arxiv_2510_26002.renyiLinearFunctional`: variational functional $R f$ in `EReal`.
* `Papers.arxiv_2510_26002.tsallisLinearThreshold`: unique threshold solving
  $\int (g - c)_+^{\beta - 1}\,d\mu = \beta^{\beta - 1}$.
* `Papers.arxiv_2510_26002.renyiLinearFunctional_extremizer_eq`,
  `Papers.arxiv_2510_26002.bddAbove_renyiLinearFunctional`,
  `Papers.arxiv_2510_26002.isGreatest_and_unique_renyiLinearFunctional`: value of $R f^*$,
  integrability of $f^* |g|$ (`(4.5)`), upper bound, and $\mu$-a.e. unique maximizer (Lemmas 4.3
  and 5.1).
* `Papers.arxiv_2510_26002.IsTsallisLinearBound`: predicate for
  $\int g\,d\nu \le T_\alpha(\nu \Vert \mu)$ across all $\nu \ll \mu$.
* `Papers.arxiv_2510_26002.memLp_posPart_of_isTsallisLinearBound`: necessity of
  $g_+ \in L^\beta(\mu)$.
* `Papers.arxiv_2510_26002.repaired_remark_eq_7_2`,
  `Papers.arxiv_2510_26002.counterexample_remark_eq_7_2`: repaired moment bound with
  $\mu\{1 + (\alpha - 1) g \ge 0\}^{\alpha - 1}$ scaling and two-point counterexample to `(7.2)`.
* `Papers.arxiv_2510_26002.isTsallisLinearBound_iff`,
  `Papers.arxiv_2510_26002.isTsallisLinearBound_iff_of_memLp`,
  `Papers.arxiv_2510_26002.isTsallisLinearBound_of_exists_threshold`,
  `Papers.arxiv_2510_26002.isTsallisLinearBound_iff_exists`: Theorems 4.1 and 4.2.

## Source correspondence

* `Weighted_CKP_inequalities.tex` (`arXiv:2510.26002v1`),
  Sections 4, 5, and 7 (Theorems 4.1–4.2, Lemmas 4.3 and 5.1, equations `(4.1)`–`(4.5)`, `(5.1)`,
  and `(7.1)`–`(7.5)`).

## Formalization Notes

* In Section 7, Remark equation `(7.2)` of `arXiv:2510.26002v1` applies Corollary 6.2 (`(6.2)`
  / `(6.3)`) with $K = 1$ to $\tilde{g} = 1 + (\alpha - 1) g$ and states
  $\int (1 + (\alpha - 1) g)_+^\beta\,d\mu \le (e\alpha)^\beta$, omitting the probability factor
  $\mu\{1 + (\alpha - 1) g \ge 0\}^{\alpha - 1}$ inherited from Corollary 6.2. Both the repaired
  inequality and a two-point counterexample at $\alpha = 2$ are formalized.
-/

public section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_26002

section RenyiLinearFunctional

variable {E : Type*} [MeasurableSpace E]

/-- Variational functional $R f = \int f g\,d\mu - T_\alpha(f\,\mu \Vert \mu)$ in `EReal`,
defined as `⊥` when $\int f^\alpha\,d\mu = \infty$. -/
noncomputable def renyiLinearFunctional (α : ℝ) (μ : Measure E) (g f : E → ℝ) : EReal :=
  if (∫⁻ x, ENNReal.ofReal (f x ^ α) ∂μ) = ∞ then ⊥
  else erealIntegral (fun x ↦ f x * g x) μ -
    ((tsallisDiv α (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) μ : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `renyiLinearFunctional`. -/
theorem renyiLinearFunctional_def (α : ℝ) (μ : Measure E) (g f : E → ℝ) :
    renyiLinearFunctional α μ g f =
      if (∫⁻ x, ENNReal.ofReal (f x ^ α) ∂μ) = ∞ then ⊥
      else erealIntegral (fun x ↦ f x * g x) μ -
        ((tsallisDiv α (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) μ : ℝ≥0∞) : EReal) := by
  rfl

/-- `renyiLinearFunctional` evaluates to `⊥` whenever $\int f^\alpha\,d\mu = \infty$. -/
theorem renyiLinearFunctional_of_lintegral_eq_top {α : ℝ} {μ : Measure E} {g f : E → ℝ}
    (h : (∫⁻ x, ENNReal.ofReal (f x ^ α) ∂μ) = ∞) :
    renyiLinearFunctional α μ g f = ⊥ := by
  simp only [renyiLinearFunctional_def, h, ↓reduceIte]

/-- Almost-everywhere congruence for `renyiLinearFunctional`. -/
theorem renyiLinearFunctional_congr_ae {α : ℝ} {μ : Measure E} {g f₁ f₂ : E → ℝ}
    (h : f₁ =ᵐ[μ] f₂) :
    renyiLinearFunctional α μ g f₁ = renyiLinearFunctional α μ g f₂ := by
  have h1 : (∫⁻ x, ENNReal.ofReal (f₁ x ^ α) ∂μ) = ∫⁻ x, ENNReal.ofReal (f₂ x ^ α) ∂μ :=
    lintegral_congr_ae (h.mono fun _ hx ↦ congrArg (fun t ↦ ENNReal.ofReal (t ^ α)) hx)
  have h2 : erealIntegral (fun x ↦ f₁ x * g x) μ = erealIntegral (fun x ↦ f₂ x * g x) μ :=
    erealIntegral_congr_ae (h.mono fun _ hx ↦ congrArg (· * g _) hx)
  have h3 : μ.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) =
      μ.withDensity (fun x ↦ ENNReal.ofReal (f₂ x)) :=
    withDensity_congr_ae (h.mono fun _ hx ↦ congrArg ENNReal.ofReal hx)
  rw [renyiLinearFunctional_def, renyiLinearFunctional_def, h1, h2, h3]

private lemma one_le_integral_rpow_of_probDensity {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {f : E → ℝ} (hf : IsProbDensity μ f)
    (hf_lp : MemLp f (ENNReal.ofReal α) μ) :
    1 ≤ ∫ x, f x ^ α ∂μ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hpow := ENNReal.toReal_mono hf_lp.eLpNorm_ne_top (one_le_eLpNorm_of_probDensity hα hf)
  rw [ENNReal.toReal_one] at hpow
  have hrpow := Real.one_le_rpow hpow hα0.le
  rw [eLpNorm_toReal_rpow_eq_integral_abs_rpow hα0 hf_lp] at hrpow
  exact hrpow.trans_eq (integral_congr_ae (hf.ae_nonneg.mono fun _ hfx ↦ by
    dsimp only; rw [abs_of_nonneg hfx]))

private lemma tsallisDiv_withDensity_coe_ereal {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {f : E → ℝ} (hf : IsProbDensity μ f)
    (hf_lp : MemLp f (ENNReal.ofReal α) μ) :
    ((tsallisDiv α (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) μ : ℝ≥0∞) : EReal) =
      (((α - 1)⁻¹ * ((∫ x, f x ^ α ∂μ) - 1) : ℝ) : EReal) := by
  have h1le := one_le_integral_rpow_of_probDensity hα hf hf_lp
  have hnn : 0 ≤ (α - 1)⁻¹ * ((∫ x, f x ^ α ∂μ) - 1) :=
    mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hα).le) (sub_nonneg.mpr h1le)
  rw [tsallisDiv_withDensity_of_memLp hα hf hf_lp, EReal.coe_ennreal_ofReal, max_eq_left hnn]

/-- Explicit `EReal` formula for `renyiLinearFunctional` on a probability density
$f \in L^\alpha(\mu)$. -/
theorem renyiLinearFunctional_of_memLp {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g f : E → ℝ} (hf : IsProbDensity μ f)
    (hf_lp : MemLp f (ENNReal.ofReal α) μ) :
    renyiLinearFunctional α μ g f =
      erealIntegral (fun x ↦ f x * g x) μ -
        (((α - 1)⁻¹ * ((∫ x, f x ^ α ∂μ) - 1) : ℝ) : EReal) := by
  simp only [renyiLinearFunctional_def,
    (memLp_iff_lintegral_rpow_ne_top_of_probDensity hα hf).mp hf_lp, ↓reduceIte,
    tsallisDiv_withDensity_coe_ereal hα hf hf_lp]

/-- Unique threshold $c \in \mathbb{R}$ solving $\int (g - c)_+^{\beta - 1}\,d\mu =
\beta^{\beta - 1}$. -/
noncomputable def tsallisLinearThreshold {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) : ℝ :=
  (existsUnique_posPartMoment_eq hα hg_meas hg_pos
    (Real.rpow_pos_of_pos (renyiConj_pos hα) (renyiConj α - 1))).choose

/-- Specification of `tsallisLinearThreshold`: the shifted moment equals $\beta^{\beta - 1}$. -/
theorem tsallisLinearThreshold_spec {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) :
    posPartMoment α μ g (tsallisLinearThreshold hα hg_meas hg_pos) =
      renyiConj α ^ (renyiConj α - 1) :=
  (existsUnique_posPartMoment_eq hα hg_meas hg_pos
    (Real.rpow_pos_of_pos (renyiConj_pos hα) (renyiConj α - 1))).choose_spec.1

/-- Uniqueness of `tsallisLinearThreshold` among solutions to
$\int (g - c)_+^{\beta - 1}\,d\mu = \beta^{\beta - 1}$. -/
theorem tsallisLinearThreshold_unique {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) {c : ℝ}
    (hc : posPartMoment α μ g c = renyiConj α ^ (renyiConj α - 1)) :
    c = tsallisLinearThreshold hα hg_meas hg_pos :=
  (existsUnique_posPartMoment_eq hα hg_meas hg_pos
    (Real.rpow_pos_of_pos (renyiConj_pos hα) (renyiConj α - 1))).choose_spec.2 c hc

/-- Integrability of $f^* |g|$ for the candidate extremizer
$f^*(x) = \beta^{1 - \beta} (g(x) - c)_+^{\beta - 1}$. -/
theorem integrable_renyiLinear_extremizer_mul_abs {μ : Measure E} [IsFiniteMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) (c : ℝ) :
    Integrable (fun x ↦
      (renyiConj α ^ (1 - renyiConj α) * max (g x - c) 0 ^ (renyiConj α - 1)) * |g x|) μ := by
  simpa only [mul_assoc] using
    (integrable_posPart_sub_rpow_sub_one_mul_abs hα hg_meas hg_pos c).const_mul
      (renyiConj α ^ (1 - renyiConj α))

/-- Evaluation of $R f^*$ on the candidate extremizer
$f^*(x) = \beta^{1 - \beta} (g(x) - c)_+^{\beta - 1}$ whenever
$\int (g - c)_+^{\beta - 1}\,d\mu = \beta^{\beta - 1}$. -/
theorem renyiLinearFunctional_extremizer_eq {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ)
    {c : ℝ} (hc : posPartMoment α μ g c = renyiConj α ^ (renyiConj α - 1)) :
    let f_star : E → ℝ := fun x ↦
      renyiConj α ^ (1 - renyiConj α) * max (g x - c) 0 ^ (renyiConj α - 1)
    renyiLinearFunctional α μ g f_star =
      ((c + renyiConj α - 1 +
        renyiConj α ^ (-renyiConj α) * ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ : ℝ) : EReal) := by
  intro f_star
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  have hβ1 : 0 < renyiConj α - 1 := sub_pos.mpr (one_lt_renyiConj hα)
  have hf_lp : MemLp f_star (ENNReal.ofReal α) μ :=
    (memLp_posPart_sub_rpow_sub_one hα hg_meas hg_pos c).const_mul _
  have hf_int_one : ∫ x, f_star x ∂μ = 1 := by
    dsimp only [f_star]
    rw [integral_const_mul, ← posPartMoment_def, hc, ← Real.rpow_add hβ,
      show (1 - renyiConj α) + (renyiConj α - 1) = 0 by ring, Real.rpow_zero]
  have hf_prob : IsProbDensity μ f_star := isProbDensity_iff.mpr
    ⟨hf_lp.aemeasurable,
      Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (Real.rpow_nonneg hβ.le _) (Real.rpow_nonneg (le_max_right _ _) _),
      (integrable_posPart_sub_rpow_sub_one hα hg_meas hg_pos c).const_mul _, hf_int_one⟩
  have hint_abs := integrable_renyiLinear_extremizer_mul_abs hα hg_meas hg_pos c
  have hint_fg : Integrable (fun x ↦ f_star x * g x) μ := by
    refine hint_abs.mono (hf_prob.aemeasurable.mul hg_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hfx : 0 ≤ f_star x :=
      mul_nonneg (Real.rpow_nonneg hβ.le _) (Real.rpow_nonneg (le_max_right _ _) _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hfx, Real.norm_of_nonneg
      (mul_nonneg hfx (abs_nonneg _))]
  have h_pt_fg : ∀ x : E, f_star x * g x =
      c * f_star x + renyiConj α ^ (1 - renyiConj α) * max (g x - c) 0 ^ renyiConj α := by
    intro x; dsimp only [f_star]
    rcases le_or_gt (g x) c with hgc | hgc
    · rw [max_eq_right (sub_nonpos.mpr hgc), Real.zero_rpow hβ1.ne', Real.zero_rpow hβ.ne']
      ring
    · have hpos : 0 < g x - c := sub_pos.mpr hgc
      rw [max_eq_left hpos.le]
      have hrw : (g x - c) ^ renyiConj α = (g x - c) ^ (renyiConj α - 1) * (g x - c) := by
        conv_lhs => rw [show renyiConj α = (renyiConj α - 1) + 1 by ring]
        rw [Real.rpow_add hpos, Real.rpow_one]
      rw [hrw]; ring
  have hint_yb := integrable_posPart_sub_rpow hα hg_meas hg_pos c
  have h_int_fg : ∫ x, f_star x * g x ∂μ =
      c + renyiConj α ^ (1 - renyiConj α) * ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ := by
    rw [integral_congr_ae (Filter.Eventually.of_forall h_pt_fg),
      integral_add (hf_prob.integrable.const_mul c) (hint_yb.const_mul _),
      integral_const_mul c, integral_const_mul (renyiConj α ^ (1 - renyiConj α)),
      ← posPartMoment_def, hc, ← Real.rpow_add hβ,
      show (1 - renyiConj α) + (renyiConj α - 1) = 0 by ring, Real.rpow_zero, mul_one,
      integral_const_mul]
  have h_pt_fa : ∀ x : E, f_star x ^ α =
      renyiConj α ^ (-renyiConj α) * max (g x - c) 0 ^ renyiConj α := fun x ↦ by
    dsimp only [f_star]
    rw [Real.mul_rpow (Real.rpow_nonneg hβ.le _) (Real.rpow_nonneg (le_max_right _ _) _),
      ← Real.rpow_mul hβ.le, ← Real.rpow_mul (le_max_right _ _),
      show (1 - renyiConj α) * α = -renyiConj α by linarith [mul_renyiConj_sub_one hα],
      show (renyiConj α - 1) * α = renyiConj α by
        rw [mul_comm]; exact mul_renyiConj_sub_one hα]
  have h_int_fa : ∫ x, f_star x ^ α ∂μ =
      renyiConj α ^ (-renyiConj α) * ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ := by
    rw [integral_congr_ae (Filter.Eventually.of_forall h_pt_fa), integral_const_mul]
  have hpow_diff : renyiConj α ^ (1 - renyiConj α) -
      (α - 1)⁻¹ * renyiConj α ^ (-renyiConj α) = renyiConj α ^ (-renyiConj α) := by
    rw [← renyiConj_sub_one hα,
      show renyiConj α ^ (1 - renyiConj α) = renyiConj α * renyiConj α ^ (-renyiConj α) by
        conv_lhs => rw [show 1 - renyiConj α = 1 + (-renyiConj α) by ring]
        rw [Real.rpow_add hβ, Real.rpow_one]]
    ring
  rw [renyiLinearFunctional_of_memLp hα hf_prob hf_lp, erealIntegral_of_integrable hint_fg,
    ← EReal.coe_sub, h_int_fg, h_int_fa]
  congr 1
  calc
    c + renyiConj α ^ (1 - renyiConj α) * ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ -
        (α - 1)⁻¹ * (renyiConj α ^ (-renyiConj α) *
          ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ - 1)
      = c + (α - 1)⁻¹ + (renyiConj α ^ (1 - renyiConj α) -
          (α - 1)⁻¹ * renyiConj α ^ (-renyiConj α)) *
          ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ := by ring
    _ = c + renyiConj α - 1 +
          renyiConj α ^ (-renyiConj α) * ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ := by
        rw [hpow_diff, ← renyiConj_sub_one hα]; ring

private lemma mul_young_rhs_eq {α : ℝ} (hα : 1 < α) {a z : ℝ} (hz : 0 ≤ z) :
    renyiConj α * (α⁻¹ * a ^ α + (renyiConj α)⁻¹ * ((renyiConj α)⁻¹ * z) ^ renyiConj α) =
      (α - 1)⁻¹ * a ^ α + renyiConj α ^ (-renyiConj α) * z ^ renyiConj α := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  rw [Real.mul_rpow (inv_nonneg.mpr hβ.le) hz, mul_add, ← mul_assoc,
    show renyiConj α * ((renyiConj α)⁻¹ * ((renyiConj α)⁻¹ ^ renyiConj α * z ^ renyiConj α)) =
      (renyiConj α)⁻¹ ^ renyiConj α * z ^ renyiConj α by field_simp [hβ.ne'],
    Real.inv_rpow hβ.le, ← Real.rpow_neg hβ.le,
    show renyiConj α * α⁻¹ = (α - 1)⁻¹ by
      rw [renyiConj_def]; field_simp [hα0.ne', (sub_pos.mpr hα).ne']]

private lemma young_tsallis_le {α : ℝ} (hα : 1 < α) {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) :
    a * z ≤ (α - 1)⁻¹ * a ^ α + renyiConj α ^ (-renyiConj α) * z ^ renyiConj α := by
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  have hyoung := Real.young_inequality_of_nonneg ha
    (mul_nonneg (inv_nonneg.mpr hβ.le) hz) (holderConjugate_renyiConj hα)
  simp only [div_eq_inv_mul] at hyoung
  have hmul := mul_le_mul_of_nonneg_left hyoung hβ.le
  rw [show renyiConj α * (a * ((renyiConj α)⁻¹ * z)) = a * z by field_simp [hβ.ne'],
    mul_young_rhs_eq hα hz] at hmul
  exact hmul

private lemma young_tsallis_eq_iff {α : ℝ} (hα : 1 < α) {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) :
    a * z = (α - 1)⁻¹ * a ^ α + renyiConj α ^ (-renyiConj α) * z ^ renyiConj α ↔
      a = renyiConj α ^ (1 - renyiConj α) * z ^ (renyiConj α - 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  let y := (renyiConj α)⁻¹ * z
  have hy : 0 ≤ y := mul_nonneg (inv_nonneg.mpr hβ.le) hz
  have heq : a * z = (α - 1)⁻¹ * a ^ α + renyiConj α ^ (-renyiConj α) * z ^ renyiConj α ↔
      a * y = α⁻¹ * a ^ α + (renyiConj α)⁻¹ * y ^ renyiConj α := by
    rw [← show renyiConj α * (a * y) = a * z by dsimp only [y]; field_simp [hβ.ne'],
      ← mul_young_rhs_eq hα hz]
    exact ⟨fun h ↦ mul_left_cancel₀ hβ.ne' h, fun h ↦ congrArg (renyiConj α * ·) h⟩
  rw [heq]
  have hy_eq := Real.young_inequality_eq_iff_of_nonneg ha hy (holderConjugate_renyiConj hα)
  simp only [div_eq_inv_mul] at hy_eq
  rw [hy_eq]
  have hrw_y : y ^ (renyiConj α - 1) =
      renyiConj α ^ (1 - renyiConj α) * z ^ (renyiConj α - 1) := by
    dsimp only [y]
    rw [Real.mul_rpow (inv_nonneg.mpr hβ.le) hz, Real.inv_rpow hβ.le, ← Real.rpow_neg hβ.le,
      neg_sub]
  refine ⟨fun hpow ↦ ?_, fun h ↦ ?_⟩
  · rw [show a = (a ^ α) ^ α⁻¹ by
        rw [← Real.rpow_mul ha, mul_inv_cancel₀ hα0.ne', Real.rpow_one],
      hpow, ← Real.rpow_mul hy, ← div_eq_mul_inv,
      show renyiConj α / α = renyiConj α - 1 from
        (div_eq_iff hα0.ne').mpr (by rw [mul_comm]; exact (mul_renyiConj_sub_one hα).symm),
      hrw_y]
  · rw [h, ← hrw_y, ← Real.rpow_mul hy, mul_comm, mul_renyiConj_sub_one hα]

/-- **Upper bound on $R f$ for every shift $c_1 \in \mathbb{R}$**: if $g_+ \in L^\beta(\mu)$,
then for every probability density $f$ and every $c_1 \in \mathbb{R}$,
$R f \le c_1 + \beta - 1 + \beta^{-\beta} \int (g - c_1)_+^\beta\,d\mu$. -/
theorem bddAbove_renyiLinearFunctional {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ)
    (c₁ : ℝ) {f : E → ℝ} (hf : IsProbDensity μ f) :
    renyiLinearFunctional α μ g f ≤
      ((c₁ + renyiConj α - 1 +
        renyiConj α ^ (-renyiConj α) * ∫ x, max (g x - c₁) 0 ^ renyiConj α ∂μ : ℝ) : EReal) := by
  by_cases htop : (∫⁻ x, ENNReal.ofReal (f x ^ α) ∂μ) = ∞
  · rw [renyiLinearFunctional_of_lintegral_eq_top htop]; exact bot_le
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hf_lp := (memLp_iff_lintegral_rpow_ne_top_of_probDensity hα hf).mpr htop
  have hfa_int := integrable_rpow_of_ae_nonneg_memLp hα0 hf.ae_nonneg hf_lp
  have hyb_int := integrable_posPart_sub_rpow hα hg_meas hg_pos c₁
  let rhs : E → ℝ := fun x ↦ (c₁ * f x + (α - 1)⁻¹ * f x ^ α) +
    renyiConj α ^ (-renyiConj α) * max (g x - c₁) 0 ^ renyiConj α
  have hrhs_int : Integrable rhs μ :=
    ((hf.integrable.const_mul c₁).add (hfa_int.const_mul _)).add (hyb_int.const_mul _)
  have hfg_le_rhs : (fun x ↦ f x * g x) ≤ᵐ[μ] rhs := hf.ae_nonneg.mono fun x hfx ↦ by
    dsimp only [rhs]
    have hgx : g x ≤ c₁ + max (g x - c₁) 0 := by linarith [le_max_left (g x - c₁) 0]
    linarith [mul_le_mul_of_nonneg_left hgx hfx,
      young_tsallis_le hα hfx (le_max_right (g x - c₁) 0)]
  have hint_fg_le : erealIntegral (fun x ↦ f x * g x) μ ≤ ((∫ x, rhs x ∂μ : ℝ) : EReal) :=
    (erealIntegral_mono_ae hfg_le_rhs).trans_eq (erealIntegral_of_integrable hrhs_int)
  have hrhs_val : ∫ x, rhs x ∂μ = c₁ + (α - 1)⁻¹ * ∫ x, f x ^ α ∂μ +
      renyiConj α ^ (-renyiConj α) * ∫ x, max (g x - c₁) 0 ^ renyiConj α ∂μ := by
    have h1 := integral_add ((hf.integrable.const_mul c₁).add (hfa_int.const_mul (α - 1)⁻¹))
      (hyb_int.const_mul (renyiConj α ^ (-renyiConj α)))
    have h2 := integral_add (hf.integrable.const_mul c₁) (hfa_int.const_mul (α - 1)⁻¹)
    dsimp only [rhs, Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2, integral_const_mul, integral_const_mul, integral_const_mul,
      hf.integral_eq_one, mul_one]
  rw [renyiLinearFunctional_of_memLp hα hf hf_lp]
  refine (EReal.sub_le_sub hint_fg_le le_rfl).trans_eq ?_
  rw [← EReal.coe_sub, hrhs_val]
  congr 1; rw [← renyiConj_sub_one hα]; ring

/-- Existence, integrability, and $\mu$-a.e. uniqueness of the maximizer of $R$: for
$c \in \mathbb{R}$ solving $\int (g - c)_+^{\beta - 1}\,d\mu = \beta^{\beta - 1}$,
$f^*(x) = \beta^{1 - \beta} (g(x) - c)_+^{\beta - 1}$ is a probability density in $L^\alpha(\mu)$
with $f^* |g| \in L^1(\mu)$ and is the $\mu$-a.e. unique maximizer of $R$. -/
theorem isGreatest_and_unique_renyiLinearFunctional {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ)
    {c : ℝ} (hc : posPartMoment α μ g c = renyiConj α ^ (renyiConj α - 1)) :
    let f_star : E → ℝ := fun x ↦
      renyiConj α ^ (1 - renyiConj α) * max (g x - c) 0 ^ (renyiConj α - 1)
    (IsProbDensity μ f_star ∧ MemLp f_star (ENNReal.ofReal α) μ ∧
        Integrable (fun x ↦ f_star x * |g x|) μ) ∧
      ∀ f : E → ℝ, IsProbDensity μ f →
        renyiLinearFunctional α μ g f ≤ renyiLinearFunctional α μ g f_star ∧
          (renyiLinearFunctional α μ g f = renyiLinearFunctional α μ g f_star ↔
            f =ᵐ[μ] f_star) := by
  intro f_star
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  have hf_star_lp : MemLp f_star (ENNReal.ofReal α) μ :=
    (memLp_posPart_sub_rpow_sub_one hα hg_meas hg_pos c).const_mul _
  have hf_star_prob : IsProbDensity μ f_star := isProbDensity_iff.mpr
    ⟨hf_star_lp.aemeasurable,
      Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (Real.rpow_nonneg hβ.le _) (Real.rpow_nonneg (le_max_right _ _) _),
      (integrable_posPart_sub_rpow_sub_one hα hg_meas hg_pos c).const_mul _, by
        dsimp only [f_star]
        rw [integral_const_mul, ← posPartMoment_def, hc, ← Real.rpow_add hβ,
          show (1 - renyiConj α) + (renyiConj α - 1) = 0 by ring, Real.rpow_zero]⟩
  have hstar_val := renyiLinearFunctional_extremizer_eq hα hg_meas hg_pos hc
  refine ⟨⟨hf_star_prob, hf_star_lp, integrable_renyiLinear_extremizer_mul_abs hα hg_meas hg_pos c⟩,
    fun f hf ↦ ?_⟩
  refine ⟨(bddAbove_renyiLinearFunctional hα hg_meas hg_pos c hf).trans_eq hstar_val.symm, ?_⟩
  refine ⟨fun heq ↦ ?_, fun hae ↦ renyiLinearFunctional_congr_ae hae⟩
  have hne_bot : renyiLinearFunctional α μ g f ≠ ⊥ := by
    rw [heq, hstar_val]; exact EReal.coe_ne_bot _
  have hntop : (∫⁻ x, ENNReal.ofReal (f x ^ α) ∂μ) ≠ ∞ := fun htop ↦
    hne_bot (renyiLinearFunctional_of_lintegral_eq_top htop)
  have hf_lp := (memLp_iff_lintegral_rpow_ne_top_of_probDensity hα hf).mpr hntop
  rw [renyiLinearFunctional_of_memLp hα hf hf_lp] at heq
  have hint_ne_bot : erealIntegral (fun x ↦ f x * g x) μ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, EReal.bot_sub (((α - 1)⁻¹ * ((∫ x, f x ^ α ∂μ) - 1) : ℝ) : EReal), hstar_val]
      at heq
    exact EReal.bot_ne_coe _ heq
  have hint_fg := integrable_mul_of_memLp_posPart_of_erealIntegral_ne_bot hα hg_meas hg_pos hf
    hf_lp hint_ne_bot
  have hfa_int := integrable_rpow_of_ae_nonneg_memLp hα0 hf.ae_nonneg hf_lp
  have hyb_int := integrable_posPart_sub_rpow hα hg_meas hg_pos c
  let lhs : E → ℝ := fun x ↦ f x * g x - (α - 1)⁻¹ * (f x ^ α - 1)
  let rhs : E → ℝ := fun x ↦ (c * f x + (renyiConj α - 1)) +
    renyiConj α ^ (-renyiConj α) * max (g x - c) 0 ^ renyiConj α
  have hint_lhs : Integrable lhs μ :=
    hint_fg.sub ((hfa_int.sub (integrable_const 1)).const_mul _)
  have hint_rhs : Integrable rhs μ :=
    ((hf.integrable.const_mul c).add (integrable_const _)).add (hyb_int.const_mul _)
  have h_pt_le : lhs ≤ᵐ[μ] rhs := hf.ae_nonneg.mono fun x hfx ↦ by
    dsimp only [lhs, rhs]
    have hgx : g x ≤ c + max (g x - c) 0 := by linarith [le_max_left (g x - c) 0]
    have hyoung := young_tsallis_le hα hfx (le_max_right (g x - c) 0)
    have hsub1 : (α - 1)⁻¹ = renyiConj α - 1 := (renyiConj_sub_one hα).symm
    linarith [mul_le_mul_of_nonneg_left hgx hfx]
  have hint_eq : ∫ x, lhs x ∂μ = ∫ x, rhs x ∂μ := by
    have hl1 := integral_sub hint_fg ((hfa_int.sub (integrable_const 1)).const_mul (α - 1)⁻¹)
    have hl2 := integral_sub hfa_int (integrable_const (1 : ℝ))
    dsimp only [Pi.sub_apply] at hl1 hl2
    have hl : ∫ x, lhs x ∂μ = (∫ x, f x * g x ∂μ) - (α - 1)⁻¹ * ((∫ x, f x ^ α ∂μ) - 1) := by
      dsimp only [lhs]; rw [hl1, integral_const_mul, hl2, integral_const, probReal_univ,
        smul_eq_mul, mul_one]
    have hr1 := integral_add ((hf.integrable.const_mul c).add (integrable_const (renyiConj α - 1)))
      (hyb_int.const_mul (renyiConj α ^ (-renyiConj α)))
    have hr2 := integral_add (hf.integrable.const_mul c) (integrable_const (renyiConj α - 1))
    dsimp only [Pi.add_apply] at hr1 hr2
    have hr : ∫ x, rhs x ∂μ = c + renyiConj α - 1 +
        renyiConj α ^ (-renyiConj α) * ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ := by
      dsimp only [rhs]
      rw [hr1, hr2, integral_const_mul, integral_const_mul, hf.integral_eq_one, mul_one,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    rw [erealIntegral_of_integrable hint_fg, ← EReal.coe_sub, hstar_val, EReal.coe_eq_coe_iff]
      at heq
    rw [hl, hr, heq]
  have hae_eq := (integral_eq_iff_of_ae_le hint_lhs hint_rhs h_pt_le).mp hint_eq
  filter_upwards [hae_eq, hf.ae_nonneg] with x hx hfx
  dsimp only [lhs, rhs, f_star] at hx ⊢
  refine (young_tsallis_eq_iff hα hfx (le_max_right _ _)).mp (le_antisymm ?_ ?_)
  · exact young_tsallis_le hα hfx (le_max_right _ _)
  · have hgx : g x ≤ c + max (g x - c) 0 := by linarith [le_max_left (g x - c) 0]
    have hsub1 : (α - 1)⁻¹ = renyiConj α - 1 := (renyiConj_sub_one hα).symm
    linarith [mul_le_mul_of_nonneg_left hgx hfx]

end RenyiLinearFunctional

/-! ### Linearization predicate and necessity of $g_+ \in L^\beta(\mu)$ -/

section TsallisLinearBound

variable {E : Type*} [MeasurableSpace E]

/-- Admissibility of $g$ in the linearized Rényi divergence power bound
$\int g\,d\nu \le T_\alpha(\nu \Vert \mu)$ across all probability measures $\nu \ll \mu$ for
which `HasERealIntegral g ν` holds. -/
def IsTsallisLinearBound (α : ℝ) (μ : Measure E) (g : E → ℝ) : Prop :=
  ∀ ν : Measure E, IsProbabilityMeasure ν → ν ≪ μ → HasERealIntegral g ν →
    erealIntegral g ν ≤ ((tsallisDiv α ν μ : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `IsTsallisLinearBound`. -/
theorem isTsallisLinearBound_def (α : ℝ) (μ : Measure E) (g : E → ℝ) :
    IsTsallisLinearBound α μ g ↔
      ∀ ν : Measure E, IsProbabilityMeasure ν → ν ≪ μ → HasERealIntegral g ν →
        erealIntegral g ν ≤ ((tsallisDiv α ν μ : ℝ≥0∞) : EReal) := by
  rfl

/-- Simplification characterization of `IsTsallisLinearBound`. -/
@[simp, grind =]
theorem isTsallisLinearBound_iff_forall {α : ℝ} {μ : Measure E} {g : E → ℝ} :
    IsTsallisLinearBound α μ g ↔
      ∀ ν : Measure E, IsProbabilityMeasure ν → ν ≪ μ → HasERealIntegral g ν →
        erealIntegral g ν ≤ ((tsallisDiv α ν μ : ℝ≥0∞) : EReal) := by
  rfl

/-- Specializing `IsTsallisLinearBound` to $\nu = \mu$ gives $\int g\,d\mu \le 0$. -/
theorem IsTsallisLinearBound.erealIntegral_nonpos {α : ℝ} {μ : Measure E}
    [IsProbabilityMeasure μ] {g : E → ℝ} (h : IsTsallisLinearBound α μ g) (hα : 0 ≤ α)
    (hg : HasERealIntegral g μ) :
    erealIntegral g μ ≤ 0 := by
  have hle := h μ inferInstance Measure.AbsolutelyContinuous.rfl hg
  rwa [tsallisDiv_self α μ hα, EReal.coe_ennreal_zero] at hle

private lemma ereal_sub_coe_nonpos_iff (a : EReal) (r : ℝ) :
    a - (r : EReal) ≤ 0 ↔ a ≤ (r : EReal) := by
  induction a using EReal.rec with
  | bot => simp
  | coe x => rw [← EReal.coe_sub, EReal.coe_nonpos, EReal.coe_le_coe_iff, sub_nonpos]
  | top => simp

private lemma isTsallisLinearBound_iff_renyiLinearFunctional_nonpos {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) :
    IsTsallisLinearBound α μ g ↔
      ∀ f : E → ℝ, IsProbDensity μ f → renyiLinearFunctional α μ g f ≤ 0 := by
  refine ⟨fun h f hf ↦ ?_, fun h ν hprob hνμ _ ↦ ?_⟩
  · by_cases htop : (∫⁻ x, ENNReal.ofReal (f x ^ α) ∂μ) = ∞
    · rw [renyiLinearFunctional_of_lintegral_eq_top htop]; exact bot_le
    have hf_lp := (memLp_iff_lintegral_rpow_ne_top_of_probDensity hα hf).mpr htop
    have h_int := (hasERealIntegral_withDensity_iff hf hg_meas).mpr
      (hasERealIntegral_mul_of_memLp_posPart hα hg_meas hg_pos hf hf_lp)
    have hle := h (μ.withDensity fun x ↦ ENNReal.ofReal (f x))
      hf.isProbabilityMeasure_withDensity (withDensity_absolutelyContinuous _ _) h_int
    rw [erealIntegral_withDensity hf hg_meas, tsallisDiv_withDensity_coe_ereal hα hf hf_lp] at hle
    rw [renyiLinearFunctional_of_memLp hα hf hf_lp, ereal_sub_coe_nonpos_iff]
    exact hle
  · by_cases hfin : tsallisDiv α ν μ = ∞
    · rw [hfin, EReal.coe_ennreal_top]; exact le_top
    let f : E → ℝ := fun x ↦ (ν.rnDeriv μ x).toReal
    have hf : IsProbDensity μ f := isProbDensity_toReal_rnDeriv_of_ac hνμ
    have hf_lp := memLp_toReal_rnDeriv_of_tsallisDiv_ne_top hα hfin
    have h_wd : μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) = ν :=
      withDensity_toReal_rnDeriv_eq hνμ
    have hle := h f hf
    rw [renyiLinearFunctional_of_memLp hα hf hf_lp, ereal_sub_coe_nonpos_iff,
      ← tsallisDiv_withDensity_coe_ereal hα hf hf_lp, h_wd,
      ← erealIntegral_withDensity hf hg_meas, h_wd] at hle
    exact hle

end TsallisLinearBound

section NecessityAndRemark

variable {E : Type*} [MeasurableSpace E]

/-- Rewriting `IsTsallisLinearBound α μ g` as a Hölder-density inequality with constant `1` for
$\tilde{g} = 1 + (\alpha - 1) g$. -/
theorem isHolderDensityConst_one_add_mul_of_isTsallisLinearBound {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (h : IsTsallisLinearBound α μ g) :
    IsHolderDensityConst α μ (fun x ↦ 1 + (α - 1) * g x) 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rw [isHolderDensityConst_def]
  intro f hf hfg_tilde
  by_cases htop : (∫⁻ x, ENNReal.ofReal (f x ^ α) ∂μ) = ∞
  · rw [htop, EReal.coe_ennreal_top, EReal.coe_one, EReal.one_mul]; exact le_top
  have hf_lp := (memLp_iff_lintegral_rpow_ne_top_of_probDensity hα hf).mpr htop
  let ν : Measure E := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hprob_ν : IsProbabilityMeasure ν := hf.isProbabilityMeasure_withDensity
  have hgt_meas : AEMeasurable (fun x ↦ 1 + (α - 1) * g x) μ :=
    (hg_meas.const_mul (α - 1)).const_add 1
  have h_eq_fn : (fun x ↦ 1 + (α - 1) * g x) = fun x ↦ (α - 1) * g x + 1 :=
    funext fun x ↦ add_comm _ _
  have h_ν : HasERealIntegral g ν := by
    have h1 : HasERealIntegral (fun x ↦ 1 + (α - 1) * g x) ν :=
      (hasERealIntegral_withDensity_iff hf hgt_meas).mpr hfg_tilde
    rw [h_eq_fn] at h1
    exact (hasERealIntegral_affine_iff hα1.ne' 1).mp h1
  have hle := h ν hprob_ν (withDensity_absolutelyContinuous _ _) h_ν
  have hlhs : erealIntegral (fun x ↦ f x * (1 + (α - 1) * g x)) μ =
      ((α - 1 : ℝ) : EReal) * erealIntegral g ν + ((1 : ℝ) : EReal) := by
    rw [← erealIntegral_withDensity hf hgt_meas, h_eq_fn, erealIntegral_affine h_ν (α - 1) 1]
  have hmul := add_le_add_left
    (mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr hα1.le)) ((1 : ℝ) : EReal)
  rw [← hlhs] at hmul
  have hrhs_eq : ((α - 1 : ℝ) : EReal) * ((tsallisDiv α ν μ : ℝ≥0∞) : EReal) +
      ((1 : ℝ) : EReal) =
      ((1 : ℝ) : EReal) * ((∫⁻ x, ENNReal.ofReal (f x ^ α) ∂μ : ℝ≥0∞) : EReal) := by
    rw [tsallisDiv_withDensity_coe_ereal hα hf hf_lp, ← EReal.coe_mul, ← EReal.coe_add,
      show (α - 1) * ((α - 1)⁻¹ * ((∫ x, f x ^ α ∂μ) - 1)) + 1 = ∫ x, f x ^ α ∂μ by
        field_simp [hα1.ne']; ring]
    have hfa_int := integrable_rpow_of_ae_nonneg_memLp hα0 hf.ae_nonneg hf_lp
    have hfa_nn : ∀ᵐ x ∂μ, 0 ≤ f x ^ α := hf.ae_nonneg.mono fun _ hfx ↦ Real.rpow_nonneg hfx _
    rw [← ofReal_integral_eq_lintegral_ofReal hfa_int hfa_nn, EReal.coe_ennreal_ofReal,
      max_eq_left (integral_nonneg_of_ae hfa_nn), EReal.coe_one, EReal.one_mul]
  exact hmul.trans_eq hrhs_eq

/-- Necessity of $g_+ \in L^\beta(\mu)$: any function satisfying `IsTsallisLinearBound α μ g`
with $1 < \alpha$ satisfies $g_+ \in L^\beta(\mu)$. -/
theorem memLp_posPart_of_isTsallisLinearBound {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (h : IsTsallisLinearBound α μ g) :
    MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hg_tilde_meas : AEMeasurable (fun x ↦ 1 + (α - 1) * g x) μ :=
    (hg_meas.const_mul (α - 1)).const_add 1
  have h1 := isHolderDensityConst_one_add_mul_of_isTsallisLinearBound hα hg_meas h
  have htilde_lp :
      MemLp (fun x ↦ max (1 + (α - 1) * g x) 0) (ENNReal.ofReal (renyiConj α)) μ :=
    (exists_nonneg_isHolderDensityConst_iff_memLp_posPart hα hg_tilde_meas).mp ⟨1, zero_le_one, h1⟩
  refine (htilde_lp.const_mul (α - 1)⁻¹).mono
    (hg_meas.max aemeasurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnn1 : 0 ≤ max (g x) 0 := le_max_right _ _
  have hnn2 : 0 ≤ (α - 1)⁻¹ * max (1 + (α - 1) * g x) 0 :=
    mul_nonneg (inv_nonneg.mpr hα1.le) (le_max_right _ _)
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
  rcases le_or_gt (g x) 0 with hgx | hgx
  · rwa [max_eq_right hgx]
  · rw [max_eq_left hgx.le]
    have hmul : (α - 1) * g x ≤ max (1 + (α - 1) * g x) 0 :=
      (by linarith : (α - 1) * g x ≤ 1 + (α - 1) * g x).trans (le_max_left _ _)
    have hle := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hα1.le)
    rwa [inv_mul_cancel_left₀ hα1.ne'] at hle

/-- Scaled positive-part moment bound under `IsTsallisLinearBound α μ g`: applying
`sInf_isHolderDensityConst_bounds_posPart` to $\tilde{g} = 1 + (\alpha - 1) g$ with $K = 1$ yields
$\mu\{1 + (\alpha - 1) g \ge 0\}^{\alpha - 1} \int (1 + (\alpha - 1) g)_+^\beta\,d\mu \le
(e \alpha)^\beta$. -/
theorem repaired_remark_eq_7_2 {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (h : IsTsallisLinearBound α μ g) :
    (μ.real {x | 0 ≤ 1 + (α - 1) * g x}) ^ (α - 1) *
        ∫ x, max (1 + (α - 1) * g x) 0 ^ renyiConj α ∂μ ≤
      (Real.exp 1 * α) ^ renyiConj α := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  let g_tilde : E → ℝ := fun x ↦ 1 + (α - 1) * g x
  let A : Set E := {x | 0 ≤ g_tilde x}
  by_cases hA : μ A = 0
  · have hm0 : μ.real A = 0 := by rw [measureReal_def, hA, ENNReal.toReal_zero]
    rw [hm0, Real.zero_rpow hα1.ne', zero_mul]
    exact Real.rpow_nonneg (mul_nonneg (Real.exp_pos 1).le hα0.le) _
  · have hA_null : NullMeasurableSet A μ :=
      nullMeasurableSet_le aemeasurable_const ((hg_meas.const_mul (α - 1)).const_add 1)
    have hm_pos : 0 < μ.real A := ENNReal.toReal_pos hA (measure_ne_top μ A)
    have hgt_meas : AEMeasurable g_tilde μ := (hg_meas.const_mul (α - 1)).const_add 1
    have h1 := isHolderDensityConst_one_add_mul_of_isTsallisLinearBound hα hg_meas h
    have hgt_lp : MemLp (fun x ↦ max (g_tilde x) 0) (ENNReal.ofReal (renyiConj α)) μ :=
      (exists_nonneg_isHolderDensityConst_iff_memLp_posPart hα hgt_meas).mp ⟨1, zero_le_one, h1⟩
    obtain ⟨_, hbdd, hlow, _, _⟩ :=
      sInf_isHolderDensityConst_bounds_posPart hα hgt_meas hA hgt_lp
    have hineq := hlow.trans (csInf_le hbdd h1)
    have hexp_pos : 0 < Real.exp 1 * α := mul_pos (Real.exp_pos 1) hα0
    have hmul := mul_le_mul_of_nonneg_left hineq hexp_pos.le
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hexp_pos.ne', one_mul, mul_one] at hmul
    have h_int_eq : ∫ x in A, g_tilde x ^ renyiConj α ∂μ =
        ∫ x, max (g_tilde x) 0 ^ renyiConj α ∂μ := by
      rw [← integral_indicator₀ hA_null]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
      by_cases hx : x ∈ A
      · have hx0 : 0 ≤ g_tilde x := hx; rw [Set.indicator_of_mem hx, max_eq_left hx0]
      · rw [Set.indicator_of_notMem hx, max_eq_right (not_le.mp hx).le, Real.zero_rpow hβ.ne']
    have h_int_nn : 0 ≤ ∫ x, max (g_tilde x) 0 ^ renyiConj α ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _
    rw [h_int_eq] at hmul
    have hrpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hm_pos.le _)
      (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hm_pos.le) h_int_nn) _)) hmul hβ.le
    rw [Real.mul_rpow (Real.rpow_nonneg hm_pos.le _)
        (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hm_pos.le) h_int_nn) _),
      ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr hm_pos.le) h_int_nn),
      inv_mul_cancel₀ hβ.ne', Real.rpow_one,
      show (α - 1) * renyiConj α = α by
        rw [renyiConj_def]; exact mul_div_cancel₀ α hα1.ne',
      ← mul_assoc,
      show (μ.real A) ^ α * (μ.real A)⁻¹ = (μ.real A) ^ (α - 1) by
        conv_lhs => rw [show α = (α - 1) + 1 by ring]
        rw [Real.rpow_add hm_pos, Real.rpow_one, mul_assoc, mul_inv_cancel₀ hm_pos.ne',
          mul_one]] at hrpow
    exact hrpow

end NecessityAndRemark

/-! ### Variational threshold characterizations -/

section Theorems41And42

variable {E : Type*} [MeasurableSpace E]

/-- Fixed-threshold characterization of `IsTsallisLinearBound`: when $g_+ \in L^\beta(\mu)$ and $c$
solves $\int (g - c)_+^{\beta - 1}\,d\mu = \beta^{\beta - 1}$, `IsTsallisLinearBound α μ g` holds
iff $\int (g - c)_+^\beta\,d\mu \le -\beta^\beta (c + \beta - 1)$. -/
theorem isTsallisLinearBound_iff_of_posPartMoment_eq {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ)
    {c : ℝ} (hc : posPartMoment α μ g c = renyiConj α ^ (renyiConj α - 1)) :
    IsTsallisLinearBound α μ g ↔
      ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ ≤
        -(renyiConj α ^ renyiConj α * (c + renyiConj α - 1)) := by
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  have hβ_pow : 0 < renyiConj α ^ renyiConj α := Real.rpow_pos_of_pos hβ _
  let f_star : E → ℝ := fun x ↦
    renyiConj α ^ (1 - renyiConj α) * max (g x - c) 0 ^ (renyiConj α - 1)
  obtain ⟨⟨hf_prob, _, _⟩, hmax⟩ :=
    isGreatest_and_unique_renyiLinearFunctional hα hg_meas hg_pos hc
  have hstar_val := renyiLinearFunctional_extremizer_eq hα hg_meas hg_pos hc
  rw [isTsallisLinearBound_iff_renyiLinearFunctional_nonpos hα hg_meas hg_pos]
  have h_le_iff : renyiLinearFunctional α μ g f_star ≤ 0 ↔
      ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ ≤
        -(renyiConj α ^ renyiConj α * (c + renyiConj α - 1)) := by
    rw [hstar_val, EReal.coe_nonpos]
    constructor
    · intro hle
      have hmul := mul_le_mul_of_nonneg_left hle hβ_pow.le
      rw [mul_zero, mul_add, ← mul_assoc,
        show renyiConj α ^ renyiConj α * renyiConj α ^ (-renyiConj α) = 1 by
          rw [← Real.rpow_add hβ, add_neg_cancel, Real.rpow_zero],
        one_mul] at hmul
      linarith
    · intro hle
      have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hβ.le (-renyiConj α))
      rw [mul_neg, ← mul_assoc,
        show renyiConj α ^ (-renyiConj α) * renyiConj α ^ renyiConj α = 1 by
          rw [← Real.rpow_add hβ, neg_add_cancel, Real.rpow_zero],
        one_mul] at hmul
      linarith
  rw [← h_le_iff]
  exact ⟨fun h ↦ h f_star hf_prob, fun h f hf ↦ (hmax f hf).1.trans h⟩

/-- Canonical-threshold characterization of `IsTsallisLinearBound`: when $g_+ \in L^\beta(\mu)$,
`IsTsallisLinearBound α μ g` holds iff
$\int (g - c)_+^\beta\,d\mu \le -\beta^\beta (c + \beta - 1)$ at `c = tsallisLinearThreshold`. -/
theorem isTsallisLinearBound_iff_of_memLp {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) :
    let c := tsallisLinearThreshold hα hg_meas hg_pos
    IsTsallisLinearBound α μ g ↔
      ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ ≤
        -(renyiConj α ^ renyiConj α * (c + renyiConj α - 1)) :=
  isTsallisLinearBound_iff_of_posPartMoment_eq hα hg_meas hg_pos
    (tsallisLinearThreshold_spec hα hg_meas hg_pos)

/-- Complete characterization of `IsTsallisLinearBound` via the unique threshold solving
$\int (g - c)_+^{\beta - 1}\,d\mu = \beta^{\beta - 1}$: `IsTsallisLinearBound α μ g` holds iff
$g_+ \in L^\beta(\mu)$ and $\int (g - c)_+^\beta\,d\mu \le -\beta^\beta (c + \beta - 1)$ at that
threshold. -/
theorem isTsallisLinearBound_iff {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ) :
    IsTsallisLinearBound α μ g ↔
      MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ ∧
        ∃ c : ℝ, posPartMoment α μ g c = renyiConj α ^ (renyiConj α - 1) ∧
          ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ ≤
            -(renyiConj α ^ renyiConj α * (c + renyiConj α - 1)) := by
  refine ⟨fun h ↦ ?_, fun ⟨hg_pos, c, hc, hbound⟩ ↦ ?_⟩
  · have hg_pos := memLp_posPart_of_isTsallisLinearBound hα hg_meas h
    exact ⟨hg_pos, tsallisLinearThreshold hα hg_meas hg_pos,
      tsallisLinearThreshold_spec hα hg_meas hg_pos,
      (isTsallisLinearBound_iff_of_memLp hα hg_meas hg_pos).mp h⟩
  · exact (isTsallisLinearBound_iff_of_posPartMoment_eq hα hg_meas hg_pos hc).mpr hbound

/-- Sufficiency of an arbitrary threshold $c_1 \in \mathbb{R}$: if $g_+ \in L^\beta(\mu)$ and
$\int (g - c_1)_+^\beta\,d\mu \le -\beta^\beta (c_1 + \beta - 1)$, then
`IsTsallisLinearBound α μ g` holds. -/
theorem isTsallisLinearBound_of_exists_threshold {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) {c₁ : ℝ}
    (hc₁ : ∫ x, max (g x - c₁) 0 ^ renyiConj α ∂μ ≤
      -(renyiConj α ^ renyiConj α * (c₁ + renyiConj α - 1))) :
    IsTsallisLinearBound α μ g := by
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  rw [isTsallisLinearBound_iff_renyiLinearFunctional_nonpos hα hg_meas hg_pos]
  intro f hf
  refine (bddAbove_renyiLinearFunctional hα hg_meas hg_pos c₁ hf).trans ?_
  rw [EReal.coe_nonpos]
  have hmul := mul_le_mul_of_nonneg_left hc₁ (Real.rpow_nonneg hβ.le (-renyiConj α))
  rw [mul_neg, ← mul_assoc,
    show renyiConj α ^ (-renyiConj α) * renyiConj α ^ renyiConj α = 1 by
      rw [← Real.rpow_add hβ, neg_add_cancel, Real.rpow_zero],
    one_mul] at hmul
  linarith

/-- Existential threshold characterization of `IsTsallisLinearBound`: `IsTsallisLinearBound α μ g`
holds iff $g_+ \in L^\beta(\mu)$ and
$\int (g - c)_+^\beta\,d\mu \le -\beta^\beta (c + \beta - 1)$ holds for at least one
$c \in \mathbb{R}$. -/
theorem isTsallisLinearBound_iff_exists {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ) :
    IsTsallisLinearBound α μ g ↔
      MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ ∧
        ∃ c : ℝ, ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ ≤
          -(renyiConj α ^ renyiConj α * (c + renyiConj α - 1)) := by
  refine ⟨fun h ↦ ?_, fun ⟨hg_pos, c, hc⟩ ↦
    isTsallisLinearBound_of_exists_threshold hα hg_meas hg_pos hc⟩
  obtain ⟨hg_pos, c, _, hbound⟩ := (isTsallisLinearBound_iff hα hg_meas).mp h
  exact ⟨hg_pos, c, hbound⟩

end Theorems41And42

/-! ### Counterexample to the unscaled positive-part moment bound -/

section RemarkCounterexample

/-- Concrete counterexample on `Bool` with
$\mu = \frac{1}{100}\delta_{\mathrm{true}} + \frac{99}{100}\delta_{\mathrm{false}}$, $\alpha = 2$,
and $g(\mathrm{true}) = 99$, $g(\mathrm{false}) = -10000$, showing that `IsTsallisLinearBound 2 μ g`
holds while $\int (1 + g)_+^2\,d\mu = 100 > (2 e)^2$. -/
theorem counterexample_remark_eq_7_2 :
    let μ : Measure Bool :=
      (1 / 100 : ℝ≥0∞) • Measure.dirac true + (99 / 100 : ℝ≥0∞) • Measure.dirac false
    let g : Bool → ℝ := fun b ↦ if b then 99 else -10000
    IsProbabilityMeasure μ ∧ Measurable g ∧ IsTsallisLinearBound 2 μ g ∧
      (Real.exp 1 * 2) ^ renyiConj 2 < ∫ x, max (1 + (2 - 1) * g x) 0 ^ renyiConj 2 ∂μ := by
  intro μ g
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 99 = 100 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)⟩
  have hg_meas : Measurable g := measurable_of_countable g
  have hconj2 : renyiConj 2 = 2 := by rw [renyiConj_def]; norm_num
  have hg_lp : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj 2)) μ := by
    refine MemLp.of_bound ((hg_meas.max measurable_const).aestronglyMeasurable) 99
      (Filter.Eventually.of_forall fun b ↦ ?_)
    cases b <;> simp [g]
  have hμ_true : μ.real {true} = 1 / 100 := by
    simp [μ, measureReal_def]
  have hμ_false : μ.real {false} = 99 / 100 := by
    simp [μ, measureReal_def]
  have hbound_c : ∫ x, max (g x - (-101)) 0 ^ renyiConj 2 ∂μ ≤
      -(renyiConj 2 ^ renyiConj 2 * (-101 + renyiConj 2 - 1)) := by
    rw [hconj2, integral_fintype, Fintype.sum_bool, smul_eq_mul, smul_eq_mul,
      hμ_true, hμ_false]
    · simp only [g, ↓reduceIte]; norm_num
    · exact Integrable.of_finite
  have hlin := isTsallisLinearBound_of_exists_threshold (by norm_num : (1 : ℝ) < 2)
    hg_meas.aemeasurable hg_lp hbound_c
  refine ⟨hprob, hg_meas, hlin, ?_⟩
  have hrhs : ∫ x, max (1 + (2 - 1) * g x) 0 ^ renyiConj 2 ∂μ = 100 := by
    rw [hconj2, integral_fintype, Fintype.sum_bool, smul_eq_mul, smul_eq_mul,
      hμ_true, hμ_false]
    · simp only [g, ↓reduceIte]; norm_num
    · exact Integrable.of_finite
  rw [hrhs, hconj2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (100 : ℝ) = 10 ^ (2 : ℕ) by norm_num]
  exact pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_three])
    (mul_nonneg (Real.exp_pos 1).le zero_le_two) two_ne_zero

end RemarkCounterexample

end Papers.arxiv_2510_26002
