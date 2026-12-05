module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou, "Learning When to Restart: Nonstationary Newsvendor
from Uncensored to Censored Demand", arXiv:2509.18709 (v1), https://arxiv.org/abs/2509.18709.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/


public import Papers.arxiv_2509_18709.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Integration

/-!
# Analytical Lemmas and Supply-Uncertainty Convexity

Integration-by-parts CDF sensitivity, transformed strong convexity / Polyak-Łojasiewicz
inequalities, the random-capacity procurement transformation on `[0, xBar]` (together with the
atomic counterexample `not_differentiableAt_capTransform_atomic` showing that continuity of
`cdf (μ.map Z)` is necessary for differentiability), and strong convexity / PL bounds for the
random-yield procurement problem (`arXiv:2509.18709v1`).

## Main declarations

* `integral_eq_sub_integral_deriv_mul_cdf`, `abs_integral_sub_le_of_lipschitz_of_cdf_sub_le`
* `IsTransformedStronglyConvex`, `IsTransformedStronglyConvex.pl_inequality`,
  `strongConvexOn_Icc_pl_inequality`
* `capTransform`, `capTransformInv`, `capTransform_sub_bounds`,
  `hasDerivAt_integral_min_capTransformInv_sq`, `strongConvexOn_capTransformedObj`,
  `hasDerivAt_capTransform`, `hasDerivAt_capTransformInv`,
  `isTransformedStronglyConvex_capObj`, `capObj_pl_inequality`,
  `not_differentiableAt_capTransform_atomic`
* `yieldLoss`, `yieldGrad`, `strongConvexOn_yieldObj`, `strongConvexOn_yieldObj_mean_sq`,
  `strongConvexOn_yieldObj_of_ae_mem`, `integral_yieldGrad_eq`, `hasDerivAt_yieldObj`,
  `yieldObj_pl_inequality`, `yieldObj_pl_inequality_of_isMinOn`,
  `yieldObj_pl_inequality_of_ae_mem`

## Source correspondence

* `\label{lem:DKW-to-error}` — `integral_eq_sub_integral_deriv_mul_cdf`,
  `abs_integral_sub_le_of_lipschitz_of_cdf_sub_le`.
* `\label{def:hidden-cvx}`, `\label{appendix:app2}` — `IsTransformedStronglyConvex`,
  `IsTransformedStronglyConvex.pl_inequality`, `strongConvexOn_Icc_pl_inequality`,
  `capTransform_sub_bounds`, `hasDerivAt_integral_min_capTransformInv_sq`,
  `strongConvexOn_capTransformedObj`, `hasDerivAt_capTransform`, `hasDerivAt_capTransformInv`,
  `isTransformedStronglyConvex_capObj`, `capObj_pl_inequality`,
  `not_differentiableAt_capTransform_atomic`.
* `\label{subsec:app2}`, `\label{appendix:app2}` — `yieldLoss`, `yieldGrad`,
  `strongConvexOn_yieldObj`, `strongConvexOn_yieldObj_mean_sq`,
  `strongConvexOn_yieldObj_of_ae_mem`, `integral_yieldGrad_eq`, `hasDerivAt_yieldObj`,
  `yieldObj_pl_inequality`, `yieldObj_pl_inequality_of_isMinOn`,
  `yieldObj_pl_inequality_of_ae_mem`.

## Formalization notes

* Differentiability of `capTransform` in `\label{appendix:app2}` (`main.tex:2506–2516`) requires
  continuity of `cdf (μ.map Z)` (`not_differentiableAt_capTransform_atomic`), and `main.tex:2513`
  equates `2 / (1 - G_Z(x))` with `2 / \P[Z ≥ \bar{x}]` instead of separating
  `2 / (1 - G_Z(x)) ≥ 2` (`2a`-strong convexity of `f_t ∘ \varphi^{-1}`) from the Jacobian bound
  `(1 - G_Z(x))^{-1} ≤ \P[Z ≥ \bar{x}]^{-1}` (`README.md#formalization-notes` §3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Gradient InnerProductSpace

namespace Papers.arxiv_2509_18709

section DKWToError

private lemma lipschitzWith_clamp_comp {a b : ℝ} (hab : a ≤ b) {L_h : ℝ≥0} {h : ℝ → ℝ}
    (hh : LipschitzOnWith L_h h (Icc a b)) :
    LipschitzWith L_h (fun x ↦ h (max a (min b x))) := by
  have hmem : MapsTo (fun x ↦ max a (min b x)) univ (Icc a b) := fun _ _ ↦
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  rw [← lipschitzOnWith_univ]
  simpa [Function.comp_def] using hh.comp
    ((LipschitzWith.id.const_min b).const_max a).lipschitzOnWith hmem

/-- Integration by parts for a Lipschitz function `h` on `[a, b]` against a probability measure `μ`
concentrated on `[a, b]`: `∫ y, h y ∂μ = h b - ∫ u in a..b, deriv h u * cdf μ u`. -/
theorem integral_eq_sub_integral_deriv_mul_cdf {a b : ℝ} (hab : a ≤ b) {L_h : ℝ≥0} {h : ℝ → ℝ}
    (hh : LipschitzOnWith L_h h (Icc a b)) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc a b)ᶜ = 0) :
    ∫ y, h y ∂μ = h b - ∫ u in a..b, deriv h u * cdf μ u := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [intervalIntegral.integral_same, sub_zero]
    have hae : ∀ᵐ y ∂μ, y = a := by rw [ae_iff]; convert hμ using 2; ext y; simp
    have hcongr : ∫ y, h y ∂μ = ∫ _, h a ∂μ := integral_congr_ae (hae.mono fun y hy ↦ by rw [hy])
    rw [hcongr, integral_const, probReal_univ, one_smul]
  · let g : ℝ → ℝ := fun x ↦ h (max a (min b x))
    have hg_eq : EqOn g h (Icc a b) := fun x hx ↦ by simp [g, min_eq_right hx.2, max_eq_right hx.1]
    have hg_lip : LipschitzWith L_h g := lipschitzWith_clamp_comp hab hh
    have hderiv_ae_eq : ∀ᵐ u ∂(volume.restrict (Ioc a b)), deriv g u = deriv h u := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [show ∀ᵐ u ∂volume, u ≠ b by simp [ae_iff]] with u hu hub
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioo_mem_nhds hub.1 (lt_of_le_of_ne hub.2 hu)] with z hz
      exact hg_eq (Ioo_subset_Icc_self hz)
    have hae_supp : ∀ᵐ y ∂μ, y ∈ Icc a b := by rw [ae_iff]; exact hμ
    let ν := volume.restrict (Ioc a b)
    have hint_g : Integrable (fun u ↦ deriv g u) ν :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
        hg_lip.lipschitzOnWith.absolutelyContinuousOnInterval.intervalIntegrable_deriv
    have h_ftc : ∀ y ∈ Icc a b, h y = h b - ∫ u, (if y ≤ u then (1 : ℝ) else 0) * deriv g u ∂ν := by
      intro y hy
      have h1 := (hg_lip.lipschitzOnWith.absolutelyContinuousOnInterval (a := y) (b := b)
        |>.integral_deriv_eq_sub)
      rw [intervalIntegral.integral_of_le hy.2, hg_eq ⟨hab, le_rfl⟩, hg_eq hy] at h1
      have h2 : ∫ u in Ioc y b, deriv g u = ∫ u, (if y ≤ u then (1 : ℝ) else 0) * deriv g u ∂ν := by
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae ((show ∀ᵐ u ∂volume, u ≠ y by simp [ae_iff]).mono fun u huy ↦ ?_)
        by_cases hu : u ∈ Ioc a b
        · by_cases hyu : y ≤ u
          · simp [hu, show u ∈ Ioc y b from ⟨lt_of_le_of_ne hyu huy.symm, hu.2⟩, hyu]
          · simp [hu, show u ∉ Ioc y b from fun hc ↦ hyu hc.1.le, hyu]
        · simp [hu, show u ∉ Ioc y b from fun hc ↦ hu ⟨lt_of_le_of_lt hy.1 hc.1, hc.2⟩]
      linarith
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ (if p.1 ≤ p.2 then (1 : ℝ) else 0) *
        deriv g p.2) (μ.prod ν) := by
      refine (by simpa using (integrable_const (1 : ℝ)).mul_prod hint_g.norm :
        Integrable (fun p : ℝ × ℝ ↦ ‖deriv g p.2‖) (μ.prod ν)).mono'
        ((Measurable.ite (measurableSet_le measurable_fst measurable_snd)
          measurable_const measurable_const).aestronglyMeasurable.mul
          hint_g.aestronglyMeasurable.comp_snd)
        (ae_of_all _ fun p ↦ by rw [norm_mul]; split_ifs <;> simp)
    rw [integral_congr_ae (hae_supp.mono h_ftc),
      integral_sub (integrable_const _) hprod_int.integral_prod_left, integral_const,
      probReal_univ, one_smul, integral_integral_swap hprod_int,
      intervalIntegral.integral_of_le hab]
    congr 1; refine integral_congr_ae (hderiv_ae_eq.mono fun u hu ↦ ?_); dsimp only
    rw [integral_mul_const, show (fun y ↦ if y ≤ u then (1 : ℝ) else 0) =
      (Iic u).indicator (fun _ ↦ 1) by ext y; simp [Set.indicator_apply],
      integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one, ← cdf_eq_real,
      mul_comm, hu]

private lemma intervalIntegrable_deriv_mul_cdf {a b : ℝ} (hab : a ≤ b) {L_h : ℝ≥0} {h : ℝ → ℝ}
    (hh : LipschitzOnWith L_h h (Icc a b)) (μ : Measure ℝ) :
    IntervalIntegrable (fun u ↦ deriv h u * cdf μ u) volume a b := by
  have hint_deriv : IntervalIntegrable (deriv h) volume a b := by
    refine (lipschitzWith_clamp_comp hab hh).lipschitzOnWith.absolutelyContinuousOnInterval
      |>.intervalIntegrable_deriv.congr_ae ?_
    rw [uIoc_of_le hab, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [show ∀ᵐ u ∂volume, u ≠ b by simp [ae_iff]] with u hu hub
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds hub.1 (lt_of_le_of_ne hub.2 hu)] with z hz
    simp [min_eq_right hz.2.le, max_eq_right hz.1.le]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hint_deriv ⊢
  refine hint_deriv.norm.mono'
    (hint_deriv.aestronglyMeasurable.mul (monotone_cdf μ).measurable.aestronglyMeasurable)
    (ae_of_all _ fun u ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs (cdf μ u), abs_of_nonneg (cdf_nonneg μ u)]
  exact mul_le_of_le_one_right (norm_nonneg _) (cdf_le_one μ u)

/-- Bound on expectation differences against two probability measures concentrated on `[a, b]` in
terms of the Lipschitz constant of `h` and the Kolmogorov distance between their CDFs. -/
theorem abs_integral_sub_le_of_lipschitz_of_cdf_sub_le {a b ε : ℝ} (hab : a ≤ b) {L_h : ℝ≥0}
    {h : ℝ → ℝ} (hh : LipschitzOnWith L_h h (Icc a b)) {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : μ₁ (Icc a b)ᶜ = 0) (hμ₂ : μ₂ (Icc a b)ᶜ = 0)
    (hcdf : ∀ y, |cdf μ₁ y - cdf μ₂ y| ≤ ε) :
    |∫ y, h y ∂μ₁ - ∫ y, h y ∂μ₂| ≤ (b - a) * (L_h : ℝ) * ε := by
  rw [integral_eq_sub_integral_deriv_mul_cdf hab hh hμ₁,
    integral_eq_sub_integral_deriv_mul_cdf hab hh hμ₂,
    show (h b - ∫ u in a..b, deriv h u * cdf μ₁ u) - (h b - ∫ u in a..b, deriv h u * cdf μ₂ u) =
      (∫ u in a..b, deriv h u * cdf μ₂ u) - (∫ u in a..b, deriv h u * cdf μ₁ u) by ring,
    abs_sub_comm, ← intervalIntegral.integral_sub
      (intervalIntegrable_deriv_mul_cdf hab hh μ₁) (intervalIntegrable_deriv_mul_cdf hab hh μ₂)]
  have hbound_ae : ∀ᵐ u ∂volume, u ∈ Set.uIoc a b →
      ‖deriv h u * cdf μ₁ u - deriv h u * cdf μ₂ u‖ ≤ (L_h : ℝ) * ε := by
    filter_upwards [show ∀ᵐ u ∂volume, u ≠ b by simp [ae_iff]] with u hu hub
    rw [uIoc_of_le hab] at hub; rw [← mul_sub, norm_mul, Real.norm_eq_abs (cdf _ _ - _)]
    exact mul_le_mul
      (norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hub.1 (lt_of_le_of_ne hub.2 hu)) hh)
      (hcdf u) (abs_nonneg _) (NNReal.coe_nonneg L_h)
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const_ae hbound_ae
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm_le; linarith [hnorm_le]
end DKWToError
/-! ### 2. Transformed Strong Convexity and Polyak-Łojasiewicz Inequalities -/
section TransformedConvexity
/-- Transformed strong convexity on `X ⊆ E` with modulus `γ > 0` and Jacobian bound `c > 0`. -/
def IsTransformedStronglyConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) (f : E → ℝ) (γ c : ℝ) : Prop :=
  0 < γ ∧ 0 < c ∧ ∃ (φ φInv : E → E) (J : E → E →L[ℝ] E),
    LeftInvOn φInv φ X ∧ (∀ u ∈ φ '' X, HasFDerivAt φInv (J u) u ∧ ‖J u‖ ≤ c) ∧
    StrongConvexOn (φ '' X) γ (f ∘ φInv)
lemma isTransformedStronglyConvex_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) (f : E → ℝ) (γ c : ℝ) :
    IsTransformedStronglyConvex X f γ c ↔
      0 < γ ∧ 0 < c ∧ ∃ (φ φInv : E → E) (J : E → E →L[ℝ] E),
        LeftInvOn φInv φ X ∧ (∀ u ∈ φ '' X, HasFDerivAt φInv (J u) u ∧ ‖J u‖ ≤ c) ∧
        StrongConvexOn (φ '' X) γ (f ∘ φInv) := Iff.rfl

/-- Transformed strong convexity implies the Polyak-Łojasiewicz inequality with constant
`c ^ 2 / (2 * γ)` on any real Hilbert space. -/
theorem IsTransformedStronglyConvex.pl_inequality {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Set H} {f : H → ℝ} {γ c : ℝ}
    (htsc : IsTransformedStronglyConvex X f γ c)
    {x xStar : H} (hx : x ∈ X) (hxStar : xStar ∈ X) {gx : H} (hg : HasGradientAt f gx x) :
    f x - f xStar ≤ (c ^ 2 / (2 * γ)) * ‖gx‖ ^ 2 := by
  obtain ⟨hγ, hc, φ, φInv, J, hInv, hJ, hSC⟩ := htsc
  obtain ⟨hJ_fderiv, hJ_norm⟩ := hJ (φ x) (mem_image_of_mem φ hx)
  let L : H →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ H gx).comp (J (φ x))
  have hcomp : HasFDerivAt (f ∘ φInv) L (φ x) :=
    (by rwa [hInv hx, ← hasGradientAt_iff_hasFDerivAt] :
      HasFDerivAt f (InnerProductSpace.toDual ℝ H gx) (φInv (φ x))).comp (φ x) hJ_fderiv
  let u := φ x
  let v := φ xStar
  have hu : u ∈ φ '' X := mem_image_of_mem φ hx
  have hv : v ∈ φ '' X := mem_image_of_mem φ hxStar
  have hdir : HasDerivAt (fun t : ℝ ↦ (f ∘ φInv) (u + t • (v - u))) (L (v - u)) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ u + t • (v - u)) (v - u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v - u)).const_add u
    have hcomp' : HasFDerivAt (f ∘ φInv) L (u + (0 : ℝ) • (v - u)) := by
      simpa [u] using hcomp
    change HasDerivAt ((f ∘ φInv) ∘ fun t : ℝ ↦ u + t • (v - u)) (L (v - u)) 0
    exact hcomp'.comp_hasDerivAt 0 hline
  have htend_lhs := hdir.tendsto_slope_zero_right
  have htend_rhs : Tendsto (fun t : ℝ ↦
      (f ∘ φInv) v - (f ∘ φInv) u - (1 - t) * (γ / 2) * ‖u - v‖ ^ 2) (𝓝[>] 0)
      (𝓝 ((f ∘ φInv) v - (f ∘ φInv) u - (γ / 2) * ‖u - v‖ ^ 2)) := by
    have hc_tend : Continuous (fun t : ℝ ↦
        (f ∘ φInv) v - (f ∘ φInv) u - (1 - t) * (γ / 2) * ‖u - v‖ ^ 2) := by fun_prop
    simpa using (hc_tend.tendsto 0).mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • ((f ∘ φInv) (u + (0 + t) • (v - u)) - (f ∘ φInv) (u + (0 : ℝ) • (v - u))) ≤
        (f ∘ φInv) v - (f ∘ φInv) u - (1 - t) * (γ / 2) * ‖u - v‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hcomb : (1 - t) • u + t • v = u + t • (v - u) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hsc := hSC.2 hu hv (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hsc
    rw [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div, div_le_iff₀ ht0]
    linarith [show t * ((1 - t) * (γ / 2) * ‖u - v‖ ^ 2) =
      t * (1 - t) * (γ / 2) * ‖u - v‖ ^ 2 by ring]
  have htan := le_of_tendsto_of_tendsto htend_lhs htend_rhs hbound
  have hL_norm : ‖L‖ ≤ c * ‖gx‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    rw [LinearIsometryEquiv.norm_map, mul_comm]
    exact mul_le_mul_of_nonneg_right hJ_norm (norm_nonneg gx))
  have hL_le : (f ∘ φInv) u - (f ∘ φInv) v ≤ ‖L‖ * ‖u - v‖ - (γ / 2) * ‖u - v‖ ^ 2 := by
    have hneg : -L (v - u) = L (u - v) := by
      rw [← map_neg]; exact congrArg L (by abel)
    have hle_norm : L (u - v) ≤ ‖L‖ * ‖u - v‖ :=
      (Real.le_norm_self (L (u - v))).trans (L.le_opNorm (u - v))
    linarith [htan, hneg, hle_norm]
  have hpl_norm : ‖L‖ * ‖u - v‖ - (γ / 2) * ‖u - v‖ ^ 2 ≤ (2 * γ)⁻¹ * ‖L‖ ^ 2 := by
    have hsq : 0 ≤ (γ / 2) * (‖u - v‖ - γ⁻¹ * ‖L‖) ^ 2 := by positivity
    have hid : (γ / 2) * (‖u - v‖ - γ⁻¹ * ‖L‖) ^ 2 =
        (2 * γ)⁻¹ * ‖L‖ ^ 2 - (‖L‖ * ‖u - v‖ - (γ / 2) * ‖u - v‖ ^ 2) := by
      field_simp [hγ.ne']; ring
    linarith
  have h2γ_nonneg : 0 ≤ (2 * γ)⁻¹ := by positivity
  calc
    f x - f xStar = (f ∘ φInv) u - (f ∘ φInv) v := by
      simp [u, v, Function.comp_apply, hInv hx, hInv hxStar]
    _ ≤ (2 * γ)⁻¹ * ‖L‖ ^ 2 := hL_le.trans hpl_norm
    _ ≤ (2 * γ)⁻¹ * (c * ‖gx‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL_norm 2) h2γ_nonneg
    _ = (c ^ 2 / (2 * γ)) * ‖gx‖ ^ 2 := by ring

/-- One-dimensional strong convexity on `[a, b]` implies that any stationary point or interior
minimizer `xStar ∈ [a, b]` satisfies `0 ≤ f x - f xStar ≤ (2 * γ)⁻¹ * (f' x) ^ 2`. -/
theorem strongConvexOn_Icc_pl_inequality {a b γ : ℝ} {f f' : ℝ → ℝ}
    (hf : StrongConvexOn (Icc a b) γ f) (hγ : 0 < γ)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) {xStar : ℝ} (hxStar : xStar ∈ Icc a b)
    (hStat : f' xStar = 0 ∨ (xStar ∈ Ioo a b ∧ IsMinOn f (Icc a b) xStar))
    {x : ℝ} (hx : x ∈ Icc a b) :
    0 ≤ f x - f xStar ∧ f x - f xStar ≤ (2 * γ)⁻¹ * (f' x) ^ 2 := by
  have hf'_zero : f' xStar = 0 := hStat.elim id fun ⟨hIoo, hMin⟩ ↦
    (hMin.isLocalMin (Icc_mem_nhds hIoo.1 hIoo.2)).hasDerivAt_eq_zero (hf' xStar hxStar)
  let g : ℝ → ℝ := fun z ↦ f z - γ / 2 * z ^ 2
  have hg_conv : ConvexOn ℝ (Icc a b) g :=
    ((strongConvexOn_iff_convex (E := ℝ) (s := Icc a b) (m := γ) (f := f)).mp hf).congr fun z _ ↦ by
      simp [g, Real.norm_eq_abs, sq_abs]
  have hg_deriv : ∀ z ∈ Icc a b, HasDerivAt g (f' z - γ * z) z := fun z hz ↦
    (hf' z hz).sub (by convert (hasDerivAt_pow 2 z).const_mul (γ / 2) using 1; ring)
  have hsecant : ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      (f' z₁ - γ * z₁) * (z₂ - z₁) ≤ g z₂ - g z₁ := fun z₁ hz₁ z₂ hz₂ ↦ by
    rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
    · have hsl := hg_conv.le_slope_of_hasDerivAt hz₁ hz₂ hlt (hg_deriv z₁ hz₁)
      rwa [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hsl
    · simp
    · have hsl := hg_conv.slope_le_of_hasDerivAt hz₂ hz₁ hgt (hg_deriv z₁ hz₁)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hsl; linarith
  refine ⟨?_, ?_⟩
  · have h1 := hsecant xStar hxStar x hx; dsimp only [g] at h1; rw [hf'_zero, zero_sub] at h1
    linarith [show 0 ≤ γ / 2 * (x - xStar) ^ 2 by positivity]
  · have h2 := hsecant x hx xStar hxStar; dsimp only [g] at h2
    have hcomplete : f' x * (x - xStar) - γ / 2 * (x - xStar) ^ 2 =
        (2 * γ)⁻¹ * (f' x) ^ 2 - γ / 2 * ((x - xStar) - γ⁻¹ * f' x) ^ 2 := by
      field_simp [hγ.ne']; ring
    linarith [show 0 ≤ γ / 2 * ((x - xStar) - γ⁻¹ * f' x) ^ 2 by positivity]
end TransformedConvexity
/-! ### 3. Procurement Problem Under Supply Uncertainty -/
section SupplyUncertainty

/-- Expected capped supply transformation `φ(x) = ∫ ω, min x (Z ω) ∂μ` under random capacity `Z`. -/
noncomputable def capTransform {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ)
    (x : ℝ) : ℝ := ∫ ω, min x (Z ω) ∂μ
lemma capTransform_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ) (x : ℝ) :
    capTransform μ Z x = ∫ ω, min x (Z ω) ∂μ := rfl

private lemma integrable_min_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ_int : Integrable Z μ) (x : ℝ) :
    Integrable (fun ω ↦ min x (Z ω)) μ := by
  rw [show (fun ω ↦ min x (Z ω)) = fun ω ↦ 2⁻¹ * (x + Z ω - |x - Z ω|) by
    ext ω; rcases le_total x (Z ω) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring]
  exact (((integrable_const x).add hZ_int).sub ((integrable_const x).sub hZ_int).abs).const_mul _

private lemma integrable_min_const_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) μ) (x : ℝ) :
    Integrable (fun ω ↦ min x (Z ω) ^ 2) μ :=
  ((integrable_const (x ^ 2)).add hZ_sq).mono'
    ((measurable_const.min hZ_meas).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rcases min_cases x (Z ω) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact le_add_of_nonneg_right (sq_nonneg (Z ω))
      · exact le_add_of_nonneg_left (sq_nonneg x))

private lemma min_sub_min_bounds {x₁ x₂ z : ℝ} (h12 : x₁ ≤ x₂) :
    0 ≤ min x₂ z - min x₁ z ∧ min x₂ z - min x₁ z ≤ x₂ - x₁ := by
  refine ⟨sub_nonneg.mpr (min_le_min_right z h12), ?_⟩
  rcases le_total z x₁ with hz1 | hz1
  · rw [min_eq_right hz1, min_eq_right (hz1.trans h12), sub_self]; linarith
  · rcases le_total z x₂ with hz2 | hz2
    · rw [min_eq_left hz1, min_eq_right hz2]; linarith
    · rw [min_eq_left hz1, min_eq_left hz2]

private lemma min_sq_sub_min_sq_bounds {x₁ x₂ z : ℝ} (h12 : x₁ ≤ x₂) :
    2 * x₁ * (min x₂ z - min x₁ z) ≤ min x₂ z ^ 2 - min x₁ z ^ 2 ∧
      min x₂ z ^ 2 - min x₁ z ^ 2 ≤ 2 * x₂ * (min x₂ z - min x₁ z) := by
  have hdiff : 0 ≤ min x₂ z - min x₁ z := (min_sub_min_bounds h12).1
  rw [show min x₂ z ^ 2 - min x₁ z ^ 2 = (min x₂ z + min x₁ z) * (min x₂ z - min x₁ z) by ring]
  refine ⟨?_, mul_le_mul_of_nonneg_right
    (by linarith [min_le_left x₂ z, (min_le_left x₁ z).trans h12]) hdiff⟩
  by_cases hEq : min x₂ z - min x₁ z = 0
  · simp [hEq]
  · have hz : x₁ ≤ z := by
      by_contra hlt; push Not at hlt
      exact hEq (by rw [min_eq_right hlt.le, min_eq_right (hlt.le.trans h12), sub_self])
    exact mul_le_mul_of_nonneg_right (by linarith [min_eq_left hz, le_min h12 hz]) hdiff

/-- Bi-Lipschitz increment bounds for `capTransform` on `[0, xBar]`. -/
theorem capTransform_sub_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_int : Integrable Z μ)
    {xBar x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (hx₂ : x₂ ≤ xBar) :
    μ.real {ω | xBar ≤ Z ω} * (x₂ - x₁) ≤ capTransform μ Z x₂ - capTransform μ Z x₁ ∧
      capTransform μ Z x₂ - capTransform μ Z x₁ ≤ x₂ - x₁ := by
  have hint1 := integrable_min_const hZ_int x₁; have hint2 := integrable_min_const hZ_int x₂
  rw [capTransform, capTransform, ← integral_sub hint2 hint1]
  refine ⟨?_, ?_⟩
  · have hmeas_set : MeasurableSet {ω | xBar ≤ Z ω} := measurableSet_le measurable_const hZ_meas
    have hint_le := integral_mono ((integrable_const (x₂ - x₁)).indicator hmeas_set)
      (hint2.sub hint1) fun ω ↦ by
        rw [Pi.sub_apply]; by_cases hω : xBar ≤ Z ω
        · rw [indicator_of_mem hω, min_eq_left (hx₂.trans hω),
            min_eq_left ((h12.trans hx₂).trans hω)]
        · rw [indicator_of_notMem hω]; exact (min_sub_min_bounds h12).1
    rwa [integral_indicator_const _ hmeas_set, smul_eq_mul] at hint_le
  · have hint_le := integral_mono (hint2.sub hint1) (integrable_const (x₂ - x₁))
      fun ω ↦ (min_sub_min_bounds h12).2
    rwa [integral_const, probReal_univ, one_smul] at hint_le

@[simp]
lemma capTransform_zero_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} (hZ_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Z ω) : capTransform μ Z 0 = 0 := by
  rw [capTransform, integral_congr_ae (hZ_nonneg.mono fun _ hω ↦ min_eq_left hω), integral_zero]

/-- Inverse of `capTransform μ Z` on `[0, capTransform μ Z xBar]`, extended affinely outside. -/
noncomputable def capTransformInv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ)
    (xBar y : ℝ) : ℝ :=
  if y ≤ 0 then y
  else if y ≤ capTransform μ Z xBar then Function.invFunOn (capTransform μ Z) (Icc 0 xBar) y
  else xBar + (μ.real {ω | xBar ≤ Z ω})⁻¹ * (y - capTransform μ Z xBar)
lemma capTransformInv_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ)
    (xBar y : ℝ) : capTransformInv μ Z xBar y =
      if y ≤ 0 then y
      else if y ≤ capTransform μ Z xBar then Function.invFunOn (capTransform μ Z) (Icc 0 xBar) y
      else xBar + (μ.real {ω | xBar ≤ Z ω})⁻¹ * (y - capTransform μ Z xBar) := rfl

section CapTransformInvProps
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ} {xBar : ℝ}

private lemma capTransform_continuousOn (hZ_int : Integrable Z μ) :
    ContinuousOn (capTransform μ Z) (Icc 0 xBar) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun x₁ hx₁ x₂ hx₂ ↦ ?_).continuousOn
  wlog h12 : x₁ ≤ x₂ generalizing x₁ x₂
  · rw [dist_comm, dist_comm x₁ x₂]; exact this x₂ hx₂ x₁ hx₁ (le_of_not_ge h12)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hint1 := integrable_min_const hZ_int x₁; have hint2 := integrable_min_const hZ_int x₂
  rw [abs_sub_comm, abs_of_nonneg (by
    rw [capTransform, capTransform, ← integral_sub hint2 hint1]
    exact integral_nonneg fun ω ↦ (min_sub_min_bounds h12).1),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12),
    capTransform, capTransform, ← integral_sub hint2 hint1]
  have hi := integral_mono (hint2.sub hint1) (integrable_const (x₂ - x₁))
    fun ω ↦ (min_sub_min_bounds h12).2
  rwa [integral_const, probReal_univ, one_smul] at hi

/-- `capTransformInv` is a two-sided inverse to `capTransform` between `[0, xBar]` and
`[0, capTransform μ Z xBar]`. -/
lemma capTransformInv_bijOn (hZ_meas : Measurable Z) (hZ_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Z ω)
    (hZ_int : Integrable Z μ) (hxBar : 0 < xBar) (hZ_tail : 0 < μ.real {ω | xBar ≤ Z ω}) :
    LeftInvOn (capTransformInv μ Z xBar) (capTransform μ Z) (Icc 0 xBar) ∧
      RightInvOn (capTransformInv μ Z xBar) (capTransform μ Z) (Icc 0 (capTransform μ Z xBar)) ∧
      MapsTo (capTransformInv μ Z xBar) (Icc 0 (capTransform μ Z xBar)) (Icc 0 xBar) := by
  have h0 : capTransform μ Z 0 = 0 := capTransform_zero_of_ae_nonneg hZ_nonneg
  have hmono : StrictMonoOn (capTransform μ Z) (Icc 0 xBar) := fun x₁ _ x₂ hx₂ h12 ↦ by
    linarith [(capTransform_sub_bounds hZ_meas hZ_int h12.le hx₂.2).1,
      mul_pos hZ_tail (sub_pos.mpr h12)]
  have hbij : BijOn (capTransform μ Z) (Icc 0 xBar) (Icc 0 (capTransform μ Z xBar)) :=
    ⟨fun x hx ↦ by rw [← h0]; exact ⟨hmono.monotoneOn ⟨le_rfl, hxBar.le⟩ hx hx.1,
      hmono.monotoneOn hx ⟨hxBar.le, le_rfl⟩ hx.2⟩, hmono.injOn, by
      have hiv := intermediate_value_Icc hxBar.le (capTransform_continuousOn hZ_int)
      rwa [h0] at hiv⟩
  have h0_inv : Function.invFunOn (capTransform μ Z) (Icc 0 xBar) 0 = 0 := by
    simpa [h0] using hbij.injOn.leftInvOn_invFunOn ⟨le_rfl, hxBar.le⟩
  have hagree : ∀ y ∈ Icc 0 (capTransform μ Z xBar),
      capTransformInv μ Z xBar y = Function.invFunOn (capTransform μ Z) (Icc 0 xBar) y :=
    fun y hy ↦ by by_cases hle0 : y ≤ 0 <;> simp [capTransformInv, hle0, hy.2,
      show y ≤ 0 → y = 0 from fun h ↦ le_antisymm h hy.1, h0_inv]
  exact ⟨fun x hx ↦ (hagree _ (hbij.mapsTo hx)).trans (hbij.injOn.leftInvOn_invFunOn hx),
    fun y hy ↦ by rw [hagree y hy]; exact hbij.surjOn.rightInvOn_invFunOn hy,
    fun y hy ↦ by rw [hagree y hy]; exact hbij.surjOn.mapsTo_invFunOn hy⟩

private lemma capTransform_on_Iic_xBar (hZ_meas : Measurable Z) (hZ_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Z ω)
    (hZ_int : Integrable Z μ) (hxBar : 0 < xBar) (hZ_tail : 0 < μ.real {ω | xBar ≤ Z ω})
    {y : ℝ} (hy : y ≤ capTransform μ Z xBar) :
    capTransform μ Z (capTransformInv μ Z xBar y) = y ∧ capTransformInv μ Z xBar y ≤ xBar := by
  by_cases hy0 : y ≤ 0
  · rw [show capTransformInv μ Z xBar y = y by simp [capTransformInv, hy0]]
    refine ⟨?_, hy0.trans hxBar.le⟩
    rw [capTransform, integral_congr_ae (hZ_nonneg.mono fun _ hω ↦ min_eq_left (hy0.trans hω)),
      integral_const, probReal_univ, one_smul]
  · push Not at hy0
    obtain ⟨_, hright, hmaps⟩ := capTransformInv_bijOn hZ_meas hZ_nonneg hZ_int hxBar hZ_tail
    exact ⟨hright ⟨hy0.le, hy⟩, (hmaps ⟨hy0.le, hy⟩).2⟩

private lemma capTransformInv_sub_bounds_on_Iic (hZ_meas : Measurable Z)
    (hZ_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Z ω) (hZ_int : Integrable Z μ) (hxBar : 0 < xBar)
    (hZ_tail : 0 < μ.real {ω | xBar ≤ Z ω})
    {y₁ y₂ : ℝ} (hy₂ : y₂ ≤ capTransform μ Z xBar) (h12 : y₁ ≤ y₂) :
    y₂ - y₁ ≤ capTransformInv μ Z xBar y₂ - capTransformInv μ Z xBar y₁ ∧
      capTransformInv μ Z xBar y₂ - capTransformInv μ Z xBar y₁ ≤
        (μ.real {ω | xBar ≤ Z ω})⁻¹ * (y₂ - y₁) := by
  obtain ⟨hy₁_eq, hx₁_le⟩ :=
    capTransform_on_Iic_xBar hZ_meas hZ_nonneg hZ_int hxBar hZ_tail (h12.trans hy₂)
  obtain ⟨hy₂_eq, hx₂_le⟩ := capTransform_on_Iic_xBar hZ_meas hZ_nonneg hZ_int hxBar hZ_tail hy₂
  set x₁ := capTransformInv μ Z xBar y₁; set x₂ := capTransformInv μ Z xBar y₂
  have hx12 : x₁ ≤ x₂ := by
    by_contra hlt; push Not at hlt
    linarith [(capTransform_sub_bounds hZ_meas hZ_int hlt.le hx₁_le).1,
      mul_pos hZ_tail (sub_pos.mpr hlt)]
  have hb := capTransform_sub_bounds hZ_meas hZ_int hx12 hx₂_le; rw [hy₁_eq, hy₂_eq] at hb
  exact ⟨hb.2, (by field_simp [hZ_tail.ne'] :
    x₂ - x₁ = (μ.real {ω | xBar ≤ Z ω})⁻¹ * (μ.real {ω | xBar ≤ Z ω} * (x₂ - x₁))).trans_le
    (mul_le_mul_of_nonneg_left hb.1 (inv_nonneg.mpr hZ_tail.le))⟩

private lemma capTransformInv_continuous (hZ_meas : Measurable Z)
    (hZ_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Z ω) (hZ_int : Integrable Z μ) (hxBar : 0 < xBar)
    (hZ_tail : 0 < μ.real {ω | xBar ≤ Z ω}) : Continuous (capTransformInv μ Z xBar) := by
  have hY_pos : 0 < capTransform μ Z xBar := by
    have hb := (capTransform_sub_bounds hZ_meas hZ_int hxBar.le le_rfl).1
    rw [capTransform_zero_of_ae_nonneg hZ_nonneg, sub_zero, sub_zero] at hb
    exact lt_of_lt_of_le (mul_pos hZ_tail hxBar) hb
  let C : ℝ≥0 := ⟨(μ.real {ω | xBar ≤ Z ω})⁻¹, inv_nonneg.mpr hZ_tail.le⟩
  refine (LipschitzWith.of_dist_le_mul (K := C) fun y₁ y₂ ↦ ?_).continuous
  wlog h12 : y₁ ≤ y₂ generalizing y₁ y₂
  · rw [dist_comm, dist_comm y₁ y₂]; exact this y₂ y₁ (le_of_not_ge h12)
  rw [Real.dist_eq, Real.dist_eq]; set yBar := capTransform μ Z xBar
  have hinv_yBar : capTransformInv μ Z xBar yBar = xBar :=
    (capTransformInv_bijOn hZ_meas hZ_nonneg hZ_int hxBar hZ_tail).1 ⟨hxBar.le, le_rfl⟩
  by_cases hy₂ : y₂ ≤ yBar
  · have hb := capTransformInv_sub_bounds_on_Iic hZ_meas hZ_nonneg hZ_int hxBar hZ_tail hy₂ h12
    rw [abs_sub_comm, abs_of_nonneg (le_trans (sub_nonneg.mpr h12) hb.1), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h12)]; exact hb.2
  · push Not at hy₂
    have hy₂_val : capTransformInv μ Z xBar y₂ = xBar + (C : ℝ) * (y₂ - yBar) := by
      rw [capTransformInv_def]; dsimp only [yBar] at hy₂; split_ifs <;> first | linarith | rfl
    by_cases hy₁ : y₁ ≤ yBar
    · have hb := capTransformInv_sub_bounds_on_Iic hZ_meas hZ_nonneg hZ_int hxBar hZ_tail le_rfl hy₁
      rw [hinv_yBar] at hb
      have hC_pos : 0 ≤ (C : ℝ) * (y₂ - yBar) :=
        mul_nonneg (NNReal.coe_nonneg C) (sub_nonneg.mpr hy₂.le)
      rw [abs_sub_comm, abs_of_nonneg (by rw [hy₂_val]; linarith [sub_nonneg.mpr hy₁, hb.1]),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12),
        show capTransformInv μ Z xBar y₂ - capTransformInv μ Z xBar y₁ =
          (xBar - capTransformInv μ Z xBar y₁) + (C : ℝ) * (y₂ - yBar) by rw [hy₂_val]; ring]
      have hb2 : xBar - capTransformInv μ Z xBar y₁ ≤ (C : ℝ) * (yBar - y₁) := hb.2; linarith
    · push Not at hy₁
      have hy₁_val : capTransformInv μ Z xBar y₁ = xBar + (C : ℝ) * (y₁ - yBar) := by
        rw [capTransformInv_def]; dsimp only [yBar] at hy₁; split_ifs <;> first | linarith | rfl
      rw [hy₁_val, hy₂_val,
        show (xBar + (C : ℝ) * (y₁ - yBar)) - (xBar + (C : ℝ) * (y₂ - yBar)) =
          (C : ℝ) * (y₁ - y₂) by ring,
        abs_mul, abs_of_nonneg (NNReal.coe_nonneg C)]

private lemma integral_min_sq_sub_sandwich (hZ_meas : Measurable Z) (hZ_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Z ω)
    (hZ_int : Integrable Z μ) (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) μ) (hxBar : 0 < xBar)
    (hZ_tail : 0 < μ.real {ω | xBar ≤ Z ω}) {u₁ u₂ : ℝ}
    (hu₂ : u₂ ≤ capTransform μ Z xBar) (hu12 : u₁ ≤ u₂) :
    2 * capTransformInv μ Z xBar u₁ * (u₂ - u₁) ≤
        (∫ ω, min (capTransformInv μ Z xBar u₂) (Z ω) ^ 2 ∂μ) -
          ∫ ω, min (capTransformInv μ Z xBar u₁) (Z ω) ^ 2 ∂μ ∧
      (∫ ω, min (capTransformInv μ Z xBar u₂) (Z ω) ^ 2 ∂μ) -
          ∫ ω, min (capTransformInv μ Z xBar u₁) (Z ω) ^ 2 ∂μ ≤
        2 * capTransformInv μ Z xBar u₂ * (u₂ - u₁) := by
  obtain ⟨hu₁_eq, _⟩ :=
    capTransform_on_Iic_xBar hZ_meas hZ_nonneg hZ_int hxBar hZ_tail (hu12.trans hu₂)
  obtain ⟨hu₂_eq, _⟩ := capTransform_on_Iic_xBar hZ_meas hZ_nonneg hZ_int hxBar hZ_tail hu₂
  set x₁ := capTransformInv μ Z xBar u₁; set x₂ := capTransformInv μ Z xBar u₂
  have hx12 : x₁ ≤ x₂ := by
    linarith [(capTransformInv_sub_bounds_on_Iic hZ_meas hZ_nonneg hZ_int hxBar hZ_tail
      hu₂ hu12).1]
  have hs1 := integrable_min_const_sq hZ_meas hZ_sq x₁
  have hs2 := integrable_min_const_sq hZ_meas hZ_sq x₂
  have hm1 := integrable_min_const hZ_int x₁; have hm2 := integrable_min_const hZ_int x₂
  rw [← integral_sub hs2 hs1]
  have hlo : ∫ ω, 2 * x₁ * (min x₂ (Z ω) - min x₁ (Z ω)) ∂μ ≤
      ∫ ω, (min x₂ (Z ω) ^ 2 - min x₁ (Z ω) ^ 2) ∂μ :=
    integral_mono ((hm2.sub hm1).const_mul (2 * x₁)) (hs2.sub hs1)
      fun ω ↦ (min_sq_sub_min_sq_bounds hx12).1
  have hhi : ∫ ω, (min x₂ (Z ω) ^ 2 - min x₁ (Z ω) ^ 2) ∂μ ≤
      ∫ ω, 2 * x₂ * (min x₂ (Z ω) - min x₁ (Z ω)) ∂μ :=
    integral_mono (hs2.sub hs1) ((hm2.sub hm1).const_mul (2 * x₂))
      fun ω ↦ (min_sq_sub_min_sq_bounds hx12).2
  rw [integral_const_mul, integral_sub hm2 hm1, ← capTransform_def, ← capTransform_def,
    hu₂_eq, hu₁_eq] at hlo hhi; exact ⟨hlo, hhi⟩

/-- Exact derivative of `y ↦ ∫ ω, min (capTransformInv μ Z xBar y) (Z ω) ^ 2 ∂μ` for
`y < capTransform μ Z xBar`. -/
theorem hasDerivAt_integral_min_capTransformInv_sq (hZ_meas : Measurable Z)
    (hZ_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Z ω) (hZ_int : Integrable Z μ)
    (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) μ) (hxBar : 0 < xBar)
    (hZ_tail : 0 < μ.real {ω | xBar ≤ Z ω}) {y : ℝ} (hy : y < capTransform μ Z xBar) :
    HasDerivAt (fun u ↦ ∫ ω, min (capTransformInv μ Z xBar u) (Z ω) ^ 2 ∂μ)
      (2 * capTransformInv μ Z xBar y) y := by
  let h : ℝ → ℝ := fun u ↦ ∫ ω, min (capTransformInv μ Z xBar u) (Z ω) ^ 2 ∂μ
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont := capTransformInv_continuous hZ_meas hZ_nonneg hZ_int hxBar hZ_tail
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), y + t < capTransform μ Z xBar := by
    have hlt : Tendsto (fun t : ℝ ↦ y + t) (𝓝[≠] 0) (𝓝 (y + 0)) :=
      ((continuous_const.add continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [add_zero] at hlt; exact hlt.eventually (gt_mem_nhds hy)
  have hbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      min (2 * capTransformInv μ Z xBar y) (2 * capTransformInv μ Z xBar (y + t)) ≤
        t⁻¹ * (h (y + t) - h y) ∧
      t⁻¹ * (h (y + t) - h y) ≤
        max (2 * capTransformInv μ Z xBar y) (2 * capTransformInv μ Z xBar (y + t)) := by
    filter_upwards [hev, self_mem_nhdsWithin] with t ht ht_ne
    have ht_ne' : t ≠ 0 := ht_ne
    rcases lt_or_gt_of_ne ht_ne' with ht_neg | ht_pos
    · obtain ⟨hlo, hhi⟩ := integral_min_sq_sub_sandwich hZ_meas hZ_nonneg hZ_int hZ_sq hxBar
        hZ_tail hy.le (by linarith : y + t ≤ y)
      change 2 * capTransformInv μ Z xBar (y + t) * (y - (y + t)) ≤ h y - h (y + t) at hlo
      change h y - h (y + t) ≤ 2 * capTransformInv μ Z xBar y * (y - (y + t)) at hhi
      have hquot : t⁻¹ * (h (y + t) - h y) = (-t)⁻¹ * (h y - h (y + t)) := by
        field_simp [ht_ne']; ring
      have hnp : 0 ≤ (-t)⁻¹ := inv_nonneg.mpr (neg_nonneg.mpr ht_neg.le)
      refine ⟨le_trans (min_le_right _ _) ?_, le_trans ?_ (le_max_left _ _)⟩
      · rw [hquot]; exact (by field_simp [ht_ne']; ring : 2 * capTransformInv μ Z xBar (y + t) =
          (-t)⁻¹ * (2 * capTransformInv μ Z xBar (y + t) * (y - (y + t)))).trans_le
          (mul_le_mul_of_nonneg_left hlo hnp)
      · rw [hquot]
        exact (mul_le_mul_of_nonneg_left hhi hnp).trans_eq (by field_simp [ht_ne']; ring)
    · obtain ⟨hlo, hhi⟩ := integral_min_sq_sub_sandwich hZ_meas hZ_nonneg hZ_int hZ_sq hxBar
        hZ_tail ht.le (by linarith : y ≤ y + t)
      change 2 * capTransformInv μ Z xBar y * (y + t - y) ≤ h (y + t) - h y at hlo
      change h (y + t) - h y ≤ 2 * capTransformInv μ Z xBar (y + t) * (y + t - y) at hhi
      have htp : 0 ≤ t⁻¹ := inv_nonneg.mpr ht_pos.le
      refine ⟨le_trans (min_le_left _ _) ?_, le_trans ?_ (le_max_right _ _)⟩
      · exact (by field_simp [ht_ne']; ring : 2 * capTransformInv μ Z xBar y =
          t⁻¹ * (2 * capTransformInv μ Z xBar y * (y + t - y))).trans_le
          (mul_le_mul_of_nonneg_left hlo htp)
      · exact (mul_le_mul_of_nonneg_left hhi htp).trans_eq (by field_simp [ht_ne']; ring)
  have htend_arg : Tendsto (fun t : ℝ ↦ 2 * capTransformInv μ Z xBar (y + t))
      (𝓝[≠] 0) (𝓝 (2 * capTransformInv μ Z xBar y)) := by
    have hc : Continuous (fun t : ℝ ↦ 2 * capTransformInv μ Z xBar (y + t)) :=
      continuous_const.mul (hcont.comp (continuous_const.add continuous_id))
    simpa [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := 2 * capTransformInv μ Z xBar y)).min htend_arg)
    (by simpa using (tendsto_const_nhds (x := 2 * capTransformInv μ Z xBar y)).max htend_arg)
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Under random capacity `Z` independent of demand `D` with `μ.real {ω | xBar ≤ Z ω} > 0`, the
transformed objective `y ↦ ∫ ω, a * (min (capTransformInv μ Z xBar y) (Z ω) - D ω) ^ 2 ∂μ` is
`2 * a`-strongly convex on `[0, capTransform μ Z xBar]`. -/
theorem strongConvexOn_capTransformedObj {a : ℝ} (ha : 0 < a) (hZ_meas : Measurable Z)
    (hZ_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Z ω) (hZ_int : Integrable Z μ)
    (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) μ) (hxBar : 0 < xBar)
    (hZ_tail : 0 < μ.real {ω | xBar ≤ Z ω}) {D : Ω → ℝ}
    (hDZ : IndepFun D Z μ) (hD_int : Integrable D μ) (hD_sq : Integrable (fun ω ↦ D ω ^ 2) μ) :
    StrongConvexOn (Icc 0 (capTransform μ Z xBar)) (2 * a)
      (fun y ↦ ∫ ω, a * (min (capTransformInv μ Z xBar y) (Z ω) - D ω) ^ 2 ∂μ) := by
  set yBar := capTransform μ Z xBar
  let h₂ : ℝ → ℝ := fun y ↦ ∫ ω, min (capTransformInv μ Z xBar y) (Z ω) ^ 2 ∂μ
  let H : ℝ → ℝ := fun y ↦ ∫ ω, a * (min (capTransformInv μ Z xBar y) (Z ω) - D ω) ^ 2 ∂μ
  have hH_eq : ∀ y ∈ Icc 0 yBar,
      H y = a * h₂ y - 2 * a * (∫ ω, D ω ∂μ) * y + a * ∫ ω, D ω ^ 2 ∂μ := by
    intro y hy
    obtain ⟨hy_eq, _⟩ := capTransform_on_Iic_xBar hZ_meas hZ_nonneg hZ_int hxBar hZ_tail hy.2
    set x := capTransformInv μ Z xBar y
    have hint_s2 := integrable_min_const_sq hZ_meas hZ_sq x
    have hint_s := integrable_min_const hZ_int x
    have hint_prod : Integrable (fun ω ↦ D ω * min x (Z ω)) μ := by
      refine (hD_sq.add hint_s2).mono' (hD_int.aestronglyMeasurable.mul hint_s.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hsq : 0 ≤ (|D ω| - |min x (Z ω)|) ^ 2 := sq_nonneg _
          have hd_sq : |D ω| ^ 2 = D ω ^ 2 := sq_abs _
          have hm_sq : |min x (Z ω)| ^ 2 = min x (Z ω) ^ 2 := sq_abs _
          change |D ω| * |min x (Z ω)| ≤ D ω ^ 2 + min x (Z ω) ^ 2; nlinarith)
    have hmul_eq : ∫ ω, D ω * min x (Z ω) ∂μ = (∫ ω, D ω ∂μ) * y := by
      have hind : IndepFun D (fun ω ↦ min x (Z ω)) μ :=
        hDZ.comp measurable_id (measurable_const.min measurable_id)
      exact (hind.integral_fun_mul_eq_mul_integral hD_int.aestronglyMeasurable
        hint_s.aestronglyMeasurable).trans (congrArg ((∫ ω, D ω ∂μ) * ·) hy_eq)
    have hexp : (fun ω ↦ a * (min x (Z ω) - D ω) ^ 2) =
        fun ω ↦ (a * min x (Z ω) ^ 2 - 2 * a * (D ω * min x (Z ω))) + a * D ω ^ 2 := by ext ω; ring
    have hint_sub : Integrable (fun ω ↦ a * min x (Z ω) ^ 2 - 2 * a * (D ω * min x (Z ω))) μ :=
      (hint_s2.const_mul a).sub (hint_prod.const_mul (2 * a))
    dsimp only [H, h₂]; change ∫ ω, a * (min x (Z ω) - D ω) ^ 2 ∂μ = _
    rw [hexp, integral_add hint_sub (hD_sq.const_mul a),
      integral_sub (hint_s2.const_mul a) (hint_prod.const_mul (2 * a)),
      integral_const_mul, integral_const_mul, integral_const_mul, hmul_eq]; ring
  rw [strongConvexOn_iff_convex]
  let G : ℝ → ℝ := fun y ↦ a * h₂ y - 2 * a * (∫ ω, D ω ∂μ) * y +
      a * (∫ ω, D ω ^ 2 ∂μ) - (2 * a) / 2 * y ^ 2
  have hG_congr : EqOn (fun y ↦ H y - (2 * a) / 2 * ‖y‖ ^ 2) G (Icc 0 yBar) := fun y hy ↦ by
    simp only [G, hH_eq y hy, Real.norm_eq_abs, sq_abs]
  have hd_G_on : ∀ y ∈ Ioo 0 yBar,
      HasDerivAt G (2 * a * (capTransformInv μ Z xBar y - y) - 2 * a * ∫ ω, D ω ∂μ) y := by
    intro y hy
    have hd1 := (hasDerivAt_integral_min_capTransformInv_sq hZ_meas hZ_nonneg hZ_int hZ_sq
      hxBar hZ_tail hy.2).const_mul a
    have hd2 : HasDerivAt (fun u : ℝ ↦ 2 * a * (∫ ω, D ω ∂μ) * u) (2 * a * ∫ ω, D ω ∂μ) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * a * ∫ ω, D ω ∂μ)
    have hd4 : HasDerivAt (fun u : ℝ ↦ (2 * a) / 2 * u ^ 2) (2 * a * y) y := by
      convert (hasDerivAt_pow 2 y).const_mul ((2 * a) / 2) using 1; ring
    convert ((hd1.sub hd2).add (hasDerivAt_const y (a * ∫ ω, D ω ^ 2 ∂μ))).sub hd4 using 1; ring
  refine (MonotoneOn.convexOn_of_deriv (convex_Icc 0 yBar) ?_ ?_ ?_).congr hG_congr.symm
  · obtain ⟨_, _, hmaps⟩ := capTransformInv_bijOn hZ_meas hZ_nonneg hZ_int hxBar hZ_tail
    let K : ℝ≥0 := ⟨2 * xBar, by positivity⟩
    have hcont_h₂ : ContinuousOn h₂ (Icc 0 yBar) :=
      (LipschitzOnWith.of_dist_le_mul (K := K) fun y₁ hy₁ y₂ hy₂ ↦ by
        wlog h12 : y₁ ≤ y₂ generalizing y₁ y₂
        · rw [dist_comm, dist_comm y₁ y₂]; exact this y₂ hy₂ y₁ hy₁ (le_of_not_ge h12)
        rw [Real.dist_eq, Real.dist_eq]
        obtain ⟨hlo, hhi⟩ := integral_min_sq_sub_sandwich hZ_meas hZ_nonneg hZ_int hZ_sq hxBar
          hZ_tail hy₂.2 h12
        change 2 * capTransformInv μ Z xBar y₁ * (y₂ - y₁) ≤ h₂ y₂ - h₂ y₁ at hlo
        change h₂ y₂ - h₂ y₁ ≤ 2 * capTransformInv μ Z xBar y₂ * (y₂ - y₁) at hhi
        rw [abs_sub_comm, abs_of_nonneg (le_trans (mul_nonneg (by linarith [(hmaps hy₁).1])
          (sub_nonneg.mpr h12)) hlo), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
        exact hhi.trans (mul_le_mul_of_nonneg_right
          (by change 2 * capTransformInv μ Z xBar y₂ ≤ 2 * xBar; linarith [(hmaps hy₂).2])
          (sub_nonneg.mpr h12))).continuousOn
    fun_prop
  · intro y hy; rw [interior_Icc] at hy
    exact (hd_G_on y hy).differentiableAt.differentiableWithinAt
  · intro y₁ hy₁ y₂ hy₂ h12; rw [interior_Icc] at hy₁ hy₂
    rw [(hd_G_on y₁ hy₁).deriv, (hd_G_on y₂ hy₂).deriv]
    have hb := (capTransformInv_sub_bounds_on_Iic hZ_meas hZ_nonneg hZ_int hxBar hZ_tail
      hy₂.2.le h12).1
    linarith [mul_le_mul_of_nonneg_left (show capTransformInv μ Z xBar y₁ - y₁ ≤
      capTransformInv μ Z xBar y₂ - y₂ by linarith) (by positivity : 0 ≤ 2 * a)]
end CapTransformInvProps

private lemma capTransform_sub_sandwich {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_int : Integrable Z μ)
    {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) :
    (1 - cdf (μ.map Z) x₂) * (x₂ - x₁) ≤ capTransform μ Z x₂ - capTransform μ Z x₁ ∧
      capTransform μ Z x₂ - capTransform μ Z x₁ ≤ (1 - cdf (μ.map Z) x₁) * (x₂ - x₁) := by
  have hint1 := integrable_min_const hZ_int x₁
  have hint2 := integrable_min_const hZ_int x₂
  rw [capTransform, capTransform, ← integral_sub hint2 hint1]
  have hcdf_eq : ∀ u : ℝ, 1 - cdf (μ.map Z) u = μ.real {ω | u < Z ω} := fun u ↦ by
    rw [cdf_eq_real, map_measureReal_apply hZ_meas measurableSet_Iic,
      ← probReal_compl_eq_one_sub (hZ_meas measurableSet_Iic)]
    exact congrArg μ.real (by ext ω; simp)
  rw [hcdf_eq x₁, hcdf_eq x₂]
  refine ⟨?_, ?_⟩
  · have hm : MeasurableSet {ω | x₂ < Z ω} := measurableSet_lt measurable_const hZ_meas
    have hle := integral_mono ((integrable_const (x₂ - x₁)).indicator hm) (hint2.sub hint1)
      fun ω ↦ by
        rw [Pi.sub_apply]; by_cases hω : x₂ < Z ω
        · rw [indicator_of_mem hω, min_eq_left hω.le, min_eq_left (h12.trans hω.le)]
        · rw [indicator_of_notMem hω]; exact (min_sub_min_bounds h12).1
    exact (by simpa [integral_indicator_const _ hm, smul_eq_mul] using hle)
  · have hm : MeasurableSet {ω | x₁ < Z ω} := measurableSet_lt measurable_const hZ_meas
    have hle := integral_mono (hint2.sub hint1) ((integrable_const (x₂ - x₁)).indicator hm)
      fun ω ↦ by
        rw [Pi.sub_apply]; by_cases hω : x₁ < Z ω
        · rw [indicator_of_mem hω]; exact (min_sub_min_bounds h12).2
        · rw [indicator_of_notMem hω]; push Not at hω
          rw [min_eq_right (hω.trans h12), min_eq_right hω, sub_self]
    exact (by simpa [integral_indicator_const _ hm, smul_eq_mul] using hle)

/-- Derivative of `capTransform μ Z` when `Z` has continuous CDF (`\label{appendix:app2}`). -/
theorem hasDerivAt_capTransform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_int : Integrable Z μ)
    (hZ_cont : Continuous (cdf (μ.map Z))) (x : ℝ) :
    HasDerivAt (capTransform μ Z) (1 - cdf (μ.map Z) x) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      min (1 - cdf (μ.map Z) x) (1 - cdf (μ.map Z) (x + t)) ≤
        t⁻¹ * (capTransform μ Z (x + t) - capTransform μ Z x) ∧
      t⁻¹ * (capTransform μ Z (x + t) - capTransform μ Z x) ≤
        max (1 - cdf (μ.map Z) x) (1 - cdf (μ.map Z) (x + t)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_ne : t ≠ 0 := ht
    rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
    · obtain ⟨hlo, hhi⟩ := capTransform_sub_sandwich hZ_meas hZ_int (by linarith : x + t ≤ x)
      have hquot : t⁻¹ * (capTransform μ Z (x + t) - capTransform μ Z x) =
          (-t)⁻¹ * (capTransform μ Z x - capTransform μ Z (x + t)) := by
        field_simp [ht_ne]; ring
      have hnp : 0 ≤ (-t)⁻¹ := inv_nonneg.mpr (neg_nonneg.mpr ht_neg.le)
      refine ⟨le_trans (min_le_left _ _) ?_, le_trans ?_ (le_max_right _ _)⟩
      · rw [hquot]
        exact (by field_simp [ht_ne]; ring : 1 - cdf (μ.map Z) x =
          (-t)⁻¹ * ((1 - cdf (μ.map Z) x) * (x - (x + t)))).trans_le
          (mul_le_mul_of_nonneg_left hlo hnp)
      · rw [hquot]
        exact (mul_le_mul_of_nonneg_left hhi hnp).trans_eq (by field_simp [ht_ne]; ring)
    · obtain ⟨hlo, hhi⟩ := capTransform_sub_sandwich hZ_meas hZ_int (by linarith : x ≤ x + t)
      have htp : 0 ≤ t⁻¹ := inv_nonneg.mpr ht_pos.le
      refine ⟨le_trans (min_le_right _ _) ?_, le_trans ?_ (le_max_left _ _)⟩
      · exact (by field_simp [ht_ne]; ring : 1 - cdf (μ.map Z) (x + t) =
          t⁻¹ * ((1 - cdf (μ.map Z) (x + t)) * (x + t - x))).trans_le
          (mul_le_mul_of_nonneg_left hlo htp)
      · exact (mul_le_mul_of_nonneg_left hhi htp).trans_eq (by field_simp [ht_ne]; ring)
  have htend : Tendsto (fun t : ℝ ↦ 1 - cdf (μ.map Z) (x + t)) (𝓝[≠] 0)
      (𝓝 (1 - cdf (μ.map Z) x)) := by
    have hc : Continuous (fun t : ℝ ↦ 1 - cdf (μ.map Z) (x + t)) :=
      continuous_const.sub (hZ_cont.comp (continuous_const.add continuous_id))
    simpa [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := 1 - cdf (μ.map Z) x)).min htend)
    (by simpa using (tendsto_const_nhds (x := 1 - cdf (μ.map Z) x)).max htend)
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

private lemma one_sub_cdf_xBar_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {xBar : ℝ} (hZ_meas : Measurable Z)
    (hZ_cont : Continuous (cdf (μ.map Z))) :
    1 - cdf (μ.map Z) xBar = μ.real {ω | xBar ≤ Z ω} := by
  have hsingleton : (μ.map Z) {xBar} = 0 := by
    rw [← measure_cdf (μ.map Z), StieltjesFunction.measure_singleton,
      hZ_cont.continuousWithinAt.leftLim_eq, sub_self, ENNReal.ofReal_zero]
  rw [cdf_eq_real, map_measureReal_apply hZ_meas measurableSet_Iic,
    ← probReal_compl_eq_one_sub (s := Z ⁻¹' Iic xBar) (hZ_meas measurableSet_Iic)]
  have hcompl : (Z ⁻¹' Iic xBar)ᶜ = {ω | xBar < Z ω} := by ext ω; simp
  rw [hcompl]
  have hle1 : μ.real {ω | xBar < Z ω} ≤ μ.real {ω | xBar ≤ Z ω} :=
    measureReal_mono fun _ (h : xBar < Z _) ↦ le_of_lt h
  have hsub : {ω | xBar ≤ Z ω} ⊆ {ω | xBar < Z ω} ∪ Z ⁻¹' {xBar} := fun ω (hω : xBar ≤ Z ω) ↦ by
    rcases lt_or_eq_of_le hω with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (by simp [heq])
  have hzero_eq : μ.real (Z ⁻¹' {xBar}) = 0 := by
    rw [← map_measureReal_apply hZ_meas (measurableSet_singleton xBar),
      measureReal_def, hsingleton, ENNReal.toReal_zero]
  have hle2 : μ.real {ω | xBar ≤ Z ω} ≤ μ.real {ω | xBar < Z ω} := by
    calc μ.real {ω | xBar ≤ Z ω}
        ≤ μ.real ({ω | xBar < Z ω} ∪ Z ⁻¹' {xBar}) := measureReal_mono hsub
      _ ≤ μ.real {ω | xBar < Z ω} + μ.real (Z ⁻¹' {xBar}) := measureReal_union_le _ _
      _ = μ.real {ω | xBar < Z ω} := by rw [hzero_eq, add_zero]
  exact le_antisymm hle1 hle2

/-- Derivative of `capTransformInv μ Z xBar` on the full closed image
`[0, capTransform μ Z xBar]` (`\label{appendix:app2}`). -/
theorem hasDerivAt_capTransformInv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {xBar : ℝ} (hZ_meas : Measurable Z)
    (hZ_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Z ω) (hZ_int : Integrable Z μ) (hxBar : 0 < xBar)
    (hZ_cont : Continuous (cdf (μ.map Z))) (hZ_tail : 0 < μ.real {ω | xBar ≤ Z ω})
    {u : ℝ} (hu : u ∈ Icc 0 (capTransform μ Z xBar)) :
    HasDerivAt (capTransformInv μ Z xBar)
      (1 - cdf (μ.map Z) (capTransformInv μ Z xBar u))⁻¹ u := by
  let φ := capTransform μ Z
  let φInv := capTransformInv μ Z xBar
  set yBar := φ xBar
  have hφ0 : φ 0 = 0 := capTransform_zero_of_ae_nonneg hZ_nonneg
  obtain ⟨hL, hR, hMaps⟩ := capTransformInv_bijOn hZ_meas hZ_nonneg hZ_int hxBar hZ_tail
  have hcont_inv := capTransformInv_continuous hZ_meas hZ_nonneg hZ_int hxBar hZ_tail
  have hY_pos : 0 < yBar := by
    have hb := (capTransform_sub_bounds hZ_meas hZ_int hxBar.le le_rfl).1
    rw [capTransform_zero_of_ae_nonneg hZ_nonneg, sub_zero, sub_zero] at hb
    exact lt_of_lt_of_le (mul_pos hZ_tail hxBar) hb
  have hcdf_xBar := one_sub_cdf_xBar_eq (xBar := xBar) hZ_meas hZ_cont
  have hpos_d : ∀ y ∈ Icc 0 yBar, μ.real {ω | xBar ≤ Z ω} ≤ 1 - cdf (μ.map Z) (φInv y) := by
    intro y hy
    rw [← hcdf_xBar]
    exact sub_le_sub_left (monotone_cdf (μ.map Z) (hMaps hy).2) 1
  rcases hu.1.eq_or_lt with rfl | hu_pos
  · have hφInv0 : φInv 0 = 0 := by simp [φInv, capTransformInv]
    have hcdf0 : cdf (μ.map Z) 0 = 0 := by
      have hneg : ∀ t : ℝ, t < 0 → cdf (μ.map Z) t = 0 := fun t ht ↦ by
        have hsub : Z ⁻¹' Iic t ⊆ {ω | ¬ (0 ≤ Z ω)} := fun ω hω h0 ↦
          not_lt.mpr (h0.trans hω) ht
        have hzero : μ (Z ⁻¹' Iic t) = 0 := measure_mono_null hsub (ae_iff.mp hZ_nonneg)
        rw [cdf_eq_real, map_measureReal_apply hZ_meas measurableSet_Iic, measureReal_def, hzero,
          ENNReal.toReal_zero]
      have hlim : Tendsto (fun t : ℝ ↦ cdf (μ.map Z) t) (𝓝[<] 0) (𝓝 (cdf (μ.map Z) 0)) :=
        hZ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim0 : Tendsto (fun t : ℝ ↦ cdf (μ.map Z) t) (𝓝[<] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hneg t ht).symm)
      exact tendsto_nhds_unique hlim hlim0
    change HasDerivAt φInv (1 - cdf (μ.map Z) (φInv 0))⁻¹ 0
    rw [hφInv0, hcdf0, sub_zero, inv_one]
    have hleft : HasDerivWithinAt φInv 1 (Iic 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr
        (fun y hy ↦ by simp [φInv, capTransformInv, show y ≤ 0 from hy]) hφInv0
    have hright : HasDerivWithinAt φInv 1 (Ici 0) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have hsdiff : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext y; simp [lt_iff_le_and_ne, eq_comm]
      rw [hsdiff]
      have hbound : ∀ᶠ y in 𝓝[>] (0 : ℝ),
          1 ≤ slope φInv 0 y ∧ slope φInv 0 y ≤ (1 - cdf (μ.map Z) (φInv y))⁻¹ := by
        filter_upwards [Ioo_mem_nhdsGT hY_pos] with y hy
        have hy_Icc : y ∈ Icc 0 yBar := Ioo_subset_Icc_self hy
        have hx_nonneg : 0 ≤ φInv y := (hMaps hy_Icc).1
        have hy_eq : φ (φInv y) = y := hR hy_Icc
        obtain ⟨hlo, hhi⟩ := capTransform_sub_sandwich hZ_meas hZ_int hx_nonneg
        change (1 - cdf (μ.map Z) (φInv y)) * (φInv y - 0) ≤ φ (φInv y) - φ 0 at hlo
        change φ (φInv y) - φ 0 ≤ (1 - cdf (μ.map Z) 0) * (φInv y - 0) at hhi
        rw [hφ0, hy_eq, sub_zero, sub_zero] at hlo hhi
        rw [hcdf0, sub_zero, one_mul] at hhi
        have hder_pos : 0 < 1 - cdf (μ.map Z) (φInv y) :=
          lt_of_lt_of_le hZ_tail (hpos_d y hy_Icc)
        have hslope_eq : slope φInv 0 y = y⁻¹ * φInv y := by
          simp [slope_def_field, hφInv0, div_eq_inv_mul]
        rw [hslope_eq]
        refine ⟨?_, ?_⟩
        · exact (inv_mul_cancel₀ hy.1.ne').symm.le.trans
            (mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hy.1.le))
        · have hdiv : φInv y ≤ (1 - cdf (μ.map Z) (φInv y))⁻¹ * y := by
            have hmul := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hder_pos.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hder_pos.ne', one_mul] at hmul
          calc y⁻¹ * φInv y
              ≤ y⁻¹ * ((1 - cdf (μ.map Z) (φInv y))⁻¹ * y) :=
                mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hy.1.le)
            _ = (1 - cdf (μ.map Z) (φInv y))⁻¹ := by field_simp [hy.1.ne']
      have htend_hi : Tendsto (fun y ↦ (1 - cdf (μ.map Z) (φInv y))⁻¹) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun y ↦ 1 - cdf (μ.map Z) (φInv y)) :=
          continuous_const.sub (hZ_cont.comp hcont_inv)
        have hne : 1 - cdf (μ.map Z) (φInv 0) ≠ 0 := by
          rw [hφInv0, hcdf0, sub_zero]; exact one_ne_zero
        have ht : Tendsto (fun y ↦ (1 - cdf (μ.map Z) (φInv y))⁻¹) (𝓝 0)
            (𝓝 (1 - cdf (μ.map Z) (φInv 0))⁻¹) := (hc.continuousAt.inv₀ hne).tendsto
        rw [hφInv0, hcdf0, sub_zero, inv_one] at ht
        exact ht.mono_left nhdsWithin_le_nhds
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_hi
        (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
    have hunion := hleft.union hright
    rw [Iic_union_Ici] at hunion
    exact hunion.hasDerivAt univ_mem
  · rcases hu.2.eq_or_lt with rfl | hu_lt
    · have hφInv_yBar : φInv yBar = xBar := hL ⟨hxBar.le, le_rfl⟩
      change HasDerivAt φInv (1 - cdf (μ.map Z) (φInv yBar))⁻¹ yBar
      rw [hφInv_yBar, hcdf_xBar]
      set c := (μ.real {ω | xBar ≤ Z ω})⁻¹
      have hright : HasDerivWithinAt φInv c (Ici yBar) yBar := by
        have haff : HasDerivAt (fun y : ℝ ↦ xBar + c * (y - yBar)) c yBar := by
          simpa using (((hasDerivAt_id yBar).sub_const yBar).const_mul c).const_add xBar
        refine haff.hasDerivWithinAt.congr (fun y hy ↦ ?_) (by simp [hφInv_yBar])
        rcases (show yBar ≤ y from hy).eq_or_lt with rfl | hgt
        · simp [hφInv_yBar]
        · rw [show φInv y = capTransformInv μ Z xBar y from rfl, capTransformInv_def]
          dsimp only [yBar, φ] at hgt
          split_ifs
          · linarith
          · linarith
          · rfl
      have hleft : HasDerivWithinAt φInv c (Iic yBar) yBar := by
        rw [hasDerivWithinAt_iff_tendsto_slope]
        have hsdiff : Iic yBar \ {yBar} = Iio yBar := by ext y; simp [lt_iff_le_and_ne]
        rw [hsdiff]
        have hbound : ∀ᶠ y in 𝓝[<] yBar,
            (1 - cdf (μ.map Z) (φInv y))⁻¹ ≤ slope φInv yBar y ∧ slope φInv yBar y ≤ c := by
          filter_upwards [Ioo_mem_nhdsLT hY_pos] with y hy
          have hy_Icc : y ∈ Icc 0 yBar := Ioo_subset_Icc_self hy
          have hx_le : φInv y ≤ xBar := (hMaps hy_Icc).2
          have hy_eq : φ (φInv y) = y := hR hy_Icc
          obtain ⟨hlo, hhi⟩ := capTransform_sub_sandwich hZ_meas hZ_int hx_le
          change (1 - cdf (μ.map Z) xBar) * (xBar - φInv y) ≤ yBar - φ (φInv y) at hlo
          change yBar - φ (φInv y) ≤ (1 - cdf (μ.map Z) (φInv y)) * (xBar - φInv y) at hhi
          rw [hy_eq] at hlo hhi
          rw [hcdf_xBar] at hlo
          have hder_pos : 0 < 1 - cdf (μ.map Z) (φInv y) :=
            lt_of_lt_of_le hZ_tail (hpos_d y hy_Icc)
          have hdy_pos : 0 < yBar - y := sub_pos.mpr hy.2
          have hslope_eq : slope φInv yBar y = (yBar - y)⁻¹ * (xBar - φInv y) := by
            rw [slope_def_field, hφInv_yBar]
            have hne : y - yBar ≠ 0 := sub_ne_zero.mpr hy.2.ne
            field_simp [hne]; ring
          rw [hslope_eq]
          refine ⟨?_, ?_⟩
          · have hdiv : (1 - cdf (μ.map Z) (φInv y))⁻¹ * (yBar - y) ≤ xBar - φInv y := by
              rw [← inv_mul_cancel_left₀ hder_pos.ne' (xBar - φInv y)]
              exact mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hder_pos.le)
            calc (1 - cdf (μ.map Z) (φInv y))⁻¹
                = (yBar - y)⁻¹ * ((1 - cdf (μ.map Z) (φInv y))⁻¹ * (yBar - y)) := by
                  field_simp [hdy_pos.ne']
              _ ≤ (yBar - y)⁻¹ * (xBar - φInv y) :=
                  mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hdy_pos.le)
          · have hdiv : xBar - φInv y ≤ c * (yBar - y) := by
              have hmul := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hZ_tail.le)
              rwa [← mul_assoc, inv_mul_cancel₀ hZ_tail.ne', one_mul] at hmul
            calc (yBar - y)⁻¹ * (xBar - φInv y)
                ≤ (yBar - y)⁻¹ * (c * (yBar - y)) :=
                  mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hdy_pos.le)
              _ = c := by field_simp [hdy_pos.ne']
        have htend_lo : Tendsto (fun y ↦ (1 - cdf (μ.map Z) (φInv y))⁻¹) (𝓝[<] yBar) (𝓝 c) := by
          have hc : Continuous (fun y ↦ 1 - cdf (μ.map Z) (φInv y)) :=
            continuous_const.sub (hZ_cont.comp hcont_inv)
          have hne : 1 - cdf (μ.map Z) (φInv yBar) ≠ 0 := by
            rw [hφInv_yBar, hcdf_xBar]; exact hZ_tail.ne'
          have ht : Tendsto (fun y ↦ (1 - cdf (μ.map Z) (φInv y))⁻¹) (𝓝 yBar)
              (𝓝 (1 - cdf (μ.map Z) (φInv yBar))⁻¹) := (hc.continuousAt.inv₀ hne).tendsto
          rw [hφInv_yBar, hcdf_xBar] at ht
          exact ht.mono_left nhdsWithin_le_nhds
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo tendsto_const_nhds
          (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
      have hunion := hleft.union hright
      rw [Iic_union_Ici] at hunion
      exact hunion.hasDerivAt univ_mem
    · have hu_Ioo : u ∈ Ioo 0 yBar := ⟨hu_pos, hu_lt⟩
      have hder_pos : 0 < 1 - cdf (μ.map Z) (φInv u) :=
        lt_of_lt_of_le hZ_tail (hpos_d u hu)
      have hd_phi : HasDerivAt φ (1 - cdf (μ.map Z) (φInv u)) (φInv u) :=
        hasDerivAt_capTransform hZ_meas hZ_int hZ_cont (φInv u)
      have hleft_inv : ∀ᶠ y in 𝓝 u, φ (φInv y) = y := by
        filter_upwards [Ioo_mem_nhds hu_Ioo.1 hu_Ioo.2] with y hy
        exact hR (Ioo_subset_Icc_self hy)
      exact hd_phi.of_local_left_inverse hcont_inv.continuousAt hder_pos.ne' hleft_inv

/-- The random-capacity procurement objective
`f x = ∫ ω, a * (min x (Z ω) - D ω) ^ 2 ∂μ` satisfies `IsTransformedStronglyConvex` on
`[0, xBar]` with `γ = 2 * a` and `c = (μ.real {ω | xBar ≤ Z ω})⁻¹` (`\label{appendix:app2}`). -/
theorem isTransformedStronglyConvex_capObj {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a xBar : ℝ} (ha : 0 < a) (hxBar : 0 < xBar)
    {Z D : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Z ω)
    (hZ_int : Integrable Z μ) (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) μ)
    (hZ_cont : Continuous (cdf (μ.map Z))) (hZ_tail : 0 < μ.real {ω | xBar ≤ Z ω})
    (hDZ : IndepFun D Z μ) (hD_int : Integrable D μ) (hD_sq : Integrable (fun ω ↦ D ω ^ 2) μ) :
    IsTransformedStronglyConvex (Icc 0 xBar)
      (fun x ↦ ∫ ω, a * (min x (Z ω) - D ω) ^ 2 ∂μ) (2 * a) (μ.real {ω | xBar ≤ Z ω})⁻¹ := by
  let φ := capTransform μ Z
  let φInv := capTransformInv μ Z xBar
  obtain ⟨hL, hR, hMaps⟩ := capTransformInv_bijOn hZ_meas hZ_nonneg hZ_int hxBar hZ_tail
  have hmono : MonotoneOn φ (Icc 0 xBar) := fun x₁ _ x₂ hx₂ h12 ↦ by
    linarith [(capTransform_sub_bounds hZ_meas hZ_int h12 hx₂.2).1,
      mul_nonneg hZ_tail.le (sub_nonneg.mpr h12)]
  have hφ0 : φ 0 = 0 := capTransform_zero_of_ae_nonneg hZ_nonneg
  have himg_eq : φ '' Icc 0 xBar = Icc 0 (φ xBar) := by
    refine Subset.antisymm ?_ fun u hu ↦ ⟨φInv u, hMaps hu, hR hu⟩
    rintro u ⟨x, hx, rfl⟩
    exact ⟨hφ0 ▸ hmono ⟨le_rfl, hxBar.le⟩ hx hx.1, hmono hx ⟨hxBar.le, le_rfl⟩ hx.2⟩
  have hSC_all := strongConvexOn_capTransformedObj ha hZ_meas hZ_nonneg hZ_int hZ_sq hxBar
    hZ_tail hDZ hD_int hD_sq
  have hSC : StrongConvexOn (φ '' Icc 0 xBar) (2 * a)
      ((fun x ↦ ∫ ω, a * (min x (Z ω) - D ω) ^ 2 ∂μ) ∘ φInv) := by
    rw [himg_eq]; exact hSC_all
  have hcdf_xBar := one_sub_cdf_xBar_eq (xBar := xBar) hZ_meas hZ_cont
  have hc_pos : 0 < (μ.real {ω | xBar ≤ Z ω})⁻¹ := inv_pos.mpr hZ_tail
  let J : ℝ → ℝ →L[ℝ] ℝ := fun u ↦ (1 - cdf (μ.map Z) (φInv u))⁻¹ • ContinuousLinearMap.id ℝ ℝ
  refine ⟨by positivity, hc_pos, φ, φInv, J, hL, fun u hu ↦ ?_, hSC⟩
  rw [himg_eq] at hu
  have hpos_d : μ.real {ω | xBar ≤ Z ω} ≤ 1 - cdf (μ.map Z) (φInv u) := by
    rw [← hcdf_xBar]
    exact sub_le_sub_left (monotone_cdf (μ.map Z) (hMaps hu).2) 1
  have hder_pos : 0 < 1 - cdf (μ.map Z) (φInv u) := lt_of_lt_of_le hZ_tail hpos_d
  have hder_inv : HasDerivAt φInv (1 - cdf (μ.map Z) (φInv u))⁻¹ u :=
    hasDerivAt_capTransformInv hZ_meas hZ_nonneg hZ_int hxBar hZ_cont hZ_tail hu
  refine ⟨?_, ?_⟩
  · have hfderiv := hder_inv.hasFDerivAt
    convert hfderiv using 1; ext; simp [J, smul_eq_mul, mul_comm]
  · have hnorm_id : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 :=
      (ContinuousLinearMap.id ℝ ℝ).opNorm_le_bound zero_le_one fun x ↦ by simp
    calc ‖J u‖ = |(1 - cdf (μ.map Z) (φInv u))⁻¹| * ‖ContinuousLinearMap.id ℝ ℝ‖ := by
          simp [J, norm_smul, Real.norm_eq_abs]
      _ ≤ (1 - cdf (μ.map Z) (φInv u))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hnorm_id (abs_nonneg _) |>.trans_eq
            (by rw [abs_of_pos (inv_pos.mpr hder_pos)])
      _ ≤ (μ.real {ω | xBar ≤ Z ω})⁻¹ := by
          rw [mul_one]; exact (inv_le_inv₀ hder_pos hZ_tail).mpr hpos_d

/-- PL inequality for the non-convex random-capacity procurement problem on `[0, xBar]`
(`\label{appendix:app2}`). -/
theorem capObj_pl_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a xBar : ℝ} (ha : 0 < a) (hxBar : 0 < xBar)
    {Z D : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Z ω)
    (hZ_int : Integrable Z μ) (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) μ)
    (hZ_cont : Continuous (cdf (μ.map Z))) (hZ_tail : 0 < μ.real {ω | xBar ≤ Z ω})
    (hDZ : IndepFun D Z μ) (hD_int : Integrable D μ) (hD_sq : Integrable (fun ω ↦ D ω ^ 2) μ)
    {x xStar : ℝ} (hx : x ∈ Icc 0 xBar) (hxStar : xStar ∈ Icc 0 xBar) {gx : ℝ}
    (hg : HasGradientAt (fun z ↦ ∫ ω, a * (min z (Z ω) - D ω) ^ 2 ∂μ) gx x) :
    (∫ ω, a * (min x (Z ω) - D ω) ^ 2 ∂μ) - (∫ ω, a * (min xStar (Z ω) - D ω) ^ 2 ∂μ) ≤
      ((μ.real {ω | xBar ≤ Z ω})⁻¹ ^ 2 / (4 * a)) * gx ^ 2 := by
  have htsc := isTransformedStronglyConvex_capObj ha hxBar hZ_meas hZ_nonneg hZ_int hZ_sq
    hZ_cont hZ_tail hDZ hD_int hD_sq
  have hpl := htsc.pl_inequality hx hxStar hg
  rw [Real.norm_eq_abs, sq_abs] at hpl
  convert hpl using 2; ring

/-- Counterexample showing `Continuous (cdf (μ.map Z))` cannot be omitted in
`hasDerivAt_capTransform`, `isTransformedStronglyConvex_capObj`, or `capObj_pl_inequality`:
for `Z ≡ 1 / 2` under `Measure.dirac ()`, `capTransform μ Z x = min x (1 / 2)` fails to be
differentiable at `x = 1 / 2`. -/
theorem not_differentiableAt_capTransform_atomic :
    ¬ DifferentiableAt ℝ (capTransform (Measure.dirac ()) (fun _ : Unit ↦ (1 / 2 : ℝ)))
      (1 / 2) := by
  intro hdiff
  let f : ℝ → ℝ := capTransform (Measure.dirac ()) (fun _ : Unit ↦ (1 / 2 : ℝ))
  have hf_eq : ∀ x : ℝ, f x = min x (1 / 2) := fun x ↦ by
    dsimp only [f]; rw [capTransform_def, integral_const, probReal_univ, one_smul]
  have hd : HasDerivAt f (deriv f (1 / 2)) (1 / 2) := hdiff.hasDerivAt
  have h1 : HasDerivWithinAt f 1 (Iic (1 / 2)) (1 / 2) :=
    (hasDerivAt_id (1 / 2 : ℝ)).hasDerivWithinAt.congr
      (fun x hx ↦ by rw [hf_eq, min_eq_left hx]; rfl) (by rw [hf_eq, min_eq_left le_rfl]; rfl)
  have h0 : HasDerivWithinAt f 0 (Ici (1 / 2)) (1 / 2) :=
    (hasDerivAt_const (1 / 2 : ℝ) (1 / 2 : ℝ)).hasDerivWithinAt.congr
      (fun x hx ↦ by rw [hf_eq, min_eq_right hx]) (by rw [hf_eq, min_eq_right le_rfl])
  have hd1 : deriv f (1 / 2) = 1 :=
    (uniqueDiffWithinAt_Iic (1 / 2 : ℝ)).eq_deriv _ hd.hasDerivWithinAt h1
  have hd0 : deriv f (1 / 2) = 0 :=
    (uniqueDiffWithinAt_Ici (1 / 2 : ℝ)).eq_deriv _ hd.hasDerivWithinAt h0
  linarith

end SupplyUncertainty

/-! ### 4. Random-Yield Procurement Problem -/
section RandomYield

/-- Random-yield quadratic procurement loss `F(x, d, z) = a * (z * x - d) ^ 2`. -/
def yieldLoss (a x d z : ℝ) : ℝ := a * (z * x - d) ^ 2
lemma yieldLoss_def (a x d z : ℝ) : yieldLoss a x d z = a * (z * x - d) ^ 2 := rfl

/-- Samplewise x-derivative `2 * a * z * (z * x - d)` of `yieldLoss a x d z`. -/
def yieldGrad (a x d z : ℝ) : ℝ := 2 * a * z * (z * x - d)
lemma yieldGrad_def (a x d z : ℝ) : yieldGrad a x d z = 2 * a * z * (z * x - d) := rfl

private lemma yieldObj_eq_decomp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : ℝ} {Z D : Ω → ℝ} (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) μ)
    (hD_sq : Integrable (fun ω ↦ D ω ^ 2) μ) (hZD : Integrable (fun ω ↦ Z ω * D ω) μ)
    (x : ℝ) :
    ∫ ω, yieldLoss a x (D ω) (Z ω) ∂μ =
      a * (∫ ω, Z ω ^ 2 ∂μ) * x ^ 2 - 2 * a * (∫ ω, Z ω * D ω ∂μ) * x +
        a * ∫ ω, D ω ^ 2 ∂μ := by
  have hexp : (fun ω ↦ yieldLoss a x (D ω) (Z ω)) =
      fun ω ↦ ((a * x ^ 2) * Z ω ^ 2 - (2 * a * x) * (Z ω * D ω)) + a * D ω ^ 2 := by
    ext ω; rw [yieldLoss]; ring
  have hint_sub : Integrable (fun ω ↦ (a * x ^ 2) * Z ω ^ 2 - (2 * a * x) * (Z ω * D ω)) μ :=
    (hZ_sq.const_mul _).sub (hZD.const_mul _)
  rw [hexp, integral_add hint_sub (hD_sq.const_mul a),
    integral_sub (hZ_sq.const_mul _) (hZD.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]; ring

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ_int : Integrable Z μ)
    (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) μ) :
    (∫ ω, Z ω ∂μ) ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂μ := by
  set m := ∫ ω, Z ω ∂μ
  have hnonneg : 0 ≤ ∫ ω, (Z ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (Z ω - m) ^ 2) = fun ω ↦ (Z ω ^ 2 - (2 * m) * Z ω) + m ^ 2 := by
    ext ω; ring
  have hsub : Integrable (fun ω ↦ Z ω ^ 2 - (2 * m) * Z ω) μ :=
    hZ_sq.sub (hZ_int.const_mul (2 * m))
  rw [hexp, integral_add hsub (integrable_const (m ^ 2)),
    show ∫ ω, (Z ω ^ 2 - (2 * m) * Z ω) ∂μ = (∫ ω, Z ω ^ 2 ∂μ) - ∫ ω, (2 * m) * Z ω ∂μ from
      integral_sub hZ_sq (hZ_int.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnonneg
  linarith

/-- Under random yield `Z`, the expected quadratic procurement objective
`x ↦ ∫ ω, yieldLoss a x (D ω) (Z ω) ∂μ` is `(2 * a * ∫ ω, Z ω ^ 2 ∂μ)`-strongly convex
on `[0, xBar]` (`\label{appendix:app2}`). -/
theorem strongConvexOn_yieldObj {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a xBar : ℝ} {Z D : Ω → ℝ}
    (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) μ) (hD_sq : Integrable (fun ω ↦ D ω ^ 2) μ)
    (hZD : Integrable (fun ω ↦ Z ω * D ω) μ) :
    StrongConvexOn (Icc 0 xBar) (2 * a * ∫ ω, Z ω ^ 2 ∂μ)
      (fun x ↦ ∫ ω, yieldLoss a x (D ω) (Z ω) ∂μ) := by
  rw [strongConvexOn_iff_convex]
  let G : ℝ → ℝ := fun x ↦ -2 * a * (∫ ω, Z ω * D ω ∂μ) * x + a * ∫ ω, D ω ^ 2 ∂μ
  have hcongr : EqOn
      (fun x ↦ (∫ ω, yieldLoss a x (D ω) (Z ω) ∂μ) - (2 * a * ∫ ω, Z ω ^ 2 ∂μ) / 2 * ‖x‖ ^ 2)
      G (Icc 0 xBar) := fun x _ ↦ by
    dsimp only [G]
    rw [yieldObj_eq_decomp hZ_sq hD_sq hZD x, Real.norm_eq_abs, sq_abs]; ring
  refine ConvexOn.congr (f := G) ⟨convex_Icc 0 xBar, fun x _ y _ u v _ _ huv ↦ ?_⟩ hcongr.symm
  dsimp only [G, smul_eq_mul]
  exact (by linear_combination -(a * ∫ ω, D ω ^ 2 ∂μ) * huv :
    -2 * a * (∫ ω, Z ω * D ω ∂μ) * (u * x + v * y) + a * (∫ ω, D ω ^ 2 ∂μ) = _).le

/-- By Jensen's inequality `(∫ ω, Z ω ∂μ) ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂μ`, the expected random-yield
objective is `(2 * a * (∫ ω, Z ω ∂μ) ^ 2)`-strongly convex on `[0, xBar]`
(`\label{appendix:app2}`). -/
theorem strongConvexOn_yieldObj_mean_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a xBar : ℝ} (ha : 0 ≤ a) {Z D : Ω → ℝ}
    (hZ_int : Integrable Z μ) (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) μ)
    (hD_sq : Integrable (fun ω ↦ D ω ^ 2) μ) (hZD : Integrable (fun ω ↦ Z ω * D ω) μ) :
    StrongConvexOn (Icc 0 xBar) (2 * a * (∫ ω, Z ω ∂μ) ^ 2)
      (fun x ↦ ∫ ω, yieldLoss a x (D ω) (Z ω) ∂μ) :=
  (strongConvexOn_yieldObj hZ_sq hD_sq hZD).mono
    (mul_le_mul_of_nonneg_left (sq_integral_le_integral_sq hZ_int hZ_sq) (by positivity))

private lemma yield_integrable_of_ae_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {xBar : ℝ} {Z D : Ω → ℝ} (hZ_meas : Measurable Z)
    (hD_meas : Measurable D) (hZ_mem : ∀ᵐ ω ∂μ, Z ω ∈ Icc 0 1)
    (hD_mem : ∀ᵐ ω ∂μ, D ω ∈ Icc 0 xBar) :
    Integrable Z μ ∧ Integrable (fun ω ↦ Z ω ^ 2) μ ∧ Integrable (fun ω ↦ D ω ^ 2) μ ∧
      Integrable (fun ω ↦ Z ω * D ω) μ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Integrable.of_bound hZ_meas.aestronglyMeasurable 1 (hZ_mem.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
  · exact Integrable.of_bound (hZ_meas.pow_const 2).aestronglyMeasurable 1
      (hZ_mem.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hω.1, hω.2])
  · exact Integrable.of_bound (hD_meas.pow_const 2).aestronglyMeasurable (xBar ^ 2)
      (hD_mem.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ hω.1 hω.2 2)
  · exact Integrable.of_bound (hZ_meas.mul hD_meas).aestronglyMeasurable xBar
      (hZ_mem.mp (hD_mem.mono fun ω hD hZ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hZ.1 hD.1)]
        nlinarith [hZ.1, hZ.2, hD.1, hD.2]))

/-- Bounded random-yield strong convexity corollary when `0 ≤ Z ≤ 1` a.e. and `0 ≤ D ≤ xBar` a.e.
(`\label{appendix:app2}`). -/
theorem strongConvexOn_yieldObj_of_ae_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a xBar : ℝ} (ha : 0 ≤ a) {Z D : Ω → ℝ}
    (hZ_meas : Measurable Z) (hD_meas : Measurable D) (hZ_mem : ∀ᵐ ω ∂μ, Z ω ∈ Icc 0 1)
    (hD_mem : ∀ᵐ ω ∂μ, D ω ∈ Icc 0 xBar) :
    StrongConvexOn (Icc 0 xBar) (2 * a * (∫ ω, Z ω ∂μ) ^ 2)
      (fun x ↦ ∫ ω, yieldLoss a x (D ω) (Z ω) ∂μ) := by
  obtain ⟨hZ_int, hZ_sq, hD_sq, hZD⟩ :=
    yield_integrable_of_ae_mem hZ_meas hD_meas hZ_mem hD_mem
  exact strongConvexOn_yieldObj_mean_sq ha hZ_int hZ_sq hD_sq hZD

/-- Closed-form expression for the expected random-yield gradient
`∫ ω, yieldGrad a x (D ω) (Z ω) ∂μ`. -/
lemma integral_yieldGrad_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : ℝ} {Z D : Ω → ℝ} (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) μ)
    (hZD : Integrable (fun ω ↦ Z ω * D ω) μ) (x : ℝ) :
    ∫ ω, yieldGrad a x (D ω) (Z ω) ∂μ =
      2 * a * (∫ ω, Z ω ^ 2 ∂μ) * x - 2 * a * ∫ ω, Z ω * D ω ∂μ := by
  have hexp : (fun ω ↦ yieldGrad a x (D ω) (Z ω)) =
      fun ω ↦ (2 * a * x) * Z ω ^ 2 - (2 * a) * (Z ω * D ω) := by
    ext ω; rw [yieldGrad]; ring
  rw [hexp, integral_sub (hZ_sq.const_mul _) (hZD.const_mul _),
    integral_const_mul, integral_const_mul]; ring

/-- Exact derivative of the expected random-yield procurement objective
(`\label{appendix:app2}`). -/
theorem hasDerivAt_yieldObj {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : ℝ} {Z D : Ω → ℝ} (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) μ)
    (hD_sq : Integrable (fun ω ↦ D ω ^ 2) μ) (hZD : Integrable (fun ω ↦ Z ω * D ω) μ)
    (x : ℝ) :
    HasDerivAt (fun z ↦ ∫ ω, yieldLoss a z (D ω) (Z ω) ∂μ)
      (∫ ω, yieldGrad a x (D ω) (Z ω) ∂μ) x := by
  rw [funext (yieldObj_eq_decomp hZ_sq hD_sq hZD), integral_yieldGrad_eq hZ_sq hZD]
  have hd1 : HasDerivAt (fun z : ℝ ↦ a * (∫ ω, Z ω ^ 2 ∂μ) * z ^ 2)
      (2 * a * (∫ ω, Z ω ^ 2 ∂μ) * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (a * ∫ ω, Z ω ^ 2 ∂μ) using 1; ring
  have hd2 : HasDerivAt (fun z : ℝ ↦ 2 * a * (∫ ω, Z ω * D ω ∂μ) * z)
      (2 * a * ∫ ω, Z ω * D ω ∂μ) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * a * ∫ ω, Z ω * D ω ∂μ)
  convert (hd1.sub hd2).add (hasDerivAt_const x (a * ∫ ω, D ω ^ 2 ∂μ)) using 1; ring

/-- PL inequality for the random-yield procurement problem on `[0, xBar]` when
`0 < ∫ ω, Z ω ∂μ` (`\label{subsec:app2}`, `\label{appendix:app2}`). -/
theorem yieldObj_pl_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a xBar : ℝ} (ha : 0 < a) {Z D : Ω → ℝ}
    (hZ_int : Integrable Z μ) (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) μ)
    (hD_sq : Integrable (fun ω ↦ D ω ^ 2) μ) (hZD : Integrable (fun ω ↦ Z ω * D ω) μ)
    (hZ_pos : 0 < ∫ ω, Z ω ∂μ) {x xStar : ℝ} (hx : x ∈ Icc 0 xBar)
    (hxStar : xStar ∈ Icc 0 xBar) {gx : ℝ}
    (hg : HasGradientAt (fun z ↦ ∫ ω, yieldLoss a z (D ω) (Z ω) ∂μ) gx x) :
    (∫ ω, yieldLoss a x (D ω) (Z ω) ∂μ) - (∫ ω, yieldLoss a xStar (D ω) (Z ω) ∂μ) ≤
      (4 * a * (∫ ω, Z ω ∂μ) ^ 2)⁻¹ * gx ^ 2 := by
  have hSC := strongConvexOn_yieldObj_mean_sq (xBar := xBar) ha.le hZ_int hZ_sq hD_sq hZD
  have hγ : 0 < 2 * a * (∫ ω, Z ω ∂μ) ^ 2 := by positivity
  have htsc : IsTransformedStronglyConvex (Icc 0 xBar)
      (fun z ↦ ∫ ω, yieldLoss a z (D ω) (Z ω) ∂μ) (2 * a * (∫ ω, Z ω ∂μ) ^ 2) 1 := by
    refine ⟨hγ, zero_lt_one, id, id, fun _ ↦ ContinuousLinearMap.id ℝ ℝ, fun _ _ ↦ rfl,
      fun u _ ↦ ⟨hasFDerivAt_id u, ?_⟩, ?_⟩
    · exact (ContinuousLinearMap.id ℝ ℝ).opNorm_le_bound zero_le_one fun v ↦ by simp
    · simpa [image_id] using hSC
  have hpl := htsc.pl_inequality hx hxStar hg
  rw [Real.norm_eq_abs, sq_abs] at hpl
  refine hpl.trans_eq ?_
  field_simp [ha.ne', hZ_pos.ne']; ring

/-- Constrained PL bound for the random-yield procurement problem when `xStar` minimizes
the expected objective over `[0, xBar]`. -/
theorem yieldObj_pl_inequality_of_isMinOn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a xBar : ℝ} (ha : 0 < a) {Z D : Ω → ℝ}
    (hZ_int : Integrable Z μ) (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) μ)
    (hD_sq : Integrable (fun ω ↦ D ω ^ 2) μ) (hZD : Integrable (fun ω ↦ Z ω * D ω) μ)
    (hZ_pos : 0 < ∫ ω, Z ω ∂μ) {x xStar : ℝ} (hx : x ∈ Icc 0 xBar)
    (hxStar : xStar ∈ Icc 0 xBar)
    (hMin : IsMinOn (fun z ↦ ∫ ω, yieldLoss a z (D ω) (Z ω) ∂μ) (Icc 0 xBar) xStar)
    {gx : ℝ} (hg : HasGradientAt (fun z ↦ ∫ ω, yieldLoss a z (D ω) (Z ω) ∂μ) gx x) :
    0 ≤ (∫ ω, yieldLoss a x (D ω) (Z ω) ∂μ) - (∫ ω, yieldLoss a xStar (D ω) (Z ω) ∂μ) ∧
      (∫ ω, yieldLoss a x (D ω) (Z ω) ∂μ) - (∫ ω, yieldLoss a xStar (D ω) (Z ω) ∂μ) ≤
        (4 * a * (∫ ω, Z ω ∂μ) ^ 2)⁻¹ * gx ^ 2 :=
  ⟨sub_nonneg.mpr (hMin hx), yieldObj_pl_inequality ha hZ_int hZ_sq hD_sq hZD hZ_pos
    hx hxStar hg⟩

/-- Bounded random-yield PL corollary when `0 ≤ Z ≤ 1` a.e., `0 ≤ D ≤ xBar` a.e., and
`0 < ∫ ω, Z ω ∂μ`. -/
theorem yieldObj_pl_inequality_of_ae_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a xBar : ℝ} (ha : 0 < a) {Z D : Ω → ℝ}
    (hZ_meas : Measurable Z) (hD_meas : Measurable D) (hZ_mem : ∀ᵐ ω ∂μ, Z ω ∈ Icc 0 1)
    (hD_mem : ∀ᵐ ω ∂μ, D ω ∈ Icc 0 xBar) (hZ_pos : 0 < ∫ ω, Z ω ∂μ)
    {x xStar : ℝ} (hx : x ∈ Icc 0 xBar) (hxStar : xStar ∈ Icc 0 xBar) {gx : ℝ}
    (hg : HasGradientAt (fun z ↦ ∫ ω, yieldLoss a z (D ω) (Z ω) ∂μ) gx x) :
    (∫ ω, yieldLoss a x (D ω) (Z ω) ∂μ) - (∫ ω, yieldLoss a xStar (D ω) (Z ω) ∂μ) ≤
      (4 * a * (∫ ω, Z ω ∂μ) ^ 2)⁻¹ * gx ^ 2 := by
  obtain ⟨hZ_int, hZ_sq, hD_sq, hZD⟩ :=
    yield_integrable_of_ae_mem hZ_meas hD_meas hZ_mem hD_mem
  exact yieldObj_pl_inequality ha hZ_int hZ_sq hD_sq hZD hZ_pos hx hxStar hg

end RandomYield

end Papers.arxiv_2509_18709
