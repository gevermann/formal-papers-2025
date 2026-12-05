module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bart Rosenzweig and Jonathan Stanfill,
"An elementary approach to integral inequalities involving higher order derivatives",
arXiv:2509.14513 (v1), https://arxiv.org/abs/2509.14513. Original paper copyright (c) 2025
Bart Rosenzweig, Jonathan Stanfill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_14513.MainInequality

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Trigonometric, Hyperbolic, Mixed-Weight, and Rellich Integral Inequalities

This file formalizes trigonometric, hyperbolic, mixed power-trigonometric, power-weighted Rellich,
classical Rellich, and second-order trigonometric integral inequalities via first-order (`n = 1`)
and second-order (`n = 2`) differential operator factorizations: parameterized and optimal cotangent
refinements on `(0, π)`, Pöschl–Teller `tan`–`cot` refinements on `(0, π / 2)`, hyperbolic
`tanh`–`coth` refinements on `(0, ∞)`, trigonometric weighted inequalities on `(0, π)` with exact
nonnegativity range `[trigWeightedLowerBound, 0]` and sharpness, mixed power-trig
inequalities on `(0, 1)`, power-weighted and classical Rellich inequalities on `(0, ∞)` via
`rellichParamPoly`, and second-order trigonometric inequalities on `(0, π)`.

## Main declarations

* Cotangent refinements on `(0, π)`: `neg_sq_add_nonneg_iff`,
  `neg_sq_add_le`, `neg_sq_add_eq_iff`,
  `integral_cot_hardy_param_le`,
  `integral_cot_hardy_param_le_testFunction`, `integral_cot_hardy_le`,
  `integral_cot_hardy_le_testFunction`.
* Pöschl–Teller refinements on `(0, π / 2)`: `sub_sq_nonneg_iff`,
  `sub_sq_le`, `sub_sq_eq_iff`,
  `integral_tan_cot_hardy_param_le`,
  `integral_tan_cot_hardy_param_le_testFunction`,
  `integral_poschl_teller_hardy_le`,
  `integral_poschl_teller_hardy_le_testFunction`.
* Hyperbolic refinements on `(0, ∞)`: `integral_tanh_coth_hardy_param_le`,
  `integral_tanh_coth_hardy_param_le_testFunction`,
  `integral_tanh_coth_hardy_le`,
  `integral_tanh_coth_hardy_le_testFunction`.
* Trigonometric weighted inequality on `(0, π)`: `trigWeightedPotential`,
  `trigWeightedPotential_def`, `trigWeightedPotential_eq_of_mem_Ioo`,
  `trigWeightedLowerBound`, `trigWeightedLowerBound_def`,
  `trigWeightedPotential_nonneg_of_mem_Icc`,
  `exists_mem_Ioo_trigWeightedPotential_neg_of_lt`,
  `trigWeightedPotential_nonneg_iff`, `integral_trig_weighted_hardy_le`,
  `integral_trig_weighted_hardy_le_testFunction`.
* Mixed power-trigonometric inequality on `(0, 1)`: `mixed_rpow_cot_factors_nonneg`,
  `mixed_rpow_cot_weights_nonneg`, `integral_rpow_cot_hardy_le`,
  `integral_rpow_cot_hardy_le_testFunction`.
* Power-weighted and classical Rellich on `(0, ∞)`: `rellichParamPoly`,
  `rellichParamPoly_def`, `rellichParamPoly_sub_sq_eq`,
  `rellichParamPoly_le`, `rellichParamPoly_eq_iff`,
  `integral_rpow_rellich_param_le`,
  `integral_rpow_rellich_param_le_testFunction`,
  `integral_rpow_rellich_le`, `integral_rpow_rellich_le_testFunction`,
  `integral_rellich_le`, `integral_rellich_le_testFunction`.
* Second-order trigonometric inequality on `(0, π)`:
  `trig_rellich_potential_nonneg_iff`, `integral_trig_rellich_le`,
  `integral_trig_rellich_le_testFunction`.

## Source correspondence

* `RS-Factorizations1D.tex` (`arXiv:2509.14513v1`):
  * Eq. `\label{eq:rellich}`, line 351 (`integral_rellich_le`).
  * Eq. `\label{eq:trighardy}`, lines 862–872 (`integral_cot_hardy_param_le`,
    `integral_cot_hardy_le`).
  * Lines 874–884 (`integral_tan_cot_hardy_param_le`,
    `integral_poschl_teller_hardy_le`).
  * Eq. `\label{eq:trighardylast}`, lines 886–895
    (`integral_tanh_coth_hardy_param_le`,
    `integral_tanh_coth_hardy_le`).
  * Eqs. `\label{eq:trigweight}` and `\label{range}`, lines 897–910
    (`trigWeightedPotential`, `trigWeightedLowerBound`,
    `trigWeightedPotential_nonneg_iff`,
    `integral_trig_weighted_hardy_le`).
  * Lines 912–918 (`mixed_rpow_cot_weights_nonneg`,
    `integral_rpow_cot_hardy_le`).
  * Eqs. `\label{4.41a}` and `\label{a.10}`, lines 938–971 (`rellichParamPoly`,
    `rellichParamPoly_eq_iff`, `integral_rpow_rellich_param_le`,
    `integral_rpow_rellich_le`).
  * Eq. `\label{eq:trigrellich2}`, lines 973–980 (`trig_rellich_potential_nonneg_iff`,
    `integral_trig_rellich_le`).
-/

@[expose] public section

open scoped ContDiff Distributions Topology

namespace Papers.arxiv_2509_14513

open MeasureTheory Polynomial Real

/-! ### Private integration, derivative, and smoothness helpers -/

private lemma integrableOn_mul_norm_sq_of_continuousOn {U : Set ℝ} (hU : IsOpen U)
    {g : ℝ → ℝ} (hg : ContinuousOn g U) {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {u : ℝ → 𝕜}
    (hu : Continuous u) (hsupp : HasCompactSupport u) (ht : tsupport u ⊆ U) :
    IntegrableOn (fun x ↦ g x * ‖u x‖ ^ 2) U := by
  have hcont : Continuous (fun x ↦ g x * ‖u x‖ ^ 2) :=
    continuous_iff_continuousAt.mpr fun x ↦ by
      by_cases hx : x ∈ U
      · exact (hg.continuousAt (hU.mem_nhds hx)).mul (hu.norm.pow 2).continuousAt
      · have hev : (fun y ↦ g y * ‖u y‖ ^ 2) =ᶠ[𝓝 x] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (ht h)] with y hy
          simp [hy]
        exact continuousAt_const.congr hev.symm
  have hcs : HasCompactSupport (fun x ↦ g x * ‖u x‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦
      subset_tsupport u fun hux ↦ hx (by simp [hux])
  exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn

private lemma integrableOn_norm_sq_of_compactSupport {U : Set ℝ} (hU : IsOpen U)
    {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {u : ℝ → 𝕜}
    (hu : Continuous u) (hsupp : HasCompactSupport u) (ht : tsupport u ⊆ U) :
    IntegrableOn (fun x ↦ ‖u x‖ ^ 2) U := by
  simpa using integrableOn_mul_norm_sq_of_continuousOn hU (continuousOn_const (c := (1 : ℝ)))
    hu hsupp ht

private lemma integrableOn_norm_sq_div_sq {U : Set ℝ} (hU : IsOpen U) {d : ℝ → ℝ}
    (hd : Continuous d) (hd_ne : ∀ x ∈ U, d x ≠ 0) {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]
    {u : ℝ → 𝕜} (hu : Continuous u) (hsupp : HasCompactSupport u) (ht : tsupport u ⊆ U) :
    IntegrableOn (fun x ↦ ‖u x‖ ^ 2 / d x ^ 2) U :=
  (integrableOn_mul_norm_sq_of_continuousOn hU
    ((hd.pow 2).continuousOn.inv₀ fun x hx ↦ pow_ne_zero 2 (hd_ne x hx)) hu hsupp ht).congr_fun
    (fun _ _ ↦ by dsimp only; rw [Pi.inv_apply, Pi.pow_apply, inv_mul_eq_div]) hU.measurableSet

private lemma integrableOn_deriv_norm_sq {U : Set ℝ} (hU : IsOpen U) {𝕜 : Type*} [RCLike 𝕜]
    {f : ℝ → 𝕜} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ U) :
    IntegrableOn (fun x ↦ ‖deriv f x‖ ^ 2) U :=
  integrableOn_norm_sq_of_compactSupport hU (contDiff_infty_iff_deriv.mp hf).2.continuous
    hsupp.deriv (tsupport_deriv_subset.trans ht)

private lemma integrableOn_iteratedDeriv2_norm_sq {U : Set ℝ} (hU : IsOpen U) {𝕜 : Type*} [RCLike 𝕜]
    {f : ℝ → 𝕜} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ U) :
    IntegrableOn (fun x ↦ ‖iteratedDeriv 2 f x‖ ^ 2) U := by
  rw [show iteratedDeriv 2 f = deriv (deriv f) from funext fun _ ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]]
  exact integrableOn_norm_sq_of_compactSupport hU
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2.continuous
    hsupp.deriv.deriv (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans ht))

private lemma integral_first_order_Ioo {a b : ℝ} (hab : a < b) {a₀ a₁ : ℝ → ℝ}
    (ha₀ : ContinuousOn a₀ (Set.Ioo a b)) (ha₁ : ContinuousOn a₁ (Set.Ioo a b))
    (hprod : ContDiffOn ℝ 1 (fun x ↦ a₀ x * a₁ x) (Set.Ioo a b)) {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Set.Ioo a b) :
    IntegrableOn (fun x ↦ a₁ x ^ 2 * ‖deriv f x‖ ^ 2) (Set.Ioo a b) ∧
      ∫ x in Set.Ioo a b, (-a₀ x ^ 2 + deriv (fun y ↦ a₀ y * a₁ y) x) * ‖f x‖ ^ 2 ≤
        ∫ x in Set.Ioo a b, a₁ x ^ 2 * ‖deriv f x‖ ^ 2 := by
  have h := integral_first_order_factorization_le (EReal.coe_lt_coe_iff.mpr hab)
    (by rw [erealOpenInterval_coe_coe]; exact ha₀) (by rw [erealOpenInterval_coe_coe]; exact ha₁)
    (by rw [erealOpenInterval_coe_coe]; exact hprod) hf hsupp (by rwa [erealOpenInterval_coe_coe])
  rw [erealOpenInterval_coe_coe] at h; exact h.2

private lemma integral_first_order_unit_ereal {a b : EReal} (hab : a < b) {a₀ : ℝ → ℝ}
    (ha₀ : ContDiffOn ℝ 1 a₀ (erealOpenInterval a b)) {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ erealOpenInterval a b) :
    IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (erealOpenInterval a b) ∧
      IntegrableOn (fun x ↦ ‖deriv f x‖ ^ 2) (erealOpenInterval a b) ∧
      ∫ x in erealOpenInterval a b, (-a₀ x ^ 2 + deriv a₀ x) * ‖f x‖ ^ 2 ≤
        ∫ x in erealOpenInterval a b, ‖deriv f x‖ ^ 2 :=
  ⟨integrableOn_norm_sq_of_compactSupport (isOpen_erealOpenInterval a b) hf.continuous hsupp ht,
    integrableOn_deriv_norm_sq (isOpen_erealOpenInterval a b) hf hsupp ht,
    by simpa only [mul_one, one_pow, one_mul] using (integral_first_order_factorization_le hab
      ha₀.continuousOn (continuousOn_const (c := (1 : ℝ)))
      (ha₀.mul (contDiffOn_const (c := (1 : ℝ)))) hf hsupp ht).2.2⟩

private lemma integral_first_order_unit_Ioo {a b : ℝ} (hab : a < b) {a₀ : ℝ → ℝ}
    (ha₀ : ContDiffOn ℝ 1 a₀ (Set.Ioo a b)) {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Set.Ioo a b) :
    IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Set.Ioo a b) ∧
      IntegrableOn (fun x ↦ ‖deriv f x‖ ^ 2) (Set.Ioo a b) ∧
      ∫ x in Set.Ioo a b, (-a₀ x ^ 2 + deriv a₀ x) * ‖f x‖ ^ 2 ≤
        ∫ x in Set.Ioo a b, ‖deriv f x‖ ^ 2 := by
  have h := integral_first_order_unit_ereal (EReal.coe_lt_coe_iff.mpr hab)
    (by rw [erealOpenInterval_coe_coe]; exact ha₀) hf hsupp (by rwa [erealOpenInterval_coe_coe])
  rwa [erealOpenInterval_coe_coe] at h

private lemma integral_first_order_unit_Ioi {a : ℝ} {a₀ : ℝ → ℝ}
    (ha₀ : ContDiffOn ℝ 1 a₀ (Set.Ioi a)) {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Set.Ioi a) :
    IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Set.Ioi a) ∧
      IntegrableOn (fun x ↦ ‖deriv f x‖ ^ 2) (Set.Ioi a) ∧
      ∫ x in Set.Ioi a, (-a₀ x ^ 2 + deriv a₀ x) * ‖f x‖ ^ 2 ≤
        ∫ x in Set.Ioi a, ‖deriv f x‖ ^ 2 := by
  have h := integral_first_order_unit_ereal (EReal.coe_lt_top a)
    (by rw [erealOpenInterval_coe_top]; exact ha₀) hf hsupp (by rwa [erealOpenInterval_coe_top])
  rwa [erealOpenInterval_coe_top] at h

private lemma integral_le_add2 {U : Set ℝ} (hU : MeasurableSet U) {lhs g₁ g₂ : ℝ → ℝ}
    {c₁ c₂ R : ℝ} (hg₁ : IntegrableOn g₁ U) (hg₂ : IntegrableOn g₂ U)
    (hlhs : Set.EqOn lhs (fun x ↦ c₁ * g₁ x + c₂ * g₂ x) U) (hineq : ∫ x in U, lhs x ≤ R) :
    c₁ * (∫ x in U, g₁ x) + c₂ * (∫ x in U, g₂ x) ≤ R := by
  rw [setIntegral_congr_fun hU hlhs, integral_add (hg₁.const_mul c₁) (hg₂.const_mul c₂),
    integral_const_mul, integral_const_mul] at hineq; exact hineq

private lemma integral_le_add3 {U : Set ℝ} (hU : MeasurableSet U) {lhs g₁ g₂ g₃ : ℝ → ℝ}
    {c₁ c₂ c₃ R : ℝ} (hg₁ : IntegrableOn g₁ U) (hg₂ : IntegrableOn g₂ U) (hg₃ : IntegrableOn g₃ U)
    (hlhs : Set.EqOn lhs (fun x ↦ c₁ * g₁ x + c₂ * g₂ x + c₃ * g₃ x) U)
    (hineq : ∫ x in U, lhs x ≤ R) :
    c₁ * (∫ x in U, g₁ x) + c₂ * (∫ x in U, g₂ x) + c₃ * (∫ x in U, g₃ x) ≤ R := by
  have h12 : IntegrableOn (fun x ↦ c₁ * g₁ x + c₂ * g₂ x) U :=
    (hg₁.const_mul c₁).add (hg₂.const_mul c₂)
  rw [setIntegral_congr_fun hU hlhs, integral_add h12 (hg₃.const_mul c₃),
    integral_add (hg₁.const_mul c₁) (hg₂.const_mul c₂), integral_const_mul, integral_const_mul,
    integral_const_mul] at hineq; exact hineq

private lemma sin_pos_of_mem_Ioo_pi_div_two {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (half_lt_self Real.pi_pos))
private lemma cos_pos_of_mem_Ioo_pi_div_two {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans hx.1, hx.2⟩
private lemma hasDerivAt_cot {x : ℝ} (hx : Real.sin x ≠ 0) :
    HasDerivAt Real.cot (-1 / Real.sin x ^ 2) x := by
  rw [show Real.cot = fun y ↦ Real.cos y / Real.sin y from funext Real.cot_eq_cos_div_sin]
  refine ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hx).congr_deriv ?_
  have hsc := Real.sin_sq_add_cos_sq x; field_simp [hx]; linarith
private lemma cot_sq_eq {x : ℝ} (hs : Real.sin x ≠ 0) :
    Real.cot x ^ 2 = 1 / Real.sin x ^ 2 - 1 := by
  rw [Real.cot_eq_cos_div_sin]; field_simp [hs]; rw [Real.cos_sq']
private lemma contDiffOn_cot {U : Set ℝ} (hsin : ∀ x ∈ U, Real.sin x ≠ 0) (d : WithTop ℕ∞) :
    ContDiffOn ℝ d Real.cot U := by
  rw [show Real.cot = fun y ↦ Real.cos y / Real.sin y from funext Real.cot_eq_cos_div_sin]
  exact Real.contDiff_cos.contDiffOn.div Real.contDiff_sin.contDiffOn hsin
private lemma contDiffOn_tan {U : Set ℝ} (hcos : ∀ x ∈ U, Real.cos x ≠ 0) (d : WithTop ℕ∞) :
    ContDiffOn ℝ d Real.tan U := by
  rw [show Real.tan = fun y ↦ Real.sin y / Real.cos y from funext Real.tan_eq_sin_div_cos]
  exact Real.contDiff_sin.contDiffOn.div Real.contDiff_cos.contDiffOn hcos
private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  exact ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv
    (by rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq])
private lemma contDiff_tanh (d : WithTop ℕ∞) : ContDiff ℝ d Real.tanh := by
  rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'
private lemma hasDerivAt_coth {x : ℝ} (hx : Real.sinh x ≠ 0) :
    HasDerivAt (fun y ↦ Real.cosh y / Real.sinh y) (-1 / Real.sinh x ^ 2) x :=
  ((Real.hasDerivAt_cosh x).div (Real.hasDerivAt_sinh x) hx).congr_deriv
    (by rw [← sq, ← sq, Real.cosh_sq']; ring)
private lemma contDiffOn_coth {U : Set ℝ} (hsinh : ∀ x ∈ U, Real.sinh x ≠ 0) (d : WithTop ℕ∞) :
    ContDiffOn ℝ d (fun y ↦ Real.cosh y / Real.sinh y) U :=
  Real.contDiff_cosh.contDiffOn.div Real.contDiff_sinh.contDiffOn hsinh
private lemma contDiffOn_rpow_const_of_subset_Ioi {U : Set ℝ} (hU : U ⊆ Set.Ioi 0) (p : ℝ)
    (d : WithTop ℕ∞) : ContDiffOn ℝ d (fun x : ℝ ↦ x ^ p) U :=
  fun _ hx ↦ (Real.contDiffAt_rpow_const_of_ne (Set.mem_Ioi.mp (hU hx)).ne').contDiffWithinAt
private lemma contDiffOn_const_mul_rpow_Ioi (c p : ℝ) (d : WithTop ℕ∞) :
    ContDiffOn ℝ d (fun x : ℝ ↦ c * x ^ p) (Set.Ioi 0) :=
  contDiffOn_const.mul (contDiffOn_rpow_const_of_subset_Ioi Set.Subset.rfl p d)
private lemma eqOn_mul_rpow_Ioi (c₁ c₂ p₁ p₂ : ℝ) :
    Set.EqOn (fun x ↦ (c₁ * x ^ p₁) * (c₂ * x ^ p₂))
      (fun x ↦ (c₁ * c₂) * x ^ (p₁ + p₂)) (Set.Ioi 0) :=
  fun x (hx : 0 < x) ↦ by dsimp only; rw [mul_mul_mul_comm, ← Real.rpow_add hx]
private lemma deriv_eqOn_const_mul_rpow {g : ℝ → ℝ} {c p x : ℝ} (hx : 0 < x)
    (hg : Set.EqOn g (fun y ↦ c * y ^ p) (Set.Ioi 0)) : deriv g x = c * p * x ^ (p - 1) := by
  rw [(Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hg).deriv_eq]
  simpa [mul_assoc] using ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).const_mul c).deriv
private lemma rpow_sq {x : ℝ} (hx : 0 < x) (p : ℝ) : (x ^ p) ^ 2 = x ^ (2 * p) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; ring

/-! ### Cotangent refinement on `(0, π)` -/

/-- The coefficient `-(α ^ 2 + α)` is nonnegative if and only if `α ∈ [-1, 0]`. -/
theorem neg_sq_add_nonneg_iff (α : ℝ) : 0 ≤ -(α ^ 2 + α) ↔ α ∈ Set.Icc (-1 : ℝ) 0 := by
  rw [Set.mem_Icc]
  exact ⟨fun h ↦ by
    rcases le_or_gt α 0 with h0 | h0
    · exact ⟨by by_contra! hlt; nlinarith, h0⟩
    · nlinarith, fun ⟨h1, h2⟩ ↦ by nlinarith⟩

/-- Quadratic upper bound `-(α ^ 2 + α) ≤ 1 / 4` for all `α : ℝ`. -/
theorem neg_sq_add_le (α : ℝ) : -(α ^ 2 + α) ≤ 1 / 4 := by nlinarith [sq_nonneg (α + 1 / 2)]

/-- Equality `-(α ^ 2 + α) = 1 / 4` holds if and only if `α = -1 / 2`. -/
@[grind =]
theorem neg_sq_add_eq_iff (α : ℝ) : -(α ^ 2 + α) = 1 / 4 ↔ α = -1 / 2 :=
  ⟨fun h ↦ by linarith [sq_eq_zero_iff.mp (by linarith : (α + 1 / 2) ^ 2 = 0)],
    by rintro rfl; ring⟩

/-- Parameterized cotangent refinement on `(0, π)` for smooth compactly supported `f : ℝ → 𝕜` with
`tsupport f ⊆ (0, π)`. -/
theorem integral_cot_hardy_param_le (α : ℝ) {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Set.Ioo 0 Real.pi) :
    IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Set.Ioo 0 Real.pi) ∧
      IntegrableOn (fun x ↦ ‖f x‖ ^ 2 / Real.sin x ^ 2) (Set.Ioo 0 Real.pi) ∧
      IntegrableOn (fun x ↦ ‖deriv f x‖ ^ 2) (Set.Ioo 0 Real.pi) ∧
      α ^ 2 * (∫ x in Set.Ioo 0 Real.pi, ‖f x‖ ^ 2) -
          (α ^ 2 + α) * (∫ x in Set.Ioo 0 Real.pi, ‖f x‖ ^ 2 / Real.sin x ^ 2) ≤
        ∫ x in Set.Ioo 0 Real.pi, ‖deriv f x‖ ^ 2 := by
  have hsin_ne : ∀ x ∈ Set.Ioo 0 Real.pi, Real.sin x ≠ 0 :=
    fun _ hx ↦ (Real.sin_pos_of_mem_Ioo hx).ne'
  obtain ⟨hint_f, hint_df, hineq⟩ := integral_first_order_unit_Ioo Real.pi_pos
    ((contDiffOn_const (c := α)).mul (contDiffOn_cot hsin_ne 1)) hf hsupp ht
  have hint_sin := integrableOn_norm_sq_div_sq isOpen_Ioo Real.continuous_sin hsin_ne
    hf.continuous hsupp ht
  refine ⟨hint_f, hint_sin, hint_df, ?_⟩
  have hlhs : Set.EqOn
      (fun x ↦ (-(α * Real.cot x) ^ 2 + deriv (fun y ↦ α * Real.cot y) x) * ‖f x‖ ^ 2)
      (fun x ↦ α ^ 2 * ‖f x‖ ^ 2 + (-(α ^ 2 + α)) * (‖f x‖ ^ 2 / Real.sin x ^ 2))
      (Set.Ioo 0 Real.pi) := fun x hx ↦ by
    have hs := hsin_ne x hx; dsimp only
    rw [((hasDerivAt_cot hs).const_mul α).deriv, mul_pow, cot_sq_eq hs]; field_simp [hs]; ring
  linarith [integral_le_add2 measurableSet_Ioo hint_f hint_sin hlhs hineq]

/-- Parameterized cotangent refinement on `(0, π)` for complex test functions. -/
theorem integral_cot_hardy_param_le_testFunction (α : ℝ)
    (f : 𝓓(⟨Set.Ioo 0 Real.pi, isOpen_Ioo⟩, ℂ)) :
    α ^ 2 * (∫ x in Set.Ioo 0 Real.pi, ‖(f : ℝ → ℂ) x‖ ^ 2) -
        (α ^ 2 + α) * (∫ x in Set.Ioo 0 Real.pi, ‖(f : ℝ → ℂ) x‖ ^ 2 / Real.sin x ^ 2) ≤
      ∫ x in Set.Ioo 0 Real.pi, ‖deriv (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_cot_hardy_param_le α f.contDiff f.hasCompactSupport f.tsupport_subset).2.2.2

/-- Sharp cotangent refinement on `(0, π)` (`α = -1 / 2`) for smooth compactly supported
`f : ℝ → 𝕜` with `tsupport f ⊆ (0, π)`. -/
theorem integral_cot_hardy_le {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Set.Ioo 0 Real.pi) :
    IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Set.Ioo 0 Real.pi) ∧
      IntegrableOn (fun x ↦ ‖f x‖ ^ 2 / Real.sin x ^ 2) (Set.Ioo 0 Real.pi) ∧
      IntegrableOn (fun x ↦ ‖deriv f x‖ ^ 2) (Set.Ioo 0 Real.pi) ∧
      (1 / 4 : ℝ) * (∫ x in Set.Ioo 0 Real.pi, ‖f x‖ ^ 2) +
          (1 / 4 : ℝ) * (∫ x in Set.Ioo 0 Real.pi, ‖f x‖ ^ 2 / Real.sin x ^ 2) ≤
        ∫ x in Set.Ioo 0 Real.pi, ‖deriv f x‖ ^ 2 := by
  obtain ⟨h1, h2, h3, hineq⟩ := integral_cot_hardy_param_le (-1 / 2) hf hsupp ht
  exact ⟨h1, h2, h3, by linarith⟩

/-- Sharp cotangent refinement on `(0, π)` for complex test functions. -/
theorem integral_cot_hardy_le_testFunction (f : 𝓓(⟨Set.Ioo 0 Real.pi, isOpen_Ioo⟩, ℂ)) :
    (1 / 4 : ℝ) * (∫ x in Set.Ioo 0 Real.pi, ‖(f : ℝ → ℂ) x‖ ^ 2) +
        (1 / 4 : ℝ) * (∫ x in Set.Ioo 0 Real.pi, ‖(f : ℝ → ℂ) x‖ ^ 2 / Real.sin x ^ 2) ≤
      ∫ x in Set.Ioo 0 Real.pi, ‖deriv (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_cot_hardy_le f.contDiff f.hasCompactSupport f.tsupport_subset).2.2.2

/-! ### Pöschl–Teller `tan`–`cot` refinement on `(0, π / 2)` -/

/-- The quadratic expression `α - α ^ 2` is nonnegative if and only if `α ∈ [0, 1]`. -/
theorem sub_sq_nonneg_iff (α : ℝ) : 0 ≤ α - α ^ 2 ↔ α ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc]
  exact ⟨fun h ↦ by
    rcases lt_or_ge α 0 with h0 | h0
    · nlinarith
    · exact ⟨h0, by by_contra! hgt; nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩

/-- Quadratic upper bound `α - α ^ 2 ≤ 1 / 4` for all `α : ℝ`. -/
theorem sub_sq_le (α : ℝ) : α - α ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2)]

/-- Equality `α - α ^ 2 = 1 / 4` holds if and only if `α = 1 / 2`. -/
@[grind =]
theorem sub_sq_eq_iff (α : ℝ) : α - α ^ 2 = 1 / 4 ↔ α = 1 / 2 :=
  ⟨fun h ↦ by linarith [sq_eq_zero_iff.mp (by linarith : (α - 1 / 2) ^ 2 = 0)],
    by rintro rfl; ring⟩

/-- Two-parameter Pöschl–Teller `tan`–`cot` refinement on `(0, π / 2)` for smooth compactly
supported `f : ℝ → 𝕜` with `tsupport f ⊆ (0, π / 2)`. -/
theorem integral_tan_cot_hardy_param_le (α β : ℝ) {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Set.Ioo 0 (Real.pi / 2)) :
    IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Set.Ioo 0 (Real.pi / 2)) ∧
      IntegrableOn (fun x ↦ ‖f x‖ ^ 2 / Real.sin x ^ 2) (Set.Ioo 0 (Real.pi / 2)) ∧
      IntegrableOn (fun x ↦ ‖f x‖ ^ 2 / Real.cos x ^ 2) (Set.Ioo 0 (Real.pi / 2)) ∧
      IntegrableOn (fun x ↦ ‖deriv f x‖ ^ 2) (Set.Ioo 0 (Real.pi / 2)) ∧
      (α + β) ^ 2 * (∫ x in Set.Ioo 0 (Real.pi / 2), ‖f x‖ ^ 2) +
          (β - β ^ 2) * (∫ x in Set.Ioo 0 (Real.pi / 2), ‖f x‖ ^ 2 / Real.sin x ^ 2) +
          (α - α ^ 2) * (∫ x in Set.Ioo 0 (Real.pi / 2), ‖f x‖ ^ 2 / Real.cos x ^ 2) ≤
        ∫ x in Set.Ioo 0 (Real.pi / 2), ‖deriv f x‖ ^ 2 := by
  have hsin_ne : ∀ x ∈ Set.Ioo 0 (Real.pi / 2), Real.sin x ≠ 0 :=
    fun _ hx ↦ (sin_pos_of_mem_Ioo_pi_div_two hx).ne'
  have hcos_ne : ∀ x ∈ Set.Ioo 0 (Real.pi / 2), Real.cos x ≠ 0 :=
    fun _ hx ↦ (cos_pos_of_mem_Ioo_pi_div_two hx).ne'
  let a₀ : ℝ → ℝ := fun x ↦ α * Real.tan x - β * Real.cot x
  have ha₀ : ContDiffOn ℝ 1 a₀ (Set.Ioo 0 (Real.pi / 2)) :=
    (contDiffOn_const.mul (contDiffOn_tan hcos_ne 1)).sub
      (contDiffOn_const.mul (contDiffOn_cot hsin_ne 1))
  obtain ⟨hint_f, hint_df, hineq⟩ :=
    integral_first_order_unit_Ioo Real.pi_div_two_pos ha₀ hf hsupp ht
  have hint_sin := integrableOn_norm_sq_div_sq isOpen_Ioo Real.continuous_sin hsin_ne
    hf.continuous hsupp ht
  have hint_cos := integrableOn_norm_sq_div_sq isOpen_Ioo Real.continuous_cos hcos_ne
    hf.continuous hsupp ht
  refine ⟨hint_f, hint_sin, hint_cos, hint_df, ?_⟩
  have hlhs : Set.EqOn (fun x ↦ (-a₀ x ^ 2 + deriv a₀ x) * ‖f x‖ ^ 2)
      (fun x ↦ (α + β) ^ 2 * ‖f x‖ ^ 2 + (β - β ^ 2) * (‖f x‖ ^ 2 / Real.sin x ^ 2) +
        (α - α ^ 2) * (‖f x‖ ^ 2 / Real.cos x ^ 2))
      (Set.Ioo 0 (Real.pi / 2)) := fun x hx ↦ by
    have hs := hsin_ne x hx; have hc := hcos_ne x hx
    have hd : deriv a₀ x = α * (1 / Real.cos x ^ 2) - β * (-1 / Real.sin x ^ 2) :=
      (((Real.hasDerivAt_tan hc).const_mul α).sub ((hasDerivAt_cot hs).const_mul β)).deriv
    dsimp only [a₀]; rw [hd, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
    field_simp [hs, hc]; rw [Real.cos_sq']; ring
  exact integral_le_add3 measurableSet_Ioo hint_f hint_sin hint_cos hlhs hineq

/-- Two-parameter Pöschl–Teller `tan`–`cot` refinement on `(0, π / 2)` for test functions. -/
theorem integral_tan_cot_hardy_param_le_testFunction (α β : ℝ)
    (f : 𝓓(⟨Set.Ioo 0 (Real.pi / 2), isOpen_Ioo⟩, ℂ)) :
    (α + β) ^ 2 * (∫ x in Set.Ioo 0 (Real.pi / 2), ‖(f : ℝ → ℂ) x‖ ^ 2) +
        (β - β ^ 2) * (∫ x in Set.Ioo 0 (Real.pi / 2), ‖(f : ℝ → ℂ) x‖ ^ 2 / Real.sin x ^ 2) +
        (α - α ^ 2) * (∫ x in Set.Ioo 0 (Real.pi / 2), ‖(f : ℝ → ℂ) x‖ ^ 2 / Real.cos x ^ 2) ≤
      ∫ x in Set.Ioo 0 (Real.pi / 2), ‖deriv (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_tan_cot_hardy_param_le α β f.contDiff f.hasCompactSupport f.tsupport_subset).2.2.2.2

/-- Optimal Pöschl–Teller inequality on `(0, π / 2)` (`α = β = 1 / 2`) for smooth compactly
supported `f : ℝ → 𝕜` with `tsupport f ⊆ (0, π / 2)`. -/
theorem integral_poschl_teller_hardy_le {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Set.Ioo 0 (Real.pi / 2)) :
    IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Set.Ioo 0 (Real.pi / 2)) ∧
      IntegrableOn (fun x ↦ ‖f x‖ ^ 2 / Real.sin x ^ 2) (Set.Ioo 0 (Real.pi / 2)) ∧
      IntegrableOn (fun x ↦ ‖f x‖ ^ 2 / Real.cos x ^ 2) (Set.Ioo 0 (Real.pi / 2)) ∧
      IntegrableOn (fun x ↦ ‖deriv f x‖ ^ 2) (Set.Ioo 0 (Real.pi / 2)) ∧
      (∫ x in Set.Ioo 0 (Real.pi / 2), ‖f x‖ ^ 2) +
          (1 / 4 : ℝ) * (∫ x in Set.Ioo 0 (Real.pi / 2), ‖f x‖ ^ 2 / Real.sin x ^ 2) +
          (1 / 4 : ℝ) * (∫ x in Set.Ioo 0 (Real.pi / 2), ‖f x‖ ^ 2 / Real.cos x ^ 2) ≤
        ∫ x in Set.Ioo 0 (Real.pi / 2), ‖deriv f x‖ ^ 2 := by
  obtain ⟨h1, h2, h3, h4, hineq⟩ := integral_tan_cot_hardy_param_le (1 / 2) (1 / 2) hf hsupp ht
  exact ⟨h1, h2, h3, h4, by linarith⟩

/-- Optimal Pöschl–Teller inequality on `(0, π / 2)` for complex test functions. -/
theorem integral_poschl_teller_hardy_le_testFunction
    (f : 𝓓(⟨Set.Ioo 0 (Real.pi / 2), isOpen_Ioo⟩, ℂ)) :
    (∫ x in Set.Ioo 0 (Real.pi / 2), ‖(f : ℝ → ℂ) x‖ ^ 2) +
        (1 / 4 : ℝ) * (∫ x in Set.Ioo 0 (Real.pi / 2), ‖(f : ℝ → ℂ) x‖ ^ 2 / Real.sin x ^ 2) +
        (1 / 4 : ℝ) * (∫ x in Set.Ioo 0 (Real.pi / 2), ‖(f : ℝ → ℂ) x‖ ^ 2 / Real.cos x ^ 2) ≤
      ∫ x in Set.Ioo 0 (Real.pi / 2), ‖deriv (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_poschl_teller_hardy_le f.contDiff f.hasCompactSupport f.tsupport_subset).2.2.2.2

/-! ### Hyperbolic `tanh`–`coth` refinement on `(0, ∞)` -/

/-- Two-parameter hyperbolic `tanh`–`coth` inequality on `(0, ∞)` for smooth compactly supported
`f : ℝ → 𝕜` with `tsupport f ⊆ (0, ∞)`. -/
theorem integral_tanh_coth_hardy_param_le (α β : ℝ) {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Set.Ioi (0 : ℝ)) :
    IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn (fun x ↦ ‖f x‖ ^ 2 / Real.cosh x ^ 2) (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn (fun x ↦ ‖f x‖ ^ 2 / Real.sinh x ^ 2) (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn (fun x ↦ ‖deriv f x‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      -(α - β) ^ 2 * (∫ x in Set.Ioi (0 : ℝ), ‖f x‖ ^ 2) +
          (α + α ^ 2) * (∫ x in Set.Ioi (0 : ℝ), ‖f x‖ ^ 2 / Real.cosh x ^ 2) +
          (β - β ^ 2) * (∫ x in Set.Ioi (0 : ℝ), ‖f x‖ ^ 2 / Real.sinh x ^ 2) ≤
        ∫ x in Set.Ioi (0 : ℝ), ‖deriv f x‖ ^ 2 := by
  have hsinh_ne : ∀ x ∈ Set.Ioi (0 : ℝ), Real.sinh x ≠ 0 :=
    fun _ hx ↦ (Real.sinh_pos_iff.mpr hx).ne'
  have hcosh_ne : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x ↦ (Real.cosh_pos x).ne'
  let a₀ : ℝ → ℝ := fun x ↦ α * Real.tanh x - β * (Real.cosh x / Real.sinh x)
  have ha₀ : ContDiffOn ℝ 1 a₀ (Set.Ioi (0 : ℝ)) :=
    (contDiffOn_const.mul (contDiff_tanh 1).contDiffOn).sub
      (contDiffOn_const.mul (contDiffOn_coth hsinh_ne 1))
  obtain ⟨hint_f, hint_df, hineq⟩ := integral_first_order_unit_Ioi ha₀ hf hsupp ht
  have hint_cosh := integrableOn_norm_sq_div_sq isOpen_Ioi Real.continuous_cosh
    (fun x _ ↦ hcosh_ne x) hf.continuous hsupp ht
  have hint_sinh := integrableOn_norm_sq_div_sq isOpen_Ioi Real.continuous_sinh hsinh_ne
    hf.continuous hsupp ht
  refine ⟨hint_f, hint_cosh, hint_sinh, hint_df, ?_⟩
  have hlhs : Set.EqOn (fun x ↦ (-a₀ x ^ 2 + deriv a₀ x) * ‖f x‖ ^ 2)
      (fun x ↦ -(α - β) ^ 2 * ‖f x‖ ^ 2 + (α + α ^ 2) * (‖f x‖ ^ 2 / Real.cosh x ^ 2) +
        (β - β ^ 2) * (‖f x‖ ^ 2 / Real.sinh x ^ 2))
      (Set.Ioi (0 : ℝ)) := fun x hx ↦ by
    have hs := hsinh_ne x hx; have hc := hcosh_ne x
    have hd : deriv a₀ x = α * (1 / Real.cosh x ^ 2) - β * (-1 / Real.sinh x ^ 2) :=
      (((hasDerivAt_tanh x).const_mul α).sub ((hasDerivAt_coth hs).const_mul β)).deriv
    dsimp only [a₀]; rw [hd, Real.tanh_eq_sinh_div_cosh]
    field_simp [hs, hc]; rw [Real.cosh_sq']; ring
  exact integral_le_add3 measurableSet_Ioi hint_f hint_cosh hint_sinh hlhs hineq

/-- Two-parameter hyperbolic `tanh`–`coth` inequality on `(0, ∞)` for complex test functions. -/
theorem integral_tanh_coth_hardy_param_le_testFunction (α β : ℝ)
    (f : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    -(α - β) ^ 2 * (∫ x in Set.Ioi (0 : ℝ), ‖(f : ℝ → ℂ) x‖ ^ 2) +
        (α + α ^ 2) * (∫ x in Set.Ioi (0 : ℝ), ‖(f : ℝ → ℂ) x‖ ^ 2 / Real.cosh x ^ 2) +
        (β - β ^ 2) * (∫ x in Set.Ioi (0 : ℝ), ‖(f : ℝ → ℂ) x‖ ^ 2 / Real.sinh x ^ 2) ≤
      ∫ x in Set.Ioi (0 : ℝ), ‖deriv (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_tanh_coth_hardy_param_le α β f.contDiff f.hasCompactSupport f.tsupport_subset).2.2.2.2

/-- Hyperbolic `tanh`–`coth` Hardy inequality at `α = β = 1 / 2` on `(0, ∞)` for smooth compactly
supported `f : ℝ → 𝕜` with `tsupport f ⊆ (0, ∞)`. -/
theorem integral_tanh_coth_hardy_le {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Set.Ioi (0 : ℝ)) :
    IntegrableOn (fun x ↦ ‖f x‖ ^ 2 / Real.cosh x ^ 2) (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn (fun x ↦ ‖f x‖ ^ 2 / Real.sinh x ^ 2) (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn (fun x ↦ ‖deriv f x‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      (3 / 4 : ℝ) * (∫ x in Set.Ioi (0 : ℝ), ‖f x‖ ^ 2 / Real.cosh x ^ 2) +
          (1 / 4 : ℝ) * (∫ x in Set.Ioi (0 : ℝ), ‖f x‖ ^ 2 / Real.sinh x ^ 2) ≤
        ∫ x in Set.Ioi (0 : ℝ), ‖deriv f x‖ ^ 2 := by
  obtain ⟨_, h2, h3, h4, hineq⟩ := integral_tanh_coth_hardy_param_le (1 / 2) (1 / 2) hf hsupp ht
  exact ⟨h2, h3, h4, by linarith⟩

/-- Hyperbolic `tanh`–`coth` Hardy inequality at `α = β = 1 / 2` on `(0, ∞)` for test functions. -/
theorem integral_tanh_coth_hardy_le_testFunction (f : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    (3 / 4 : ℝ) * (∫ x in Set.Ioi (0 : ℝ), ‖(f : ℝ → ℂ) x‖ ^ 2 / Real.cosh x ^ 2) +
        (1 / 4 : ℝ) * (∫ x in Set.Ioi (0 : ℝ), ‖(f : ℝ → ℂ) x‖ ^ 2 / Real.sinh x ^ 2) ≤
      ∫ x in Set.Ioi (0 : ℝ), ‖deriv (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_tanh_coth_hardy_le f.contDiff f.hasCompactSupport f.tsupport_subset).2.2.2

/-! ### Trigonometric weighted inequality on `(0, π)` -/

/-- Lower-order potential `F_α(x) = -α (α cot^2 x + (sin x)⁻¹ + 2 cot^2 x (sin x)⁻¹)`. -/
noncomputable def trigWeightedPotential (α x : ℝ) : ℝ :=
  -α * (α * Real.cot x ^ 2 + (Real.sin x)⁻¹ + 2 * Real.cot x ^ 2 * (Real.sin x)⁻¹)

/-- Explicit unfolding of `trigWeightedPotential`. -/
theorem trigWeightedPotential_def (α x : ℝ) :
    trigWeightedPotential α x =
      -α * (α * Real.cot x ^ 2 + (Real.sin x)⁻¹ + 2 * Real.cot x ^ 2 * (Real.sin x)⁻¹) := rfl

/-- Equivalent polynomial-in-csc form of `trigWeightedPotential` on `(0, π)`. -/
theorem trigWeightedPotential_eq_of_mem_Ioo (α : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    trigWeightedPotential α x =
      -α * (2 * (Real.sin x)⁻¹ ^ 3 + α * (Real.sin x)⁻¹ ^ 2 - (Real.sin x)⁻¹ - α) := by
  have hs := (Real.sin_pos_of_mem_Ioo hx).ne'
  rw [trigWeightedPotential_def, cot_sq_eq hs]; field_simp [hs]; ring

/-- Sharp lower endpoint `-(1 / 4) (4 √(5 + √17) + √(14 + 2 √17))` for potential nonnegativity. -/
noncomputable def trigWeightedLowerBound : ℝ :=
  -(1 / 4 : ℝ) * (4 * Real.sqrt (5 + Real.sqrt 17) + Real.sqrt (14 + 2 * Real.sqrt 17))

/-- Explicit unfolding of `trigWeightedLowerBound`. -/
theorem trigWeightedLowerBound_def :
    trigWeightedLowerBound =
      -(1 / 4 : ℝ) * (4 * Real.sqrt (5 + Real.sqrt 17) + Real.sqrt (14 + 2 * Real.sqrt 17)) := rfl

private lemma trigWeighted_cubic_factor :
    let A := -trigWeightedLowerBound; let t₀ := Real.sqrt (5 + Real.sqrt 17) / 2
    1 < t₀ ∧ ∀ t : ℝ, 2 * t ^ 3 - A * t ^ 2 - t + A =
      2 * (t - t₀) ^ 2 * (t + (2 * t₀ ^ 2 + 1) / (4 * t₀)) := by
  intro A t₀
  have hs17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h3_lt : (3 : ℝ) < Real.sqrt (5 + Real.sqrt 17) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (4 : ℝ) ^ 2 < 17)])
  have ht₀_gt : 1 < t₀ := by dsimp [t₀]; linarith
  have ht₀_ne : t₀ ≠ 0 := by linarith
  have ht₀_sq : t₀ ^ 2 = (5 + Real.sqrt 17) / 4 := by
    dsimp [t₀]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  have hquart : 2 * t₀ ^ 4 - 5 * t₀ ^ 2 + 1 = 0 := by
    rw [show t₀ ^ 4 = (t₀ ^ 2) ^ 2 by ring, ht₀_sq]; linear_combination (1 / 8 : ℝ) * hs17
  have h2t : 2 * t₀ = Real.sqrt (5 + Real.sqrt 17) := by dsimp [t₀]; ring
  have hprod_sqrt : 2 * t₀ * Real.sqrt (14 + 2 * Real.sqrt 17) = 2 * (3 + Real.sqrt 17) := by
    rw [h2t, ← Real.sqrt_mul (by positivity),
      show (5 + Real.sqrt 17) * (14 + 2 * Real.sqrt 17) = (2 * (3 + Real.sqrt 17)) ^ 2 by
        linear_combination -2 * hs17, Real.sqrt_sq (by positivity)]
  have hsqrt14 : Real.sqrt (14 + 2 * Real.sqrt 17) = (3 + Real.sqrt 17) / t₀ := by
    field_simp [ht₀_ne]; linarith
  have hA_eq : A = (6 * t₀ ^ 2 - 1) / (2 * t₀) := by
    have hA_def : A = (1 / 4 : ℝ) *
        (4 * Real.sqrt (5 + Real.sqrt 17) + Real.sqrt (14 + 2 * Real.sqrt 17)) := by
      dsimp [A]; rw [trigWeightedLowerBound_def]; ring
    rw [hA_def, ← h2t, hsqrt14, show Real.sqrt 17 = 4 * t₀ ^ 2 - 5 by linarith [ht₀_sq]]
    field_simp [ht₀_ne]; ring
  refine ⟨ht₀_gt, fun t ↦ ?_⟩
  have hdiff : (2 * t ^ 3 - A * t ^ 2 - t + A) -
      2 * (t - t₀) ^ 2 * (t + (2 * t₀ ^ 2 + 1) / (4 * t₀)) =
      -(2 * t₀ ^ 4 - 5 * t₀ ^ 2 + 1) / (2 * t₀) := by rw [hA_eq]; field_simp [ht₀_ne]; ring
  rw [hquart, neg_zero, zero_div] at hdiff; linarith

/-- Nonnegativity of `trigWeightedPotential α x` on `(0, π)` when
`α ∈ [trigWeightedLowerBound, 0]`. -/
theorem trigWeightedPotential_nonneg_of_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc trigWeightedLowerBound 0)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) : 0 ≤ trigWeightedPotential α x := by
  rw [trigWeightedPotential_eq_of_mem_Ioo α hx]
  obtain ⟨ht₀_gt, hpoly⟩ := trigWeighted_cubic_factor
  set A := -trigWeightedLowerBound; set t₀ := Real.sqrt (5 + Real.sqrt 17) / 2
  set t := (Real.sin x)⁻¹
  have ht_ge : 1 ≤ t := (one_le_inv₀ (Real.sin_pos_of_mem_Ioo hx)).mpr (Real.sin_le_one x)
  have ht₀_pos : 0 < t₀ := by linarith
  have hcub : 0 ≤ 2 * t ^ 3 - A * t ^ 2 - t + A := by
    rw [hpoly t]; exact mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (by positivity)
  rw [show 2 * t ^ 3 + α * t ^ 2 - t - α =
      (2 * t ^ 3 - A * t ^ 2 - t + A) + (α + A) * (t ^ 2 - 1) by ring]
  exact mul_nonneg (neg_nonneg.mpr hα.2)
    (add_nonneg hcub (mul_nonneg (by linarith [hα.1]) (by nlinarith)))

/-- Sharpness of `trigWeightedLowerBound` on `(0, π)`. -/
theorem exists_mem_Ioo_trigWeightedPotential_neg_of_lt {α : ℝ} (hα : α < trigWeightedLowerBound) :
    ∃ x ∈ Set.Ioo 0 Real.pi, trigWeightedPotential α x < 0 := by
  obtain ⟨ht₀_gt, hpoly⟩ := trigWeighted_cubic_factor
  set A := -trigWeightedLowerBound; set t₀ := Real.sqrt (5 + Real.sqrt 17) / 2
  have ht₀_pos : 0 < t₀ := by linarith
  have hinv_lt : t₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht₀_gt
  let x : ℝ := Real.arcsin (t₀⁻¹)
  have hx_mem : x ∈ Set.Ioo 0 Real.pi := ⟨Real.arcsin_pos.mpr (inv_pos.mpr ht₀_pos),
    (Real.arcsin_lt_pi_div_two.mpr hinv_lt).trans (half_lt_self Real.pi_pos)⟩
  refine ⟨x, hx_mem, ?_⟩
  have hsx : Real.sin x = t₀⁻¹ := Real.sin_arcsin (by linarith [inv_pos.mpr ht₀_pos]) hinv_lt.le
  rw [trigWeightedPotential_eq_of_mem_Ioo α hx_mem, show (Real.sin x)⁻¹ = t₀ by rw [hsx, inv_inv]]
  have hroot : 2 * t₀ ^ 3 - A * t₀ ^ 2 - t₀ + A = 0 := by rw [hpoly t₀]; ring
  rw [show 2 * t₀ ^ 3 + α * t₀ ^ 2 - t₀ - α = (α + A) * (t₀ ^ 2 - 1) by linear_combination hroot]
  have hA_def : A = (1 / 4 : ℝ) *
      (4 * Real.sqrt (5 + Real.sqrt 17) + Real.sqrt (14 + 2 * Real.sqrt 17)) := by
    dsimp [A]; rw [trigWeightedLowerBound_def]; ring
  have hA_pos : 0 < A := by rw [hA_def]; positivity
  exact mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_neg_of_pos (by linarith) (by nlinarith))

/-- Exact characterization of `0 ≤ trigWeightedPotential α x` on `(0, π)`. -/
theorem trigWeightedPotential_nonneg_iff (α : ℝ) :
    (∀ x ∈ Set.Ioo 0 Real.pi, 0 ≤ trigWeightedPotential α x) ↔
      α ∈ Set.Icc trigWeightedLowerBound 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun hα _ hx ↦ trigWeightedPotential_nonneg_of_mem_Icc hα hx⟩
  · by_contra! hlt
    obtain ⟨x, hx, _⟩ := exists_mem_Ioo_trigWeightedPotential_neg_of_lt hlt; linarith [h x hx]
  · have hhalf : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨Real.pi_div_two_pos, half_lt_self Real.pi_pos⟩
    have hval := h (Real.pi / 2) hhalf
    rw [trigWeightedPotential_eq_of_mem_Ioo α hhalf, Real.sin_pi_div_two, inv_one] at hval; linarith

/-- Trigonometric weighted inequality on `(0, π)` for smooth compactly supported `f : ℝ → 𝕜`. -/
theorem integral_trig_weighted_hardy_le (α : ℝ) {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Set.Ioo 0 Real.pi) :
    IntegrableOn (fun x ↦ trigWeightedPotential α x * ‖f x‖ ^ 2) (Set.Ioo 0 Real.pi) ∧
      IntegrableOn (fun x ↦ ‖deriv f x‖ ^ 2 / Real.sin x ^ 2) (Set.Ioo 0 Real.pi) ∧
      ∫ x in Set.Ioo 0 Real.pi, trigWeightedPotential α x * ‖f x‖ ^ 2 ≤
        ∫ x in Set.Ioo 0 Real.pi, ‖deriv f x‖ ^ 2 / Real.sin x ^ 2 := by
  have hsin_ne : ∀ x ∈ Set.Ioo 0 Real.pi, Real.sin x ≠ 0 :=
    fun _ hx ↦ (Real.sin_pos_of_mem_Ioo hx).ne'
  let a₀ : ℝ → ℝ := fun x ↦ α * Real.cot x; let a₁ : ℝ → ℝ := fun x ↦ (Real.sin x)⁻¹
  have hcd_a₀ : ContDiffOn ℝ 1 a₀ (Set.Ioo 0 Real.pi) :=
    contDiffOn_const.mul (contDiffOn_cot hsin_ne 1)
  have hcd_a₁ : ContDiffOn ℝ 1 a₁ (Set.Ioo 0 Real.pi) := Real.contDiff_sin.contDiffOn.inv hsin_ne
  obtain ⟨hint_rhs, hineq⟩ := integral_first_order_Ioo Real.pi_pos
    hcd_a₀.continuousOn hcd_a₁.continuousOn (hcd_a₀.mul hcd_a₁) hf hsupp ht
  have hlhs_eq : Set.EqOn
      (fun x ↦ (-a₀ x ^ 2 + deriv (fun y ↦ a₀ y * a₁ y) x) * ‖f x‖ ^ 2)
      (fun x ↦ trigWeightedPotential α x * ‖f x‖ ^ 2) (Set.Ioo 0 Real.pi) := fun x hx ↦ by
    have hs := hsin_ne x hx
    have hd : deriv (fun y ↦ α * Real.cot y * (Real.sin y)⁻¹) x =
        α * (-1 / Real.sin x ^ 2) * (Real.sin x)⁻¹ +
          α * Real.cot x * (-Real.cos x / Real.sin x ^ 2) := by
      simpa [div_eq_mul_inv, neg_div] using
        (((hasDerivAt_cot hs).const_mul α).fun_mul ((Real.hasDerivAt_sin x).inv hs)).deriv
    dsimp only [a₀, a₁]; rw [hd, trigWeightedPotential_eq_of_mem_Ioo α hx, Real.cot_eq_cos_div_sin]
    field_simp [hs]; rw [Real.cos_sq']; ring
  have hrhs_eq : Set.EqOn (fun x ↦ a₁ x ^ 2 * ‖deriv f x‖ ^ 2)
      (fun x ↦ ‖deriv f x‖ ^ 2 / Real.sin x ^ 2) (Set.Ioo 0 Real.pi) := fun _ _ ↦ by
    dsimp only [a₁]; rw [inv_pow, inv_mul_eq_div]
  have hinv : ContinuousOn (fun x ↦ (Real.sin x)⁻¹) (Set.Ioo 0 Real.pi) :=
    Real.continuous_sin.continuousOn.inv₀ hsin_ne
  have hpot_cont : ContinuousOn (fun x ↦ trigWeightedPotential α x) (Set.Ioo 0 Real.pi) :=
    (continuousOn_const.mul ((((hinv.pow 3).const_mul 2).add ((hinv.pow 2).const_mul α)).sub hinv
      |>.sub continuousOn_const)).congr fun x hx ↦ trigWeightedPotential_eq_of_mem_Ioo α hx
  refine ⟨integrableOn_mul_norm_sq_of_continuousOn isOpen_Ioo hpot_cont hf.continuous hsupp ht,
    hint_rhs.congr_fun hrhs_eq measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hlhs_eq,
    setIntegral_congr_fun measurableSet_Ioo hrhs_eq] at hineq; exact hineq

/-- Trigonometric weighted inequality on `(0, π)` for complex test functions. -/
theorem integral_trig_weighted_hardy_le_testFunction (α : ℝ)
    (f : 𝓓(⟨Set.Ioo 0 Real.pi, isOpen_Ioo⟩, ℂ)) :
    ∫ x in Set.Ioo 0 Real.pi, trigWeightedPotential α x * ‖(f : ℝ → ℂ) x‖ ^ 2 ≤
      ∫ x in Set.Ioo 0 Real.pi, ‖deriv (f : ℝ → ℂ) x‖ ^ 2 / Real.sin x ^ 2 :=
  (integral_trig_weighted_hardy_le α f.contDiff f.hasCompactSupport f.tsupport_subset).2.2

/-! ### Mixed power-weight and trigonometric inequality on `(0, 1)` -/

/-- Nonnegativity of scalar prefactors and pointwise integrand factors on `(0, 1)` when
`α ∈ [-1, 0]` and `γ ≤ 0`. -/
theorem mixed_rpow_cot_factors_nonneg {α γ : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 0) (hγ : γ ≤ 0)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ α ^ 2 ∧ 0 ≤ -α ∧ 0 ≤ (α + x ^ (γ / 2)) / Real.sin x ^ 2 ∧
      0 ≤ α * γ / 2 ∧ 0 ≤ x ^ (γ / 2 - 1) * Real.cot x := by
  have hx_pi : x ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨hx.1, hx.2.trans (by linarith [Real.pi_gt_three])⟩
  have hrpow_ge : 1 ≤ x ^ (γ / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2.le (by linarith)
  have hcot_pos : 0 < Real.cot x := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_pos (cos_pos_of_mem_Ioo_pi_div_two hx_pi) (sin_pos_of_mem_Ioo_pi_div_two hx_pi)
  exact ⟨sq_nonneg α, neg_nonneg.mpr hα.2, div_nonneg (by linarith [hα.1]) (sq_nonneg _),
    div_nonneg (mul_nonneg_of_nonpos_of_nonpos hα.2 hγ) zero_le_two,
    mul_nonneg (Real.rpow_pos_of_pos hx.1 _).le hcot_pos.le⟩

/-- Pointwise nonnegativity of all three lower-bound weights on `(0, 1)` when `α ∈ [-1, 0]` and
`γ ≤ 0`. -/
theorem mixed_rpow_cot_weights_nonneg {α γ : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 0) (hγ : γ ≤ 0)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ α ^ 2 ∧ 0 ≤ -α * ((α + x ^ (γ / 2)) / Real.sin x ^ 2) ∧
      0 ≤ (α * γ / 2) * (x ^ (γ / 2 - 1) * Real.cot x) := by
  obtain ⟨h1, h2a, h2b, h3a, h3b⟩ := mixed_rpow_cot_factors_nonneg hα hγ hx
  exact ⟨h1, mul_nonneg h2a h2b, mul_nonneg h3a h3b⟩

/-- Mixed power-weight and trigonometric inequality on `(0, 1)` for all `α, γ : ℝ` and smooth
compactly supported `f : ℝ → 𝕜` with `tsupport f ⊆ (0, 1)`. -/
theorem integral_rpow_cot_hardy_le (α γ : ℝ) {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Set.Ioo (0 : ℝ) 1) ∧
      IntegrableOn (fun x ↦ ((α + x ^ (γ / 2)) / Real.sin x ^ 2) * ‖f x‖ ^ 2)
        (Set.Ioo (0 : ℝ) 1) ∧
      IntegrableOn (fun x ↦ x ^ (γ / 2 - 1) * Real.cot x * ‖f x‖ ^ 2) (Set.Ioo (0 : ℝ) 1) ∧
      IntegrableOn (fun x ↦ x ^ γ * ‖deriv f x‖ ^ 2) (Set.Ioo (0 : ℝ) 1) ∧
      α ^ 2 * (∫ x in Set.Ioo (0 : ℝ) 1, ‖f x‖ ^ 2) -
          α * (∫ x in Set.Ioo (0 : ℝ) 1, ((α + x ^ (γ / 2)) / Real.sin x ^ 2) * ‖f x‖ ^ 2) +
          (α * γ / 2) * (∫ x in Set.Ioo (0 : ℝ) 1, x ^ (γ / 2 - 1) * Real.cot x * ‖f x‖ ^ 2) ≤
        ∫ x in Set.Ioo (0 : ℝ) 1, x ^ γ * ‖deriv f x‖ ^ 2 := by
  have hsub_Ioi : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦ hx.1
  have hsin_ne : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Real.sin x ≠ 0 := fun _ hx ↦
    (Real.sin_pos_of_mem_Ioo ⟨hx.1, hx.2.trans (by linarith [Real.pi_gt_three])⟩).ne'
  let a₀ : ℝ → ℝ := fun x ↦ α * Real.cot x; let a₁ : ℝ → ℝ := fun x ↦ x ^ (γ / 2)
  have hcd_a₁ := contDiffOn_rpow_const_of_subset_Ioi hsub_Ioi (γ / 2) 1
  obtain ⟨hint_rhs, hineq⟩ := integral_first_order_Ioo zero_lt_one
    (contDiffOn_const.mul (contDiffOn_cot hsin_ne 1)).continuousOn hcd_a₁.continuousOn
    ((contDiffOn_const.mul (contDiffOn_cot hsin_ne 1)).mul hcd_a₁) hf hsupp ht
  have hrhs_eq : Set.EqOn (fun x ↦ a₁ x ^ 2 * ‖deriv f x‖ ^ 2)
      (fun x ↦ x ^ γ * ‖deriv f x‖ ^ 2) (Set.Ioo 0 1) := fun x hx ↦ by
    dsimp only [a₁]; rw [rpow_sq hx.1 (γ / 2), show 2 * (γ / 2) = γ by ring]
  have hint_f := integrableOn_norm_sq_of_compactSupport isOpen_Ioo hf.continuous hsupp ht
  have hint_2 : IntegrableOn (fun x ↦ ((α + x ^ (γ / 2)) / Real.sin x ^ 2) * ‖f x‖ ^ 2)
      (Set.Ioo 0 1) := integrableOn_mul_norm_sq_of_continuousOn isOpen_Ioo
    (((continuousOn_const (c := α)).add hcd_a₁.continuousOn).div
      (Real.continuous_sin.pow 2).continuousOn fun x hx ↦ pow_ne_zero 2 (hsin_ne x hx))
    hf.continuous hsupp ht
  have hint_3 : IntegrableOn (fun x ↦ x ^ (γ / 2 - 1) * Real.cot x * ‖f x‖ ^ 2) (Set.Ioo 0 1) :=
    integrableOn_mul_norm_sq_of_continuousOn isOpen_Ioo
      ((contDiffOn_rpow_const_of_subset_Ioi hsub_Ioi (γ / 2 - 1) 0).continuousOn.mul
        (contDiffOn_cot hsin_ne 0).continuousOn) hf.continuous hsupp ht
  refine ⟨hint_f, hint_2, hint_3, hint_rhs.congr_fun hrhs_eq measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hrhs_eq] at hineq
  have hlhs : Set.EqOn (fun x ↦ (-a₀ x ^ 2 + deriv (fun y ↦ a₀ y * a₁ y) x) * ‖f x‖ ^ 2)
      (fun x ↦ α ^ 2 * ‖f x‖ ^ 2 + (-α) * (((α + x ^ (γ / 2)) / Real.sin x ^ 2) * ‖f x‖ ^ 2) +
        (α * γ / 2) * (x ^ (γ / 2 - 1) * Real.cot x * ‖f x‖ ^ 2))
      (Set.Ioo 0 1) := fun x hx ↦ by
    have hs := hsin_ne x hx
    have hd := (((hasDerivAt_cot hs).const_mul α).fun_mul
      (Real.hasDerivAt_rpow_const (x := x) (p := γ / 2) (Or.inl hx.1.ne'))).deriv
    dsimp only [a₀, a₁]; rw [hd, mul_pow, cot_sq_eq hs]; field_simp [hs]; ring
  linarith [integral_le_add3 measurableSet_Ioo hint_f hint_2 hint_3 hlhs hineq]

/-- Mixed power-weight and trigonometric inequality on `(0, 1)` for complex test functions. -/
theorem integral_rpow_cot_hardy_le_testFunction (α γ : ℝ)
    (f : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℂ)) :
    α ^ 2 * (∫ x in Set.Ioo (0 : ℝ) 1, ‖(f : ℝ → ℂ) x‖ ^ 2) -
        α * (∫ x in Set.Ioo (0 : ℝ) 1,
          ((α + x ^ (γ / 2)) / Real.sin x ^ 2) * ‖(f : ℝ → ℂ) x‖ ^ 2) +
        (α * γ / 2) * (∫ x in Set.Ioo (0 : ℝ) 1,
          x ^ (γ / 2 - 1) * Real.cot x * ‖(f : ℝ → ℂ) x‖ ^ 2) ≤
      ∫ x in Set.Ioo (0 : ℝ) 1, x ^ γ * ‖deriv (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_rpow_cot_hardy_le α γ f.contDiff f.hasCompactSupport f.tsupport_subset).2.2.2.2

/-! ### Power-weighted and classical Rellich inequalities on `(0, ∞)` -/

/-- Auxiliary polynomial `F_γ(α)` in the power-weighted Rellich family. -/
noncomputable def rellichParamPoly (γ α : ℝ) : ℝ :=
  α * (1 - α - γ) * (α * (γ - 3) - (α / 2) * (1 - α - γ) + (γ - 2) * (γ - 3)) / 2

/-- Explicit unfolding of `rellichParamPoly`. -/
theorem rellichParamPoly_def (γ α : ℝ) :
    rellichParamPoly γ α =
      α * (1 - α - γ) * (α * (γ - 3) - (α / 2) * (1 - α - γ) + (γ - 2) * (γ - 3)) / 2 := rfl

/-- Exact sum-of-squares identity for `rellichParamPoly γ α`. -/
theorem rellichParamPoly_sub_sq_eq (γ α : ℝ) :
    ((γ - 1) * (γ - 3) / 4) ^ 2 - rellichParamPoly γ α =
      (1 / 4 : ℝ) * ((α + γ - 2) ^ 2 - ((γ - 2) ^ 2 + 1) / 2) ^ 2 := by
  rw [rellichParamPoly_def]; ring

/-- Global upper bound `rellichParamPoly γ α ≤ ((γ - 1) * (γ - 3) / 4) ^ 2`. -/
theorem rellichParamPoly_le (γ α : ℝ) :
    rellichParamPoly γ α ≤ ((γ - 1) * (γ - 3) / 4) ^ 2 := by
  have h := rellichParamPoly_sub_sq_eq γ α
  have hsq : 0 ≤ (1 / 4 : ℝ) * ((α + γ - 2) ^ 2 - ((γ - 2) ^ 2 + 1) / 2) ^ 2 := by positivity
  linarith

/-- Characterization of the global maxima of `rellichParamPoly γ`. -/
@[grind =]
theorem rellichParamPoly_eq_iff (γ α : ℝ) :
    rellichParamPoly γ α = ((γ - 1) * (γ - 3) / 4) ^ 2 ↔
      α = 2 - γ + Real.sqrt (((γ - 2) ^ 2 + 1) / 2) ∨
        α = 2 - γ - Real.sqrt (((γ - 2) ^ 2 + 1) / 2) := by
  have hdiff := rellichParamPoly_sub_sq_eq γ α
  set s := Real.sqrt (((γ - 2) ^ 2 + 1) / 2)
  have hs_sq : s ^ 2 = ((γ - 2) ^ 2 + 1) / 2 := Real.sq_sqrt (by positivity)
  constructor
  · intro h
    rcases mul_eq_zero.mp (by linear_combination sq_eq_zero_iff.mp (by rw [hs_sq]; linarith :
        ((α + γ - 2) ^ 2 - s ^ 2) ^ 2 = 0) :
        (α + γ - 2 - s) * (α + γ - 2 + s) = 0) with hsub | hadd <;> [left; right] <;> linarith
  · rintro (rfl | rfl)
    · have hzero : (2 - γ + s + γ - 2) ^ 2 - ((γ - 2) ^ 2 + 1) / 2 = 0 := by
        linear_combination hs_sq
      rw [hzero, zero_pow two_ne_zero, mul_zero] at hdiff; linarith
    · have hzero : (2 - γ - s + γ - 2) ^ 2 - ((γ - 2) ^ 2 + 1) / 2 = 0 := by
        linear_combination hs_sq
      rw [hzero, zero_pow two_ne_zero, mul_zero] at hdiff; linarith

/-- Parameterized two-parameter power-weighted Rellich family on `(0, ∞)` for smooth compactly
supported `f : ℝ → 𝕜` with `tsupport f ⊆ (0, ∞)`. -/
theorem integral_rpow_rellich_param_le (α β γ : ℝ) {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Set.Ioi (0 : ℝ)) :
    IntegrableOn (fun x ↦ x ^ (γ - 2) * ‖deriv f x‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn (fun x ↦ x ^ (γ - 4) * ‖f x‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn (fun x ↦ x ^ γ * ‖iteratedDeriv 2 f x‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      (-α ^ 2 - α * (γ - 1) - 2 * β) *
          (∫ x in Set.Ioi (0 : ℝ), x ^ (γ - 2) * ‖deriv f x‖ ^ 2) +
          (-β ^ 2 + α * β * (γ - 3) + β * (γ - 2) * (γ - 3)) *
          (∫ x in Set.Ioi (0 : ℝ), x ^ (γ - 4) * ‖f x‖ ^ 2) ≤
        ∫ x in Set.Ioi (0 : ℝ), x ^ γ * ‖iteratedDeriv 2 f x‖ ^ 2 := by
  let a₀ : ℝ → ℝ := fun x ↦ β * x ^ (γ / 2 - 2)
  let a₁ : ℝ → ℝ := fun x ↦ α * x ^ (γ / 2 - 1)
  let a₂ : ℝ → ℝ := fun x ↦ -x ^ (γ / 2)
  have h01_eq : Set.EqOn (fun x ↦ a₀ x * a₁ x) (fun x ↦ (α * β) * x ^ (γ - 3)) (Set.Ioi 0) :=
    fun x hx ↦ by simpa [a₀, a₁, mul_comm β α, show γ / 2 - 2 + (γ / 2 - 1) = γ - 3 by ring] using
      eqOn_mul_rpow_Ioi β α (γ / 2 - 2) (γ / 2 - 1) hx
  have h12_eq : Set.EqOn (fun x ↦ a₁ x * a₂ x) (fun x ↦ (-α) * x ^ (γ - 1)) (Set.Ioi 0) :=
    fun x hx ↦ by simpa [a₁, a₂, show γ / 2 - 1 + γ / 2 = γ - 1 by ring] using
      eqOn_mul_rpow_Ioi α (-1) (γ / 2 - 1) (γ / 2) hx
  have h02_eq : Set.EqOn (fun x ↦ a₀ x * a₂ x) (fun x ↦ (-β) * x ^ (γ - 2)) (Set.Ioi 0) :=
    fun x hx ↦ by simpa [a₀, a₂, show γ / 2 - 2 + γ / 2 = γ - 2 by ring] using
      eqOn_mul_rpow_Ioi β (-1) (γ / 2 - 2) (γ / 2) hx
  obtain ⟨_, _, hint2, hineq⟩ := integral_second_order_factorization_le (a₀ := a₀) (a₁ := a₁)
    (a₂ := a₂) (EReal.coe_lt_top 0)
    (by rw [erealOpenInterval_coe_top]
        exact (contDiffOn_const_mul_rpow_Ioi β (γ / 2 - 2) 0).continuousOn)
    (by rw [erealOpenInterval_coe_top]
        exact (contDiffOn_const_mul_rpow_Ioi α (γ / 2 - 1) 0).continuousOn)
    (by rw [erealOpenInterval_coe_top]
        exact (contDiffOn_rpow_const_of_subset_Ioi Set.Subset.rfl (γ / 2) 0).continuousOn.neg)
    (by rw [erealOpenInterval_coe_top]
        exact (contDiffOn_const_mul_rpow_Ioi (α * β) (γ - 3) 1).congr h01_eq)
    (by rw [erealOpenInterval_coe_top]
        exact (contDiffOn_const_mul_rpow_Ioi (-α) (γ - 1) 1).congr h12_eq)
    (by rw [erealOpenInterval_coe_top]
        exact (contDiffOn_const_mul_rpow_Ioi (-β) (γ - 2) 2).congr h02_eq)
    hf hsupp (by rwa [erealOpenInterval_coe_top])
  rw [erealOpenInterval_coe_top] at hint2 hineq
  have hc1_eq : Set.EqOn
      (fun x ↦ (-a₁ x ^ 2 + deriv (fun y ↦ a₁ y * a₂ y) x + 2 * a₀ x * a₂ x) * ‖deriv f x‖ ^ 2)
      (fun x ↦ (-α ^ 2 - α * (γ - 1) - 2 * β) * (x ^ (γ - 2) * ‖deriv f x‖ ^ 2))
      (Set.Ioi 0) := fun x (hx : 0 < x) ↦ by
    have hd12 := deriv_eqOn_const_mul_rpow hx h12_eq
    have ha₁_sq : a₁ x ^ 2 = α ^ 2 * x ^ (γ - 2) := by
      dsimp only [a₁]; rw [mul_pow, rpow_sq hx (γ / 2 - 1), show 2 * (γ / 2 - 1) = γ - 2 by ring]
    have ha₀₂ : a₀ x * a₂ x = -β * x ^ (γ - 2) := h02_eq hx
    dsimp only; rw [hd12, show γ - 1 - 1 = γ - 2 by ring, ha₁_sq, mul_assoc 2 (a₀ x) (a₂ x), ha₀₂]
    ring
  have hc0_eq : Set.EqOn
      (fun x ↦ (-a₀ x ^ 2 + deriv (fun y ↦ a₀ y * a₁ y) x -
        iteratedDeriv 2 (fun y ↦ a₀ y * a₂ y) x) * ‖f x‖ ^ 2)
      (fun x ↦ (-β ^ 2 + α * β * (γ - 3) + β * (γ - 2) * (γ - 3)) * (x ^ (γ - 4) * ‖f x‖ ^ 2))
      (Set.Ioi 0) := fun x (hx : 0 < x) ↦ by
    have hd01 := deriv_eqOn_const_mul_rpow hx h01_eq
    have hd02 : iteratedDeriv 2 (fun y ↦ a₀ y * a₂ y) x =
        (-β * (γ - 2)) * (γ - 3) * x ^ (γ - 4) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      simpa [show γ - 3 - 1 = γ - 4 by ring] using
        deriv_eqOn_const_mul_rpow (c := -β * (γ - 2)) (p := γ - 3) hx fun y (hy : 0 < y) ↦ by
          dsimp only; rw [deriv_eqOn_const_mul_rpow hy h02_eq, show γ - 2 - 1 = γ - 3 by ring]
    have ha₀_sq : a₀ x ^ 2 = β ^ 2 * x ^ (γ - 4) := by
      dsimp only [a₀]; rw [mul_pow, rpow_sq hx (γ / 2 - 2), show 2 * (γ / 2 - 2) = γ - 4 by ring]
    dsimp only; rw [ha₀_sq, hd01, hd02, show γ - 3 - 1 = γ - 4 by ring]; ring
  have hrhs_eq : Set.EqOn (fun x ↦ a₂ x ^ 2 * ‖iteratedDeriv 2 f x‖ ^ 2)
      (fun x ↦ x ^ γ * ‖iteratedDeriv 2 f x‖ ^ 2) (Set.Ioi 0) := fun x (hx : 0 < x) ↦ by
    dsimp only [a₂]; rw [neg_sq, rpow_sq hx (γ / 2), show 2 * (γ / 2) = γ by ring]
  refine ⟨integrableOn_mul_norm_sq_of_continuousOn isOpen_Ioi
      (contDiffOn_rpow_const_of_subset_Ioi Set.Subset.rfl (γ - 2) 0).continuousOn
      (contDiff_infty_iff_deriv.mp hf).2.continuous hsupp.deriv (tsupport_deriv_subset.trans ht),
    integrableOn_mul_norm_sq_of_continuousOn isOpen_Ioi
      (contDiffOn_rpow_const_of_subset_Ioi Set.Subset.rfl (γ - 4) 0).continuousOn
      hf.continuous hsupp ht, hint2.congr_fun hrhs_eq measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hc1_eq,
    setIntegral_congr_fun measurableSet_Ioi hc0_eq, setIntegral_congr_fun measurableSet_Ioi hrhs_eq,
    integral_const_mul, integral_const_mul] at hineq; exact hineq

/-- Parameterized power-weighted Rellich family on `(0, ∞)` for complex test functions. -/
theorem integral_rpow_rellich_param_le_testFunction (α β γ : ℝ)
    (f : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    (-α ^ 2 - α * (γ - 1) - 2 * β) *
        (∫ x in Set.Ioi (0 : ℝ), x ^ (γ - 2) * ‖deriv (f : ℝ → ℂ) x‖ ^ 2) +
        (-β ^ 2 + α * β * (γ - 3) + β * (γ - 2) * (γ - 3)) *
        (∫ x in Set.Ioi (0 : ℝ), x ^ (γ - 4) * ‖(f : ℝ → ℂ) x‖ ^ 2) ≤
      ∫ x in Set.Ioi (0 : ℝ), x ^ γ * ‖iteratedDeriv 2 (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_rpow_rellich_param_le α β γ f.contDiff f.hasCompactSupport f.tsupport_subset).2.2.2

/-- Power-weighted Rellich inequality on `(0, ∞)` for all `γ : ℝ` and smooth compactly supported
`f : ℝ → 𝕜` with `tsupport f ⊆ (0, ∞)`. -/
theorem integral_rpow_rellich_le (γ : ℝ) {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Set.Ioi (0 : ℝ)) :
    IntegrableOn (fun x ↦ x ^ (γ - 4) * ‖f x‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn (fun x ↦ x ^ γ * ‖iteratedDeriv 2 f x‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      ((γ - 1) * (γ - 3) / 4) ^ 2 * ∫ x in Set.Ioi (0 : ℝ), x ^ (γ - 4) * ‖f x‖ ^ 2 ≤
        ∫ x in Set.Ioi (0 : ℝ), x ^ γ * ‖iteratedDeriv 2 f x‖ ^ 2 := by
  let α : ℝ := 2 - γ + Real.sqrt (((γ - 2) ^ 2 + 1) / 2)
  let β : ℝ := α * (1 - α - γ) / 2
  obtain ⟨_, hint_f, hint_d2, hineq⟩ := integral_rpow_rellich_param_le α β γ hf hsupp ht
  have hc1_zero : -α ^ 2 - α * (γ - 1) - 2 * β = 0 := by dsimp only [β]; ring
  have hc0_eq : -β ^ 2 + α * β * (γ - 3) + β * (γ - 2) * (γ - 3) =
      ((γ - 1) * (γ - 3) / 4) ^ 2 := by
    have hcoeff : -β ^ 2 + α * β * (γ - 3) + β * (γ - 2) * (γ - 3) = rellichParamPoly γ α := by
      dsimp only [β]; rw [rellichParamPoly_def]; ring
    rw [hcoeff, (rellichParamPoly_eq_iff γ α).mpr (Or.inl rfl)]
  rw [hc1_zero, zero_mul, zero_add, hc0_eq] at hineq
  exact ⟨hint_f, hint_d2, hineq⟩

/-- Power-weighted Rellich inequality on `(0, ∞)` for complex test functions. -/
theorem integral_rpow_rellich_le_testFunction (γ : ℝ) (f : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    ((γ - 1) * (γ - 3) / 4) ^ 2 *
        ∫ x in Set.Ioi (0 : ℝ), x ^ (γ - 4) * ‖(f : ℝ → ℂ) x‖ ^ 2 ≤
      ∫ x in Set.Ioi (0 : ℝ), x ^ γ * ‖iteratedDeriv 2 (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_rpow_rellich_le γ f.contDiff f.hasCompactSupport f.tsupport_subset).2.2

/-- Classical Rellich inequality (`γ = 0`) on `(0, ∞)` for smooth compactly supported `f : ℝ → 𝕜`
with `tsupport f ⊆ (0, ∞)`. -/
theorem integral_rellich_le {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Set.Ioi (0 : ℝ)) :
    IntegrableOn (fun x ↦ |x| ^ (-4 : ℝ) * ‖f x‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn (fun x ↦ ‖iteratedDeriv 2 f x‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      (9 / 16 : ℝ) * ∫ x in Set.Ioi (0 : ℝ), |x| ^ (-4 : ℝ) * ‖f x‖ ^ 2 ≤
        ∫ x in Set.Ioi (0 : ℝ), ‖iteratedDeriv 2 f x‖ ^ 2 := by
  obtain ⟨hint_lhs, hint_rhs, hineq⟩ := integral_rpow_rellich_le 0 hf hsupp ht
  have hlhs : Set.EqOn (fun x ↦ x ^ ((0 : ℝ) - 4) * ‖f x‖ ^ 2)
      (fun x ↦ |x| ^ (-4 : ℝ) * ‖f x‖ ^ 2) (Set.Ioi 0) :=
    fun x (hx : 0 < x) ↦ by dsimp only; rw [abs_of_pos hx, zero_sub]
  have hrhs : Set.EqOn (fun x ↦ x ^ (0 : ℝ) * ‖iteratedDeriv 2 f x‖ ^ 2)
      (fun x ↦ ‖iteratedDeriv 2 f x‖ ^ 2) (Set.Ioi 0) :=
    fun _ _ ↦ by dsimp only; rw [Real.rpow_zero, one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hlhs, setIntegral_congr_fun measurableSet_Ioi hrhs,
    show (((0 : ℝ) - 1) * ((0 : ℝ) - 3) / 4) ^ 2 = (9 / 16 : ℝ) by ring] at hineq
  exact ⟨hint_lhs.congr_fun hlhs measurableSet_Ioi,
    hint_rhs.congr_fun hrhs measurableSet_Ioi, hineq⟩

/-- Classical Rellich inequality on `(0, ∞)` for complex test functions. -/
theorem integral_rellich_le_testFunction (f : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    (9 / 16 : ℝ) * ∫ x in Set.Ioi (0 : ℝ), |x| ^ (-4 : ℝ) * ‖(f : ℝ → ℂ) x‖ ^ 2 ≤
      ∫ x in Set.Ioi (0 : ℝ), ‖iteratedDeriv 2 (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_rellich_le f.contDiff f.hasCompactSupport f.tsupport_subset).2.2

/-! ### Second-order trigonometric inequality on `(0, π)` -/

/-- The potential `β / sin^2 x - β ^ 2` is nonnegative on `(0, π)` if and only if `β ∈ [0, 1]`. -/
theorem trig_rellich_potential_nonneg_iff (β : ℝ) :
    (∀ x ∈ Set.Ioo 0 Real.pi, 0 ≤ β / Real.sin x ^ 2 - β ^ 2) ↔ β ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨fun h ↦ ?_, fun hβ x hx ↦ ?_⟩
  · have hhalf : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨Real.pi_div_two_pos, half_lt_self Real.pi_pos⟩
    have hval := h (Real.pi / 2) hhalf
    rw [Real.sin_pi_div_two, one_pow, div_one] at hval; exact (sub_sq_nonneg_iff β).mp hval
  · have hβ' : 0 ≤ β ∧ β ≤ 1 := Set.mem_Icc.mp hβ
    have hdiv : β ≤ β / Real.sin x ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos (Real.sin_pos_of_mem_Ioo hx))).mpr
        (mul_le_of_le_one_right hβ'.1 (Real.sin_sq_le_one x))
    nlinarith

/-- Second-order trigonometric inequality on `(0, π)` for smooth compactly supported `f : ℝ → 𝕜`. -/
theorem integral_trig_rellich_le (β : ℝ) {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Set.Ioo 0 Real.pi) :
    IntegrableOn (fun x ↦ ‖deriv f x‖ ^ 2) (Set.Ioo 0 Real.pi) ∧
      IntegrableOn (fun x ↦ (β / Real.sin x ^ 2 - β ^ 2) * ‖f x‖ ^ 2) (Set.Ioo 0 Real.pi) ∧
      IntegrableOn (fun x ↦ ‖iteratedDeriv 2 f x‖ ^ 2) (Set.Ioo 0 Real.pi) ∧
      (2 * β + 1) * (∫ x in Set.Ioo 0 Real.pi, ‖deriv f x‖ ^ 2) +
          (∫ x in Set.Ioo 0 Real.pi, (β / Real.sin x ^ 2 - β ^ 2) * ‖f x‖ ^ 2) ≤
        ∫ x in Set.Ioo 0 Real.pi, ‖iteratedDeriv 2 f x‖ ^ 2 := by
  have hsin_ne : ∀ x ∈ Set.Ioo 0 Real.pi, Real.sin x ≠ 0 :=
    fun _ hx ↦ (Real.sin_pos_of_mem_Ioo hx).ne'
  let a₁ : ℝ → ℝ := fun x ↦ -Real.cot x
  have hcd_a₁ : ContDiffOn ℝ 1 a₁ (erealOpenInterval ((0 : ℝ) : EReal) Real.pi) := by
    rw [erealOpenInterval_coe_coe]; exact (contDiffOn_cot hsin_ne 1).neg
  obtain ⟨_, _, _, hineq⟩ := integral_second_order_factorization_le
    (EReal.coe_lt_coe_iff.mpr Real.pi_pos) continuousOn_const hcd_a₁.continuousOn
    continuousOn_const (contDiffOn_const.mul hcd_a₁) (hcd_a₁.mul contDiffOn_const)
    (contDiffOn_const (c := β * (1 : ℝ))) hf hsupp (by rwa [erealOpenInterval_coe_coe])
  rw [erealOpenInterval_coe_coe] at hineq
  have hc1_eq : Set.EqOn
      (fun x ↦ (-a₁ x ^ 2 + deriv (fun y ↦ a₁ y * 1) x + 2 * β * 1) * ‖deriv f x‖ ^ 2)
      (fun x ↦ (2 * β + 1) * ‖deriv f x‖ ^ 2) (Set.Ioo 0 Real.pi) := fun x hx ↦ by
    have hs := hsin_ne x hx
    have hd := ((hasDerivAt_cot hs).neg.mul_const 1).deriv
    dsimp only [a₁]; rw [show deriv (fun y ↦ -Real.cot y * 1) x = -(-1 / Real.sin x ^ 2) by
      simpa using hd, neg_sq, cot_sq_eq hs]; field_simp [hs]; ring
  have hc0_eq : Set.EqOn
      (fun x ↦ (-β ^ 2 + deriv (fun y ↦ β * a₁ y) x - iteratedDeriv 2 (fun _ : ℝ ↦ β * 1) x) *
        ‖f x‖ ^ 2)
      (fun x ↦ (β / Real.sin x ^ 2 - β ^ 2) * ‖f x‖ ^ 2) (Set.Ioo 0 Real.pi) := fun x hx ↦ by
    have hd01 : deriv (fun y ↦ β * -Real.cot y) x = β * -(-1 / Real.sin x ^ 2) := by
      simpa using ((hasDerivAt_cot (hsin_ne x hx)).neg.const_mul β).deriv
    dsimp only [a₁]
    rw [hd01, show iteratedDeriv 2 (fun _ : ℝ ↦ β * (1 : ℝ)) x = 0 by
      rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const']]; ring
  refine ⟨integrableOn_deriv_norm_sq isOpen_Ioo hf hsupp ht,
    integrableOn_mul_norm_sq_of_continuousOn isOpen_Ioo
      (((continuousOn_const (c := β)).div (Real.continuous_sin.pow 2).continuousOn
        fun x hx ↦ pow_ne_zero 2 (hsin_ne x hx)).sub (continuousOn_const (c := β ^ 2)))
      hf.continuous hsupp ht, integrableOn_iteratedDeriv2_norm_sq isOpen_Ioo hf hsupp ht, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hc1_eq,
    setIntegral_congr_fun measurableSet_Ioo hc0_eq,
    show (fun x ↦ (1 : ℝ) ^ 2 * ‖iteratedDeriv 2 f x‖ ^ 2) = fun x ↦ ‖iteratedDeriv 2 f x‖ ^ 2 from
      funext fun _ ↦ by simp, integral_const_mul] at hineq; exact hineq

/-- Second-order trigonometric inequality on `(0, π)` for complex test functions. -/
theorem integral_trig_rellich_le_testFunction (β : ℝ)
    (f : 𝓓(⟨Set.Ioo 0 Real.pi, isOpen_Ioo⟩, ℂ)) :
    (2 * β + 1) * (∫ x in Set.Ioo 0 Real.pi, ‖deriv (f : ℝ → ℂ) x‖ ^ 2) +
        (∫ x in Set.Ioo 0 Real.pi, (β / Real.sin x ^ 2 - β ^ 2) * ‖(f : ℝ → ℂ) x‖ ^ 2) ≤
      ∫ x in Set.Ioo 0 Real.pi, ‖iteratedDeriv 2 (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_trig_rellich_le β f.contDiff f.hasCompactSupport f.tsupport_subset).2.2.2

end Papers.arxiv_2509_14513
