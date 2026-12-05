/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Amorino, Arnaud Gloter,
   "Factorization by extremal privacy mechanisms: new insights into efficiency",
   arXiv:2507.21769 (v2), https://arxiv.org/abs/2507.21769v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21769.DualOperators
public import Mathlib.Topology.Compactification.OnePoint.Basic

import PaperLib.Probability.MarkovProcess.DirichletHunt.OnePointTopology
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Dual `L¹` Bound and Compact-Support Inequality (Lemmas 14 and 16)

Formalization of Appendix B.2 (`FactorizationFisher.tex:3436–3467, 3547–3632`) from Amorino and
Gloter (`arXiv:2507.21769v2`), establishing the sharp `L¹` norm bound on dual-feasible functions
and the crucial compact-support inequality via one-point compactification and Urysohn bump
functions:

## Main declarations

* `dualFeasible_norm_lp_le_integral`, `dualFeasible_norm_lp_le`: **Lemma 14**, proving the sharp
  `L¹` bound `‖f‖ ≤ (Ĩ* + 1) * (exp α + 1) / (exp α - 1)` for feasible `f` with `∫ f ≤ Ĩ* + 1`.
* `boundedWeakDual`, `indicatorWeakDual`, `pullOnePoint`, `pushOnePoint`,
  `exists_compact_open_sandwich`: indicator mechanisms in `WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))`
  and `OnePoint ↥𝒳` pushforward/pullback helpers.
* `dual_crucial_compact_ineq`: **Lemma 16**, bounding `i(r_K)` for compact `K ⊆ 𝒳` by
  `Ĩ* + (exp α - 1) * (∫_K ν₀ - ν₁⁻(X̂))` via outer regularity and Urysohn bumps on `OnePoint ↥𝒳`.

## Source correspondence

* Lemma 14: `\label{lem : constraint implies L1 bound}` (`FactorizationFisher.tex:3440–3467`).
* Lemma 16: `\label{lem : ineg crucial existence f}` (`FactorizationFisher.tex:3547–3632`).

All declarations in this module are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators Topology Papers.arxiv_2507_21769

namespace Papers.arxiv_2507_21769

/-! ### 1. Indicator Mechanisms and Lemma 14 (`dualFeasible_norm_lp_le`) -/

section Lemma14

/-- Embed a bounded measurable function `1 ≤ g ≤ exp α` as an element of
`WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))`. -/
noncomputable def boundedWeakDual {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg_meas : AEStronglyMeasurable g (domainMeasure 𝒳))
    (hg_bd : ∀ᵐ x ∂(domainMeasure 𝒳), 1 ≤ g x ∧ g x ≤ Real.exp α) :
    WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) :=
  toLpWeakDual 𝒳 (memLp_top_of_bound hg_meas (Real.exp α) (hg_bd.mono fun _ hx ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]; exact hx.2)).toLp

/-- Almost-everywhere representative of `boundedWeakDual`. -/
lemma ofLpWeakDual_boundedWeakDual_ae {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg_meas : AEStronglyMeasurable g (domainMeasure 𝒳))
    (hg_bd : ∀ᵐ x ∂(domainMeasure 𝒳), 1 ≤ g x ∧ g x ≤ Real.exp α) :
    (ofLpWeakDual 𝒳 (boundedWeakDual 𝒳 α g hg_meas hg_bd) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[domainMeasure 𝒳] g := by
  rw [boundedWeakDual, ofLpWeakDual_toLpWeakDual]; exact MemLp.coeFn_toLp _

/-- Membership of `boundedWeakDual` in `hyperrectSet 𝒳 α`. -/
lemma boundedWeakDual_mem_hyperrectSet {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg_meas : AEStronglyMeasurable g (domainMeasure 𝒳))
    (hg_bd : ∀ᵐ x ∂(domainMeasure 𝒳), 1 ≤ g x ∧ g x ≤ Real.exp α) :
    boundedWeakDual 𝒳 α g hg_meas hg_bd ∈ hyperrectSet 𝒳 α := by
  rw [mem_hyperrectSet_iff]
  filter_upwards [ofLpWeakDual_boundedWeakDual_ae 𝒳 α g hg_meas hg_bd, hg_bd] with x hx1 hx2
  rwa [hx1]

/-- Extremal indicator functional `1 + (exp α - 1) * 1_E` in
`WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))`. -/
noncomputable def indicatorWeakDual {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    {α : ℝ} (hα : 0 ≤ α) {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) :=
  boundedWeakDual 𝒳 α (fun x ↦ 1 + (Real.exp α - 1) * E.indicator (fun _ ↦ (1 : ℝ)) x)
    (aestronglyMeasurable_const.add
      (aestronglyMeasurable_const.mul (measurable_const.indicator hE).aestronglyMeasurable))
    (.of_forall fun x ↦ by
      have h1 : 1 ≤ Real.exp α := Real.one_le_exp hα
      by_cases hx : x ∈ E <;> simp [hx, h1])

/-- Almost-everywhere representative of `indicatorWeakDual`. -/
lemma ofLpWeakDual_indicatorWeakDual_ae {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) {α : ℝ} (hα : 0 ≤ α)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    (ofLpWeakDual 𝒳 (indicatorWeakDual 𝒳 hα hE) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      domainMeasure 𝒳] fun x ↦ 1 + (Real.exp α - 1) * E.indicator (fun _ ↦ (1 : ℝ)) x :=
  ofLpWeakDual_boundedWeakDual_ae 𝒳 α _ _ _

/-- Membership of `indicatorWeakDual` in `hyperrectSet 𝒳 α`. -/
lemma indicatorWeakDual_mem_hyperrectSet {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) {α : ℝ} (hα : 0 ≤ α)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    indicatorWeakDual 𝒳 hα hE ∈ hyperrectSet 𝒳 α :=
  boundedWeakDual_mem_hyperrectSet 𝒳 α _ _ _

/-- Integral pairing of `indicatorWeakDual` with an integrable function `g`. -/
lemma integral_ofLpWeakDual_indicatorWeakDual_mul {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) {α : ℝ} (hα : 0 ≤ α)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g (domainMeasure 𝒳)) :
    ∫ x, ofLpWeakDual 𝒳 (indicatorWeakDual 𝒳 hα hE) x * g x ∂(domainMeasure 𝒳) =
      (∫ x, g x ∂(domainMeasure 𝒳)) + (Real.exp α - 1) * ∫ x in E, g x ∂(domainMeasure 𝒳) := by
  have hae : (fun x ↦ ofLpWeakDual 𝒳 (indicatorWeakDual 𝒳 hα hE) x * g x) =ᵐ[domainMeasure 𝒳]
      fun x ↦ g x + (Real.exp α - 1) * E.indicator g x :=
    (ofLpWeakDual_indicatorWeakDual_ae 𝒳 hα hE).mono fun x hx ↦ by
      dsimp only; rw [hx]; by_cases h : x ∈ E <;> simp [h]; ring
  rw [integral_congr_ae hae, integral_add hg ((hg.indicator hE).const_mul _),
    integral_const_mul, integral_indicator hE]

/-- Evaluation of `dualOpA 𝒳 f` on `indicatorWeakDual`. -/
lemma dualOpA_indicatorWeakDual {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) {α : ℝ} (hα : 0 ≤ α)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    (f : Lp ℝ 1 (domainMeasure 𝒳)) :
    dualOpA 𝒳 f (indicatorWeakDual 𝒳 hα hE) =
      (∫ x, f x ∂(domainMeasure 𝒳)) +
        (Real.exp α - 1) * ∫ x in E, f x ∂(domainMeasure 𝒳) := by
  rw [dualOpA_eq_integral]
  exact integral_ofLpWeakDual_indicatorWeakDual_mul 𝒳 hα hE
    (memLp_one_iff_integrable.mp (Lp.memLp f))

/-- Sharp `L¹` norm bound for any dual-feasible function in terms of its own integral. -/
theorem dualFeasible_norm_lp_le_integral {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hα : 0 < α)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    {f : Lp ℝ 1 (domainMeasure 𝒳)} (hf : IsDualFeasible 𝒳 α p₀ s f) :
    ‖f‖ ≤ (∫ x, f x ∂(domainMeasure 𝒳)) * (Real.exp α + 1) / (Real.exp α - 1) := by
  let dm := domainMeasure 𝒳
  have hf_int := memLp_one_iff_integrable.mp (Lp.memLp f)
  let E : Set (EuclideanSpace ℝ (Fin d)) := { x | f x ≤ 0 }
  have hE : MeasurableSet E :=
    measurableSet_le (Lp.stronglyMeasurable f).measurable measurable_const
  let r := indicatorWeakDual 𝒳 hα.le hE
  have hr := indicatorWeakDual_mem_hyperrectSet 𝒳 hα.le hE
  have hr_nonneg := contFisherObj_nonneg (s := s) hp₀_int hp₀_nn hp₀_one hr
  have hr_le := (isDualFeasible_iff 𝒳 α p₀ s).mp hf r hr
  have hA_eq := dualOpA_indicatorWeakDual 𝒳 hα.le hE f
  have h_pos_exp : 0 < Real.exp α - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
  have h_neg_bd : -(∫ x in E, f x ∂dm) ≤ (∫ x, f x ∂dm) / (Real.exp α - 1) := by
    rw [le_div_iff₀ h_pos_exp]; linarith
  have h_abs_eq : ∀ x, |f x| = f x - 2 * E.indicator (f : EuclideanSpace ℝ (Fin d) → ℝ) x :=
    fun x ↦ by
      by_cases hx : f x ≤ 0
      · have hm : x ∈ E := hx; simp [hm, abs_of_nonpos hx]; ring
      · have hm : x ∉ E := hx; simp [hm, abs_of_pos (lt_of_not_ge hx)]
  rw [L1.norm_eq_integral_norm,
    integral_congr_ae (.of_forall fun x ↦ by rw [Real.norm_eq_abs, h_abs_eq x]),
    integral_sub hf_int ((hf_int.indicator hE).const_mul 2), integral_const_mul,
    integral_indicator hE]
  have h1 : (∫ x, f x ∂dm) - 2 * ∫ x in E, f x ∂dm ≤
      (∫ x, f x ∂dm) + 2 * ((∫ x, f x ∂dm) / (Real.exp α - 1)) := by linarith
  refine h1.trans_eq ?_; field_simp [h_pos_exp.ne']; ring

/-- **Lemma 14 (`lem : constraint implies L1 bound`, `FactorizationFisher.tex:3440–3467`)**:
any dual-feasible `f ∈ L¹(𝒳)` with `∫_𝒳 f ≤ Ĩ* + 1` satisfies
`‖f‖ ≤ (Ĩ* + 1) * (exp α + 1) / (exp α - 1)`. -/
theorem dualFeasible_norm_lp_le {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hα : 0 < α)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    {f : Lp ℝ 1 (domainMeasure 𝒳)} (hf : IsDualFeasible 𝒳 α p₀ s f)
    (hbd : ∫ x, f x ∂(domainMeasure 𝒳) ≤ dualFisherInf 𝒳 α p₀ s + 1) :
    ‖f‖ ≤ (dualFisherInf 𝒳 α p₀ s + 1) * (Real.exp α + 1) / (Real.exp α - 1) := by
  have h_pos_exp : 0 < Real.exp α - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
  have h_le := dualFeasible_norm_lp_le_integral hα hp₀_int hp₀_nn hp₀_one hf
  have h_mul := mul_le_mul_of_nonneg_right hbd (by positivity : 0 ≤
    (Real.exp α + 1) / (Real.exp α - 1))
  nlinarith [div_mul_cancel₀ ((∫ x, f x ∂(domainMeasure 𝒳)) * (Real.exp α + 1)) h_pos_exp.ne',
    div_mul_cancel₀ ((dualFisherInf 𝒳 α p₀ s + 1) * (Real.exp α + 1)) h_pos_exp.ne']

end Lemma14

/-! ### 2. One-Point Compactification Helpers and Lemma 16 (`dual_crucial_compact_ineq`) -/

section OnePointAndLemma16

/-- Extend a function `φ : OnePoint ↥𝒳 → ℝ` by zero outside `𝒳` on `ℝ^d`. -/
@[expose] noncomputable def pullOnePoint {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (φ : OnePoint ↥𝒳 → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  @dite _ (x ∈ 𝒳) (Classical.propDecidable _) (fun hx ↦ φ (OnePoint.some ⟨x, hx⟩)) (fun _ ↦ 0)

/-- Evaluation of `pullOnePoint 𝒳 φ x` for `x ∈ 𝒳`. -/
@[simp]
lemma pullOnePoint_of_mem {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (φ : OnePoint ↥𝒳 → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ 𝒳) :
    pullOnePoint 𝒳 φ x = φ (OnePoint.some ⟨x, hx⟩) := by
  rw [pullOnePoint, dite_eq_left_of_eq_true (eq_true hx)]

/-- Evaluation of `pullOnePoint 𝒳 φ x` for `x ∉ 𝒳`. -/
@[simp]
lemma pullOnePoint_of_notMem {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (φ : OnePoint ↥𝒳 → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ 𝒳) :
    pullOnePoint 𝒳 φ x = 0 := by
  rw [pullOnePoint, dite_eq_right_of_eq_false (eq_false hx)]

/-- Measurability of `pullOnePoint 𝒳 φ` when `𝒳` is open and `φ` is measurable. -/
lemma measurable_pullOnePoint {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳)
    [MeasurableSpace (OnePoint ↥𝒳)] [BorelSpace (OnePoint ↥𝒳)]
    {φ : OnePoint ↥𝒳 → ℝ} (hφ : Measurable φ) :
    Measurable (pullOnePoint 𝒳 φ) := by
  classical
  have h_emb := h𝒳_open.isOpenEmbedding_subtypeVal.measurableEmbedding
  intro s hs
  rw [show pullOnePoint 𝒳 φ ⁻¹' s =
      (Subtype.val '' ((fun y : ↥𝒳 ↦ φ (OnePoint.some y)) ⁻¹' s)) ∪
        (if (0 : ℝ) ∈ s then 𝒳ᶜ else ∅) from by
    ext x; by_cases hx : x ∈ 𝒳
    · simp [pullOnePoint, hx, Set.mem_image, Subtype.exists]
    · by_cases h0 : (0 : ℝ) ∈ s <;> simp [pullOnePoint, hx, h0]]
  refine (h_emb.measurableSet_image.mpr ((hφ.comp OnePoint.continuous_coe.measurable) hs)).union ?_
  split_ifs
  · exact h𝒳_open.measurableSet.compl
  · exact MeasurableSet.empty

/-- Push a measure on `ℝ^d` forward to `OnePoint ↥𝒳` via restriction to `𝒳` and `OnePoint.some`. -/
@[expose] noncomputable def pushOnePoint {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    [MeasurableSpace (OnePoint ↥𝒳)] (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (OnePoint ↥𝒳) :=
  (μ.comap Subtype.val).map OnePoint.some

/-- Evaluation of `pushOnePoint 𝒳 μ` on measurable sets of `OnePoint ↥𝒳`. -/
lemma pushOnePoint_apply_eq_domain {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳)
    [MeasurableSpace (OnePoint ↥𝒳)] [BorelSpace (OnePoint ↥𝒳)]
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {A : Set (OnePoint ↥𝒳)} (hA : MeasurableSet A) :
    pushOnePoint 𝒳 μ A = μ (Subtype.val '' (OnePoint.some ⁻¹' A)) := by
  rw [pushOnePoint, Measure.map_apply OnePoint.continuous_coe.measurable hA,
    h𝒳_open.isOpenEmbedding_subtypeVal.measurableEmbedding.comap_apply]

/-- Finiteness of `pushOnePoint 𝒳 μ` whenever `μ` is finite. -/
lemma isFiniteMeasure_pushOnePoint {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳)
    [MeasurableSpace (OnePoint ↥𝒳)] [BorelSpace (OnePoint ↥𝒳)]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    IsFiniteMeasure (pushOnePoint 𝒳 μ) := by
  refine ⟨?_⟩
  rw [pushOnePoint_apply_eq_domain h𝒳_open μ MeasurableSet.univ]
  exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top μ Set.univ)

/-- Null sets of `pushOnePoint 𝒳 (domainMeasure 𝒳)` remain null under `pushOnePoint 𝒳 μ`
when `μ ≪ domainMeasure 𝒳`. -/
lemma pushOnePoint_null_of_domainMeasure_null {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳)
    [MeasurableSpace (OnePoint ↥𝒳)] [BorelSpace (OnePoint ↥𝒳)]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ_ac : μ ≪ domainMeasure 𝒳)
    {A : Set (OnePoint ↥𝒳)} (hA : MeasurableSet A)
    (hdm : pushOnePoint 𝒳 (domainMeasure 𝒳) A = 0) :
    pushOnePoint 𝒳 μ A = 0 := by
  rw [pushOnePoint_apply_eq_domain h𝒳_open (domainMeasure 𝒳) hA] at hdm
  rw [pushOnePoint_apply_eq_domain h𝒳_open μ hA]; exact hμ_ac hdm

/-- Change-of-variables formula for integrals against `pushOnePoint 𝒳 μ`. -/
lemma integral_pushOnePoint {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳)
    [MeasurableSpace (OnePoint ↥𝒳)] [BorelSpace (OnePoint ↥𝒳)]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hμ_compl : μ 𝒳ᶜ = 0)
    {φ : OnePoint ↥𝒳 → ℝ} (hφ : Measurable φ) :
    ∫ xh, φ xh ∂(pushOnePoint 𝒳 μ) = ∫ x, pullOnePoint 𝒳 φ x ∂μ := by
  have h_val_emb := h𝒳_open.isOpenEmbedding_subtypeVal.measurableEmbedding
  have h_map : (μ.comap (Subtype.val : ↥𝒳 → EuclideanSpace ℝ (Fin d))).map Subtype.val = μ := by
    rw [h_val_emb.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ_compl)
  rw [pushOnePoint, integral_map OnePoint.continuous_coe.aemeasurable hφ.aestronglyMeasurable]
  conv_rhs => rw [← h_map]
  rw [integral_map h_val_emb.measurable.aemeasurable
    (measurable_pullOnePoint h𝒳_open hφ).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun y ↦ by simp [pullOnePoint, y.2])

/-- Real-valued measure of a Borel set under `pushOnePoint 𝒳 ((domainMeasure 𝒳).withDensity w)`. -/
lemma measureReal_pushOnePoint_withDensity {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳)
    [MeasurableSpace (OnePoint ↥𝒳)] [BorelSpace (OnePoint ↥𝒳)]
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_int : Integrable w (domainMeasure 𝒳))
    (hw_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ w x)
    {A : Set (OnePoint ↥𝒳)} (hA : MeasurableSet A) :
    (pushOnePoint 𝒳 ((domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (w x)))).real A =
      ∫ x in Subtype.val '' (OnePoint.some ⁻¹' A), w x ∂(domainMeasure 𝒳) := by
  let S := Subtype.val '' (OnePoint.some ⁻¹' A)
  have hS : MeasurableSet S := h𝒳_open.isOpenEmbedding_subtypeVal.measurableEmbedding
    |>.measurableSet_image.mpr (OnePoint.continuous_coe.measurable hA)
  rw [measureReal_def, pushOnePoint_apply_eq_domain h𝒳_open _ hA, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal hw_int.integrableOn (ae_restrict_of_ae hw_nn),
    ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae hw_nn)]

private lemma abs_integral_pullOnePoint_mul_le {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳)
    [MeasurableSpace (OnePoint ↥𝒳)] [BorelSpace (OnePoint ↥𝒳)]
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_int : Integrable w (domainMeasure 𝒳))
    {φ : OnePoint ↥𝒳 → ℝ} (hφ_meas : Measurable φ)
    {A : Set (OnePoint ↥𝒳)} (hA : MeasurableSet A)
    (hφ_bd : ∀ z, |φ z| ≤ A.indicator (fun _ ↦ (1 : ℝ)) z) :
    |∫ x, pullOnePoint 𝒳 φ x * w x ∂(domainMeasure 𝒳)| ≤
      (pushOnePoint 𝒳
        ((domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal |w x|))).real A := by
  classical
  let S := Subtype.val '' (OnePoint.some ⁻¹' A)
  have hS : MeasurableSet S := h𝒳_open.isOpenEmbedding_subtypeVal.measurableEmbedding
    |>.measurableSet_image.mpr (OnePoint.continuous_coe.measurable hA)
  rw [measureReal_pushOnePoint_withDensity h𝒳_open hw_int.abs (.of_forall fun _ ↦ abs_nonneg _) hA]
  have h_pt : ∀ x, |pullOnePoint 𝒳 φ x * w x| ≤ S.indicator (fun x ↦ |w x|) x := fun x ↦ by
    rw [abs_mul]; by_cases hx : x ∈ 𝒳
    · have hφx := hφ_bd (OnePoint.some ⟨x, hx⟩)
      by_cases hxA : OnePoint.some (⟨x, hx⟩ : ↥𝒳) ∈ A
      · have hxS : x ∈ S := ⟨⟨x, hx⟩, hxA, rfl⟩
        simp only [pullOnePoint, hx, ↓reduceDIte, Set.indicator_of_mem hxA,
          Set.indicator_of_mem hxS] at hφx ⊢
        exact mul_le_of_le_one_left (abs_nonneg _) hφx
      · have hxS : x ∉ S := fun ⟨⟨y, hy⟩, hyA, hyx⟩ ↦
          hxA ((Subtype.ext hyx : (⟨y, hy⟩ : ↥𝒳) = ⟨x, hx⟩) ▸ hyA)
        have h0 : φ (OnePoint.some ⟨x, hx⟩) = 0 :=
          abs_eq_zero.mp (le_antisymm (by simpa [hxA] using hφx) (abs_nonneg _))
        simp [pullOnePoint, hx, hxS, h0]
    · have hxS : x ∉ S := fun ⟨y, _, hyx⟩ ↦ hx (hyx ▸ y.2); simp [pullOnePoint, hx, hxS]
  have h_prod_int : Integrable (fun x ↦ pullOnePoint 𝒳 φ x * w x) (domainMeasure 𝒳) :=
    hw_int.bdd_mul (c := 1) (measurable_pullOnePoint h𝒳_open hφ_meas).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; by_cases hx : x ∈ 𝒳
        · simp only [pullOnePoint, hx, ↓reduceDIte]
          exact (hφ_bd _).trans (by by_cases h : OnePoint.some (⟨x, hx⟩ : ↥𝒳) ∈ A <;> simp [h])
        · simp [pullOnePoint, hx])
  calc |∫ x, pullOnePoint 𝒳 φ x * w x ∂(domainMeasure 𝒳)|
      ≤ ∫ x, |pullOnePoint 𝒳 φ x * w x| ∂(domainMeasure 𝒳) := abs_integral_le_integral_abs
    _ ≤ ∫ x, S.indicator (fun x ↦ |w x|) x ∂(domainMeasure 𝒳) :=
        integral_mono h_prod_int.abs (hw_int.abs.indicator hS) h_pt
    _ = ∫ x in S, |w x| ∂(domainMeasure 𝒳) := integral_indicator hS

private lemma abs_integral_sub_measureReal_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {φ : α → ℝ} (hφ_meas : Measurable φ)
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) (_hAB : A ⊆ B)
    (hφ_A : ∀ z ∈ A, φ z = 1) (hφ_Bc : ∀ z ∉ B, φ z = 0)
    (hφ_Icc : ∀ z, φ z ∈ Set.Icc 0 1) :
    |∫ z, φ z ∂μ - μ.real A| ≤ μ.real (B \ A) := by
  classical
  have hφ_int : Integrable φ μ := Integrable.of_bound hφ_meas.aestronglyMeasurable 1
    (.of_forall fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hφ_Icc z).1]; exact (hφ_Icc z).2)
  have hA_int : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  have h_pt : ∀ z, |φ z - A.indicator (fun _ ↦ (1 : ℝ)) z| ≤
      (B \ A).indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦ by
    by_cases hzA : z ∈ A
    · simp [hzA, hφ_A z hzA]
    · by_cases hzB : z ∈ B
      · rw [Set.indicator_of_notMem hzA, sub_zero,
          Set.indicator_of_mem (⟨hzB, hzA⟩ : z ∈ B \ A), abs_of_nonneg (hφ_Icc z).1]
        exact (hφ_Icc z).2
      · simp [hzA, show z ∉ B \ A from fun h ↦ hzB h.1, hφ_Bc z hzB]
  rw [show μ.real A = ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) z ∂μ from by
      rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one],
    ← integral_sub hφ_int hA_int]
  calc |∫ z, (φ z - A.indicator (fun _ ↦ (1 : ℝ)) z) ∂μ|
      ≤ ∫ z, |φ z - A.indicator (fun _ ↦ (1 : ℝ)) z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, (B \ A).indicator (fun _ ↦ (1 : ℝ)) z ∂μ :=
        integral_mono (hφ_int.sub hA_int).abs ((integrable_const (1 : ℝ)).indicator (hB.diff hA))
          h_pt
    _ = μ.real (B \ A) := by
        rw [integral_indicator (hB.diff hA), setIntegral_const, smul_eq_mul, mul_one]

private lemma abs_sq_div_sub_sq_div_le {N₁ N₂ D₁ D₂ M : ℝ}
    (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hN₁ : |N₁| ≤ M) (hN₂ : |N₂| ≤ M) :
    |N₁ ^ 2 / D₁ - N₂ ^ 2 / D₂| ≤ 2 * M * |N₁ - N₂| + M ^ 2 * |D₁ - D₂| := by
  have hD₁_pos : 0 < D₁ := by linarith
  have hD₂_pos : 0 < D₂ := by linarith
  have h_term1 : |(N₁ ^ 2 - N₂ ^ 2) / D₁| ≤ 2 * M * |N₁ - N₂| := by
    rw [abs_div, abs_of_pos hD₁_pos]
    refine (div_le_self (abs_nonneg _) hD₁).trans ?_
    rw [show N₁ ^ 2 - N₂ ^ 2 = (N₁ + N₂) * (N₁ - N₂) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le N₁ N₂).trans (by linarith)) (abs_nonneg _)
  have h_term2 : |N₂ ^ 2 * (D₂ - D₁) / (D₁ * D₂)| ≤ M ^ 2 * |D₁ - D₂| := by
    rw [abs_div, abs_of_pos (mul_pos hD₁_pos hD₂_pos)]
    refine (div_le_self (abs_nonneg _) (by nlinarith)).trans ?_
    rw [abs_mul, abs_sub_comm D₂ D₁, abs_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hN₂ 2) (abs_nonneg _)
  rw [show N₁ ^ 2 / D₁ - N₂ ^ 2 / D₂ =
      (N₁ ^ 2 - N₂ ^ 2) / D₁ + N₂ ^ 2 * (D₂ - D₁) / (D₁ * D₂) by
    field_simp [hD₁_pos.ne', hD₂_pos.ne']; ring]
  exact (abs_add_le _ _).trans (add_le_add h_term1 h_term2)

/-- Compact-open inner/outer regularity sandwich `I ⊆ A ⊆ U` with `η.real (U \ I) < ε`
for a finite Borel measure `η` on a compact metric space. -/
lemma exists_compact_open_sandwich {α : Type*}
    [MetricSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α]
    (η : Measure α) [IsFiniteMeasure η]
    {A : Set α} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I U : Set α), IsCompact I ∧ IsOpen U ∧ I ⊆ A ∧ A ⊆ U ∧ η.real (U \ I) < ε := by
  have h_or : η.OuterRegular := inferInstance
  let δ := ENNReal.ofReal (ε / 2)
  have hδ : 0 < δ := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨U, hAU, hU_open, hU_lt⟩ :=
    h_or.outerRegular hA (η A + δ) (ENNReal.lt_add_right (measure_ne_top η A) hδ.ne')
  obtain ⟨W, hAcW, hW_open, hW_lt⟩ :=
    h_or.outerRegular hA.compl (η Aᶜ + δ) (ENNReal.lt_add_right (measure_ne_top η Aᶜ) hδ.ne')
  let I := Wᶜ
  have hU_diff : η (U \ A) < δ := by
    rw [measure_sdiff hAU hA.nullMeasurableSet (measure_ne_top η A)]
    exact ENNReal.sub_lt_of_lt_add (measure_mono hAU) (by rw [add_comm]; exact hU_lt)
  have hAI_diff : η (A \ I) < δ := by
    rw [show A \ I = W \ Aᶜ from by ext x; simp [I]; tauto,
      measure_sdiff hAcW hA.compl.nullMeasurableSet (measure_ne_top η Aᶜ)]
    exact ENNReal.sub_lt_of_lt_add (measure_mono hAcW) (by rw [add_comm]; exact hW_lt)
  refine ⟨I, U, hW_open.isClosed_compl.isCompact, hU_open, Set.compl_subset_comm.mp hAcW, hAU, ?_⟩
  rw [measureReal_def]
  refine (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top ?_).trans_eq
    (ENNReal.toReal_ofReal hε.le)
  calc η (U \ I) ≤ η ((U \ A) ∪ (A \ I)) :=
        measure_mono fun x ⟨hxU, hxI⟩ ↦ by by_cases hxA : x ∈ A <;> tauto
    _ ≤ η (U \ A) + η (A \ I) := measure_union_le _ _
    _ < δ + δ := ENNReal.add_lt_add hU_diff hAI_diff
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

private lemma abs_integral_ofLpWeakDual_sub_le {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (OnePoint ↥𝒳)] [BorelSpace (OnePoint ↥𝒳)]
    {r_K r_eps : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))}
    (hr_K : r_K ∈ hyperrectSet 𝒳 α) (hr_eps : r_eps ∈ hyperrectSet 𝒳 α)
    {φ_diff : OnePoint ↥𝒳 → ℝ} (hφ_m : Measurable φ_diff)
    {E_err : Set (OnePoint ↥𝒳)} (hE_m : MeasurableSet E_err)
    (hφ_bd : ∀ z, |φ_diff z| ≤ E_err.indicator (fun _ ↦ (1 : ℝ)) z)
    (h_diff : (fun x ↦ ofLpWeakDual 𝒳 r_eps x - ofLpWeakDual 𝒳 r_K x) =ᵐ[domainMeasure 𝒳]
      fun x ↦ (Real.exp α - 1) * pullOnePoint 𝒳 φ_diff x)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_int : Integrable w (domainMeasure 𝒳))
    {δ : ℝ} (hw_err : (pushOnePoint 𝒳 ((domainMeasure 𝒳).withDensity
      (fun x ↦ ENNReal.ofReal |w x|))).real E_err < 4 * δ) :
    |∫ x, ofLpWeakDual 𝒳 r_K x * w x ∂(domainMeasure 𝒳) -
        ∫ x, ofLpWeakDual 𝒳 r_eps x * w x ∂(domainMeasure 𝒳)| ≤ 4 * (Real.exp α - 1) * δ := by
  have h_pos_exp : 0 ≤ Real.exp α - 1 := sub_nonneg.mpr (Real.one_le_exp hα)
  have h_int_r : ∀ {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))}, r ∈ hyperrectSet 𝒳 α →
      Integrable (fun x ↦ ofLpWeakDual 𝒳 r x * w x) (domainMeasure 𝒳) := fun {r} hr ↦
    hw_int.bdd_mul (Lp.aestronglyMeasurable (ofLpWeakDual 𝒳 r))
      ((mem_hyperrectSet_iff.mp hr).mono fun _ hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]; exact hx.2)
  have h_eq : (∫ x, ofLpWeakDual 𝒳 r_eps x * w x ∂(domainMeasure 𝒳)) -
        ∫ x, ofLpWeakDual 𝒳 r_K x * w x ∂(domainMeasure 𝒳) =
      (Real.exp α - 1) * ∫ x, pullOnePoint 𝒳 φ_diff x * w x ∂(domainMeasure 𝒳) := by
    rw [← integral_sub (h_int_r hr_eps) (h_int_r hr_K), ← integral_const_mul]
    exact integral_congr_ae (h_diff.mono fun x hx ↦ by dsimp only at hx ⊢; rw [← sub_mul, hx]; ring)
  rw [abs_sub_comm, h_eq, abs_mul, abs_of_nonneg h_pos_exp]
  exact (mul_le_mul_of_nonneg_left ((abs_integral_pullOnePoint_mul_le h𝒳_open hw_int hφ_m
    hE_m hφ_bd).trans hw_err.le) h_pos_exp).trans_eq (by ring)

private lemma abs_bump_sub_indicator_le {α : Type*} (K_hat K₀ E_err : Set α) (φ : α → ℝ)
    (hK₀_sub : K₀ ⊆ K_hat) (h_Icc : ∀ z, φ z ∈ Set.Icc 0 1)
    (h_one : ∀ z ∈ K₀, φ z = 1) (h_zero : ∀ z ∉ K₀, z ∉ E_err → φ z = 0)
    (h_Kh : ∀ z ∈ K_hat, z ∉ E_err → z ∈ K₀) :
    ∀ z, |φ z - K_hat.indicator (fun _ ↦ (1 : ℝ)) z| ≤ E_err.indicator (fun _ ↦ (1 : ℝ)) z := by
  classical
  intro z
  by_cases hzK₀ : z ∈ K₀
  · rw [h_one z hzK₀, Set.indicator_of_mem (hK₀_sub hzK₀), sub_self, abs_zero]
    exact Set.indicator_apply_nonneg fun _ ↦ zero_le_one
  · by_cases hzErr : z ∈ E_err
    · rw [Set.indicator_of_mem hzErr]
      by_cases hzKh : z ∈ K_hat
      · rw [Set.indicator_of_mem hzKh]
        exact abs_sub_le_iff.mpr ⟨by linarith [(h_Icc z).2], by linarith [(h_Icc z).1]⟩
      · rw [Set.indicator_of_notMem hzKh, sub_zero, abs_of_nonneg (h_Icc z).1]
        exact (h_Icc z).2
    · rw [h_zero z hzK₀ hzErr, Set.indicator_of_notMem (fun h ↦ hzK₀ (h_Kh z h hzErr)),
        sub_zero, abs_zero, Set.indicator_of_notMem hzErr]

/-- **Lemma 16 (`lem : ineg crucial existence f`, `FactorizationFisher.tex:3547–3632`)**:
for any compact `K ⊆ 𝒳` and any weak-* limit `ν⁺ - ν⁻` decomposed into `ν₀ dx + ν₁⁺ - ν₁⁻`
with `ν₁⁺`, `ν₁⁻` supported on disjoint Lebesgue-null Borel sets `X₁⁺`, `X₁⁻` in
`OnePoint ↥𝒳`, `i(r_K) ≤ Ĩ* + (exp α - 1) * (∫_K ν₀ - ν₁⁻(X̂))`. -/
theorem dual_crucial_compact_ineq {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (OnePoint ↥𝒳)] [BorelSpace (OnePoint ↥𝒳)]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳))
    {νpos νneg : Measure (OnePoint ↥𝒳)} [IsFiniteMeasure νpos] [IsFiniteMeasure νneg]
    (h_mass : νpos.real Set.univ - νneg.real Set.univ = dualFisherInf 𝒳 α p₀ s)
    (h_lim : ∀ (g : C(OnePoint ↥𝒳, ℝ)) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))),
      ((ofLpWeakDual 𝒳 r : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[domainMeasure 𝒳]
        fun x ↦ @dite _ (x ∈ 𝒳) (Classical.propDecidable _)
          (fun hx ↦ g (OnePoint.some ⟨x, hx⟩)) (fun _ ↦ 1)) →
      (∀ z, 1 ≤ g z ∧ g z ≤ Real.exp α) →
      contFisherObj 𝒳 p₀ s r ≤ (∫ z, g z ∂νpos) - ∫ z, g z ∂νneg)
    {ν₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hν₀_int : Integrable ν₀ (domainMeasure 𝒳))
    {ν₁pos ν₁neg : Measure (OnePoint ↥𝒳)} [IsFiniteMeasure ν₁pos] [IsFiniteMeasure ν₁neg]
    {X₁pos X₁neg : Set (OnePoint ↥𝒳)}
    (hX₁pos_m : MeasurableSet X₁pos) (hX₁neg_m : MeasurableSet X₁neg)
    (hX₁_disj : Disjoint X₁pos X₁neg)
    (hdm_pos : ((domainMeasure 𝒳).comap Subtype.val).map OnePoint.some X₁pos = 0)
    (hdm_neg : ((domainMeasure 𝒳).comap Subtype.val).map OnePoint.some X₁neg = 0)
    (hν₁pos_supp : ν₁pos X₁posᶜ = 0)
    (hν₁neg_supp : ν₁neg X₁negᶜ = 0)
    (hdecomp : ∀ φ : C(OnePoint ↥𝒳, ℝ),
      (∫ z, φ z ∂νpos) - ∫ z, φ z ∂νneg =
        (∫ x, @dite _ (x ∈ 𝒳) (Classical.propDecidable _)
          (fun hx ↦ φ (OnePoint.some ⟨x, hx⟩)) (fun _ ↦ 0) *
          ν₀ x ∂(domainMeasure 𝒳)) +
          ((∫ z, φ z ∂ν₁pos) - ∫ z, φ z ∂ν₁neg))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K) (hK_sub : K ⊆ 𝒳)
    {r_K : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))}
    (hr_K : (ofLpWeakDual 𝒳 r_K : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[domainMeasure 𝒳]
      fun x ↦ 1 + (Real.exp α - 1) * K.indicator (fun _ ↦ 1) x) :
    contFisherObj 𝒳 p₀ s r_K ≤
      dualFisherInf 𝒳 α p₀ s +
        (Real.exp α - 1) * ((∫ x in K, ν₀ x ∂(domainMeasure 𝒳)) - ν₁neg.real Set.univ) := by
  classical
  have : LocallyCompactSpace ↥𝒳 := h𝒳_open.locallyCompactSpace
  have : MetrizableSpace (OnePoint ↥𝒳) := PaperLib.ProbabilityTheory.onePoint_metrizableSpace
  let _d : MetricSpace (OnePoint ↥𝒳) := TopologicalSpace.metrizableSpaceMetric (OnePoint ↥𝒳)
  let p₀_hat := pushOnePoint 𝒳 ((domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
  let sp₀_hat := pushOnePoint 𝒳
    ((domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (|s x| * p₀ x)))
  let ν₀_hat := pushOnePoint 𝒳 ((domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal |ν₀ x|))
  have hsp_abs_int : Integrable (fun x ↦ |s x| * p₀ x) (domainMeasure 𝒳) :=
    hsp_int.abs.congr (hp₀_nn.mono fun x hx ↦ by dsimp only; rw [abs_mul, abs_of_nonneg hx])
  have := isFiniteMeasure_withDensity_ofReal hp₀_int.2
  have := isFiniteMeasure_withDensity_ofReal hsp_abs_int.2
  have := isFiniteMeasure_withDensity_ofReal hν₀_int.abs.2
  have : IsFiniteMeasure p₀_hat := isFiniteMeasure_pushOnePoint h𝒳_open _
  have : IsFiniteMeasure sp₀_hat := isFiniteMeasure_pushOnePoint h𝒳_open _
  have : IsFiniteMeasure ν₀_hat := isFiniteMeasure_pushOnePoint h𝒳_open _
  let η : Measure (OnePoint ↥𝒳) := ν₁pos + ν₁neg + p₀_hat + sp₀_hat + ν₀_hat
  have : IsFiniteMeasure η := inferInstance
  have h_pos_exp : 0 ≤ Real.exp α - 1 := sub_nonneg.mpr (Real.one_le_exp hα)
  let M : ℝ := Real.exp α * ∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)
  have hM_nn : 0 ≤ M := mul_nonneg (Real.exp_pos α).le
    (integral_nonneg_of_ae (hp₀_nn.mono fun _ hx ↦ mul_nonneg (abs_nonneg _) hx))
  let C_i : ℝ := 4 * (Real.exp α - 1) * (2 * M + M ^ 2)
  let C_tot : ℝ := C_i + 13 * (Real.exp α - 1)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hC_tot_nn : 0 ≤ C_tot := by dsimp only [C_tot, C_i]; positivity
  let δ : ℝ := ε / (C_tot + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨Ipos, Upos, _, hUpos_open, hIpos_sub, hUpos_sup, hUpos_lt⟩ :=
    exists_compact_open_sandwich η hX₁pos_m hδ
  obtain ⟨Ineg, Uneg, hIneg_comp, hUneg_open, hIneg_sub, hUneg_sup, hUneg_lt⟩ :=
    exists_compact_open_sandwich η hX₁neg_m hδ
  let K_hat : Set (OnePoint ↥𝒳) := OnePoint.some '' (Subtype.val ⁻¹' K)
  have hK_hat_comp : IsCompact K_hat :=
    ((h𝒳_open.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage_iff
      (by simpa [Subtype.range_coe] using hK_sub)).mpr hK_comp).image OnePoint.continuous_coe
  let K₀ : Set (OnePoint ↥𝒳) := K_hat ∩ (Upos ∪ Uneg)ᶜ
  have hK₀_closed : IsClosed K₀ :=
    hK_hat_comp.isClosed.inter (hUpos_open.union hUneg_open).isClosed_compl
  obtain ⟨WK, Wneg, hWK_open, hWneg_open, hK₀_WK, hIneg_Wneg, hW_disj⟩ :=
    normal_separation hK₀_closed hIneg_comp.isClosed (Set.disjoint_left.mpr fun _ hzK hzI ↦
      hzK.2 (Or.inr (hUneg_sup (hIneg_sub hzI))))
  obtain ⟨IK', VK', -, hVK'_open, hIK'_sub, hK₀_VK', hVK'_lt⟩ :=
    exists_compact_open_sandwich η hK₀_closed.measurableSet hδ
  obtain ⟨Ineg', Vneg', -, hVneg'_open, hIneg'_sub, hIneg_Vneg', hVneg'_lt⟩ :=
    exists_compact_open_sandwich η hIneg_comp.isClosed.measurableSet hδ
  let VK : Set (OnePoint ↥𝒳) := VK' ∩ WK
  let Vneg : Set (OnePoint ↥𝒳) := Vneg' ∩ Wneg
  have hVK_open : IsOpen VK := hVK'_open.inter hWK_open
  have hVneg_open : IsOpen Vneg := hVneg'_open.inter hWneg_open
  have hK₀_VK : K₀ ⊆ VK := Set.subset_inter hK₀_VK' hK₀_WK
  have hIneg_Vneg : Ineg ⊆ Vneg := Set.subset_inter hIneg_Vneg' hIneg_Wneg
  have hV_disj : Disjoint VK Vneg := hW_disj.mono Set.inter_subset_right Set.inter_subset_right
  have hVK_lt : η.real (VK \ K₀) < δ := (measureReal_mono ((Set.sdiff_subset_sdiff_left
    Set.inter_subset_left).trans (Set.sdiff_subset_sdiff_right hIK'_sub))).trans_lt hVK'_lt
  have hVneg_lt : η.real (Vneg \ Ineg) < δ := (measureReal_mono ((Set.sdiff_subset_sdiff_left
    Set.inter_subset_left).trans (Set.sdiff_subset_sdiff_right hIneg'_sub))).trans_lt hVneg'_lt
  obtain ⟨φK, hφK_0, hφK_1, hφK_Icc⟩ := exists_continuous_zero_one_of_isClosed
    hVK_open.isClosed_compl hK₀_closed (Set.disjoint_compl_left_iff_subset.mpr hK₀_VK)
  obtain ⟨φneg, hφneg_0, hφneg_1, hφneg_Icc⟩ := exists_continuous_zero_one_of_isClosed
    hVneg_open.isClosed_compl hIneg_comp.isClosed
    (Set.disjoint_compl_left_iff_subset.mpr hIneg_Vneg)
  let g_eps : C(OnePoint ↥𝒳, ℝ) := ContinuousMap.const (OnePoint ↥𝒳) 1 +
    ContinuousMap.const (OnePoint ↥𝒳) (Real.exp α - 1) * (φK + φneg)
  have hφ_sum_Icc : ∀ z, φK z + φneg z ∈ Set.Icc 0 1 := fun z ↦
    ⟨add_nonneg (hφK_Icc z).1 (hφneg_Icc z).1, by
      by_cases hzV : z ∈ VK
      · have h0 : φneg z = 0 := hφneg_0 (Set.disjoint_left.mp hV_disj hzV)
        linarith [(hφK_Icc z).2]
      · have h0 : φK z = 0 := hφK_0 hzV; linarith [(hφneg_Icc z).2]⟩
  have hg_eps_bd : ∀ z, 1 ≤ g_eps z ∧ g_eps z ≤ Real.exp α := fun z ↦
    ⟨by change 1 ≤ 1 + (Real.exp α - 1) * (φK z + φneg z)
        linarith [mul_nonneg h_pos_exp (hφ_sum_Icc z).1],
     by change 1 + (Real.exp α - 1) * (φK z + φneg z) ≤ Real.exp α
        linarith [mul_le_of_le_one_right h_pos_exp (hφ_sum_Icc z).2]⟩
  let r_eps_fun : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ if hx : x ∈ 𝒳 then g_eps (OnePoint.some ⟨x, hx⟩) else 1
  have hr_eps_meas : Measurable r_eps_fun := by
    rw [show r_eps_fun = fun x ↦ pullOnePoint 𝒳 (fun z ↦ g_eps z - 1) x + 1 from
      funext fun x ↦ by by_cases hx : x ∈ 𝒳 <;> simp [r_eps_fun, pullOnePoint, hx]]
    exact (measurable_pullOnePoint h𝒳_open (g_eps.continuous.sub continuous_const).measurable).add
      measurable_const
  have hr_eps_bd : ∀ᵐ x ∂(domainMeasure 𝒳), 1 ≤ r_eps_fun x ∧ r_eps_fun x ≤ Real.exp α :=
    .of_forall fun x ↦ by
      by_cases hx : x ∈ 𝒳
      · simpa [r_eps_fun, hx] using hg_eps_bd (OnePoint.some ⟨x, hx⟩)
      · simp [r_eps_fun, hx, Real.one_le_exp hα]
  let r_eps := boundedWeakDual 𝒳 α r_eps_fun hr_eps_meas.aestronglyMeasurable hr_eps_bd
  have hr_eps_ae := ofLpWeakDual_boundedWeakDual_ae 𝒳 α _ hr_eps_meas.aestronglyMeasurable hr_eps_bd
  have hr_eps_lim := h_lim g_eps r_eps hr_eps_ae hg_eps_bd
  have hη_le_real : ∀ (μ : Measure (OnePoint ↥𝒳)), μ ≤ η → ∀ A, μ.real A ≤ η.real A :=
    fun μ hμ A ↦ ENNReal.toReal_mono (measure_ne_top η A) (hμ A)
  have hν₁pos_le_m : ν₁pos ≤ η := Measure.le_iff.mpr fun _ _ ↦
    le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have hν₁neg_le_m : ν₁neg ≤ η := Measure.le_iff.mpr fun _ _ ↦
    le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have hp₀_le_m : p₀_hat ≤ η := Measure.le_iff.mpr fun _ _ ↦
    le_add_self.trans (le_self_add.trans le_self_add)
  have hsp₀_le_m : sp₀_hat ≤ η := Measure.le_iff.mpr fun _ _ ↦ le_add_self.trans le_self_add
  have hν₀_le_m : ν₀_hat ≤ η := Measure.le_iff.mpr fun _ _ ↦ le_add_self
  have hdm_null : ∀ {μ : Measure (EuclideanSpace ℝ (Fin d))}, IsFiniteMeasure μ →
      μ ≪ domainMeasure 𝒳 → ∀ {A : Set (OnePoint ↥𝒳)}, MeasurableSet A →
      pushOnePoint 𝒳 (domainMeasure 𝒳) A = 0 → (pushOnePoint 𝒳 μ).real A = 0 :=
    fun _ hμ_ac _ hA hdm ↦ by
      rw [measureReal_def, pushOnePoint_null_of_domainMeasure_null h𝒳_open hμ_ac hA hdm,
        ENNReal.toReal_zero]
  let E_err : Set (OnePoint ↥𝒳) := (Upos ∪ Uneg) ∪ (VK \ K₀) ∪ Vneg
  have hE_err_meas : MeasurableSet E_err :=
    ((hUpos_open.union hUneg_open).measurableSet.union
      (hVK_open.measurableSet.diff hK₀_closed.measurableSet)).union hVneg_open.measurableSet
  have h_err_lt : ∀ {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ],
      μ ≪ domainMeasure 𝒳 → pushOnePoint 𝒳 μ ≤ η → (pushOnePoint 𝒳 μ).real E_err < 4 * δ :=
    fun {μ} _ h_ac h_le ↦ by
      have : IsFiniteMeasure (pushOnePoint 𝒳 μ) := isFiniteMeasure_pushOnePoint h𝒳_open μ
      have hU : ∀ {X U I : Set (OnePoint ↥𝒳)}, MeasurableSet X →
          pushOnePoint 𝒳 (domainMeasure 𝒳) X = 0 → η.real (U \ I) < δ → I ⊆ X →
          (pushOnePoint 𝒳 μ).real U < δ := fun {X U I} hX hdmX hUI hIX ↦ by
        have h1 := (measureReal_mono (μ := pushOnePoint 𝒳 μ)
          (Set.subset_sdiff_union U X)).trans (measureReal_union_le _ _)
        have h2 : (pushOnePoint 𝒳 μ).real (U \ X) < δ := (hη_le_real _ h_le _).trans_lt
          ((measureReal_mono (Set.sdiff_subset_sdiff_right hIX)).trans_lt hUI)
        linarith [hdm_null inferInstance h_ac hX hdmX]
      have h1 := hU hX₁pos_m hdm_pos hUpos_lt hIpos_sub
      have h2 := hU hX₁neg_m hdm_neg hUneg_lt hIneg_sub
      have h3 : (pushOnePoint 𝒳 μ).real (VK \ K₀) < δ := (hη_le_real _ h_le _).trans_lt hVK_lt
      have h_ineg0 : (pushOnePoint 𝒳 μ).real Ineg = 0 := hdm_null inferInstance h_ac
        hIneg_comp.isClosed.measurableSet (measure_mono_null hIneg_sub hdm_neg)
      have h4_le := (measureReal_mono (μ := pushOnePoint 𝒳 μ)
        (Set.subset_sdiff_union Vneg Ineg)).trans (measureReal_union_le _ _)
      have h4 : (pushOnePoint 𝒳 μ).real Vneg < δ := by
        linarith [(hη_le_real _ h_le _).trans_lt hVneg_lt]
      have hu1 := measureReal_union_le (μ := pushOnePoint 𝒳 μ) ((Upos ∪ Uneg) ∪ (VK \ K₀)) Vneg
      have hu2 := measureReal_union_le (μ := pushOnePoint 𝒳 μ) (Upos ∪ Uneg) (VK \ K₀)
      have hu3 := measureReal_union_le (μ := pushOnePoint 𝒳 μ) Upos Uneg
      linarith
  have hp₀_err_lt := h_err_lt (withDensity_absolutelyContinuous _ _) hp₀_le_m
  have hsp₀_err_lt := h_err_lt (withDensity_absolutelyContinuous _ _) hsp₀_le_m
  have hν₀_err_lt := h_err_lt (withDensity_absolutelyContinuous _ _) hν₀_le_m
  have h_int_cm : ∀ (φ : C(OnePoint ↥𝒳, ℝ)) (μ : Measure (OnePoint ↥𝒳)) [IsFiniteMeasure μ],
      Integrable (fun z ↦ φ z) μ := fun φ _ _ ↦
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_rhs_decomp : (∫ z, g_eps z ∂νpos) - ∫ z, g_eps z ∂νneg =
      dualFisherInf 𝒳 α p₀ s + (Real.exp α - 1) *
        (((∫ z, φK z ∂νpos) - ∫ z, φK z ∂νneg) +
          ((∫ z, φneg z ∂νpos) - ∫ z, φneg z ∂νneg)) := by
    have h_eq : ∀ (μ : Measure (OnePoint ↥𝒳)) [IsFiniteMeasure μ],
        ∫ z, g_eps z ∂μ = μ.real Set.univ +
          (Real.exp α - 1) * ((∫ z, φK z ∂μ) + ∫ z, φneg z ∂μ) := fun μ _ ↦ by
      have h_int_sum : Integrable (fun z ↦ (Real.exp α - 1) * (φK z + φneg z)) μ :=
        ((h_int_cm φK μ).add (h_int_cm φneg μ)).const_mul _
      rw [show (fun z ↦ g_eps z) = fun z ↦ (1 : ℝ) + (Real.exp α - 1) * (φK z + φneg z) from
          rfl, integral_add (integrable_const 1) h_int_sum, integral_const_mul,
        integral_add (h_int_cm φK μ) (h_int_cm φneg μ), integral_const, smul_eq_mul, mul_one]
    rw [h_eq νpos, h_eq νneg, ← h_mass]; ring
  have h_φK_sing : ∀ {ν : Measure (OnePoint ↥𝒳)} [IsFiniteMeasure ν] {X : Set (OnePoint ↥𝒳)},
      ν ≤ η → ν Xᶜ = 0 → (∀ z ∈ K₀, z ∉ X) → |∫ z, φK z ∂ν| < δ :=
    fun {ν} _ {X} hν hν_supp hdisj ↦ by
      have h0 : ν.real K₀ = 0 := by
        rw [measureReal_def, measure_mono_null (fun z hz ↦ hdisj z hz) hν_supp, ENNReal.toReal_zero]
      have hle := abs_integral_sub_measureReal_le ν φK.continuous.measurable
        hK₀_closed.measurableSet hVK_open.measurableSet hK₀_VK hφK_1 hφK_0 hφK_Icc
      rw [h0, sub_zero] at hle; exact hle.trans_lt ((hη_le_real ν hν _).trans_lt hVK_lt)
  have h_φK_ν₁pos :=
    h_φK_sing hν₁pos_le_m hν₁pos_supp fun _ hzK hzX ↦ hzK.2 (Or.inl (hUpos_sup hzX))
  have h_φK_ν₁neg :=
    h_φK_sing hν₁neg_le_m hν₁neg_supp fun _ hzK hzX ↦ hzK.2 (Or.inr (hUneg_sup hzX))
  have h_pull_K : ∀ x, pullOnePoint 𝒳 (K_hat.indicator (fun _ ↦ (1 : ℝ))) x =
      K.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
    by_cases hxK : x ∈ K
    · have hmem : OnePoint.some (⟨x, hK_sub hxK⟩ : ↥𝒳) ∈ K_hat := ⟨_, hxK, rfl⟩
      simp [pullOnePoint, hK_sub hxK, hxK, hmem]
    · by_cases hx : x ∈ 𝒳
      · have hnmem : OnePoint.some (⟨x, hx⟩ : ↥𝒳) ∉ K_hat := by
          rintro ⟨⟨y, hy⟩, hyK, hyx⟩
          have : y = x := Subtype.ext_iff.mp (OnePoint.coe_eq_coe.mp hyx)
          exact hxK (this ▸ hyK)
        simp [pullOnePoint, hx, hxK, hnmem]
      · simp [pullOnePoint, hx, hxK]
  have h_φK_ν₀ : |∫ x, (if hx : x ∈ 𝒳 then φK (OnePoint.some ⟨x, hx⟩) else 0) *
      ν₀ x ∂(domainMeasure 𝒳) - ∫ x in K, ν₀ x ∂(domainMeasure 𝒳)| < 4 * δ := by
    let ψ : OnePoint ↥𝒳 → ℝ := fun z ↦ φK z - K_hat.indicator (fun _ ↦ (1 : ℝ)) z
    have hψ_bd : ∀ z, |ψ z| ≤ E_err.indicator (fun _ ↦ (1 : ℝ)) z :=
      abs_bump_sub_indicator_le K_hat K₀ E_err (⇑φK) (fun _ h ↦ h.1) hφK_Icc hφK_1
        (fun _ hzK₀ hzErr ↦ hφK_0 (fun h ↦ hzErr (Or.inl (Or.inr ⟨h, hzK₀⟩))))
        (fun _ hzKh hzErr ↦ ⟨hzKh, fun h ↦ hzErr (Or.inl (Or.inl h))⟩)
    have h_int1 : Integrable (fun x ↦
        (if hx : x ∈ 𝒳 then φK (OnePoint.some ⟨x, hx⟩) else 0) * ν₀ x) (domainMeasure 𝒳) :=
      hν₀_int.bdd_mul
        (measurable_pullOnePoint h𝒳_open φK.continuous.measurable).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; by_cases hx : x ∈ 𝒳
          · simp only [hx, ↓reduceDIte, abs_of_nonneg (hφK_Icc _).1]; exact (hφK_Icc _).2
          · simp [hx])
    have h_int2 : Integrable (fun x ↦
        pullOnePoint 𝒳 (K_hat.indicator (fun _ ↦ (1 : ℝ))) x * ν₀ x) (domainMeasure 𝒳) :=
      (hν₀_int.indicator hK_comp.isClosed.measurableSet).congr (.of_forall fun x ↦ by
        by_cases hxK : x ∈ K <;> simp [h_pull_K x, hxK])
    rw [show (∫ x, (if hx : x ∈ 𝒳 then φK (OnePoint.some ⟨x, hx⟩) else 0) *
          ν₀ x ∂(domainMeasure 𝒳)) - ∫ x in K, ν₀ x ∂(domainMeasure 𝒳) =
        ∫ x, pullOnePoint 𝒳 ψ x * ν₀ x ∂(domainMeasure 𝒳) from by
      rw [← integral_indicator hK_comp.isClosed.measurableSet,
        show ∫ x, K.indicator ν₀ x ∂(domainMeasure 𝒳) =
          ∫ x, pullOnePoint 𝒳 (K_hat.indicator (fun _ ↦ (1 : ℝ))) x * ν₀ x ∂(domainMeasure 𝒳) from
          integral_congr_ae (.of_forall fun x ↦ by by_cases hxK : x ∈ K <;> simp [h_pull_K x, hxK]),
        ← integral_sub h_int1 h_int2]
      exact integral_congr_ae (.of_forall fun x ↦ by
        by_cases hx : x ∈ 𝒳
        · simp [pullOnePoint, ψ, hx]; ring
        · simp [pullOnePoint, hx])]
    exact (abs_integral_pullOnePoint_mul_le h𝒳_open hν₀_int
      (φK.continuous.measurable.sub (measurable_const.indicator hK_hat_comp.isClosed.measurableSet))
      hE_err_meas hψ_bd).trans_lt hν₀_err_lt
  have h_φK_bd : (∫ z, φK z ∂νpos) - ∫ z, φK z ∂νneg <
      (∫ x in K, ν₀ x ∂(domainMeasure 𝒳)) + 6 * δ := by
    rw [hdecomp φK]
    linarith [(abs_lt.mp h_φK_ν₀).2, (abs_lt.mp h_φK_ν₁pos).2, (abs_lt.mp h_φK_ν₁neg).1]
  have h_φneg_ν₀ : |∫ x, (if hx : x ∈ 𝒳 then φneg (OnePoint.some ⟨x, hx⟩) else 0) *
      ν₀ x ∂(domainMeasure 𝒳)| < 4 * δ := by
    have h_bd : ∀ z, |φneg z| ≤ E_err.indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦ by
      by_cases hzV : z ∈ Vneg
      · rw [Set.indicator_of_mem (Or.inr hzV), abs_of_nonneg (hφneg_Icc z).1]; exact (hφneg_Icc z).2
      · simp [hφneg_0 hzV, Set.indicator_apply_nonneg]
    exact (abs_integral_pullOnePoint_mul_le h𝒳_open hν₀_int φneg.continuous.measurable
      hE_err_meas h_bd).trans_lt hν₀_err_lt
  have h_φneg_ν₁pos : |∫ z, φneg z ∂ν₁pos| < δ := by
    have h0 : ν₁pos.real Ineg = 0 := by
      rw [measureReal_def, measure_mono_null (Set.subset_compl_iff_disjoint_right.mpr
        (hX₁_disj.symm.mono_left hIneg_sub)) hν₁pos_supp, ENNReal.toReal_zero]
    have hle := abs_integral_sub_measureReal_le ν₁pos φneg.continuous.measurable
      hIneg_comp.isClosed.measurableSet hVneg_open.measurableSet hIneg_Vneg hφneg_1 hφneg_0
      hφneg_Icc
    rw [h0, sub_zero] at hle; exact hle.trans_lt ((hη_le_real _ hν₁pos_le_m _).trans_lt hVneg_lt)
  have h_φneg_ν₁neg : ν₁neg.real Set.univ - 2 * δ < ∫ z, φneg z ∂ν₁neg := by
    have h1 := (abs_le.mp (abs_integral_sub_measureReal_le ν₁neg φneg.continuous.measurable
      hIneg_comp.isClosed.measurableSet hVneg_open.measurableSet hIneg_Vneg hφneg_1 hφneg_0
      hφneg_Icc)).1
    have h_eq : ν₁neg.real Set.univ = ν₁neg.real X₁neg := by
      rw [measureReal_def, measureReal_def]; congr 1
      have h := measure_add_measure_compl (μ := ν₁neg) hX₁neg_m
      rw [hν₁neg_supp, add_zero] at h; exact h.symm
    have h_univ_sub : ν₁neg.real Set.univ - ν₁neg.real Ineg ≤ ν₁neg.real (X₁neg \ Ineg) := by
      rw [h_eq, ← measureReal_sdiff hIneg_sub hIneg_comp.isClosed.measurableSet]
    linarith [(hη_le_real _ hν₁neg_le_m _).trans_lt hVneg_lt, (hη_le_real _ hν₁neg_le_m _).trans_lt
      ((measureReal_mono (Set.sdiff_subset_sdiff_left hUneg_sup)).trans_lt hUneg_lt)]
  have h_φneg_bd : (∫ z, φneg z ∂νpos) - ∫ z, φneg z ∂νneg < -ν₁neg.real Set.univ + 7 * δ := by
    rw [hdecomp φneg]; linarith [(abs_lt.mp h_φneg_ν₀).2, (abs_lt.mp h_φneg_ν₁pos).2]
  have h_rhs_bd : (∫ z, g_eps z ∂νpos) - ∫ z, g_eps z ∂νneg ≤
      dualFisherInf 𝒳 α p₀ s + (Real.exp α - 1) *
        ((∫ x in K, ν₀ x ∂(domainMeasure 𝒳)) - ν₁neg.real Set.univ) +
        13 * (Real.exp α - 1) * δ := by
    rw [h_rhs_decomp]
    linarith [mul_le_mul_of_nonneg_left (show ((∫ z, φK z ∂νpos) - ∫ z, φK z ∂νneg) +
      ((∫ z, φneg z ∂νpos) - ∫ z, φneg z ∂νneg) ≤
      ((∫ x in K, ν₀ x ∂(domainMeasure 𝒳)) - ν₁neg.real Set.univ) + 13 * δ by linarith) h_pos_exp]
  let φ_diff : OnePoint ↥𝒳 → ℝ := fun z ↦ (φK z + φneg z) - K_hat.indicator (fun _ ↦ (1 : ℝ)) z
  have hφ_diff_bd : ∀ z, |φ_diff z| ≤ E_err.indicator (fun _ ↦ (1 : ℝ)) z :=
    abs_bump_sub_indicator_le K_hat K₀ E_err (fun z ↦ φK z + φneg z) (fun _ h ↦ h.1) hφ_sum_Icc
      (fun z hzK₀ ↦ by simp [hφK_1 hzK₀, hφneg_0 (Set.disjoint_left.mp hV_disj (hK₀_VK hzK₀))])
      (fun z hzK₀ hzErr ↦ by
        simp [hφK_0 (fun h ↦ hzErr (Or.inl (Or.inr ⟨h, hzK₀⟩))),
          hφneg_0 (fun h ↦ hzErr (Or.inr h))])
      (fun _ hzKh hzErr ↦ ⟨hzKh, fun h ↦ hzErr (Or.inl (Or.inl h))⟩)
  have h_r_diff_ae : (fun x ↦ ofLpWeakDual 𝒳 r_eps x - ofLpWeakDual 𝒳 r_K x) =ᵐ[domainMeasure 𝒳]
      fun x ↦ (Real.exp α - 1) * pullOnePoint 𝒳 φ_diff x := by
    filter_upwards [hr_eps_ae, hr_K] with x h1 h2
    rw [h1, h2, ← h_pull_K x]
    by_cases hx : x ∈ 𝒳
    · simp [r_eps_fun, g_eps, hx, pullOnePoint, φ_diff]; ring
    · simp [r_eps_fun, g_eps, hx, pullOnePoint]
  have hr_K_mem : r_K ∈ hyperrectSet 𝒳 α := by
    rw [mem_hyperrectSet_iff]; filter_upwards [hr_K] with x hx
    rw [hx]; by_cases hxK : x ∈ K <;> simp [hxK, Real.one_le_exp hα]
  have hr_eps_mem : r_eps ∈ hyperrectSet 𝒳 α := boundedWeakDual_mem_hyperrectSet 𝒳 α _ _ _
  have hφ_m : Measurable φ_diff := (φK.continuous.measurable.add
    φneg.continuous.measurable).sub (measurable_const.indicator hK_hat_comp.isClosed.measurableSet)
  let N_K : ℝ := ∫ x, s x * ofLpWeakDual 𝒳 r_K x * p₀ x ∂(domainMeasure 𝒳)
  let N_e : ℝ := ∫ x, s x * ofLpWeakDual 𝒳 r_eps x * p₀ x ∂(domainMeasure 𝒳)
  have hD_K := (tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int hp₀_nn hp₀_one hr_K_mem).1
  have hD_e := (tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int hp₀_nn hp₀_one hr_eps_mem).1
  have h_num_bd : ∀ {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))},
      r ∈ hyperrectSet 𝒳 α → |∫ x, s x * ofLpWeakDual 𝒳 r x * p₀ x ∂(domainMeasure 𝒳)| ≤ M :=
    fun {r} hr ↦ by
      have hhr := mem_hyperrectSet_iff.mp hr
      have hint : Integrable (fun x ↦ s x * ofLpWeakDual 𝒳 r x * p₀ x) (domainMeasure 𝒳) :=
        (hsp_int.bdd_mul (Lp.aestronglyMeasurable (ofLpWeakDual 𝒳 r)) (hhr.mono fun _ hx ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]; exact hx.2)).congr
          (.of_forall fun _ ↦ by dsimp only; ring)
      exact abs_integral_le_integral_abs.trans ((integral_mono_ae hint.abs
        (hsp_abs_int.const_mul (Real.exp α)) (by
          filter_upwards [hhr, hp₀_nn] with x hrx hpx
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hrx.1] : 0 ≤ ofLpWeakDual 𝒳 r x),
            abs_of_nonneg hpx, mul_comm (|s x|), mul_assoc]
          exact mul_le_mul_of_nonneg_right hrx.2 (mul_nonneg (abs_nonneg _) hpx))).trans_eq
        (integral_const_mul _ _))
  have h_N_diff : |N_K - N_e| ≤ 4 * (Real.exp α - 1) * δ := by
    have h_wd : (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal |s x * p₀ x|) =
        (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (|s x| * p₀ x)) :=
      withDensity_congr_ae (hp₀_nn.mono fun x hx ↦ by dsimp only; rw [abs_mul, abs_of_nonneg hx])
    rw [show N_K - N_e = (∫ x, ofLpWeakDual 𝒳 r_K x * (s x * p₀ x) ∂(domainMeasure 𝒳)) -
        ∫ x, ofLpWeakDual 𝒳 r_eps x * (s x * p₀ x) ∂(domainMeasure 𝒳) from by
      dsimp only [N_K, N_e]; congr 1 <;> exact integral_congr_ae (.of_forall fun _ ↦ by ring)]
    exact abs_integral_ofLpWeakDual_sub_le h𝒳_open hα hr_K_mem hr_eps_mem hφ_m hE_err_meas
      hφ_diff_bd h_r_diff_ae hsp_int (h_wd ▸ hsp₀_err_lt)
  have h_D_diff : |tildeP 𝒳 p₀ r_K - tildeP 𝒳 p₀ r_eps| ≤ 4 * (Real.exp α - 1) * δ := by
    have h_wd : (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal |p₀ x|) =
        (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)) :=
      withDensity_congr_ae (hp₀_nn.mono fun x hx ↦ by dsimp only; rw [abs_of_nonneg hx])
    rw [tildeP_apply, tildeP_apply]
    exact abs_integral_ofLpWeakDual_sub_le h𝒳_open hα hr_K_mem hr_eps_mem hφ_m hE_err_meas
      hφ_diff_bd h_r_diff_ae hp₀_int (h_wd ▸ hp₀_err_lt)
  have h_i_diff : contFisherObj 𝒳 p₀ s r_K - contFisherObj 𝒳 p₀ s r_eps ≤ C_i * δ := by
    have h1 := (le_abs_self _).trans
      (abs_sq_div_sub_sq_div_le hD_K hD_e (h_num_bd hr_K_mem) (h_num_bd hr_eps_mem))
    have h2 : 2 * M * |N_K - N_e| + M ^ 2 * |tildeP 𝒳 p₀ r_K - tildeP 𝒳 p₀ r_eps| ≤ C_i * δ := by
      dsimp only [C_i]
      nlinarith [mul_le_mul_of_nonneg_left h_N_diff (by positivity : 0 ≤ 2 * M),
        mul_le_mul_of_nonneg_left h_D_diff (by positivity : 0 ≤ M ^ 2)]
    exact h1.trans h2
  have h_eps_lt : C_i * δ + 13 * (Real.exp α - 1) * δ < ε := by
    have h_pos_tot : 0 < C_tot + 1 := by linarith only [hC_tot_nn]
    have h1 : C_tot * δ < ε := calc
      C_tot * δ = (C_tot / (C_tot + 1)) * ε := by dsimp only [δ]; ring
      _ < 1 * ε := mul_lt_mul_of_pos_right
        ((div_lt_one h_pos_tot).mpr (by linarith only)) hε
      _ = ε := one_mul ε
    have h2 : C_i * δ + 13 * (Real.exp α - 1) * δ = C_tot * δ := by
      dsimp only [C_tot]; ring
    linarith only [h1, h2]
  linarith only [hr_eps_lim, h_rhs_bd, h_i_diff, h_eps_lt]

end OnePointAndLemma16

end Papers.arxiv_2507_21769
