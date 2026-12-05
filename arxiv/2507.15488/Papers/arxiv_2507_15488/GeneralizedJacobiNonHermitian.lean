module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Orive, Joaquín Sánchez-Lara,
   Daniel Seco, "Optimal polynomial approximants and orthogonal polynomials on the unit circle.
   An electrostatic approach", arXiv:2507.15488, https://arxiv.org/abs/2507.15488. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15488.InversionEquilibrium
public import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Generalized Jacobi Weights and Non-Hermitian Orthogonality on the Circle

Formalizes the generalized Jacobi weight `w(z) = ∏ |z - a_j|^{2 α_j}` (`\eqref{GJOPUC}`),
Lemma 4.1 (`\label{lem:nonhermit}`, `\eqref{CocCte}`, `\eqref{IdentPesos}`), and the
semi-classical polynomials `A(z)` and `B_n(z)` (`\eqref{WnABn}`) from Section 4 of
*Optimal polynomial approximants and orthogonal polynomials on the unit circle. An electrostatic
approach* (`arXiv:2507.15488`).

## Main declarations

* `Papers.«arxiv-2507.15488».genJacobiWeight`, `Papers.«arxiv-2507.15488».genJacobiMeasure`,
  `Papers.«arxiv-2507.15488».circleIntegrable_genJacobiWeight`,
  `Papers.«arxiv-2507.15488».isFiniteMeasure_genJacobiMeasure`,
  `Papers.«arxiv-2507.15488».infinite_support_genJacobiMeasure`
* `Papers.«arxiv-2507.15488».branchPowerFactor`, `Papers.«arxiv-2507.15488».genJacobiWeightC`,
  `Papers.«arxiv-2507.15488».genJacobiPhase`,
  `Papers.«arxiv-2507.15488».genJacobiWeightC_div_phase_eq`,
  `Papers.«arxiv-2507.15488».lem_nonhermit`
* `Papers.«arxiv-2507.15488».semiClassicalA`, `Papers.«arxiv-2507.15488».semiClassicalB`
-/

public section

noncomputable section

open Finset MeasureTheory Metric Polynomial
open scoped ComplexConjugate Interval Real Topology

namespace Papers.arxiv_2507_15488

/-! ### Section 1: Generalized Jacobi Weights and Measures -/

/-- Generalized Jacobi weight `\prod_{j=1}^m |z - a_j|^{2 α_j}` on `ℂ` (`\eqref{GJOPUC}`). -/
def genJacobiWeight {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) (z : ℂ) : ℝ :=
  ∏ j : Fin m, ‖z - (a j : ℂ)‖ ^ (2 * α j)

/-- Definitional unfolding of `genJacobiWeight`. -/
theorem genJacobiWeight_def {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) (z : ℂ) :
    genJacobiWeight a α z = ∏ j : Fin m, ‖z - (a j : ℂ)‖ ^ (2 * α j) :=
  (rfl)

/-- `genJacobiWeight` is everywhere nonnegative. -/
theorem genJacobiWeight_nonneg {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) (z : ℂ) :
    0 ≤ genJacobiWeight a α z :=
  Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- `genJacobiWeight` is strictly positive away from `{a_j}`. -/
theorem genJacobiWeight_pos {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) {z : ℂ}
    (hz : ∀ j : Fin m, z ≠ (a j : ℂ)) : 0 < genJacobiWeight a α z :=
  Finset.prod_pos fun j _ ↦
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz j))) _

/-- Generalized Jacobi measure `w(z) dθ / (2π)` on `Circle`. -/
def genJacobiMeasure {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) : Measure Circle :=
  TauCeti.circleDensityMeasure (genJacobiWeight a α)

/-- Definitional unfolding of `genJacobiMeasure`. -/
theorem genJacobiMeasure_def {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) :
    genJacobiMeasure a α = TauCeti.circleDensityMeasure (genJacobiWeight a α) :=
  (rfl)

private lemma circleMap_sub_circleMap (θ τ : ℝ) :
    circleMap 0 1 θ - circleMap 0 1 τ =
      2 * Complex.I * (Real.sin ((θ - τ) / 2) : ℂ) *
        Complex.exp (((θ + τ) / 2 : ℝ) * Complex.I) := by
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
  have hsin : (2 : ℂ) * Complex.I * (Real.sin ((θ - τ) / 2) : ℂ) =
      Complex.exp (((θ - τ) / 2 : ℝ) * Complex.I) -
        Complex.exp (((-((θ - τ) / 2) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hsin, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1 <;> congr 1 <;> push_cast <;> ring

private lemma norm_circleMap_sub_circleMap (θ τ : ℝ) :
    ‖circleMap 0 1 θ - circleMap 0 1 τ‖ = 2 * |Real.sin ((θ - τ) / 2)| := by
  rw [circleMap_sub_circleMap]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I]

private lemma integrableOn_abs_sub_rpow {θ₀ r δ : ℝ} (hr : -1 < r) (hδ : 0 < δ) :
    IntegrableOn (fun θ : ℝ ↦ |θ - θ₀| ^ r) (Metric.ball θ₀ δ) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ r) volume 0 δ :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have hR : IntervalIntegrable (fun θ : ℝ ↦ |θ - θ₀| ^ r) volume θ₀ (θ₀ + δ) := by
    have h1 : IntervalIntegrable (fun θ : ℝ ↦ (θ - θ₀) ^ r) volume θ₀ (θ₀ + δ) := by
      simpa [add_comm] using h0.comp_sub_right θ₀
    refine IntervalIntegrable.congr (fun θ hθ ↦ ?_) h1
    rw [Set.uIoc_of_le (by linarith)] at hθ
    rw [abs_of_pos (sub_pos.mpr hθ.1)]
  have hL : IntervalIntegrable (fun θ : ℝ ↦ |θ - θ₀| ^ r) volume (θ₀ - δ) θ₀ := by
    have h1 : IntervalIntegrable (fun θ : ℝ ↦ (θ₀ - θ) ^ r) volume (θ₀ - δ) θ₀ := by
      simpa [sub_eq_add_neg] using (h0.comp_sub_left θ₀).symm
    refine IntervalIntegrable.congr (fun θ hθ ↦ ?_) h1
    rw [Set.uIoc_of_le (by linarith)] at hθ
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hθ.2)]
  refine ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp
    (hL.trans hR)).mono_set fun θ hθ ↦ ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hθ
  exact ⟨by linarith, by linarith⟩

theorem measurable_genJacobiWeight_circle {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) :
    Measurable fun θ : ℝ ↦ genJacobiWeight a α (circleMap 0 1 θ) :=
  Finset.measurable_prod _ fun _ _ ↦
    (((continuous_circleMap 0 1).sub continuous_const).norm.measurable).pow_const _

private lemma local_integrableOn_genJacobiWeight {m : ℕ} {a : Fin m → Circle}
    (ha : Function.Injective a) {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) (θ₀ : ℝ) :
    ∃ δ > 0, IntegrableOn (fun θ : ℝ ↦ genJacobiWeight a α (circleMap 0 1 θ))
      (Metric.ball θ₀ δ) := by
  let S_ne := Finset.univ.filter fun j : Fin m ↦ (a j : ℂ) ≠ circleMap 0 1 θ₀
  have hne : ∀ j ∈ S_ne, ∃ δ > 0, ∃ M ≥ 0, ∀ θ ∈ Metric.ball θ₀ δ,
      ‖circleMap 0 1 θ - (a j : ℂ)‖ ^ (2 * α j) ≤ M := fun j hj ↦ by
    have hpos : 0 < ‖circleMap 0 1 θ₀ - (a j : ℂ)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hj).2.symm)
    have hcont : ContinuousAt (fun θ ↦ ‖circleMap 0 1 θ - (a j : ℂ)‖) θ₀ :=
      ((continuous_circleMap 0 1).sub continuous_const).norm.continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont
      (‖circleMap 0 1 θ₀ - (a j : ℂ)‖ / 2) (half_pos hpos)
    let c := ‖circleMap 0 1 θ₀ - (a j : ℂ)‖ / 2
    refine ⟨δ, hδ, max (c ^ (2 * α j)) ((2 : ℝ) ^ (2 * α j)),
      le_max_of_le_left (Real.rpow_nonneg (half_pos hpos).le _), fun θ hθ ↦ ?_⟩
    have hlb : c ≤ ‖circleMap 0 1 θ - (a j : ℂ)‖ := by
      have hd := hball hθ; rw [Real.dist_eq, abs_lt] at hd; dsimp [c]; linarith
    have hub : ‖circleMap 0 1 θ - (a j : ℂ)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by simp [Circle.norm_coe]; norm_num)
    rcases le_or_gt 0 (2 * α j) with h | h
    · exact (Real.rpow_le_rpow (norm_nonneg _) hub h).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (half_pos hpos) hlb h.le).trans (le_max_left _ _)
  choose! δf hδf Mf hMf hMf_ub using hne
  have hmin : ∀ S : Finset (Fin m), (∀ j ∈ S, 0 < δf j) →
      ∃ δ > 0, δ ≤ Real.pi ∧ ∀ j ∈ S, δ ≤ δf j := fun S ↦ by
    induction S using Finset.induction with
    | empty => exact fun _ ↦ ⟨Real.pi, Real.pi_pos, le_rfl, fun _ h ↦ absurd h (by simp)⟩
    | insert j s hj ih =>
      intro hs
      obtain ⟨δ', h1, h2, h3⟩ := ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
      refine ⟨min δ' (δf j), lt_min h1 (hs j (Finset.mem_insert_self j s)),
        (min_le_left _ _).trans h2, fun k hk ↦ ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h3 k hk')
  obtain ⟨δ, hδ, hδ_pi, hδ_le⟩ := hmin S_ne hδf
  let M_rest := ∏ j ∈ S_ne, Mf j
  have hM_nn : 0 ≤ M_rest := Finset.prod_nonneg hMf
  have hrest_ub : ∀ θ ∈ Metric.ball θ₀ δ,
      ∏ j ∈ S_ne, ‖circleMap 0 1 θ - (a j : ℂ)‖ ^ (2 * α j) ≤ M_rest := fun θ hθ ↦
    Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      fun j hj ↦ hMf_ub j hj θ (Metric.ball_subset_ball (hδ_le j hj) hθ)
  have hm : AEStronglyMeasurable (fun θ : ℝ ↦ genJacobiWeight a α (circleMap 0 1 θ))
      (volume.restrict (Metric.ball θ₀ δ)) :=
    (measurable_genJacobiWeight_circle a α).aestronglyMeasurable.restrict
  by_cases hhit : ∃ j₀ : Fin m, (a j₀ : ℂ) = circleMap 0 1 θ₀
  · obtain ⟨j₀, hj₀⟩ := hhit
    have hj₀_not : j₀ ∉ S_ne := by simp [S_ne, hj₀]
    have hsplit : Finset.univ = insert j₀ S_ne := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
        S_ne]; exact (eq_or_ne (a j : ℂ) (circleMap 0 1 θ₀)).imp
          (fun h ↦ ha (Subtype.ext (h.trans hj₀.symm))) id
    rcases le_or_gt 0 (2 * α j₀) with hα0 | hα0
    · refine ⟨δ, hδ, (integrableOn_const (C := M_rest * (2 : ℝ) ^ (2 * α j₀))
        (hs := measure_ball_lt_top.ne)).mono' hm ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_ball] with θ hθ
      rw [Real.norm_eq_abs, abs_of_nonneg (genJacobiWeight_nonneg a α _), genJacobiWeight_def,
        hsplit, Finset.prod_insert hj₀_not, mul_comm]
      have hub : ‖circleMap 0 1 θ - (a j₀ : ℂ)‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by simp [Circle.norm_coe]; norm_num)
      exact mul_le_mul (hrest_ub θ hθ) (Real.rpow_le_rpow (norm_nonneg _) hub hα0)
        (Real.rpow_nonneg (norm_nonneg _) _) hM_nn
    · refine ⟨δ, hδ, ((integrableOn_abs_sub_rpow (r := 2 * α j₀) (by linarith [hα j₀]) hδ).const_mul
        (M_rest * (2 / Real.pi) ^ (2 * α j₀))).mono' hm ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (ae_iff.mpr (by simp : volume {θ : ℝ | ¬ θ ≠ θ₀} = 0))] with θ hθ hθ_ne
      rw [Real.norm_eq_abs, abs_of_nonneg (genJacobiWeight_nonneg a α _), genJacobiWeight_def,
        hsplit, Finset.prod_insert hj₀_not, mul_comm, mul_assoc]
      have hdist : |θ - θ₀| ≤ Real.pi := by
        rw [Metric.mem_ball, Real.dist_eq] at hθ; exact hθ.le.trans hδ_pi
      have hlb : (2 / Real.pi) * |θ - θ₀| ≤ ‖circleMap 0 1 θ - (a j₀ : ℂ)‖ := by
        rw [hj₀, norm_circleMap_sub_circleMap]
        have hsin := Real.mul_abs_le_abs_sin (by rw [abs_div, abs_two]; linarith :
          |(θ - θ₀) / 2| ≤ Real.pi / 2)
        rw [abs_div, abs_two] at hsin; linarith
      refine mul_le_mul (hrest_ub θ hθ) ?_ (Real.rpow_nonneg (norm_nonneg _) _) hM_nn
      exact (Real.rpow_le_rpow_of_nonpos
        (mul_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr hθ_ne))) hlb hα0.le).trans_eq
        (Real.mul_rpow (by positivity) (abs_nonneg (θ - θ₀)))
  · have hS_eq : S_ne = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S_ne]
      exact fun h ↦ hhit ⟨j, h⟩
    refine ⟨δ, hδ, (integrableOn_const (C := M_rest) (hs := measure_ball_lt_top.ne)).mono' hm ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_ball] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (genJacobiWeight_nonneg a α _), genJacobiWeight_def,
      ← hS_eq]
    exact hrest_ub θ hθ

/-- `genJacobiWeight a α` is circle integrable on `C(0, 1)` when `a` is injective and
`-(1 / 2 : ℝ) < α j`. -/
theorem circleIntegrable_genJacobiWeight {m : ℕ} {a : Fin m → Circle}
    (ha : Function.Injective a) {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) :
    CircleIntegrable (genJacobiWeight a α) 0 1 := by
  have hloc : ∀ θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∃ U ∈ 𝓝 θ₀, IntegrableOn (fun θ : ℝ ↦ genJacobiWeight a α (circleMap 0 1 θ)) U := fun θ₀ _ ↦
    let ⟨δ, hδ, hi⟩ := local_integrableOn_genJacobiWeight ha hα θ₀
    ⟨Metric.ball θ₀ δ, Metric.ball_mem_nhds θ₀ hδ, hi⟩
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_nhds_subcover'
    (fun θ₀ hθ₀ ↦ (hloc θ₀ hθ₀).choose) (fun θ₀ hθ₀ ↦ (hloc θ₀ hθ₀).choose_spec.1)
  rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Icc_of_le Real.two_pi_pos.le]
  exact (integrableOn_finset_iUnion.mpr fun x _ ↦ (hloc x.1 x.2).choose_spec.2).mono_set ht

/-- `genJacobiMeasure a α` is a finite measure on `Circle`. -/
theorem isFiniteMeasure_genJacobiMeasure {m : ℕ} {a : Fin m → Circle}
    (ha : Function.Injective a) {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) :
    IsFiniteMeasure (genJacobiMeasure a α) :=
  TauCeti.isFiniteMeasure_circleDensityMeasure (circleIntegrable_genJacobiWeight ha hα)

private lemma mem_support_genJacobiMeasure {m : ℕ} {a : Fin m → Circle}
    (ha : Function.Injective a) {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j)
    {z₀ : Circle} (hz1 : z₀ ≠ 1) (hza : ∀ j : Fin m, z₀ ≠ a j) :
    z₀ ∈ (genJacobiMeasure a α).support := by
  have : IsFiniteMeasure (TauCeti.circleDensityMeasure (genJacobiWeight a α)) :=
    isFiniteMeasure_genJacobiMeasure ha hα
  rw [genJacobiMeasure_def, Measure.support_eq_forall_isOpen]
  intro U hz₀U hUopen
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp hUopen z₀ hz₀U
  let g : ℂ → ℝ := fun ζ ↦ max 0 (1 - dist ζ (z₀ : ℂ) / r)
  have hg_cont : Continuous g := continuous_const.max
    (continuous_const.sub ((continuous_id.dist continuous_const).div_const r))
  let θ₀ := if 0 ≤ Complex.arg (z₀ : ℂ) then Complex.arg (z₀ : ℂ)
    else Complex.arg (z₀ : ℂ) + 2 * Real.pi
  have hθ₀_mem : θ₀ ∈ Set.Ioo 0 (2 * Real.pi) := by
    have hlt := Complex.neg_pi_lt_arg (z₀ : ℂ); have hle := Complex.arg_le_pi (z₀ : ℂ)
    have h0 : Complex.arg (z₀ : ℂ) ≠ 0 := fun h ↦ hz1 (Circle.arg_eq_zero.mp h)
    dsimp [θ₀]; split_ifs with h
    · exact ⟨lt_of_le_of_ne h h0.symm, by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith, by linarith⟩
  have hθ₀_map : circleMap 0 1 θ₀ = (z₀ : ℂ) := by
    have hcirc : ∀ θ : ℝ, circleMap 0 1 θ = (Circle.exp θ : ℂ) := fun θ ↦ by
      simp [circleMap, Circle.coe_exp]
    rw [hcirc]; dsimp [θ₀]; split_ifs
    · exact congrArg ((↑) : Circle → ℂ) (Circle.exp_arg z₀)
    · exact congrArg ((↑) : Circle → ℂ) ((Circle.exp_add_two_pi _).trans (Circle.exp_arg z₀))
  let F : ℝ → ℝ := fun θ ↦ genJacobiWeight a α (circleMap 0 1 θ) * g (circleMap 0 1 θ)
  have hF_nn : ∀ θ, 0 ≤ F θ := fun _ ↦ mul_nonneg (genJacobiWeight_nonneg a α _) (le_max_left 0 _)
  have hF_int : IntervalIntegrable F volume 0 (2 * Real.pi) :=
    (circleIntegrable_genJacobiWeight ha hα).mul_continuousOn hg_cont.continuousOn
  have hF_pos : 0 < F θ₀ := by
    simpa [F, g, hθ₀_map] using genJacobiWeight_pos a α fun j h ↦ hza j (Subtype.ext h)
  have hF_cont : ContinuousAt F θ₀ := by
    refine ContinuousAt.mul ?_ (hg_cont.comp (continuous_circleMap 0 1)).continuousAt
    change Filter.Tendsto (fun θ ↦ ∏ j : Fin m, ‖circleMap 0 1 θ - (a j : ℂ)‖ ^ (2 * α j))
      (𝓝 θ₀) (𝓝 (∏ j : Fin m, ‖circleMap 0 1 θ₀ - (a j : ℂ)‖ ^ (2 * α j)))
    exact tendsto_finsetProd _ fun j _ ↦ ContinuousAt.rpow_const
      ((continuous_circleMap 0 1).sub continuous_const).norm.continuousAt
      (Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by
        rw [hθ₀_map]; exact fun h ↦ hza j (Subtype.ext h)))))
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hF_cont (F θ₀ / 2) (half_pos hF_pos)
  let δ' := min (δ / 2) (min (θ₀ / 2) ((2 * Real.pi - θ₀) / 2))
  have hδ' : 0 < δ' := lt_min (half_pos hδ)
    (lt_min (half_pos hθ₀_mem.1) (half_pos (by linarith [hθ₀_mem.2])))
  have hlo : 0 ≤ θ₀ - δ' := by
    have := (min_le_right (δ / 2) (min (θ₀ / 2) ((2 * Real.pi - θ₀) / 2))).trans
      (min_le_left (θ₀ / 2) ((2 * Real.pi - θ₀) / 2))
    linarith
  have hhi : θ₀ + δ' ≤ 2 * Real.pi := by
    have := (min_le_right (δ / 2) (min (θ₀ / 2) ((2 * Real.pi - θ₀) / 2))).trans
      (min_le_right (θ₀ / 2) ((2 * Real.pi - θ₀) / 2))
    linarith
  have hmono : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi → IntervalIntegrable F volume a b :=
    fun a b h1 h2 h3 ↦ hF_int.mono_set (by
      rw [Set.uIcc_of_le h2, Set.uIcc_of_le Real.two_pi_pos.le]; exact Set.Icc_subset_Icc h1 h3)
  have hsub_pos : 0 < ∫ θ in (θ₀ - δ')..(θ₀ + δ'), F θ :=
    (show 0 < ∫ _ in (θ₀ - δ')..(θ₀ + δ'), (F θ₀ / 2) by
      rw [intervalIntegral.integral_const, smul_eq_mul]; nlinarith).trans_le
      (intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hmono _ _ hlo (by linarith) hhi) fun θ hθ ↦ by
        have hd := hδ_ball (show θ ∈ Metric.ball θ₀ δ by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have := min_le_left (δ / 2) (min (θ₀ / 2) ((2 * Real.pi - θ₀) / 2))
          exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
        rw [Real.dist_eq, abs_lt] at hd; linarith)
  have hfull_pos : 0 < ∫ θ in 0..2 * Real.pi, F θ := by
    have hsplit : (∫ θ in 0..2 * Real.pi, F θ) =
        (∫ θ in 0..(θ₀ - δ'), F θ) + (∫ θ in (θ₀ - δ')..(θ₀ + δ'), F θ) +
          (∫ θ in (θ₀ + δ')..(2 * Real.pi), F θ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hmono _ _ le_rfl (by linarith) hhi) (hmono _ _ (by linarith) hhi le_rfl),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hmono _ _ le_rfl hlo (by linarith)) (hmono _ _ hlo (by linarith) hhi)]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hlo fun θ _ ↦ hF_nn θ,
      intervalIntegral.integral_nonneg (μ := volume) hhi fun θ _ ↦ hF_nn θ]
  have hint_pos : 0 < ∫ z : Circle, g (z : ℂ)
      ∂TauCeti.circleDensityMeasure (genJacobiWeight a α) := by
    have havg : ∫ z : Circle, g (z : ℂ) ∂TauCeti.circleDensityMeasure (genJacobiWeight a α) =
        Real.circleAverage (fun ζ ↦ genJacobiWeight a α ζ * g ζ) 0 1 := by
      simpa [smul_eq_mul] using TauCeti.integral_circleDensityMeasure (E := ℝ)
        (measurable_genJacobiWeight_circle a α).aestronglyMeasurable.restrict
        (fun ζ _ ↦ genJacobiWeight_nonneg a α ζ) g
    rw [havg, Real.circleAverage_def, smul_eq_mul]
    exact mul_pos (inv_pos.mpr Real.two_pi_pos) hfull_pos
  have hg_int : Integrable (fun z : Circle ↦ g (z : ℂ))
      (TauCeti.circleDensityMeasure (genJacobiWeight a α)) :=
    Integrable.of_bound ((hg_cont.comp continuous_subtype_val).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
        have hd : 0 ≤ dist (z : ℂ) (z₀ : ℂ) / r := div_nonneg dist_nonneg hr.le
        exact max_le zero_le_one (by linarith))
  have hreal_pos : 0 < (TauCeti.circleDensityMeasure (genJacobiWeight a α)).real U := by
    have hle := integral_mono hg_int ((integrable_const (1 : ℝ)).indicator hUopen.measurableSet)
      fun z ↦ by
        by_cases hzU : z ∈ U
        · rw [Set.indicator_of_mem hzU]
          have hd : 0 ≤ dist (z : ℂ) (z₀ : ℂ) / r := div_nonneg dist_nonneg hr.le
          exact max_le zero_le_one (by linarith)
        · rw [Set.indicator_of_notMem hzU]
          exact max_le le_rfl (sub_nonpos.mpr
            ((one_le_div hr).mpr (not_lt.mp fun h ↦ hzU (hr_ball h))))
    have hind : ∫ z : Circle, U.indicator (fun _ ↦ (1 : ℝ)) z
        ∂TauCeti.circleDensityMeasure (genJacobiWeight a α) =
        (TauCeti.circleDensityMeasure (genJacobiWeight a α)).real U := by
      simp [integral_indicator hUopen.measurableSet, integral_const]
    linarith
  exact (ENNReal.toReal_pos_iff.mp hreal_pos).1

/-- `genJacobiMeasure a α` has infinite support on `Circle`. -/
theorem infinite_support_genJacobiMeasure {m : ℕ} {a : Fin m → Circle}
    (ha : Function.Injective a) {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) :
    (genJacobiMeasure a α).support.Infinite := by
  have hcirc : (Set.univ : Set Circle).Infinite :=
    ((Set.Ioc_infinite Real.two_pi_pos).image
      (Circle.exp_injOn_Ioc (by norm_num : 2 * Real.pi - 0 ≤ 2 * Real.pi))).mono
        (Set.subset_univ _)
  refine (hcirc.sdiff ((Set.finite_singleton (1 : Circle)).union (Set.finite_range a))).mono
    fun z hz ↦ ?_
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, Set.mem_range,
    not_or, not_exists, true_and] at hz
  exact mem_support_genJacobiMeasure ha hα hz.1 fun j hj ↦ hz.2 j hj.symm

/-! ### Section 2: Complex Branch `W_n`, Piecewise-Constant Phase `λ`, and Lemma 4.1 -/

/-- Holomorphic branch factor `z^{-α₀} (z - a₀)^{2 α₀}` with cut from `a₀` through `-1`. -/
def branchPowerFactor (a₀ : Circle) (α₀ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((2 * α₀ : ℂ) *
    (Complex.log ((z - (a₀ : ℂ)) * Complex.exp (-Complex.I * (Complex.arg (a₀ : ℂ) / 2))) +
      Complex.I * (Complex.arg (a₀ : ℂ) / 2))) *
  Complex.exp (-(α₀ : ℂ) * Complex.log z)

/-- Definitional unfolding of `branchPowerFactor`. -/
theorem branchPowerFactor_def (a₀ : Circle) (α₀ : ℝ) (z : ℂ) :
    branchPowerFactor a₀ α₀ z =
      Complex.exp ((2 * α₀ : ℂ) *
        (Complex.log ((z - (a₀ : ℂ)) * Complex.exp (-Complex.I * (Complex.arg (a₀ : ℂ) / 2))) +
          Complex.I * (Complex.arg (a₀ : ℂ) / 2))) *
      Complex.exp (-(α₀ : ℂ) * Complex.log z) :=
  (rfl)

/-- Complex varying non-hermitian weight `W_n(z) = z^{-n} ∏_j z^{-α_j} (z - a_j)^{2 α_j}`. -/
def genJacobiWeightC {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  z ^ (-(n : ℤ)) * ∏ j : Fin m, branchPowerFactor (a j) (α j) z

/-- Definitional unfolding of `genJacobiWeightC`. -/
theorem genJacobiWeightC_def {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) (n : ℕ) (z : ℂ) :
    genJacobiWeightC a α n z =
      z ^ (-(n : ℤ)) * ∏ j : Fin m, branchPowerFactor (a j) (α j) z :=
  (rfl)

/-- Piecewise-constant unimodular phase factor `λ : Circle → Circle` on the arcs determined by
`{a_1, ..., a_m, -1}` in Lemma 4.1 (`\label{lem:nonhermit}`). -/
def genJacobiPhase {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) (z : Circle) : Circle :=
  ∏ j : Fin m,
    if Complex.arg (z : ℂ) < Complex.arg (a j : ℂ) then
      Circle.exp (α j * (Complex.arg (a j : ℂ) - Real.pi))
    else
      Circle.exp (α j * (Complex.arg (a j : ℂ) + Real.pi))

/-- Definitional unfolding of `genJacobiPhase`. -/
theorem genJacobiPhase_def {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) (z : Circle) :
    genJacobiPhase a α z =
      ∏ j : Fin m,
        if Complex.arg (z : ℂ) < Complex.arg (a j : ℂ) then
          Circle.exp (α j * (Complex.arg (a j : ℂ) - Real.pi))
        else
          Circle.exp (α j * (Complex.arg (a j : ℂ) + Real.pi)) :=
  (rfl)

/-- `genJacobiPhase a α` is constant on every open arc `Circle.exp '' Ioo θ₁ θ₂` inside
`Circle \ {-1}` avoiding all `a j`. -/
theorem genJacobiPhase_const_on_arc {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ)
    {θ₁ θ₂ : ℝ} (hlo : -Real.pi ≤ θ₁) (hhi : θ₂ ≤ Real.pi)
    (havoid : ∀ j : Fin m, Complex.arg (a j : ℂ) ∉ Set.Ioo θ₁ θ₂)
    {θ θ' : ℝ} (hθ : θ ∈ Set.Ioo θ₁ θ₂) (hθ' : θ' ∈ Set.Ioo θ₁ θ₂) :
    genJacobiPhase a α (Circle.exp θ) = genJacobiPhase a α (Circle.exp θ') := by
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Circle.arg_exp (by linarith [hθ.1]) (by linarith [hθ.2]),
    Circle.arg_exp (by linarith [hθ'.1]) (by linarith [hθ'.2])]
  have hiff : θ < Complex.arg (a j : ℂ) ↔ θ' < Complex.arg (a j : ℂ) := by
    by_contra hneq
    rcases lt_or_ge θ (Complex.arg (a j : ℂ)) with h1 | h1
    · exact havoid j ⟨hθ.1.trans h1,
        (not_lt.mp fun h2 ↦ hneq (iff_of_true h1 h2)).trans_lt hθ'.2⟩
    · exact havoid j ⟨hθ'.1.trans (by_contra fun h2 ↦ hneq (iff_of_false (not_lt.mpr h1) h2)),
        h1.trans_lt hθ.2⟩
  simp only [hiff]

theorem coe_eq_circleMap_arg (z : Circle) :
    (z : ℂ) = circleMap 0 1 (Complex.arg (z : ℂ)) := by
  have h := congrArg ((↑) : Circle → ℂ) (Circle.exp_arg z)
  rw [Circle.coe_exp] at h; simpa [circleMap] using h.symm

theorem circleMap_sub_rot (θ τ : ℝ) :
    (circleMap 0 1 θ - circleMap 0 1 τ) * Complex.exp (-Complex.I * (τ / 2)) =
      ((2 * Real.sin ((θ - τ) / 2) : ℝ) : ℂ) *
        Complex.exp (((θ + Real.pi) / 2 : ℝ) * Complex.I) := by
  rw [circleMap_sub_circleMap]
  have hI : Complex.I = Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) := by simp [Complex.exp_mul_I]
  calc (2 * Complex.I * (Real.sin ((θ - τ) / 2) : ℂ) *
          Complex.exp (((θ + τ) / 2 : ℝ) * Complex.I)) * Complex.exp (-Complex.I * (τ / 2))
      = ((2 * Real.sin ((θ - τ) / 2) : ℝ) : ℂ) *
          (Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) *
            (Complex.exp (((θ + τ) / 2 : ℝ) * Complex.I) *
              Complex.exp (-Complex.I * (τ / 2)))) := by
        push_cast; rw [← hI]; ring
    _ = ((2 * Real.sin ((θ - τ) / 2) : ℝ) : ℂ) *
          Complex.exp (((θ + Real.pi) / 2 : ℝ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma branchPowerFactor_circle_eq (a₀ : Circle) (α₀ : ℝ) {z : Circle} (hz1 : z ≠ -1)
    (hza : z ≠ a₀) :
    branchPowerFactor a₀ α₀ (z : ℂ) =
      ((‖(z : ℂ) - (a₀ : ℂ)‖ ^ (2 * α₀) : ℝ) : ℂ) *
        ((if Complex.arg (z : ℂ) < Complex.arg (a₀ : ℂ) then
          Circle.exp (α₀ * (Complex.arg (a₀ : ℂ) - Real.pi))
        else
          Circle.exp (α₀ * (Complex.arg (a₀ : ℂ) + Real.pi)) : Circle) : ℂ) := by
  let θ := Complex.arg (z : ℂ); let τ := Complex.arg (a₀ : ℂ)
  have hθ_lt : θ < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi _) fun h ↦ hz1 (Circle.injective_arg (by simpa [θ] using h))
  have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_arg _
  have hτ_mem : τ ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
  have hz_exp : (z : ℂ) = circleMap 0 1 θ := coe_eq_circleMap_arg z
  have ha_exp : (a₀ : ℂ) = circleMap 0 1 τ := coe_eq_circleMap_arg a₀
  have hlog_z : Complex.log (z : ℂ) = (θ : ℂ) * Complex.I := by
    rw [hz_exp]; simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
    exact Complex.log_exp (by simpa using hθ_gt) (by simpa using hθ_lt.le)
  have hrot : ((z : ℂ) - (a₀ : ℂ)) * Complex.exp (-Complex.I * (τ / 2)) =
      ((2 * Real.sin ((θ - τ) / 2) : ℝ) : ℂ) *
        Complex.exp (((θ + Real.pi) / 2 : ℝ) * Complex.I) := by
    rw [hz_exp, ha_exp]; exact circleMap_sub_rot θ τ
  have hnorm_s : ‖(z : ℂ) - (a₀ : ℂ)‖ = |2 * Real.sin ((θ - τ) / 2)| := by
    rw [hz_exp, ha_exp, norm_circleMap_sub_circleMap, abs_mul, abs_two]
  rw [branchPowerFactor_def, hrot, hlog_z]
  rcases lt_or_gt_of_ne (fun h ↦ hza (Circle.injective_arg h)) with hlt | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    have hsin : Real.sin ((θ - τ) / 2) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hθ_gt, hτ_mem.2])
    have hs_pos : 0 < -(2 * Real.sin ((θ - τ) / 2)) := by linarith
    have hprod : ((2 * Real.sin ((θ - τ) / 2) : ℝ) : ℂ) *
        Complex.exp (((θ + Real.pi) / 2 : ℝ) * Complex.I) =
        ((-(2 * Real.sin ((θ - τ) / 2)) : ℝ) : ℂ) *
          Complex.exp (((θ - Real.pi) / 2 : ℝ) * Complex.I) := by
      have hm1 : (-1 : ℂ) = Complex.exp (-(Real.pi : ℂ) * Complex.I) := by
        simp [Complex.exp_neg, Complex.exp_pi_mul_I]
      calc _ = ((-(2 * Real.sin ((θ - τ) / 2)) : ℝ) : ℂ) *
              ((-1 : ℂ) * Complex.exp (((θ + Real.pi) / 2 : ℝ) * Complex.I)) := by push_cast; ring
        _ = _ := by rw [hm1, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hprod, Complex.log_ofReal_mul hs_pos (Complex.exp_ne_zero _),
      Complex.log_exp (by simp; linarith) (by simp; linarith), ← Complex.exp_add,
      hnorm_s, abs_of_neg (by linarith), Real.rpow_def_of_pos hs_pos]
    rw [show (2 * (α₀ : ℂ)) *
        ((Real.log (-(2 * Real.sin ((θ - τ) / 2))) : ℂ) + ((θ - Real.pi) / 2 : ℝ) * Complex.I +
          Complex.I * ((τ : ℂ) / 2)) + -(α₀ : ℂ) * ((θ : ℂ) * Complex.I) =
        ((Real.log (-(2 * Real.sin ((θ - τ) / 2))) * (2 * α₀) : ℝ) : ℂ) +
          ((α₀ * (τ - Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Circle.coe_exp]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)]
    have hsin : 0 < Real.sin ((θ - τ) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ_lt, hτ_mem.1])
    have hs_pos : 0 < 2 * Real.sin ((θ - τ) / 2) := by linarith
    rw [Complex.log_ofReal_mul hs_pos (Complex.exp_ne_zero _),
      Complex.log_exp (by simp; linarith) (by simp; linarith), ← Complex.exp_add,
      hnorm_s, abs_of_pos hs_pos, Real.rpow_def_of_pos hs_pos]
    rw [show (2 * (α₀ : ℂ)) *
        ((Real.log (2 * Real.sin ((θ - τ) / 2)) : ℂ) + ((θ + Real.pi) / 2 : ℝ) * Complex.I +
          Complex.I * ((τ : ℂ) / 2)) + -(α₀ : ℂ) * ((θ : ℂ) * Complex.I) =
        ((Real.log (2 * Real.sin ((θ - τ) / 2)) * (2 * α₀) : ℝ) : ℂ) +
          ((α₀ * (τ + Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Circle.coe_exp]

private lemma coe_circle_prod {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.prod_insert hi, ih]

/-- Pointwise identity `\eqref{IdentPesos}` on `Circle \ ({-1} ∪ Set.range a)`:
`W_n(z) / λ(z) = w(z) * z^{-n}`. -/
theorem genJacobiWeightC_div_phase_eq {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) (n : ℕ)
    {z : Circle} (hz1 : z ≠ -1) (hza : ∀ j : Fin m, z ≠ a j) :
    genJacobiWeightC a α n (z : ℂ) / (genJacobiPhase a α z : ℂ) =
      (genJacobiWeight a α (z : ℂ) : ℂ) * (z : ℂ) ^ (-(n : ℤ)) := by
  rw [genJacobiWeightC_def, genJacobiWeight_def, genJacobiPhase_def, coe_circle_prod]
  have hprod : (∏ j : Fin m, branchPowerFactor (a j) (α j) (z : ℂ)) =
      (∏ j : Fin m, ((‖(z : ℂ) - (a j : ℂ)‖ ^ (2 * α j) : ℝ) : ℂ)) *
        (∏ j : Fin m, ((if Complex.arg (z : ℂ) < Complex.arg (a j : ℂ) then
          Circle.exp (α j * (Complex.arg (a j : ℂ) - Real.pi))
        else Circle.exp (α j * (Complex.arg (a j : ℂ) + Real.pi)) : Circle) : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ branchPowerFactor_circle_eq (a j) (α j) hz1 (hza j)
  have hne : (∏ j : Fin m, ((if Complex.arg (z : ℂ) < Complex.arg (a j : ℂ) then
      Circle.exp (α j * (Complex.arg (a j : ℂ) - Real.pi))
    else Circle.exp (α j * (Complex.arg (a j : ℂ) + Real.pi)) : Circle) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Circle.coe_ne_zero _
  rw [hprod, ← mul_assoc, mul_div_cancel_right₀ _ hne, Complex.ofReal_prod,
    mul_comm ((z : ℂ) ^ (-(n : ℤ)))]

theorem circleIntegrable_mul_weight {m : ℕ} {a : Fin m → Circle}
    (ha : Function.Injective a) {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) (n : ℕ)
    {g : ℂ → ℂ} (hg : ContinuousOn g (Metric.sphere (0 : ℂ) 1)) :
    CircleIntegrable
      (fun z ↦ g z * ((genJacobiWeight a α z : ℂ) * z ^ (-(n : ℤ)))) 0 1 := by
  have hreal := circleIntegrable_genJacobiWeight ha hα
  have hC : CircleIntegrable (fun z : ℂ ↦ (genJacobiWeight a α z : ℂ)) 0 1 :=
    ⟨Complex.ofRealCLM.integrable_comp hreal.1, Complex.ofRealCLM.integrable_comp hreal.2⟩
  have hcont : ContinuousOn (fun z : ℂ ↦ g z * z ^ (-(n : ℤ))) (Metric.sphere (0 : ℂ) |1|) := by
    rw [abs_one]
    exact hg.mul (continuousOn_id.zpow₀ _ fun z hz ↦ Or.inl (norm_ne_zero_iff.mp
      (by simp only [id_eq, mem_sphere_zero_iff_norm.mp hz]; exact one_ne_zero)))
  have hmul : CircleIntegrable
      (fun z ↦ (g z * z ^ (-(n : ℤ))) * (genJacobiWeight a α z : ℂ)) 0 1 :=
    hC.continuousOn_mul hcont
  refine (circleIntegrable_congr (f₁ := fun z ↦ (g z * z ^ (-(n : ℤ))) *
    (genJacobiWeight a α z : ℂ)) fun z _ ↦ by ring).mp hmul

theorem circleIntegral_genJacobiWeight_orthog {m : ℕ} {a : Fin m → Circle}
    (ha : Function.Injective a) {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j)
    (n k : ℕ) (hk : k < n) :
    (∮ z in C(0, 1), z ^ k * (opucPhi (genJacobiMeasure a α) n).eval z *
      ((genJacobiWeight a α z : ℂ) * z ^ (-(n : ℤ)))) = 0 := by
  have : IsFiniteMeasure (genJacobiMeasure a α) := isFiniteMeasure_genJacobiMeasure ha hα
  have hsupp := infinite_support_genJacobiMeasure ha hα
  let μ := genJacobiMeasure a α; let φ_n := opucPhi μ n
  have horth : circlePolyInner μ φ_n (X ^ (n - 1 - k)) = 0 :=
    opucPhi_orthog_X_pow hsupp n (by omega)
  have havg : circlePolyInner μ φ_n (X ^ (n - 1 - k)) =
      Real.circleAverage (fun ζ ↦
        (genJacobiWeight a α ζ : ℂ) * (φ_n.eval ζ * starRingEnd ℂ ((X ^ (n - 1 - k)).eval ζ)))
        0 1 := by
    dsimp [μ]; rw [circlePolyInner_def, genJacobiMeasure_def]
    simpa [Complex.real_smul, mul_assoc] using TauCeti.integral_circleDensityMeasure (E := ℂ)
      (measurable_genJacobiWeight_circle a α).aestronglyMeasurable.restrict
      (fun ζ _ ↦ genJacobiWeight_nonneg a α ζ)
      (fun ζ ↦ φ_n.eval ζ * starRingEnd ℂ ((X ^ (n - 1 - k)).eval ζ))
  have hcint : (∮ z in C(0, 1), z ^ k * φ_n.eval z *
        ((genJacobiWeight a α z : ℂ) * z ^ (-(n : ℤ)))) =
      (2 * (Real.pi : ℂ) * Complex.I) *
        Real.circleAverage (fun ζ ↦
          (genJacobiWeight a α ζ : ℂ) * (φ_n.eval ζ * starRingEnd ℂ ((X ^ (n - 1 - k)).eval ζ)))
          0 1 := by
    rw [Real.circleAverage_def, Complex.real_smul, ← mul_assoc,
      show (2 * (Real.pi : ℂ) * Complex.I) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = Complex.I by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpi],
      circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set ζ := circleMap 0 1 θ
    have hζ_norm : ‖ζ‖ = 1 := by simp [ζ]
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm]; exact one_ne_zero)
    have hconj : starRingEnd ℂ ζ = ζ⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hζ_norm]; simp
    have hpow : ζ * ζ ^ k * ζ ^ (-(n : ℤ)) = (starRingEnd ℂ ζ) ^ (n - 1 - k) := by
      rw [hconj, ← zpow_natCast (ζ⁻¹), ← zpow_neg_one, ← zpow_mul, ← zpow_natCast ζ k,
        ← zpow_one_add₀ hζ_ne, ← zpow_add₀ hζ_ne]
      congr 1; omega
    simp only [deriv_circleMap, smul_eq_mul, eval_pow, eval_X, map_pow]
    calc (ζ * Complex.I) * (ζ ^ k * φ_n.eval ζ * ((genJacobiWeight a α ζ : ℂ) * ζ ^ (-(n : ℤ))))
        = Complex.I * ((genJacobiWeight a α ζ : ℂ) *
            (φ_n.eval ζ * (ζ * ζ ^ k * ζ ^ (-(n : ℤ))))) := by ring
      _ = _ := by rw [hpow]
  rw [hcint, ← havg, horth, mul_zero]

/-- Lemma 4.1 (`\label{lem:nonhermit}`): the monic OPUC `φ_n` for `genJacobiMeasure a α`
satisfies the varying non-hermitian orthogonality relations
`∮ z in C(0, 1), z^k φ_n(z) W_n(z) / λ(z) dz = 0` for `0 ≤ k < n`. -/
theorem lem_nonhermit {m : ℕ} {a : Fin m → Circle} (ha : Function.Injective a)
    {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) (n k : ℕ) (hk : k < n) :
    (∮ z in C(0, 1), z ^ k * (opucPhi (genJacobiMeasure a α) n).eval z *
      (genJacobiWeightC a α n z /
        (genJacobiPhase a α (Circle.exp (Complex.arg z)) : ℂ))) = 0 := by
  refine Eq.trans ?_ (circleIntegral_genJacobiWeight_orthog ha hα n k hk)
  refine intervalIntegral.integral_congr_ae ?_
  let exc : Set ℂ := {-1} ∪ Set.range (fun j : Fin m ↦ (a j : ℂ))
  have hexc : (circleMap (0 : ℂ) 1 ⁻¹' exc).Countable :=
    ((Set.finite_singleton (-1 : ℂ)).union (Set.finite_range _)).countable.preimage_circleMap
      0 one_ne_zero
  filter_upwards [hexc.ae_notMem volume] with θ hθ _
  let z_c : Circle := ⟨circleMap 0 1 θ, circleMap_mem_sphere 0 zero_le_one θ⟩
  have hz1 : z_c ≠ -1 := fun h ↦ hθ (Set.mem_union_left _ (congrArg ((↑) : Circle → ℂ) h))
  have hza : ∀ j : Fin m, z_c ≠ a j := fun j h ↦
    hθ (Set.mem_union_right _ ⟨j, (congrArg ((↑) : Circle → ℂ) h).symm⟩)
  change deriv (circleMap 0 1) θ • _ = deriv (circleMap 0 1) θ • _
  rw [Circle.exp_arg z_c]; congr 2
  exact genJacobiWeightC_div_phase_eq a α n hz1 hza

/-! ### Section 3: Semi-Classical ODE, Partner Polynomial `S_n`, and Degree Bound -/

/-- Semi-classical denominator polynomial `A(z) = z ∏_{j=1}^m (z - a_j)` (`\eqref{WnABn}`). -/
def semiClassicalA {m : ℕ} (a : Fin m → Circle) : ℂ[X] :=
  X * ∏ j : Fin m, (X - C (a j : ℂ))

/-- Definitional unfolding of `semiClassicalA`. -/
theorem semiClassicalA_def {m : ℕ} (a : Fin m → Circle) :
    semiClassicalA a = X * ∏ j : Fin m, (X - C (a j : ℂ)) :=
  (rfl)

/-- Semi-classical numerator polynomial `B_n(z)` satisfying
`B_n(z) / A(z) = -(n + ∑ α_j) / z + ∑ 2 α_j / (z - a_j)` (`\eqref{WnABn}`). -/
def semiClassicalB {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) (n : ℕ) : ℂ[X] :=
  C (-((n : ℂ) + ∑ j : Fin m, (α j : ℂ))) * ∏ j : Fin m, (X - C (a j : ℂ)) +
    ∑ j : Fin m, C (2 * (α j : ℂ)) * X * ∏ r ∈ Finset.univ.erase j, (X - C (a r : ℂ))

/-- Definitional unfolding of `semiClassicalB`. -/
theorem semiClassicalB_def {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) (n : ℕ) :
    semiClassicalB a α n =
      C (-((n : ℂ) + ∑ j : Fin m, (α j : ℂ))) * ∏ j : Fin m, (X - C (a j : ℂ)) +
        ∑ j : Fin m, C (2 * (α j : ℂ)) * X * ∏ r ∈ Finset.univ.erase j, (X - C (a r : ℂ)) :=
  (rfl)


end Papers.arxiv_2507_15488
