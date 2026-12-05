module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, C. Yalçın Kaya,
   "Probability Density Estimation via Optimal Control", arXiv:2510.00835 (v1),
   https://arxiv.org/abs/2510.00835. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00835.Discretization
public import Papers.arxiv_2510_00835.VariationalAdjoint

import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Global Existence of Optimal Controls and Normal Adjoints

Coercivity, uniform-in-`n` bounds, Tonelli direct method in `H¹(0, 1)`, `W^{1,∞}(0, 1)` regularity
bootstrap, and global existence of solutions and normal Pontryagin adjoint systems for Problem
`(OCP)` and constrained Problem `(P)` in Markus Hegland and C. Yalçın Kaya,
*Probability Density Estimation via Optimal Control* (`arXiv:2510.00835v1`,
`densities.tex`).

## Main declarations

- **Coercivity & a priori bounds (`H¹(0, 1)`)**: `exists_zero_of_hasUnitExpIntegral`,
  `abs_evalAt2_sub_le_sqrt_mul_norm_gradient`,
  `abs_evalAt2_le_norm_gradient_of_hasUnitExpIntegral`, `ocpObjective2_ge_coercive`,
  `integral_evalAt2_le_zero_of_hasUnitExpIntegral`, `uniform_minimizer_bounds_of_w_one`.
- **Direct method in `H¹(0, 1)`**: `exists_isH1OCPMinimizer`.
- **Global existence in `W^{1,∞}(0, 1)`**: `exists_isOCPSolution`,
  `exists_isHalfScaledConstrainedProblemPSolution`, `exists_isConstrainedProblemPSolution`,
  `exists_isGeneralAdjointSystem`, `exists_isStageAdjointSystem`.
- **Intended-domain witness**: `exists_nondegenerate_normal_ocp_and_adjoint`.

## Source correspondence

- `densities.tex` (`arXiv:2510.00835v1`):
  - Variational Problem `(P)` and constrained optimal control formulation `(OCP)` (Section 2,
    lines 155–213): `exists_isH1OCPMinimizer`, `exists_isOCPSolution`,
    `exists_isHalfScaledConstrainedProblemPSolution`, `exists_isConstrainedProblemPSolution`.
  - Stagewise `(8a)–(8f)` and general `(9a)–(9e)` normal adjoint systems (Section 3,
    lines 262–335): `exists_isGeneralAdjointSystem`, `exists_isStageAdjointSystem`.
  - Uniform-in-`n` integral bounds for `w = 1` supporting the analysis of Remark 3 (Section 4,
    lines 399–404): `uniform_minimizer_bounds_of_w_one`.
  - Section 5.2 Example 1 normal reference prior on `[0, 1]` (lines 162, 566–585):
    `exists_nondegenerate_normal_ocp_and_adjoint`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_00835

open MeasureTheory Set Filter TopologicalSpace
open scoped BigOperators BoundedContinuousFunction ENNReal InnerProductSpace Topology

/-! ### 1. Private Sobolev and Measure Helpers -/

private lemma evalAt2_continuous (v : DensityW12) : Continuous (evalAt2 v) := by
  rw [show evalAt2 v = fun t ↦ evalRep2 v (Set.projIcc 0 1 zero_le_one t) from
    funext (evalAt2_def v)]
  exact (evalRep2 v).continuous.comp continuous_projIcc

private lemma evalAt2_continuousOn (v : DensityW12) : ContinuousOn (evalAt2 v) (Set.Icc 0 1) :=
  (evalAt2_continuous v).continuousOn

private lemma evalAt2_integral_gradient_sub (v : DensityW12) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∫ r in a..b, TauCeti.W1p.gradient v r = evalAt2 v b - evalAt2 v a := by
  have h := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one v
    ⟨a, ha⟩ ⟨b, hb⟩
  simpa only [evalAt2_def, evalRep2_def, Set.projIcc_of_mem zero_le_one ha,
    Set.projIcc_of_mem zero_le_one hb] using h

private lemma evalAt2_ae_restrict_hasDerivAt (v : DensityW12) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (densityDomain : Set ℝ),
      HasDerivAt (evalAt2 v) (TauCeti.W1p.gradient v t) t := by
  change ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), _
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one v] with t ht hm
  have hfn : (fun s ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one v
      (Set.projIcc 0 1 zero_le_one s)) = evalAt2 v := by ext s; rw [evalAt2_def, evalRep2_def]
  rw [hfn] at ht
  exact ht (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Set.Ioo_subset_Ioc_self hm)

private lemma evalAt2_intervalIntegrable_exp (v : DensityW12) :
    IntervalIntegrable (fun t ↦ Real.exp (evalAt2 v t)) volume 0 1 :=
  (Real.continuous_exp.comp (evalAt2_continuous v)).intervalIntegrable 0 1

private lemma intervalIntegrable_track2 (β : ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1))
    (v : DensityW12) :
    IntervalIntegrable (fun t ↦ β ^ 2 * (evalAt2 v t - w t) ^ 2) volume 0 1 :=
  ((((evalAt2_continuousOn v).sub hw).pow 2).const_mul (β ^ 2)).intervalIntegrable_of_Icc
    zero_le_one

private lemma intervalIntegrable_sq_gradient2 (v : DensityW12) :
    IntervalIntegrable (fun t ↦ (TauCeti.W1p.gradient v t) ^ 2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  change Integrable (fun t ↦ (TauCeti.W1p.gradient v t) ^ 2)
    (volume.restrict (densityDomain : Set ℝ))
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
    (Lp.memLp (TauCeti.W1p.gradient v))
  simpa only [Real.norm_eq_abs, sq_abs] using h

private lemma integral_sq_gradient_eq_norm_sq (v : DensityW12) :
    ∫ t in (0 : ℝ)..1, (TauCeti.W1p.gradient v t) ^ 2 = ‖TauCeti.W1p.gradient v‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
  change ∫ t in (densityDomain : Set ℝ), (TauCeti.W1p.gradient v t) ^ 2 = _
  simpa only [Real.norm_eq_abs, sq_abs] using
    MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.gradient v)

private lemma inner_indicator_Ioc_eq_intervalIntegral {s t : ℝ} (hst : s ≤ t)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (g : Lp ℝ 2 (volume.restrict (densityDomain : Set ℝ))) :
    ⟪indicatorConstLp 2 measurableSet_Ioc
        (measure_ne_top (volume.restrict (densityDomain : Set ℝ)) (Set.Ioc s t)) (1 : ℝ),
      g⟫_ℝ = ∫ r in s..t, g r := by
  rw [MeasureTheory.L2.inner_indicatorConstLp_one measurableSet_Ioc
      (measure_ne_top (volume.restrict (densityDomain : Set ℝ)) (Set.Ioc s t)) g,
    intervalIntegral.integral_of_le hst]
  change ∫ r, g r ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).restrict (Set.Ioc s t)) = _
  rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
    Measure.restrict_restrict_of_subset (Set.Ioc_subset_Ioc hs.1 ht.2)]

private lemma norm_indicator_Ioc_eq_sqrt {s t : ℝ} (hst : s ≤ t)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖indicatorConstLp 2 measurableSet_Ioc
      (measure_ne_top (volume.restrict (densityDomain : Set ℝ)) (Set.Ioc s t)) (1 : ℝ)‖ =
      Real.sqrt (t - s) := by
  set μ := volume.restrict (densityDomain : Set ℝ)
  set χ := indicatorConstLp 2 measurableSet_Ioc (measure_ne_top μ (Set.Ioc s t)) (1 : ℝ)
  have hsq : ‖χ‖ ^ 2 = t - s := by
    rw [← real_inner_self_eq_norm_sq,
      MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc
        measurableSet_Ioc,
      Set.inter_self, measureReal_def]
    change (volume.restrict (Set.Ioo (0 : ℝ) 1) (Set.Ioc s t)).toReal = t - s
    rw [Measure.restrict_apply measurableSet_Ioc,
      TauCeti.volume_Ioc_inter_Ioo_of_le_of_le hs.1 ht.2,
      ENNReal.toReal_ofReal (sub_nonneg.2 hst)]
  rw [← Real.sqrt_sq (norm_nonneg χ), hsq]

private lemma exists_w12_primitive (u : Lp ℝ 2 (volume.restrict (densityDomain : Set ℝ))) :
    ∃ v : DensityW12,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, evalAt2 v t = ∫ τ in (0 : ℝ)..t, u τ) ∧
        TauCeti.W1p.gradient v = u := by
  have hint : IntervalIntegrable u volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      ((Lp.memLp u).integrable one_le_two)
  let φ : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, u τ
  have hac := hint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hderiv : deriv φ =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] u := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hint] with t ht hm
    exact (ht (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Set.Ioo_subset_Icc_self hm) 0
      Set.left_mem_uIcc).deriv
  have hmem : MemLp (deriv φ) 2 (volume.restrict (densityDomain : Set ℝ)) :=
    (Lp.memLp u).ae_eq hderiv.symm
  obtain ⟨v, hv_eq, -⟩ := TauCeti.W1p.existsUnique_intervalRepresentativeL_eq zero_lt_one hac hmem
  have hv_eval : ∀ t ∈ Set.Icc (0 : ℝ) 1, evalAt2 v t = φ t := fun t ht ↦ by
    simpa only [evalAt2_def, evalRep2_def, Set.projIcc_of_mem zero_le_one ht] using hv_eq ⟨t, ht⟩
  have hgrad_ae : ⇑(TauCeti.W1p.gradient v) =ᵐ[volume.restrict (densityDomain : Set ℝ)] u := by
    change ⇑(TauCeti.W1p.gradient v) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] u
    have hae_grad : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        HasDerivAt (evalAt2 v) (TauCeti.W1p.gradient v t) t := evalAt2_ae_restrict_hasDerivAt v
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hderiv ⊢
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_grad
    filter_upwards [hae_grad, hderiv] with t ht1 ht2 hm
    have hrep : evalAt2 v =ᶠ[𝓝 t] φ := by
      filter_upwards [isOpen_Ioo.mem_nhds hm] with s hs
      exact hv_eval s (Set.Ioo_subset_Icc_self hs)
    rw [((ht1 hm).congr_of_eventuallyEq hrep.symm).deriv.symm]
    exact ht2 hm
  exact ⟨v, hv_eval, Lp.ext hgrad_ae⟩

private lemma integral_sq_ge_sq_integral {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    (∫ τ in (0 : ℝ)..1, f τ) ^ 2 ≤ ∫ τ in (0 : ℝ)..1, f τ ^ 2 := by
  set c : ℝ := ∫ τ in (0 : ℝ)..1, f τ
  have hi1 : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun τ ↦ f τ ^ 2) volume 0 1 :=
    (hf.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hnonneg : 0 ≤ ∫ τ in (0 : ℝ)..1, (f τ - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hexp : ∫ τ in (0 : ℝ)..1, (f τ - c) ^ 2 =
      (∫ τ in (0 : ℝ)..1, f τ ^ 2) - c ^ 2 := by
    have hfun : (fun τ ↦ (f τ - c) ^ 2) = fun τ ↦ (f τ ^ 2 - 2 * c * f τ) + c ^ 2 := by
      ext τ; ring
    rw [hfun, intervalIntegral.integral_add (hi2.sub (hi1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hi2 (hi1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    ring
  linarith

/-! ### 2. Coercivity and A Priori Bounds in `H¹(0, 1)` -/

/-- Any function `f` continuous on `[0, 1]` with `∫₀¹ exp(f(t)) dt = 1` vanishes at some point
`t₀ ∈ [0, 1]`. -/
theorem exists_zero_of_hasUnitExpIntegral {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hunit : HasUnitExpIntegral f) : ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, f t₀ = 0 := by
  have hint : IntervalIntegrable (fun t ↦ Real.exp (f t)) volume 0 1 :=
    (Real.continuous_exp.comp_continuousOn hf).intervalIntegrable_of_Icc zero_le_one
  have h1 : ∫ t in (0 : ℝ)..1, Real.exp (f t) = 1 := hasUnitExpIntegral_iff.mp hunit
  obtain ⟨t_min, hmin_mem, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 zero_le_one⟩ hf
  obtain ⟨t_max, hmax_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le_one⟩ hf
  rcases lt_or_ge 0 (f t_min) with hpos | hmin_le
  · have hle : Real.exp (f t_min) ≤ ∫ t in (0 : ℝ)..1, Real.exp (f t) := by
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using
        intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint
          fun t ht ↦ Real.exp_le_exp.2 (hmin ht)
    have hgt : (1 : ℝ) < Real.exp (f t_min) := by simpa using Real.exp_lt_exp.2 hpos
    linarith
  · rcases lt_or_ge (f t_max) 0 with hneg | hmax_ge
    · have hle : ∫ t in (0 : ℝ)..1, Real.exp (f t) ≤ Real.exp (f t_max) := by
        simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using
          intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
            fun t ht ↦ Real.exp_le_exp.2 (hmax ht)
      have hlt : Real.exp (f t_max) < 1 := by simpa using Real.exp_lt_exp.2 hneg
      linarith
    · exact isPreconnected_Icc.intermediate_value hmin_mem hmax_mem hf ⟨hmin_le, hmax_ge⟩

/-- Sobolev `C^{0, 1/2}` oscillation bound on `[0, 1]` for `v ∈ H¹(0, 1)`:
`|v(t) - v(s)| ≤ √|t - s| * ‖v'‖_{L²(0, 1)}`. -/
theorem abs_evalAt2_sub_le_sqrt_mul_norm_gradient (v : DensityW12) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |evalAt2 v t - evalAt2 v s| ≤ Real.sqrt |t - s| * ‖TauCeti.W1p.gradient v‖ := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm t s]
    exact this ht hs (le_of_not_ge hst)
  set μ := volume.restrict (densityDomain : Set ℝ)
  set χ := indicatorConstLp 2 measurableSet_Ioc (measure_ne_top μ (Set.Ioc s t)) (1 : ℝ)
  have hinner : ⟪χ, TauCeti.W1p.gradient v⟫_ℝ = evalAt2 v t - evalAt2 v s := by
    rw [inner_indicator_Ioc_eq_intervalIntegral hst hs ht (TauCeti.W1p.gradient v),
      evalAt2_integral_gradient_sub v hs ht]
  have hnorm := norm_indicator_Ioc_eq_sqrt hst hs ht
  have hle := abs_real_inner_le_norm χ (TauCeti.W1p.gradient v)
  rwa [hinner, hnorm, ← abs_of_nonneg (sub_nonneg.2 hst)] at hle

/-- Uniform `L^∞` bound on `[0, 1]` for normalized `H¹(0, 1)` functions:
`∫₀¹ exp(v) = 1` implies `|v(t)| ≤ ‖v'‖_{L²(0, 1)}` for all `t ∈ [0, 1]`. -/
theorem abs_evalAt2_le_norm_gradient_of_hasUnitExpIntegral {v : DensityW12}
    (hv : HasUnitExpIntegral (evalAt2 v)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |evalAt2 v t| ≤ ‖TauCeti.W1p.gradient v‖ := by
  obtain ⟨t₀, ht₀, hzero⟩ := exists_zero_of_hasUnitExpIntegral (evalAt2_continuousOn v) hv
  have hosc := abs_evalAt2_sub_le_sqrt_mul_norm_gradient v ht₀ ht
  rw [hzero, sub_zero] at hosc
  have hdist : |t - t₀| ≤ 1 :=
    abs_sub_le_iff.2 ⟨by linarith [ht.2, ht₀.1], by linarith [ht.1, ht₀.2]⟩
  have hsqrt : Real.sqrt |t - t₀| ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hdist
  exact hosc.trans (mul_le_of_le_one_left (norm_nonneg _) hsqrt)

/-- Quadratic coercivity of `ocpObjective2` on `{v : DensityW12 | HasUnitExpIntegral (evalAt2 v)}`
when `0 < α` and `w` is continuous on `[0, 1]`:
`(1 / 4) * ‖gradient v‖² - n² / α² ≤ ocpObjective2 g α β w v`. -/
theorem ocpObjective2_ge_coercive {n : ℕ} (g : SampleGrid n) {α : ℝ} (hα : 0 < α) (β : ℝ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1)) {v : DensityW12}
    (hv : HasUnitExpIntegral (evalAt2 v)) :
    (1 / 4 : ℝ) * ‖TauCeti.W1p.gradient v‖ ^ 2 - (n : ℝ) ^ 2 / α ^ 2 ≤
      ocpObjective2 g α β w v := by
  have hw_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, β ^ 2 * (evalAt2 v t - w t) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
  have hsum_le : ∑ i : Fin n, evalAt2 v (g.samplePt i) ≤
      (n : ℝ) * ‖TauCeti.W1p.gradient v‖ := by
    calc ∑ i : Fin n, evalAt2 v (g.samplePt i)
        ≤ ∑ _i : Fin n, ‖TauCeti.W1p.gradient v‖ :=
          Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans
            (abs_evalAt2_le_norm_gradient_of_hasUnitExpIntegral hv (g.samplePt_mem_Icc i))
      _ = (n : ℝ) * ‖TauCeti.W1p.gradient v‖ := by simp
  have hobj_ge : (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient v‖ ^ 2 -
      ((n : ℝ) / α) * ‖TauCeti.W1p.gradient v‖ ≤ ocpObjective2 g α β w v := by
    rw [ocpObjective2_def,
      intervalIntegral.integral_add (intervalIntegrable_track2 β hw v)
        (intervalIntegrable_sq_gradient2 v),
      integral_sq_gradient_eq_norm_sq v]
    have hmul : -((n : ℝ) / α) * ‖TauCeti.W1p.gradient v‖ ≤
        -(1 / α) * ∑ i : Fin n, evalAt2 v (g.samplePt i) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one hα.le)
      rw [show (1 / α) * ((n : ℝ) * ‖TauCeti.W1p.gradient v‖) =
          ((n : ℝ) / α) * ‖TauCeti.W1p.gradient v‖ by ring] at h1
      linarith
    linarith
  have hsq_compl : ((1 / 2 : ℝ) * ‖TauCeti.W1p.gradient v‖ - (n : ℝ) / α) ^ 2 ≥ 0 := sq_nonneg _
  have hring : (1 / 4 : ℝ) * ‖TauCeti.W1p.gradient v‖ ^ 2 - (n : ℝ) ^ 2 / α ^ 2 ≤
      (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient v‖ ^ 2 - ((n : ℝ) / α) * ‖TauCeti.W1p.gradient v‖ := by
    have hdiv : ((n : ℝ) / α) ^ 2 = (n : ℝ) ^ 2 / α ^ 2 := by ring
    linarith
  exact hring.trans hobj_ge

/-- Jensen's inequality for normalized `H¹(0, 1)` functions: `∫₀¹ exp(v) = 1` implies
`∫₀¹ v(t) dt ≤ 0`. -/
theorem integral_evalAt2_le_zero_of_hasUnitExpIntegral {v : DensityW12}
    (hv : HasUnitExpIntegral (evalAt2 v)) : ∫ t in (0 : ℝ)..1, evalAt2 v t ≤ 0 := by
  have hint_l : IntervalIntegrable (fun t ↦ evalAt2 v t + 1) volume 0 1 :=
    ((evalAt2_continuous v).add continuous_const).intervalIntegrable 0 1
  have hle : ∫ t in (0 : ℝ)..1, (evalAt2 v t + 1) ≤ ∫ t in (0 : ℝ)..1, Real.exp (evalAt2 v t) :=
    intervalIntegral.integral_mono zero_le_one hint_l (evalAt2_intervalIntegrable_exp v)
      fun t ↦ Real.add_one_le_exp (evalAt2 v t)
  rw [intervalIntegral.integral_add ((evalAt2_continuous v).intervalIntegrable 0 1)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
    hasUnitExpIntegral_iff.mp hv] at hle
  linarith

private lemma samplePt_mem_bin {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    (j : ℝ) / (n : ℝ) ≤ (SampleGrid.uniform n).samplePt j ∧
      (SampleGrid.uniform n).samplePt j ≤ ((j : ℝ) + 1) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [SampleGrid.uniform_samplePt, Nat.cast_add, Nat.cast_one]
  refine ⟨(div_le_div_iff₀ hn_pos hn1_pos).2 ?_, ?_⟩
  · have hj : (j : ℝ) ≤ n := by exact_mod_cast j.isLt.le
    linarith
  · exact div_le_div_of_nonneg_left (by positivity) hn_pos (by linarith)

private lemma sum_evalAt2_samplePt_le_norm_gradient {n : ℕ} (hn : 1 ≤ n) {v : DensityW12}
    (hv : HasUnitExpIntegral (evalAt2 v)) :
    ∑ j : Fin n, evalAt2 v ((SampleGrid.uniform n).samplePt j) ≤ ‖TauCeti.W1p.gradient v‖ := by
  set g := SampleGrid.uniform n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (n : ℝ)
  have ha_mem : ∀ k ≤ n, a k ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le,
      div_le_one_of_le₀ (by exact_mod_cast hk) hn_pos.le⟩
  have hint_gabs : IntervalIntegrable (fun r ↦ |TauCeti.W1p.gradient v r|) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    change Integrable (fun r ↦ |TauCeti.W1p.gradient v r|) (volume.restrict (densityDomain : Set ℝ))
    exact ((Lp.memLp (TauCeti.W1p.gradient v)).integrable one_le_two).abs
  have hint_v : IntervalIntegrable (evalAt2 v) volume 0 1 :=
    (evalAt2_continuous v).intervalIntegrable 0 1
  have hbin_le : ∀ j : Fin n, evalAt2 v (g.samplePt j) -
      (n : ℝ) * ∫ τ in a j.val..a (j.val + 1), evalAt2 v τ ≤
      ∫ r in a j.val..a (j.val + 1), |TauCeti.W1p.gradient v r| := fun j ↦ by
    have haj : a j.val ∈ Set.Icc (0 : ℝ) 1 := ha_mem j.val j.isLt.le
    have hbj : a (j.val + 1) ∈ Set.Icc (0 : ℝ) 1 := ha_mem (j.val + 1) j.isLt
    have hab : a j.val ≤ a (j.val + 1) := by dsimp [a]; gcongr; exact Nat.le_succ _
    have hbin_sub : Set.uIcc (a j.val) (a (j.val + 1)) ⊆ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc haj.1 hbj.2
    have hpt_mem : g.samplePt j ∈ Set.Icc (a j.val) (a (j.val + 1)) := by
      dsimp [a]; simpa only [Set.mem_Icc, Nat.cast_add, Nat.cast_one] using samplePt_mem_bin hn j
    have hosc : ∀ τ ∈ Set.Icc (a j.val) (a (j.val + 1)),
        evalAt2 v (g.samplePt j) - evalAt2 v τ ≤
          ∫ r in a j.val..a (j.val + 1), |TauCeti.W1p.gradient v r| := fun τ hτ ↦ by
      rw [← evalAt2_integral_gradient_sub v (Set.Icc_subset_Icc haj.1 hbj.2 hτ)
        (g.samplePt_mem_Icc j)]
      refine (le_abs_self _).trans ?_
      rcases le_total τ (g.samplePt j) with hle | hle
      · exact (intervalIntegral.abs_integral_le_integral_abs hle).trans
          (intervalIntegral.integral_mono_interval hτ.1 hle hpt_mem.2
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (hint_gabs.mono_set hbin_sub))
      · rw [intervalIntegral.integral_symm, abs_neg]
        exact (intervalIntegral.abs_integral_le_integral_abs hle).trans
          (intervalIntegral.integral_mono_interval hpt_mem.1 hle hτ.2
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (hint_gabs.mono_set hbin_sub))
    have hmono := intervalIntegral.integral_mono_on hab
      ((intervalIntegrable_const.sub (hint_v.mono_set hbin_sub))) intervalIntegrable_const hosc
    have hlen : a (j.val + 1) - a j.val = 1 / (n : ℝ) := by
      dsimp [a]; push_cast; field_simp [hn_pos.ne']; ring
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hint_v.mono_set hbin_sub),
      intervalIntegral.integral_const, intervalIntegral.integral_const, hlen, smul_eq_mul,
      smul_eq_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono hn_pos.le
    have hn_inv : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hn_inv, one_mul, one_mul] at hmul
    exact hmul
  have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hbin_le j
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_le
  have hadj_v : ∑ j : Fin n, ∫ τ in a j.val..a (j.val + 1), evalAt2 v τ =
      ∫ τ in (0 : ℝ)..1, evalAt2 v τ := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ τ in a k..a (k + 1), evalAt2 v τ)]
    have heq := intervalIntegral.sum_integral_adjacent_intervals (a := a) (f := evalAt2 v)
      fun k hk ↦ hint_v.mono_set (by
        rw [Set.uIcc_of_le (by dsimp [a]; gcongr; exact Nat.le_succ k),
          Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc (ha_mem k hk.le).1 (ha_mem (k + 1) hk).2)
    simpa only [a, Nat.cast_zero, zero_div, div_self hn_pos.ne'] using heq
  have hadj_g : ∑ j : Fin n, ∫ r in a j.val..a (j.val + 1), |TauCeti.W1p.gradient v r| =
      ∫ r in (0 : ℝ)..1, |TauCeti.W1p.gradient v r| := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ r in a k..a (k + 1), |TauCeti.W1p.gradient v r|)]
    have heq := intervalIntegral.sum_integral_adjacent_intervals (a := a)
      (f := fun r ↦ |TauCeti.W1p.gradient v r|) fun k hk ↦ hint_gabs.mono_set (by
        rw [Set.uIcc_of_le (by dsimp [a]; gcongr; exact Nat.le_succ k),
          Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc (ha_mem k hk.le).1 (ha_mem (k + 1) hk).2)
    simpa only [a, Nat.cast_zero, zero_div, div_self hn_pos.ne'] using heq
  rw [hadj_v, hadj_g] at hsum_le
  have hv_nonpos := integral_evalAt2_le_zero_of_hasUnitExpIntegral hv
  have hl1 : ∫ r in (0 : ℝ)..1, |TauCeti.W1p.gradient v r| ≤ ‖TauCeti.W1p.gradient v‖ := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    change ∫ r in (densityDomain : Set ℝ), |TauCeti.W1p.gradient v r| ≤ ‖TauCeti.W1p.gradient v‖
    have hnorm := MeasureTheory.Lp.integral_norm_le_mul_norm (TauCeti.W1p.gradient v)
    have huniv : ((volume.restrict (densityDomain : Set ℝ)) Set.univ ^
        (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = 1 := by simp
    simpa only [Real.norm_eq_abs, huniv, one_mul] using hnorm
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hn_pos.le hv_nonpos]

/-- Uniform-in-`n` a priori bounds for any `H¹(0, 1)` minimizer on the uniform grid `uniform n`
with `α = 1`, `β = 1`, and `w = 1` (`1 ≤ n`). -/
theorem uniform_minimizer_bounds_of_w_one {n : ℕ} (hn : 1 ≤ n) {v : DensityW12}
    (hv : HasUnitExpIntegral (evalAt2 v))
    (hmin : ∀ y : DensityW12, HasUnitExpIntegral (evalAt2 y) →
      ocpObjective2 (SampleGrid.uniform n) 1 1 (fun _ ↦ 1) v ≤
        ocpObjective2 (SampleGrid.uniform n) 1 1 (fun _ ↦ 1) y) :
    ocpObjective2 (SampleGrid.uniform n) 1 1 (fun _ ↦ 1) v ≤ 1 / 2 ∧
      ∑ j : Fin n, evalAt2 v ((SampleGrid.uniform n).samplePt j) ≤ ‖TauCeti.W1p.gradient v‖ ∧
      1 ≤ |∫ τ in (0 : ℝ)..1, (evalAt2 v τ - 1)| ∧
      |∫ τ in (0 : ℝ)..1, (evalAt2 v τ - 1)| ≤ 2 := by
  set g := SampleGrid.uniform n
  have hzero_unit : HasUnitExpIntegral (evalAt2 0) :=
    hasUnitExpIntegral_iff.2 (by simp [evalAt2_zero])
  have hobj_zero : ocpObjective2 g 1 1 (fun _ ↦ 1) 0 = 1 / 2 := by
    rw [ocpObjective2_def]
    simp only [evalAt2_zero, Finset.sum_const_zero, mul_zero, zero_add, one_pow,
      zero_sub, neg_sq, one_mul]
    rw [show TauCeti.W1p.gradient (0 : DensityW12) = 0 from by
      rw [← TauCeti.W1p.gradientL_apply, map_zero]]
    have h0_int : ∫ t in (0 : ℝ)..1,
        (1 + ((0 : Lp ℝ 2 (volume.restrict (densityDomain : Set ℝ))) t) ^ 2) = 1 := by
      have hae : (0 : Lp ℝ 2 (volume.restrict (densityDomain : Set ℝ))) =ᵐ[
          volume.restrict (Set.Ioc (0 : ℝ) 1)] fun _ ↦ 0 := by
        rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
        exact MeasureTheory.Lp.coeFn_zero ℝ 2 (volume.restrict (densityDomain : Set ℝ))
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae
      rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (1 : ℝ)) (by
        filter_upwards [hae] with t ht hm
        rw [ht (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hm)]; norm_num)]
      simp
    rw [h0_int, mul_one]
  have hobj_le : ocpObjective2 g 1 1 (fun _ ↦ 1) v ≤ 1 / 2 :=
    (hmin 0 hzero_unit).trans_eq hobj_zero
  have hsum_bins : ∑ j : Fin n, evalAt2 v (g.samplePt j) ≤ ‖TauCeti.W1p.gradient v‖ :=
    sum_evalAt2_samplePt_le_norm_gradient hn hv
  have hint_sub : IntervalIntegrable (fun τ ↦ (evalAt2 v τ - 1) ^ 2) volume 0 1 :=
    (((evalAt2_continuousOn v).sub continuousOn_const).pow 2).intervalIntegrable_of_Icc zero_le_one
  have hI1_bound : ∫ τ in (0 : ℝ)..1, (evalAt2 v τ - 1) ^ 2 ≤ 2 := by
    have hobj_eq : ocpObjective2 g 1 1 (fun _ ↦ 1) v =
        -(∑ j : Fin n, evalAt2 v (g.samplePt j)) +
          (1 / 2) * ((∫ τ in (0 : ℝ)..1, (evalAt2 v τ - 1) ^ 2) +
            ‖TauCeti.W1p.gradient v‖ ^ 2) := by
      rw [ocpObjective2_def, one_div, inv_one, neg_one_mul, one_pow]
      simp_rw [one_mul]
      rw [intervalIntegral.integral_add hint_sub (intervalIntegrable_sq_gradient2 v),
        integral_sq_gradient_eq_norm_sq v]
    have hsq_nonneg : (‖TauCeti.W1p.gradient v‖ - 1) ^ 2 ≥ 0 := sq_nonneg _
    linarith
  have hI0_le : ∫ τ in (0 : ℝ)..1, (evalAt2 v τ - 1) ≤ -1 := by
    rw [intervalIntegral.integral_sub ((evalAt2_continuous v).intervalIntegrable 0 1)
        intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    linarith [integral_evalAt2_le_zero_of_hasUnitExpIntegral hv]
  have hI0_abs_ge : 1 ≤ |∫ τ in (0 : ℝ)..1, (evalAt2 v τ - 1)| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have hI0_abs_le : |∫ τ in (0 : ℝ)..1, (evalAt2 v τ - 1)| ≤ 2 := by
    have hcs := integral_sq_ge_sq_integral (f := fun τ ↦ evalAt2 v τ - 1)
      ((evalAt2_continuousOn v).sub continuousOn_const)
    have hsq4 : |∫ τ in (0 : ℝ)..1, (evalAt2 v τ - 1)| ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [sq_abs]; linarith
    nlinarith [abs_nonneg (∫ τ in (0 : ℝ)..1, (evalAt2 v τ - 1))]
  exact ⟨hobj_le, hsum_bins, hI0_abs_ge, hI0_abs_le⟩

/-! ### 3. Tonelli Direct Method in `H¹(0, 1)` -/

private lemma exists_w12_subseq_of_bounded {v : ℕ → DensityW12} {R : ℝ}
    (hgrad_bdd : ∀ k : ℕ, ‖TauCeti.W1p.gradient (v k)‖ ≤ R)
    (heval_bdd : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |evalAt2 (v k) t| ≤ R) :
    ∃ (v₀ : DensityW12) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun k ↦ evalAt2 (v (φ k)) t) atTop (𝓝 (evalAt2 v₀ t))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (densityDomain : Set ℝ)))
          (TauCeti.W1p.gradient (v (φ k))))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (densityDomain : Set ℝ)))
          (TauCeti.W1p.gradient v₀))) := by
  let F : ℕ → (Set.Icc (0 : ℝ) 1 →ᵇ ℝ) := fun k ↦
    BoundedContinuousFunction.mkOfCompact (evalRep2 (v k))
  let A : Set (Set.Icc (0 : ℝ) 1 →ᵇ ℝ) := Set.range F
  have hA_in : ∀ (f : Set.Icc (0 : ℝ) 1 →ᵇ ℝ) (x : Set.Icc (0 : ℝ) 1),
      f ∈ A → f x ∈ Set.Icc (-R) R := by
    rintro f x ⟨k, rfl⟩
    have hfk : F k x = evalAt2 (v k) x.1 := by
      simp only [F, BoundedContinuousFunction.mkOfCompact_apply, evalAt2_def,
        Set.projIcc_of_mem zero_le_one x.2]
    rw [hfk]
    exact abs_le.1 (heval_bdd k x.1 x.2)
  have hA_equi : Equicontinuous ((↑) : A → Set.Icc (0 : ℝ) 1 → ℝ) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ Real.sqrt r * R) ?_ _ fun x y f ↦ ?_
    · simpa only [Real.sqrt_zero, zero_mul] using ((Real.continuous_sqrt.tendsto 0).mul_const R)
    · obtain ⟨k, hfk⟩ := f.2
      have hval : ∀ z : Set.Icc (0 : ℝ) 1, (f : Set.Icc (0 : ℝ) 1 →ᵇ ℝ) z = evalAt2 (v k) z.1 :=
        fun z ↦ by
          rw [← hfk]
          simp only [F, BoundedContinuousFunction.mkOfCompact_apply, evalAt2_def,
            Set.projIcc_of_mem zero_le_one z.2]
      rw [hval x, hval y, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
      exact (abs_evalAt2_sub_le_sqrt_mul_norm_gradient (v k) y.2 x.2).trans
        (mul_le_mul_of_nonneg_left (hgrad_bdd k) (Real.sqrt_nonneg _))
  have hc_compact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (-R) R) isCompact_Icc A hA_in hA_equi
  obtain ⟨f₀, -, φ₁, hφ₁, hlim_F⟩ :=
    hc_compact.isSeqCompact (fun k ↦ subset_closure (Set.mem_range_self k))
  obtain ⟨u₀, -, φ₂, hφ₂, hweak⟩ := TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded
    (u := fun k ↦ TauCeti.W1p.gradient (v (φ₁ k))) (C := R) (fun k ↦ hgrad_bdd (φ₁ k))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hlim_Fφ : Tendsto (fun k ↦ F (φ k)) atTop (𝓝 f₀) := hlim_F.comp hφ₂.tendsto_atTop
  have hlim_pt : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      Tendsto (fun k ↦ evalAt2 (v (φ k)) t) atTop (𝓝 (f₀ ⟨t, ht⟩)) := fun t ht ↦ by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (tendsto_iff_dist_tendsto_zero.1 hlim_Fφ))
    have hfk : evalAt2 (v (φ k)) t = F (φ k) ⟨t, ht⟩ := by
      simp only [F, BoundedContinuousFunction.mkOfCompact_apply, evalAt2_def,
        Set.projIcc_of_mem zero_le_one ht]
    rw [hfk]
    exact BoundedContinuousFunction.dist_coe_le_dist (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1)
  have hf₀_id : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      f₀ ⟨t, ht⟩ - f₀ ⟨0, Set.left_mem_Icc.2 zero_le_one⟩ = ∫ τ in (0 : ℝ)..t, u₀ τ := by
    intro t ht
    let μ := volume.restrict (densityDomain : Set ℝ)
    let χ := indicatorConstLp 2 measurableSet_Ioc (measure_ne_top μ (Set.Ioc 0 t)) (1 : ℝ)
    have hLHS : Tendsto (fun k ↦ evalAt2 (v (φ k)) t - evalAt2 (v (φ k)) 0) atTop
        (𝓝 (f₀ ⟨t, ht⟩ - f₀ ⟨0, Set.left_mem_Icc.2 zero_le_one⟩)) :=
      (hlim_pt t ht).sub (hlim_pt 0 (Set.left_mem_Icc.2 zero_le_one))
    have hRHS_eq : ∀ k : ℕ, evalAt2 (v (φ k)) t - evalAt2 (v (φ k)) 0 =
        ⟪χ, TauCeti.W1p.gradient (v (φ k))⟫_ℝ := fun k ↦ by
      rw [inner_indicator_Ioc_eq_intervalIntegral ht.1 (Set.left_mem_Icc.2 zero_le_one) ht
          (TauCeti.W1p.gradient (v (φ k))),
        evalAt2_integral_gradient_sub (v (φ k)) (Set.left_mem_Icc.2 zero_le_one) ht]
    have hRHS : Tendsto (fun k ↦ ⟪χ, TauCeti.W1p.gradient (v (φ k))⟫_ℝ) atTop (𝓝 ⟪χ, u₀⟫_ℝ) := by
      simpa only [innerSL_apply_apply, φ, Function.comp_apply] using
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak (innerSL ℝ χ)
    have hRHS' : Tendsto (fun k ↦ evalAt2 (v (φ k)) t - evalAt2 (v (φ k)) 0) atTop
        (𝓝 (∫ τ in (0 : ℝ)..t, u₀ τ)) := by
      rw [← inner_indicator_Ioc_eq_intervalIntegral ht.1 (Set.left_mem_Icc.2 zero_le_one) ht u₀]
      exact hRHS.congr fun k ↦ (hRHS_eq k).symm
    exact tendsto_nhds_unique hLHS hRHS'
  obtain ⟨v_prim, hv_prim_eval, hv_prim_grad⟩ := exists_w12_primitive u₀
  let v₀ : DensityW12 := v_prim + TauCeti.W1p.const (f₀ ⟨0, Set.left_mem_Icc.2 zero_le_one⟩)
  have hv₀_eval : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1), evalAt2 v₀ t = f₀ ⟨t, ht⟩ :=
    fun t ht ↦ by
      simp only [v₀, evalAt2_add, evalAt2_const, hv_prim_eval t ht, ← hf₀_id t ht]
      ring
  have hv₀_grad : TauCeti.W1p.gradient v₀ = u₀ := by
    rw [← TauCeti.W1p.gradientL_apply, map_add, TauCeti.W1p.gradientL_apply,
      TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradient_const, add_zero, hv_prim_grad]
  refine ⟨v₀, φ, hφ₁.comp hφ₂, fun t ht ↦ ?_, ?_⟩
  · simpa only [hv₀_eval t ht] using hlim_pt t ht
  · simpa only [hv₀_grad, φ, Function.comp_apply] using hweak

/-- **Tonelli Direct Method in `H¹(0, 1)`**: for every sample grid `g : SampleGrid n`, `0 < α`,
`β : ℝ`, and `w` continuous on `[0, 1]`, `ocpObjective2 g α β w` attains its minimum over
`{v : DensityW12 | HasUnitExpIntegral (evalAt2 v)}`. -/
theorem exists_isH1OCPMinimizer {n : ℕ} (g : SampleGrid n) {α : ℝ} (hα : 0 < α) (β : ℝ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1)) :
    ∃ v : DensityW12, HasUnitExpIntegral (evalAt2 v) ∧
      ∀ y : DensityW12, HasUnitExpIntegral (evalAt2 y) →
        ocpObjective2 g α β w v ≤ ocpObjective2 g α β w y := by
  let S : Set DensityW12 := {y : DensityW12 | HasUnitExpIntegral (evalAt2 y)}
  have h0_mem : (0 : DensityW12) ∈ S := hasUnitExpIntegral_iff.2 (by simp [evalAt2_zero])
  have hne : (ocpObjective2 g α β w '' S).Nonempty := ⟨_, 0, h0_mem, rfl⟩
  have hbdd : BddBelow (ocpObjective2 g α β w '' S) :=
    ⟨-((n : ℝ) ^ 2 / α ^ 2), fun _ ⟨y, hy, hy_eq⟩ ↦ by
      rw [← hy_eq]
      have hcoerc := ocpObjective2_ge_coercive g hα β hw hy
      have hsq : 0 ≤ (1 / 4 : ℝ) * ‖TauCeti.W1p.gradient y‖ ^ 2 := by positivity
      linarith⟩
  set m : ℝ := sInf (ocpObjective2 g α β w '' S)
  have hex : ∀ k : ℕ, ∃ y ∈ S, ocpObjective2 g α β w y < m + 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hlt : m < m + 1 / ((k : ℝ) + 1) := lt_add_of_pos_right m (by positivity)
    obtain ⟨_, ⟨y, hy, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨y, hy, hy_lt⟩
  choose v hv_mem hv_lt using hex
  have hm_le : ∀ k : ℕ, m ≤ ocpObjective2 g α β w (v k) := fun k ↦
    csInf_le hbdd ⟨v k, hv_mem k, rfl⟩
  have hlim_obj : Tendsto (fun k ↦ ocpObjective2 g α β w (v k)) atTop (𝓝 m) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using
        (tendsto_const_nhds (x := m)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      hm_le fun k ↦ (hv_lt k).le
  set M_obj : ℝ := max (m + 1 + (n : ℝ) ^ 2 / α ^ 2) 0
  set R : ℝ := Real.sqrt (4 * M_obj)
  have hgrad_bdd : ∀ k : ℕ, ‖TauCeti.W1p.gradient (v k)‖ ≤ R := fun k ↦ by
    have hdiv1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    have hk_le : ocpObjective2 g α β w (v k) ≤ m + 1 := (hv_lt k).le.trans (by gcongr)
    have hcoerc := ocpObjective2_ge_coercive g hα β hw (hv_mem k)
    have hsq : ‖TauCeti.W1p.gradient (v k)‖ ^ 2 ≤ 4 * M_obj := by
      have h1 : (1 / 4 : ℝ) * ‖TauCeti.W1p.gradient (v k)‖ ^ 2 ≤ M_obj :=
        (by linarith : (1 / 4 : ℝ) * ‖TauCeti.W1p.gradient (v k)‖ ^ 2 ≤
          m + 1 + (n : ℝ) ^ 2 / α ^ 2).trans (le_max_left _ _)
      linarith
    calc ‖TauCeti.W1p.gradient (v k)‖
        = Real.sqrt (‖TauCeti.W1p.gradient (v k)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (4 * M_obj) := Real.sqrt_le_sqrt hsq
  have heval_bdd : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |evalAt2 (v k) t| ≤ R := fun k t ht ↦
    (abs_evalAt2_le_norm_gradient_of_hasUnitExpIntegral (hv_mem k) ht).trans (hgrad_bdd k)
  obtain ⟨v₀, φ, hφ, hlim_pt₀, hweak⟩ := exists_w12_subseq_of_bounded hgrad_bdd heval_bdd
  have hv₀_unit : HasUnitExpIntegral (evalAt2 v₀) := by
    rw [hasUnitExpIntegral_iff]
    have hlim_exp : Tendsto (fun k ↦ ∫ t in (0 : ℝ)..1, Real.exp (evalAt2 (v (φ k)) t)) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, Real.exp (evalAt2 v₀ t))) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp R)
        (fun k ↦ (Real.continuous_exp.comp (evalAt2_continuous (v (φ k)))).aestronglyMeasurable)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun k ↦ ?_) ?_
      · rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards with t ht
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2
          ((le_abs_self _).trans (heval_bdd (φ k) t (Set.Ioc_subset_Icc_self ht)))
      · rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards with t ht
        exact (Real.continuous_exp.tendsto _).comp (hlim_pt₀ t (Set.Ioc_subset_Icc_self ht))
    have hconst : (fun k ↦ ∫ t in (0 : ℝ)..1, Real.exp (evalAt2 (v (φ k)) t)) = fun _ ↦ 1 :=
      funext fun k ↦ hasUnitExpIntegral_iff.mp (hv_mem (φ k))
    rw [hconst] at hlim_exp
    exact tendsto_nhds_unique hlim_exp tendsto_const_nhds
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hlim_track : Tendsto (fun k ↦ ∫ t in (0 : ℝ)..1, β ^ 2 * (evalAt2 (v (φ k)) t - w t) ^ 2)
      atTop (𝓝 (∫ t in (0 : ℝ)..1, β ^ 2 * (evalAt2 v₀ t - w t) ^ 2)) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ ↦ β ^ 2 * (R + max Mw 0) ^ 2) (fun k ↦ ?_)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun k ↦ ?_) ?_
    · exact ((((evalAt2_continuousOn (v (φ k))).sub hw).pow 2).const_mul (β ^ 2)).mono
        Set.Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with t ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
      rw [Real.norm_of_nonneg (by positivity)]
      have hvw : |evalAt2 (v (φ k)) t - w t| ≤ R + max Mw 0 :=
        (abs_sub _ _).trans (add_le_add (heval_bdd (φ k) t htIcc)
          ((hMw t htIcc).trans (le_max_left Mw 0)))
      exact mul_le_mul_of_nonneg_left (by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hvw 2) (sq_nonneg β)
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with t ht
      exact (((hlim_pt₀ t (Set.Ioc_subset_Icc_self ht)).sub_const (w t)).pow 2).const_mul (β ^ 2)
  have hlim_sum : Tendsto (fun k ↦ -(1 / α) * ∑ j : Fin n, evalAt2 (v (φ k)) (g.samplePt j))
      atTop (𝓝 (-(1 / α) * ∑ j : Fin n, evalAt2 v₀ (g.samplePt j))) :=
    (tendsto_finsetSum Finset.univ fun j _ ↦
      hlim_pt₀ (g.samplePt j) (g.samplePt_mem_Icc j)).const_mul _
  have hlim_inner : Tendsto (fun k ↦
      ⟪TauCeti.W1p.gradient (v (φ k)), TauCeti.W1p.gradient v₀⟫_ℝ) atTop
      (𝓝 (‖TauCeti.W1p.gradient v₀‖ ^ 2)) := by
    have heval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak
      (innerSL ℝ (TauCeti.W1p.gradient v₀))
    simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq] at heval
    exact heval.congr fun k ↦ real_inner_comm _ _
  have hobj_le_m : ocpObjective2 g α β w v₀ ≤ m := by
    have hobj_v0 : ocpObjective2 g α β w v₀ =
        -(1 / α) * ∑ j : Fin n, evalAt2 v₀ (g.samplePt j) +
          (1 / 2) * (∫ t in (0 : ℝ)..1, β ^ 2 * (evalAt2 v₀ t - w t) ^ 2) +
          (1 / 2) * ‖TauCeti.W1p.gradient v₀‖ ^ 2 := by
      rw [ocpObjective2_def,
        intervalIntegral.integral_add (intervalIntegrable_track2 β hw v₀)
          (intervalIntegrable_sq_gradient2 v₀),
        integral_sq_gradient_eq_norm_sq v₀]
      ring
    have hobj_vk : ∀ k : ℕ,
        -(1 / α) * ∑ j : Fin n, evalAt2 (v (φ k)) (g.samplePt j) +
          (1 / 2) * (∫ t in (0 : ℝ)..1, β ^ 2 * (evalAt2 (v (φ k)) t - w t) ^ 2) +
          (1 / 2) * (2 * ⟪TauCeti.W1p.gradient (v (φ k)), TauCeti.W1p.gradient v₀⟫_ℝ -
            ‖TauCeti.W1p.gradient v₀‖ ^ 2) ≤
        ocpObjective2 g α β w (v (φ k)) := fun k ↦ by
      rw [ocpObjective2_def,
        intervalIntegral.integral_add (intervalIntegrable_track2 β hw (v (φ k)))
          (intervalIntegrable_sq_gradient2 (v (φ k))),
        integral_sq_gradient_eq_norm_sq (v (φ k))]
      have hdiff_sq : 0 ≤ ‖TauCeti.W1p.gradient (v (φ k)) - TauCeti.W1p.gradient v₀‖ ^ 2 :=
        sq_nonneg _
      rw [norm_sub_sq_real] at hdiff_sq
      linarith
    have hlim_lb : Tendsto (fun k ↦
        -(1 / α) * ∑ j : Fin n, evalAt2 (v (φ k)) (g.samplePt j) +
          (1 / 2) * (∫ t in (0 : ℝ)..1, β ^ 2 * (evalAt2 (v (φ k)) t - w t) ^ 2) +
          (1 / 2) * (2 * ⟪TauCeti.W1p.gradient (v (φ k)), TauCeti.W1p.gradient v₀⟫_ℝ -
            ‖TauCeti.W1p.gradient v₀‖ ^ 2))
        atTop (𝓝 (ocpObjective2 g α β w v₀)) := by
      rw [hobj_v0]
      refine (hlim_sum.add (hlim_track.const_mul (1 / 2))).add ?_
      have hlim_g := ((hlim_inner.const_mul 2).sub_const
        (‖TauCeti.W1p.gradient v₀‖ ^ 2)).const_mul (1 / 2)
      rwa [show (1 / 2 : ℝ) * (2 * ‖TauCeti.W1p.gradient v₀‖ ^ 2 -
          ‖TauCeti.W1p.gradient v₀‖ ^ 2) = 1 / 2 * ‖TauCeti.W1p.gradient v₀‖ ^ 2 from by ring]
        at hlim_g
    exact le_of_tendsto_of_tendsto' hlim_lb (hlim_obj.comp hφ.tendsto_atTop) hobj_vk
  exact ⟨v₀, hv₀_unit, fun y hy ↦ hobj_le_m.trans (csInf_le hbdd ⟨y, hy, rfl⟩)⟩

/-! ### 4. Global Existence in `W^{1,∞}(0, 1)` and Joint Satisfiability Witness -/

/-- **Global Existence for Problem `(OCP)`**: for every `g : SampleGrid n`, `0 < α`, `β : ℝ`, and
`w` continuous on `[0, 1]`, there exists a global optimal trajectory `(x₁, x₂, u)` in
`W^{1,∞}(0, 1) × W^{1,∞}(0, 1) × L^∞(0, 1)`. -/
theorem exists_isOCPSolution {n : ℕ} (g : SampleGrid n) {α : ℝ} (hα : 0 < α) (β : ℝ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1)) :
    ∃ (x₁ x₂ : DensityW1Inf) (u : DensityLInf), IsOCPSolution g α β w x₁ x₂ u := by
  obtain ⟨v, hv_unit, hv_min⟩ := exists_isH1OCPMinimizer g hα β hw
  obtain ⟨x₁, x₂, u, γ, lam₂, hx2_eq, -, hgen, -⟩ :=
    exists_normalAdjoint_of_isH1OCPMinimizer g hα β hw hv_unit hv_min
  have hadm : IsOCPAdmissible x₁ x₂ u := (isGeneralAdjointSystem_iff.1 hgen).1
  have hu : TauCeti.W1p.gradient x₂ = u := (isOCPAdmissible_iff_evalAt x₁ x₂ u).1 hadm |>.2.2
  refine ⟨x₁, x₂, u, ?_⟩
  rw [isOCPSolution_def]
  refine ⟨hadm, fun y₁ y₂ q hy ↦ ?_⟩
  obtain ⟨-, hy_unit, hq⟩ := (isOCPAdmissible_iff_evalAt y₁ y₂ q).1 hy
  have hy2_unit : HasUnitExpIntegral (evalAt2 (toW12 y₂)) :=
    hasUnitExpIntegral_iff.2 (by simpa only [evalAt2_toW12] using hasUnitExpIntegral_iff.1 hy_unit)
  have hopt2 := hv_min (toW12 y₂) hy2_unit
  rw [← hx2_eq, ocpObjective2_toW12, ocpObjective2_toW12, hu, hq] at hopt2
  exact hopt2

/-- **Global Existence for Half-Scaled Constrained Problem `(P)`**: for every `0 < n`,
`g : SampleGrid n`, `0 < α`, `β : ℝ`, and `w` continuous on `[0, 1]`, there exists a global
minimizer `v ∈ W^{1,∞}(0, 1)` of `halfScaledProblemPObjective` subject to `∫₀¹ exp(v) = 1`. -/
theorem exists_isHalfScaledConstrainedProblemPSolution {n : ℕ} (hn : 0 < n) (g : SampleGrid n)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1)) :
    ∃ v : DensityW1Inf, IsHalfScaledConstrainedProblemPSolution g α β w v := by
  obtain ⟨x₁, x₂, u, hsol⟩ := exists_isOCPSolution g hα β hw
  rw [isOCPSolution_def] at hsol
  obtain ⟨hadm, hopt⟩ := hsol
  obtain ⟨-, hx2_unit, hu⟩ := (isOCPAdmissible_iff_evalAt x₁ x₂ u).1 hadm
  refine ⟨x₂, ?_⟩
  rw [isHalfScaledConstrainedProblemPSolution_def]
  refine ⟨hx2_unit, fun y hy ↦ ?_⟩
  obtain ⟨y₁, hy_adm⟩ := exists_x1_isOCPAdmissible_of_hasUnitExpIntegral hy
  have hle := hopt y₁ y (TauCeti.W1p.gradient y) hy_adm
  rw [← hu, ocpObjective_eq_halfScaled_problemPObjective hn.ne' g hα.ne' β hw hx2_unit,
    ocpObjective_eq_halfScaled_problemPObjective hn.ne' g hα.ne' β hw hy] at hle
  have hpos : (0 : ℝ) < (n : ℝ) / α := div_pos (Nat.cast_pos.2 hn) hα
  exact le_of_mul_le_mul_left hle hpos

/-- **Global Existence for Constrained Problem `(P)`**: for every `0 < n`, `g : SampleGrid n`,
`0 < α`, `β : ℝ`, and `w` continuous on `[0, 1]`, there exists a global minimizer
`v ∈ W^{1,∞}(0, 1)` of `problemPObjective` subject to `∫₀¹ exp(v) = 1`. -/
theorem exists_isConstrainedProblemPSolution {n : ℕ} (hn : 0 < n) (g : SampleGrid n) {α : ℝ}
    (hα : 0 < α) (β : ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1)) :
    ∃ v : DensityW1Inf, IsConstrainedProblemPSolution g α β w v := by
  obtain ⟨v, hv⟩ := exists_isHalfScaledConstrainedProblemPSolution hn g (mul_pos two_pos hα) β hw
  rw [isHalfScaledConstrainedProblemPSolution_def] at hv
  obtain ⟨hv_unit, hv_min⟩ := hv
  refine ⟨v, ?_⟩
  rw [isConstrainedProblemPSolution_def]
  refine ⟨hv_unit, fun y hy ↦ ?_⟩
  have hle := hv_min y hy
  rwa [halfScaledProblemPObjective_eq_problemPObjective,
    halfScaledProblemPObjective_eq_problemPObjective, mul_div_cancel_left₀ α two_ne_zero] at hle

/-- **Global Existence of Normal General Adjoint Systems**: for every `g : SampleGrid n`,
`0 < α`, `β : ℝ`, and `w` continuous on `[0, 1]`, there exist an optimal `(OCP)` trajectory
`(x₁, x₂, u)` and a normal multiplier pair `(γ, lam₂)` (`λ₀ = 1`) solving
`IsGeneralAdjointSystem`. -/
theorem exists_isGeneralAdjointSystem {n : ℕ} (g : SampleGrid n) {α : ℝ} (hα : 0 < α) (β : ℝ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1)) :
    ∃ (x₁ x₂ : DensityW1Inf) (u : DensityLInf) (γ : ℝ) (lam₂ : Fin (n + 1) → DensityW1Inf),
      IsOCPSolution g α β w x₁ x₂ u ∧
      γ = (n : ℝ) / α - β ^ 2 * ∫ τ in (0 : ℝ)..1, (evalAt x₂ τ - w τ) ∧
      IsGeneralAdjointSystem g α β w x₁ x₂ u 1 γ lam₂ := by
  obtain ⟨x₁, x₂, u, hsol⟩ := exists_isOCPSolution g hα β hw
  obtain ⟨γ, lam₂, hγ, hgen, -⟩ := exists_normalAdjoint_of_isOCPSolution g hα β hw hsol
  exact ⟨x₁, x₂, u, γ, lam₂, hsol, hγ, hgen⟩

/-- **Global Existence of Normal Stagewise Adjoint Systems**: for every `g : SampleGrid n`,
`0 < α`, `β : ℝ`, and `w` continuous on `[0, 1]`, there exist an optimal `(OCP)` trajectory
`(x₁, x₂, u)` and a normal stagewise multiplier pair `(γ, lam₂)` (`λ₀ = 1`) solving
`IsStageAdjointSystem`. -/
theorem exists_isStageAdjointSystem {n : ℕ} (g : SampleGrid n) {α : ℝ} (hα : 0 < α) (β : ℝ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1)) :
    ∃ (x₁ x₂ : DensityW1Inf) (u : DensityLInf) (γ : ℝ) (lam₂ : Fin (n + 1) → DensityW1Inf),
      IsOCPSolution g α β w x₁ x₂ u ∧
      γ = (n : ℝ) / α - β ^ 2 * ∫ τ in (0 : ℝ)..1, (evalAt x₂ τ - w τ) ∧
      IsStageAdjointSystem g α β w (fun i ↦ stageRescaleW1Inf g i x₁)
        (fun i ↦ stageRescaleW1Inf g i x₂) (fun i ↦ stageRescaleLInf g i u)
        1 (fun _ ↦ TauCeti.W1p.const γ) lam₂ := by
  obtain ⟨x₁, x₂, u, hsol⟩ := exists_isOCPSolution g hα β hw
  obtain ⟨γ, lam₂, hγ, -, hstage⟩ := exists_normalAdjoint_of_isOCPSolution g hα β hw hsol
  exact ⟨x₁, x₂, u, γ, lam₂, hsol, hγ, hstage⟩

/-- **Intended-domain joint satisfiability witness**: for `SampleGrid.thirdsTwo` (`n = 2`,
`t₁ = 1/3`, `t₂ = 2/3`), `α = 1`, `β = 1`, and the normal reference prior
`w = normalReference (1/2) (1/10)`, there exist an optimal `(OCP)` solution `(x₁, x₂, u)` with
`u ≠ 0` and a normal adjoint `(γ, lam₂)` satisfying both `IsGeneralAdjointSystem` and
`IsStageAdjointSystem`. -/
theorem exists_nondegenerate_normal_ocp_and_adjoint :
    let w : ℝ → ℝ := normalReference (1 / 2) (1 / 10)
    ∃ (x₁ x₂ : DensityW1Inf) (u : DensityLInf) (γ : ℝ) (lam₂ : Fin 3 → DensityW1Inf),
      IsOCPSolution SampleGrid.thirdsTwo 1 1 w x₁ x₂ u ∧
      IsGeneralAdjointSystem SampleGrid.thirdsTwo 1 1 w x₁ x₂ u 1 γ lam₂ ∧
      IsStageAdjointSystem SampleGrid.thirdsTwo 1 1 w
        (fun i ↦ stageRescaleW1Inf SampleGrid.thirdsTwo i x₁)
        (fun i ↦ stageRescaleW1Inf SampleGrid.thirdsTwo i x₂)
        (fun i ↦ stageRescaleLInf SampleGrid.thirdsTwo i u)
        1 (fun _ ↦ TauCeti.W1p.const γ) lam₂ ∧
      u ≠ 0 := by
  intro w
  have hw : ContinuousOn w (Set.Icc 0 1) :=
    (continuous_normalReference (1 / 2) (1 / 10)).continuousOn
  obtain ⟨x₁, x₂, u, hsol⟩ := exists_isOCPSolution SampleGrid.thirdsTwo zero_lt_one 1 hw
  obtain ⟨γ, lam₂, -, hgen, hstage⟩ :=
    exists_normalAdjoint_of_isOCPSolution SampleGrid.thirdsTwo zero_lt_one 1 hw hsol
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hctrl := (isGeneralAdjointSystem_iff.1 hgen).2.2.2.2.2.2
    have hjmp := (isGeneralAdjointSystem_iff.1 hgen).2.2.2.2.2.1 0
    have hcat : ∀ᵐ t ∂volume.restrict (densityDomain : Set ℝ),
        concatStages SampleGrid.thirdsTwo lam₂ t = 0 := by
      filter_upwards [hctrl, MeasureTheory.Lp.coeFn_zero ℝ ⊤
        (volume.restrict (densityDomain : Set ℝ))] with t ht h0
      rw [one_mul, hu0, h0, Pi.zero_apply] at ht
      linarith
    have hconst_lam : ∀ i : Fin 3, ∀ s ∈ Set.Icc (0 : ℝ) 1, evalAt (lam₂ i) s = 0 := by
      intro i s hs
      have hstage_ae : ∀ᵐ r ∂volume.restrict (densityDomain : Set ℝ),
          evalAt (lam₂ i) r = 0 := by
        change ∀ᵐ r ∂volume.restrict (Set.Ioo (0 : ℝ) 1), _
        rw [ae_restrict_iff' measurableSet_Ioo]
        have hfun : SampleGrid.thirdsTwo.stageTime i =
            fun r ↦ SampleGrid.thirdsTwo.stageDuration i * r +
              SampleGrid.thirdsTwo.pts i.castSucc := by
          ext r; rw [SampleGrid.stageTime_def]; ring
        have hqmp : QuasiMeasurePreserving (SampleGrid.thirdsTwo.stageTime i) volume volume := by
          refine ⟨(SampleGrid.thirdsTwo.continuous_stageTime i).measurable.aemeasurable, ?_⟩
          rw [hfun, TauCeti.map_volume_mul_add (SampleGrid.thirdsTwo.stageDuration_ne_zero i)
            (SampleGrid.thirdsTwo.pts i.castSucc)]
          exact Measure.AbsolutelyContinuous.rfl.smul_left _
        change ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
          concatStages SampleGrid.thirdsTwo lam₂ t = 0 at hcat
        rw [ae_restrict_iff' measurableSet_Ioo] at hcat
        filter_upwards [hqmp.ae hcat] with r hr hm
        have hr_mem : SampleGrid.thirdsTwo.stageTime i r ∈
            Set.Ioo (SampleGrid.thirdsTwo.pts i.castSucc) (SampleGrid.thirdsTwo.pts i.succ) :=
          (SampleGrid.thirdsTwo.stageTime_mem_Ioo_iff i r).2 hm
        have hval := hr (SampleGrid.thirdsTwo.stageTime_mem_Ioo_unit i hm)
        rwa [concatStages_eq_evalAt_of_mem_Ioo SampleGrid.thirdsTwo lam₂ hr_mem,
          SampleGrid.thirdsTwo.stageCoord_stageTime] at hval
      have hae : evalAt (lam₂ i) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun _ ↦ 0 := by
        rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]; exact hstage_ae
      exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae (continuousOn_evalAt (lam₂ i))
        continuousOn_const hs
    rw [hconst_lam (0 : Fin 2).succ 0 (Set.left_mem_Icc.2 zero_le_one),
      hconst_lam (0 : Fin 2).castSucc 1 (Set.right_mem_Icc.2 zero_le_one), zero_add,
      div_one] at hjmp
    exact one_ne_zero hjmp.symm
  exact ⟨x₁, x₂, u, γ, lam₂, hsol, hgen, hstage, hu_ne⟩

end Papers.arxiv_2510_00835
