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

public import Papers.arxiv_2510_00835.MaximumPrinciple

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Real

/-!
# Direct Variational Adjoint Reconstruction and `W^{1,∞}` Regularity Bootstrap

`H¹(0, 1)` extension `ocpObjective2` of Problem `(OCP)`, first-order variational optimality
identities, explicit reconstruction of normal Pontryagin adjoint multipliers (`λ₀ = 1`),
`W^{1,∞}(0, 1)` regularity bootstrap for `H¹(0, 1)` minimizers, and non-vacuity witness for
Markus Hegland and C. Yalçın Kaya, *Probability Density Estimation via Optimal Control*
(`arXiv:2510.00835v1`, `densities.tex`, Section 3, lines 262–342).

## Main declarations

- **`H¹(0, 1)` helpers & objective `ocpObjective2`**: `evalAt2_zero`, `evalAt2_const`,
  `evalAt2_neg`, `evalAt2_add`, `evalAt2_sub`, `evalAt2_smul`, `ocpObjective2`,
  `ocpObjective2_def`, `ocpObjective2_toW12`.
- **Direct variational derivation**: `variationalIdentity_of_isOCPSolution_W12`,
  `variationalIdentity_of_isOCPSolution`.
- **Adjoint reconstruction & `W^{1,∞}` bootstrap**: `exists_normalAdjoint_of_isH1OCPMinimizer`,
  `exists_normalAdjoint_of_isOCPSolution`.
- **Non-vacuity**: `exists_isGeneralAdjointSystem_zero_n0`.

## Source correspondence

- `densities.tex` (`arXiv:2510.00835v1`, Section 3, lines 262–342):
  first-principles derivation and regularity bootstrap producing `(8a)–(8f)`
  (`IsStageAdjointSystem`) and `(9a)–(9e)` (`IsGeneralAdjointSystem`) with `λ₀ = 1`
  (`exists_normalAdjoint_of_isH1OCPMinimizer`, `exists_normalAdjoint_of_isOCPSolution`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_00835

open MeasureTheory Set Filter TopologicalSpace
open scoped BigOperators ENNReal Topology

/-! ### 1. `H¹(0, 1)` Sobolev Helpers and Objective `ocpObjective2` -/

@[simp, grind =] theorem evalAt2_zero (t : ℝ) : evalAt2 0 t = 0 := by
  rw [evalAt2_def, map_zero, ContinuousMap.zero_apply]

@[simp, grind =] theorem evalAt2_const (c t : ℝ) : evalAt2 (TauCeti.W1p.const c) t = c := by
  rw [evalAt2_def, evalRep2_def, TauCeti.W1p.intervalRepresentativeL_const,
    ContinuousMap.const_apply]

@[simp, grind =] theorem evalAt2_neg (v : DensityW12) (t : ℝ) : evalAt2 (-v) t = -evalAt2 v t := by
  rw [evalAt2_def, map_neg, ContinuousMap.neg_apply, evalAt2_def]

@[simp, grind =] theorem evalAt2_add (u v : DensityW12) (t : ℝ) :
    evalAt2 (u + v) t = evalAt2 u t + evalAt2 v t := by
  rw [evalAt2_def, map_add, ContinuousMap.add_apply, evalAt2_def, evalAt2_def]

@[simp, grind =] theorem evalAt2_sub (u v : DensityW12) (t : ℝ) :
    evalAt2 (u - v) t = evalAt2 u t - evalAt2 v t := by
  rw [evalAt2_def, map_sub, ContinuousMap.sub_apply, evalAt2_def, evalAt2_def]

@[simp, grind =] theorem evalAt2_smul (c : ℝ) (v : DensityW12) (t : ℝ) :
    evalAt2 (c • v) t = c * evalAt2 v t := by
  rw [evalAt2_def, map_smul, ContinuousMap.smul_apply, smul_eq_mul, evalAt2_def]

private lemma integral_congr_densityDomain {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (densityDomain : Set ℝ)] g) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t in (0 : ℝ)..1, g t := by
  refine intervalIntegral.integral_congr_ae ?_
  have h' : f =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] g := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]; exact h
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at h'
  filter_upwards [h'] with t ht hm
  exact ht (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hm)

private lemma toW12_add (u v : DensityW1Inf) : toW12 (u + v) = toW12 u + toW12 v := by
  simp only [toW12_def, TauCeti.W1p.ofExponentLE_add]

private lemma toW12_smul (c : ℝ) (v : DensityW1Inf) : toW12 (c • v) = c • toW12 v := by
  simp only [toW12_def, TauCeti.W1p.ofExponentLE_smul]

private lemma toW12_sub (u v : DensityW1Inf) : toW12 (u - v) = toW12 u - toW12 v := by
  apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
  rw [← evalRep2_def, ← evalRep2_def, map_sub, evalRep2_toW12, evalRep2_toW12, evalRep2_toW12,
    map_sub]

private lemma toW12_const (c : ℝ) : toW12 (TauCeti.W1p.const c) = TauCeti.W1p.const c := by
  apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
  rw [← evalRep2_def, ← evalRep2_def, evalRep2_toW12, evalRep_def, evalRep2_def,
    TauCeti.W1p.intervalRepresentativeL_const, TauCeti.W1p.intervalRepresentativeL_const]

private lemma const_zero_W12 : (TauCeti.W1p.const 0 : DensityW12) = 0 := by
  apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
  rw [TauCeti.W1p.intervalRepresentativeL_const, map_zero]; rfl

private lemma continuous_evalAt2 (v : DensityW12) : Continuous (evalAt2 v) := by
  rw [show evalAt2 v = fun t ↦ evalRep2 v (Set.projIcc 0 1 zero_le_one t) from
    funext (evalAt2_def v)]
  exact (evalRep2 v).continuous.comp continuous_projIcc

private lemma continuousOn_evalAt2 (v : DensityW12) : ContinuousOn (evalAt2 v) (Set.Icc 0 1) :=
  (continuous_evalAt2 v).continuousOn

private lemma absolutelyContinuousOnInterval_evalAt2 (v : DensityW12) :
    AbsolutelyContinuousOnInterval (evalAt2 v) 0 1 := by
  rw [show evalAt2 v = fun t ↦ evalRep2 v (Set.projIcc 0 1 zero_le_one t) from
    funext (evalAt2_def v)]
  exact TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one v

private lemma integral_gradient_eq_evalAt2_sub (v : DensityW12) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∫ r in a..b, TauCeti.W1p.gradient v r = evalAt2 v b - evalAt2 v a := by
  have h := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one v
    ⟨a, ha⟩ ⟨b, hb⟩
  simpa only [evalAt2_def, evalRep2_def, Set.projIcc_of_mem zero_le_one ha,
    Set.projIcc_of_mem zero_le_one hb] using h

private lemma ae_restrict_hasDerivAt_evalAt2 (v : DensityW12) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (densityDomain : Set ℝ),
      HasDerivAt (evalAt2 v) (TauCeti.W1p.gradient v t) t := by
  change ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), _
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one v] with t ht hm
  have hfn : (fun s ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one v
      (Set.projIcc 0 1 zero_le_one s)) = evalAt2 v := by ext s; rw [evalAt2_def, evalRep2_def]
  rw [hfn] at ht
  exact ht (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Set.Ioo_subset_Ioc_self hm)

private lemma intervalIntegrable_exp_evalAt2 (v : DensityW12) :
    IntervalIntegrable (fun t ↦ Real.exp (evalAt2 v t)) volume 0 1 :=
  (Real.continuous_exp.comp (continuous_evalAt2 v)).intervalIntegrable 0 1

/-- Objective functional of Problem `(OCP)` extended to `H¹(0, 1)` (`DensityW12`). -/
@[expose] def ocpObjective2 {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (v : DensityW12) : ℝ :=
  -(1 / α) * (∑ i : Fin n, evalAt2 v (g.samplePt i)) +
    (1 / 2) * (∫ t in (0 : ℝ)..1,
      (β ^ 2 * (evalAt2 v t - w t) ^ 2 + (TauCeti.W1p.gradient v t) ^ 2))

theorem ocpObjective2_def {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (v : DensityW12) :
    ocpObjective2 g α β w v = -(1 / α) * (∑ i : Fin n, evalAt2 v (g.samplePt i)) +
      (1 / 2) * (∫ t in (0 : ℝ)..1,
        (β ^ 2 * (evalAt2 v t - w t) ^ 2 + (TauCeti.W1p.gradient v t) ^ 2)) := rfl

private lemma integral_gradient_toW12_mul (x η : DensityW1Inf) :
    (∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient (toW12 x) t * TauCeti.W1p.gradient (toW12 η) t) =
      ∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient x t * TauCeti.W1p.gradient η t :=
  integral_congr_densityDomain (by
    filter_upwards [gradient_toW12_ae x, gradient_toW12_ae η] with t h1 h2; rw [h1, h2])

/-- On `W^{1,∞}(0, 1)` states embedded into `H¹(0, 1)`, `ocpObjective2` agrees with
`ocpObjective`. -/
theorem ocpObjective2_toW12 {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (x₂ : DensityW1Inf) :
    ocpObjective2 g α β w (toW12 x₂) = ocpObjective g α β w x₂ (TauCeti.W1p.gradient x₂) := by
  rw [ocpObjective2_def, ocpObjective_def]; simp only [evalAt2_toW12]
  congr 2; exact integral_congr_densityDomain (by
    filter_upwards [gradient_toW12_ae x₂] with t ht; rw [ht])

/-! ### 2. Direct Variational Derivation of the First-Order Condition -/

private lemma hasDerivAt_integral_exp_perturbation (v η : DensityW12) :
    HasDerivAt (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..1, Real.exp (evalAt2 v t + ε * evalAt2 η t))
      (∫ t in (0 : ℝ)..1, Real.exp (evalAt2 v t) * evalAt2 η t) 0 := by
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_evalAt2 v)
  obtain ⟨Mη, hMη⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_evalAt2 η)
  have hder := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) 1)
    (bound := fun _ ↦ Real.exp (max Mv 0 + max Mη 0) * max Mη 0)
    (F := fun ε t ↦ Real.exp (evalAt2 v t + ε * evalAt2 η t))
    (F' := fun ε t ↦ Real.exp (evalAt2 v t + ε * evalAt2 η t) * evalAt2 η t)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Filter.Eventually.of_forall fun ε ↦ (Real.continuous_exp.comp ((continuous_evalAt2 v).add
      (continuous_const.mul (continuous_evalAt2 η)))).aestronglyMeasurable)
    ((Real.continuous_exp.comp ((continuous_evalAt2 v).add
      (continuous_const.mul (continuous_evalAt2 η)))).intervalIntegrable 0 1)
    ((Real.continuous_exp.comp ((continuous_evalAt2 v).add
      (continuous_const.mul (continuous_evalAt2 η)))).mul
        (continuous_evalAt2 η)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht ε hε ↦ by
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 :=
        Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le zero_le_one).le ht
      have hvt : evalAt2 v t ≤ max Mv (0 : ℝ) :=
        (le_abs_self _).trans ((hMv t htIcc).trans (le_max_left Mv (0 : ℝ)))
      have hηt : |evalAt2 η t| ≤ max Mη (0 : ℝ) := (hMη t htIcc).trans (le_max_left Mη (0 : ℝ))
      have hε1 : |ε| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.1 hε
      have hmul : ε * evalAt2 η t ≤ max Mη (0 : ℝ) := calc
        ε * evalAt2 η t ≤ |ε * evalAt2 η t| := le_abs_self _
        _ = |ε| * |evalAt2 η t| := abs_mul _ _
        _ ≤ 1 * max Mη (0 : ℝ) := mul_le_mul hε1.le hηt (abs_nonneg _) zero_le_one
        _ = max Mη (0 : ℝ) := one_mul _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.2 (add_le_add hvt hmul)) hηt (abs_nonneg _)
        (Real.exp_pos _).le)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ ε _ ↦
      (((hasDerivAt_id ε).mul_const (evalAt2 η t)).const_add (evalAt2 v t) |>.congr_deriv
        (by simp)).exp)
  simpa only [zero_mul, add_zero] using hder.2

private lemma intervalIntegrable_L2_mul (f g : Lp ℝ 2 (volume.restrict (densityDomain : Set ℝ))) :
    IntervalIntegrable (fun t ↦ f t * g t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact (Lp.memLp f).integrable_mul (Lp.memLp g)

private lemma hasDerivAt_quad_perturbation {c : ℝ → ℝ} {c' : ℝ}
    (hc : HasDerivAt c c' 0) (hc0 : c 0 = 0)
    (α β n S₀ S₁ K₀ K₁ K₂ K₃ K₄ A₀ A₁ A₂ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦
      (-(1 / α) * S₀ + (1 / 2) * (β ^ 2 * K₀ + A₀)) + ε * (-(1 / α) * S₁ + β ^ 2 * K₁ + A₁) +
        c ε * (n / α - β ^ 2 * K₂) + ε ^ 2 * ((1 / 2) * (β ^ 2 * K₃ + A₂)) -
        (β ^ 2 * K₄) * (ε * c ε) + ((1 / 2) * β ^ 2) * (c ε) ^ 2)
      (-(1 / α) * S₁ + β ^ 2 * K₁ + A₁ + c' * (n / α - β ^ 2 * K₂)) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ (-(1 / α) * S₀ + (1 / 2) * (β ^ 2 * K₀ + A₀)) +
      ε * (-(1 / α) * S₁ + β ^ 2 * K₁ + A₁)) (-(1 / α) * S₁ + β ^ 2 * K₁ + A₁) 0 := by
    simpa only [one_mul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (-(1 / α) * S₁ + β ^ 2 * K₁ + A₁)).const_add _
  have h3 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * ((1 / 2) * (β ^ 2 * K₃ + A₂))) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const ((1 / 2) * (β ^ 2 * K₃ + A₂))
  have h4 : HasDerivAt (fun ε : ℝ ↦ (β ^ 2 * K₄) * (ε * c ε)) 0 0 := by
    have hmul : HasDerivAt (fun ε : ℝ ↦ ε * c ε) 0 0 :=
      ((hasDerivAt_id (0 : ℝ)).fun_mul hc).congr_deriv (by simp [hc0])
    simpa only [mul_zero] using hmul.const_mul (β ^ 2 * K₄)
  have h5 : HasDerivAt (fun ε : ℝ ↦ ((1 / 2) * β ^ 2) * (c ε) ^ 2) 0 0 :=
    ((hc.fun_pow 2).const_mul ((1 / 2) * β ^ 2)).congr_deriv (by simp [hc0])
  simpa only [add_zero, sub_zero] using
    (((h1.fun_add (hc.mul_const _)).fun_add h3).fun_sub h4).fun_add h5

private lemma variationalIdentity_of_perturbation_min {n : ℕ} (g : SampleGrid n) (α β : ℝ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1)) {v η : DensityW12}
    (hv : HasUnitExpIntegral (evalAt2 v))
    (hmin : ∀ ε : ℝ,
      let c := Real.log (∫ t in (0 : ℝ)..1, Real.exp (evalAt2 (v + ε • η) t))
      ocpObjective2 g α β w v ≤ ocpObjective2 g α β w (v + ε • η - TauCeti.W1p.const c)) :
    (∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient v t * TauCeti.W1p.gradient η t) +
      (∫ t in (0 : ℝ)..1, (β ^ 2 * (evalAt2 v t - w t) +
        ((n : ℝ) / α - β ^ 2 * ∫ τ in (0 : ℝ)..1, (evalAt2 v τ - w τ)) *
          Real.exp (evalAt2 v t)) * evalAt2 η t) -
      (1 / α) * ∑ j : Fin n, evalAt2 η (g.samplePt j) = 0 := by
  let I : ℝ → ℝ := fun ε ↦ ∫ t in (0 : ℝ)..1, Real.exp (evalAt2 v t + ε * evalAt2 η t)
  let c : ℝ → ℝ := fun ε ↦ Real.log (I ε)
  let vε : ℝ → DensityW12 := fun ε ↦ v + ε • η - TauCeti.W1p.const (c ε)
  have hI0 : I 0 = 1 := by simpa only [I, zero_mul, add_zero] using hasUnitExpIntegral_iff.1 hv
  have hc0 : c 0 = 0 := by simp [c, hI0]
  have hv0 : vε 0 = v := by simp [vε, hc0, const_zero_W12]
  have hc_deriv : HasDerivAt c (∫ t in (0 : ℝ)..1, Real.exp (evalAt2 v t) * evalAt2 η t) 0 := by
    have hI0' : ∫ t in (0 : ℝ)..1, Real.exp (evalAt2 v t + 0 * evalAt2 η t) = 1 := hI0
    have hlog := (hasDerivAt_integral_exp_perturbation v η).log (by rw [hI0']; exact one_ne_zero)
    rwa [hI0', div_one] at hlog
  set S₀ := ∑ j : Fin n, evalAt2 v (g.samplePt j)
  set S₁ := ∑ j : Fin n, evalAt2 η (g.samplePt j)
  set K₀ := ∫ t in (0 : ℝ)..1, (evalAt2 v t - w t) ^ 2
  set K₁ := ∫ t in (0 : ℝ)..1, (evalAt2 v t - w t) * evalAt2 η t
  set K₂ := ∫ t in (0 : ℝ)..1, (evalAt2 v t - w t)
  set K₃ := ∫ t in (0 : ℝ)..1, (evalAt2 η t) ^ 2
  set K₄ := ∫ t in (0 : ℝ)..1, evalAt2 η t
  set A₀ := ∫ t in (0 : ℝ)..1, (TauCeti.W1p.gradient v t) ^ 2
  set A₁ := ∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient v t * TauCeti.W1p.gradient η t
  set A₂ := ∫ t in (0 : ℝ)..1, (TauCeti.W1p.gradient η t) ^ 2
  have hvw : ContinuousOn (fun t ↦ evalAt2 v t - w t) (Set.Icc 0 1) :=
    (continuousOn_evalAt2 v).sub hw
  have hi0 : IntervalIntegrable (fun t ↦ (evalAt2 v t - w t) ^ 2) volume 0 1 :=
    (hvw.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hi1 : IntervalIntegrable (fun t ↦ (evalAt2 v t - w t) * evalAt2 η t) volume 0 1 :=
    (hvw.mul (continuousOn_evalAt2 η)).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun t ↦ evalAt2 v t - w t) volume 0 1 :=
    hvw.intervalIntegrable_of_Icc zero_le_one
  have hi3 : IntervalIntegrable (fun t ↦ (evalAt2 η t) ^ 2) volume 0 1 :=
    ((continuousOn_evalAt2 η).pow 2).intervalIntegrable_of_Icc zero_le_one
  have hi4 : IntervalIntegrable (fun t ↦ evalAt2 η t) volume 0 1 :=
    (continuousOn_evalAt2 η).intervalIntegrable_of_Icc zero_le_one
  have ha0 : IntervalIntegrable (fun t ↦ (TauCeti.W1p.gradient v t) ^ 2) volume 0 1 := by
    simpa only [sq] using
      intervalIntegrable_L2_mul (TauCeti.W1p.gradient v) (TauCeti.W1p.gradient v)
  have ha1 := intervalIntegrable_L2_mul (TauCeti.W1p.gradient v) (TauCeti.W1p.gradient η)
  have ha2 : IntervalIntegrable (fun t ↦ (TauCeti.W1p.gradient η t) ^ 2) volume 0 1 := by
    simpa only [sq] using
      intervalIntegrable_L2_mul (TauCeti.W1p.gradient η) (TauCeti.W1p.gradient η)
  have hobj : ∀ ε : ℝ, ocpObjective2 g α β w (vε ε) =
      (-(1 / α) * S₀ + (1 / 2) * (β ^ 2 * K₀ + A₀)) + ε * (-(1 / α) * S₁ + β ^ 2 * K₁ + A₁) +
        c ε * ((n : ℝ) / α - β ^ 2 * K₂) + ε ^ 2 * ((1 / 2) * (β ^ 2 * K₃ + A₂)) -
        (β ^ 2 * K₄) * (ε * c ε) + ((1 / 2) * β ^ 2) * (c ε) ^ 2 := fun ε ↦ by
    have hsum : ∑ j : Fin n, evalAt2 (vε ε) (g.samplePt j) = S₀ + ε * S₁ - (n : ℝ) * c ε := by
      simp only [vε, evalAt2_sub, evalAt2_add, evalAt2_smul, evalAt2_const,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, S₀, S₁]
    have hquad_w : ∫ t in (0 : ℝ)..1, β ^ 2 * (evalAt2 (vε ε) t - w t) ^ 2 =
        β ^ 2 * (K₀ + 2 * ε * K₁ - 2 * c ε * K₂ + ε ^ 2 * K₃ - 2 * ε * c ε * K₄ + (c ε) ^ 2) := by
      have hfun : (fun t ↦ β ^ 2 * (evalAt2 (vε ε) t - w t) ^ 2) = fun t ↦ β ^ 2 *
          (((evalAt2 v t - w t) ^ 2 + 2 * ε * ((evalAt2 v t - w t) * evalAt2 η t) -
            2 * c ε * (evalAt2 v t - w t) + ε ^ 2 * (evalAt2 η t) ^ 2 -
            2 * ε * c ε * evalAt2 η t) + (c ε) ^ 2) := by
        ext t; simp only [vε, evalAt2_sub, evalAt2_add, evalAt2_smul, evalAt2_const]; ring
      rw [hfun, intervalIntegral.integral_const_mul]; congr 1
      have h12 := (hi0.add (hi1.const_mul (2 * ε))).sub (hi2.const_mul (2 * c ε))
      have h123 := h12.add (hi3.const_mul (ε ^ 2))
      rw [intervalIntegral.integral_add (h123.sub (hi4.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub h123 (hi4.const_mul _),
        intervalIntegral.integral_add h12 (hi3.const_mul _),
        intervalIntegral.integral_sub (hi0.add (hi1.const_mul _)) (hi2.const_mul _),
        intervalIntegral.integral_add hi0 (hi1.const_mul _)]
      simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, one_mul, K₀, K₁, K₂, K₃, K₄]
    have hquad_g : ∫ t in (0 : ℝ)..1, (TauCeti.W1p.gradient (vε ε) t) ^ 2 =
        A₀ + 2 * ε * A₁ + ε ^ 2 * A₂ := by
      have hg_eq : TauCeti.W1p.gradient (vε ε) =
          TauCeti.W1p.gradient v + ε • TauCeti.W1p.gradient η := by
        rw [← TauCeti.W1p.gradientL_apply, map_sub, map_add, map_smul]
        simp only [TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradient_const, sub_zero]
      have hcongr := integral_congr_densityDomain (f := fun t ↦ (TauCeti.W1p.gradient (vε ε) t) ^ 2)
        (g := fun t ↦ (TauCeti.W1p.gradient v t) ^ 2 +
          2 * ε * (TauCeti.W1p.gradient v t * TauCeti.W1p.gradient η t) +
          ε ^ 2 * (TauCeti.W1p.gradient η t) ^ 2) (by
          rw [hg_eq]
          filter_upwards [MeasureTheory.Lp.coeFn_add (TauCeti.W1p.gradient v)
              (ε • TauCeti.W1p.gradient η),
            MeasureTheory.Lp.coeFn_smul ε (TauCeti.W1p.gradient η)] with t hadd hsmul
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]; ring)
      rw [hcongr, intervalIntegral.integral_add (ha0.add (ha1.const_mul _)) (ha2.const_mul _),
        intervalIntegral.integral_add ha0 (ha1.const_mul _)]
      simp only [intervalIntegral.integral_const_mul, A₀, A₁, A₂]
    have hi_w : IntervalIntegrable (fun t ↦ β ^ 2 * (evalAt2 (vε ε) t - w t) ^ 2) volume 0 1 :=
      ((((continuousOn_evalAt2 (vε ε)).sub hw).pow 2).const_mul
        (β ^ 2)).intervalIntegrable_of_Icc zero_le_one
    have hi_g : IntervalIntegrable (fun t ↦ (TauCeti.W1p.gradient (vε ε) t) ^ 2) volume 0 1 := by
      simpa only [sq] using
        intervalIntegrable_L2_mul (TauCeti.W1p.gradient (vε ε)) (TauCeti.W1p.gradient (vε ε))
    rw [ocpObjective2_def, hsum, intervalIntegral.integral_add hi_w hi_g, hquad_w, hquad_g]; ring
  have hPhi_deriv := (hasDerivAt_quad_perturbation hc_deriv hc0 α β (n : ℝ) S₀ S₁ K₀ K₁ K₂ K₃ K₄
    A₀ A₁ A₂).congr_of_eventuallyEq (Filter.Eventually.of_forall hobj)
  have hmin_f : IsLocalMin (fun ε ↦ ocpObjective2 g α β w (vε ε)) 0 :=
    Filter.Eventually.of_forall fun ε ↦ by
      dsimp only; rw [hv0]; dsimp only [vε]
      simpa only [c, I, evalAt2_add, evalAt2_smul] using hmin ε
  have hderiv_zero := hmin_f.hasDerivAt_eq_zero hPhi_deriv
  have hi_exp : IntervalIntegrable (fun t ↦ Real.exp (evalAt2 v t) * evalAt2 η t) volume 0 1 :=
    ((Real.continuous_exp.comp (continuous_evalAt2 v)).mul
      (continuous_evalAt2 η)).intervalIntegrable 0 1
  have hsplit : (∫ t in (0 : ℝ)..1, (β ^ 2 * (evalAt2 v t - w t) +
      ((n : ℝ) / α - β ^ 2 * K₂) * Real.exp (evalAt2 v t)) * evalAt2 η t) =
      β ^ 2 * K₁ + (∫ t in (0 : ℝ)..1, Real.exp (evalAt2 v t) * evalAt2 η t) *
        ((n : ℝ) / α - β ^ 2 * K₂) := by
    rw [show (fun t ↦ (β ^ 2 * (evalAt2 v t - w t) +
        ((n : ℝ) / α - β ^ 2 * K₂) * Real.exp (evalAt2 v t)) * evalAt2 η t) =
        fun t ↦ β ^ 2 * ((evalAt2 v t - w t) * evalAt2 η t) +
          ((n : ℝ) / α - β ^ 2 * K₂) * (Real.exp (evalAt2 v t) * evalAt2 η t) from by ext t; ring,
      intervalIntegral.integral_add (hi1.const_mul _) (hi_exp.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      mul_comm ((n : ℝ) / α - β ^ 2 * K₂) _]
  rw [hsplit]; linarith

/-- First-order variational identity for any `H¹(0, 1)` minimizer of `ocpObjective2` subject to
`HasUnitExpIntegral (evalAt2 v)`. -/
theorem variationalIdentity_of_isOCPSolution_W12 {n : ℕ} (g : SampleGrid n) {α : ℝ}
    (_hα : 0 < α) (β : ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1)) {v : DensityW12}
    (hv : HasUnitExpIntegral (evalAt2 v))
    (hmin : ∀ y : DensityW12, HasUnitExpIntegral (evalAt2 y) →
      ocpObjective2 g α β w v ≤ ocpObjective2 g α β w y) (η : DensityW12) :
    (∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient v t * TauCeti.W1p.gradient η t) +
      (∫ t in (0 : ℝ)..1, (β ^ 2 * (evalAt2 v t - w t) +
        ((n : ℝ) / α - β ^ 2 * ∫ τ in (0 : ℝ)..1, (evalAt2 v τ - w τ)) *
          Real.exp (evalAt2 v t)) * evalAt2 η t) -
      (1 / α) * ∑ j : Fin n, evalAt2 η (g.samplePt j) = 0 := by
  refine variationalIdentity_of_perturbation_min g α β hw hv fun ε ↦ hmin _ ?_
  have hunit := hasUnitExpIntegral_sub_log_integral (intervalIntegrable_exp_evalAt2 (v + ε • η))
  exact hasUnitExpIntegral_iff.2 (by
    simpa only [evalAt2_sub, evalAt2_const] using hasUnitExpIntegral_iff.1 hunit)

/-- First-order variational identity for any `W^{1,∞}(0, 1)` solution of Problem `(OCP)`. -/
theorem variationalIdentity_of_isOCPSolution {n : ℕ} (g : SampleGrid n) {α : ℝ} (_hα : 0 < α)
    (β : ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1)) {x₁ x₂ : DensityW1Inf}
    {u : DensityLInf} (hsol : IsOCPSolution g α β w x₁ x₂ u) (η : DensityW1Inf) :
    (∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient x₂ t * TauCeti.W1p.gradient η t) +
      (∫ t in (0 : ℝ)..1, (β ^ 2 * (evalAt x₂ t - w t) +
        ((n : ℝ) / α - β ^ 2 * ∫ τ in (0 : ℝ)..1, (evalAt x₂ τ - w τ)) *
          Real.exp (evalAt x₂ t)) * evalAt η t) -
      (1 / α) * ∑ j : Fin n, evalAt η (g.samplePt j) = 0 := by
  rcases (isOCPSolution_def g α β w x₁ x₂ u ▸ hsol) with ⟨hadm, hopt⟩
  rcases (isOCPAdmissible_iff_evalAt x₁ x₂ u).1 hadm with ⟨_, hunit, hu⟩
  have hunit2 : HasUnitExpIntegral (evalAt2 (toW12 x₂)) :=
    hasUnitExpIntegral_iff.2 (by simpa only [evalAt2_toW12] using hasUnitExpIntegral_iff.1 hunit)
  have hvar := variationalIdentity_of_perturbation_min g α β hw hunit2
    (v := toW12 x₂) (η := toW12 η) fun ε ↦ by
      let c := Real.log (∫ t in (0 : ℝ)..1, Real.exp (evalAt (x₂ + ε • η) t))
      let y₂ : DensityW1Inf := x₂ + ε • η - TauCeti.W1p.const c
      have hc_eq : Real.log (∫ t in (0 : ℝ)..1, Real.exp (evalAt2 (toW12 x₂ + ε • toW12 η) t)) =
          c := by
        simp only [c]; congr 2; ext t
        simp only [evalAt2_add, evalAt2_smul, evalAt2_toW12, evalAt_add, evalAt_smul]
      have hy_eq : toW12 x₂ + ε • toW12 η - TauCeti.W1p.const c = toW12 y₂ := by
        rw [← toW12_const c, ← toW12_smul, ← toW12_add, ← toW12_sub]
      have hy_unit : HasUnitExpIntegral (evalAt y₂) := hasUnitExpIntegral_iff.2 (by
        simpa only [y₂, c, evalAt_sub, evalAt_const] using hasUnitExpIntegral_iff.1
          (hasUnitExpIntegral_sub_log_integral (intervalIntegrable_exp_evalAt (x₂ + ε • η))))
      obtain ⟨y₁, hy_adm⟩ := exists_x1_isOCPAdmissible_of_hasUnitExpIntegral hy_unit
      have hopt' := hopt y₁ y₂ (TauCeti.W1p.gradient y₂) hy_adm
      rw [← hu] at hopt'; dsimp only; rwa [hc_eq, hy_eq, ocpObjective2_toW12, ocpObjective2_toW12]
  simpa only [evalAt2_toW12, integral_gradient_toW12_mul x₂ η] using hvar

/-! ### 3. Adjoint Reconstruction and `W^{1,∞}` Regularity Bootstrap -/

private lemma exists_w1p_primitive {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℝ → ℝ}
    (hf : MemLp f p (volume.restrict (densityDomain : Set ℝ))) :
    ∃ u : TauCeti.W1p volume densityDomain p,
      (∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        TauCeti.W1p.intervalRepresentativeL zero_lt_one u ⟨t, ht⟩ = ∫ τ in (0 : ℝ)..t, f τ) ∧
        ⇑(TauCeti.W1p.gradient u) =ᵐ[volume.restrict (densityDomain : Set ℝ)] f := by
  have hint : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (hf.integrable Fact.out)
  let φ : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, f τ
  have hac := hint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hderiv : deriv φ =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] f := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hint] with t ht hm
    exact (ht (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Set.Ioo_subset_Icc_self hm) 0
      Set.left_mem_uIcc).deriv
  obtain ⟨u, hu, -⟩ :=
    TauCeti.W1p.existsUnique_intervalRepresentativeL_eq zero_lt_one hac (hf.ae_eq hderiv.symm)
  have hgrad : ⇑(TauCeti.W1p.gradient u) =ᵐ[volume.restrict (densityDomain : Set ℝ)] f := by
    change ⇑(TauCeti.W1p.gradient u) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] f
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hderiv ⊢
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one u,
      hderiv] with t ht1 ht2 hm
    have hrep : (fun s ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u
        (Set.projIcc 0 1 zero_le_one s)) =ᶠ[𝓝 t] φ := by
      filter_upwards [isOpen_Ioo.mem_nhds hm] with s hs
      rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hs)]
      exact hu ⟨s, Set.Ioo_subset_Icc_self hs⟩
    have hd := ht1 (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Set.Ioo_subset_Ioc_self hm)
    rw [((hd.congr_of_eventuallyEq hrep.symm).deriv).symm]; exact ht2 hm
  exact ⟨u, fun t ht ↦ hu ⟨t, ht⟩, hgrad⟩

private lemma integral_evalAt_mul_gradient_eq_sub (u : DensityW1Inf) (η : DensityW12) :
    ∫ t in (0 : ℝ)..1, evalAt u t * TauCeti.W1p.gradient η t =
      evalAt u 1 * evalAt2 η 1 - evalAt u 0 * evalAt2 η 0 -
        ∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient u t * evalAt2 η t := by
  have h := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one u η
  have hp0 : (⟨0, Set.left_mem_Icc.2 zero_lt_one.le⟩ : Set.Icc (0 : ℝ) 1) =
      Set.projIcc 0 1 zero_le_one 0 := Subtype.ext (by simp)
  have hp1 : (⟨1, Set.right_mem_Icc.2 zero_lt_one.le⟩ : Set.Icc (0 : ℝ) 1) =
      Set.projIcc 0 1 zero_le_one 1 := Subtype.ext (by simp)
  simp only [TauCeti.W1p.intervalTraceL_apply, hp0, hp1, ← evalRep_def, ← evalRep2_def,
    ← evalAt_def, ← evalAt2_def] at h
  exact h

private lemma integral_step_mul_gradient {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (η : DensityW12) :
    ∫ t in (0 : ℝ)..1, (if a ≤ t then (1 : ℝ) else 0) * TauCeti.W1p.gradient η t =
      evalAt2 η 1 - evalAt2 η a := by
  have hint_g : IntegrableOn (TauCeti.W1p.gradient η) (Set.Ioo 0 1) :=
    (Lp.memLp (TauCeti.W1p.gradient η)).integrable (by norm_num)
  have hint_step : IntegrableOn
      (fun t ↦ (if a ≤ t then (1 : ℝ) else 0) * TauCeti.W1p.gradient η t) (Set.Ioo 0 1) :=
    hint_g.norm.mono ((Measurable.ite measurableSet_Ici measurable_const
      measurable_const).aestronglyMeasurable.mul hint_g.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ by split_ifs <;> simp [abs_nonneg])
  have hi_01 := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hint_step
  have ha_u : a ∈ Set.uIcc (0 : ℝ) 1 := Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ha
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi_01.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1)) ha_u))
    (hi_01.mono_set (Set.uIcc_subset_uIcc ha_u (Set.right_mem_uIcc (a := (0 : ℝ)) (b := 1))))]
  have hleft : ∫ t in (0 : ℝ)..a,
      (if a ≤ t then (1 : ℝ) else 0) * TauCeti.W1p.gradient η t = 0 := by
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards [show ∀ᵐ t ∂volume, t ≠ a by simp [ae_iff, measure_singleton]] with t hne ht
    rw [Set.uIoc_of_le ha.1] at ht; simp [not_le.2 (lt_of_le_of_ne ht.2 hne)]
  have hright : ∫ t in a..1, (if a ≤ t then (1 : ℝ) else 0) * TauCeti.W1p.gradient η t =
      evalAt2 η 1 - evalAt2 η a := by
    rw [← integral_gradient_eq_evalAt2_sub η ha (Set.right_mem_Icc.2 zero_le_one)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht; rw [Set.uIoc_of_le ha.2] at ht; simp [ht.1.le]
  rw [hleft, hright, zero_add]

private def adjointGamma (n : ℕ) (α β : ℝ) (w : ℝ → ℝ) (v : DensityW12) : ℝ :=
  (n : ℝ) / α - β ^ 2 * ∫ τ in (0 : ℝ)..1, (evalAt2 v τ - w τ)

private def adjointIntegrand (n : ℕ) (α β : ℝ) (w : ℝ → ℝ) (v : DensityW12) (τ : ℝ) : ℝ :=
  β ^ 2 * (evalAt2 v τ - w τ) + adjointGamma n α β w v * Real.exp (evalAt2 v τ)

private def adjointCandidate {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (v : DensityW12) (t : ℝ) : ℝ :=
  (∫ τ in (0 : ℝ)..t, adjointIntegrand n α β w v τ) -
    (1 / α) * ∑ j : Fin n, if g.samplePt j ≤ t then (1 : ℝ) else 0

private lemma memLp_evalAt_top (u : DensityW1Inf) :
    MemLp (evalAt u) ⊤ (volume.restrict (densityDomain : Set ℝ)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_evalAt u)
  change MemLp (evalAt u) ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1))
  refine MeasureTheory.memLp_top_of_bound (continuous_evalAt u).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Set.Ioo_subset_Icc_self ht)

private lemma build_adjointCandidate {n : ℕ} (g : SampleGrid n) (α β : ℝ) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 1)) (v : DensityW12) :
    ∃ P : DensityW1Inf,
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        evalAt P t = ∫ τ in (0 : ℝ)..t, adjointIntegrand n α β w v τ) ∧
        (∀ᵐ t ∂volume.restrict (densityDomain : Set ℝ),
          TauCeti.W1p.gradient P t = adjointIntegrand n α β w v t) ∧
        MemLp (adjointCandidate g α β w v) ⊤ (volume.restrict (densityDomain : Set ℝ)) := by
  have hF_cont : ContinuousOn (adjointIntegrand n α β w v) (Set.Icc 0 1) :=
    (((continuousOn_evalAt2 v).sub hw).const_mul (β ^ 2)).add
      ((Real.continuous_exp.comp (continuous_evalAt2 v)).continuousOn.const_mul _)
  obtain ⟨CF, hCF⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont
  have hmemF : MemLp (adjointIntegrand n α β w v) ⊤ (volume.restrict (densityDomain : Set ℝ)) := by
    change MemLp (adjointIntegrand n α β w v) ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1))
    refine MeasureTheory.memLp_top_of_bound
      ((hF_cont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) CF ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hCF t (Set.Ioo_subset_Icc_self ht)
  obtain ⟨P, hP_val, hP_grad⟩ := exists_w1p_primitive hmemF
  have hP_eval : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      evalAt P t = ∫ τ in (0 : ℝ)..t, adjointIntegrand n α β w v τ := fun t ht ↦ by
    simpa only [evalAt_def, evalRep_def, Set.projIcc_of_mem zero_le_one ht] using hP_val t ht
  have hS_top : MemLp
      (fun t ↦ (1 / α) * ∑ j : Fin n, if g.samplePt j ≤ t then (1 : ℝ) else 0) ⊤
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine MeasureTheory.memLp_top_of_bound (Measurable.const_mul (Finset.measurable_sum _
      fun j _ ↦ Measurable.ite measurableSet_Ici measurable_const measurable_const)
      _).aestronglyMeasurable (|1 / α| * (n : ℝ)) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
    calc ∑ j : Fin n, |(if g.samplePt j ≤ t then (1 : ℝ) else 0)|
        ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
      _ = (n : ℝ) := by simp
  have hG_top : MemLp (adjointCandidate g α β w v) ⊤ (volume.restrict (densityDomain : Set ℝ)) := by
    change MemLp (adjointCandidate g α β w v) ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1))
    refine ((memLp_evalAt_top P).sub hS_top).ae_eq ?_
    change (fun t ↦ evalAt P t - (1 / α) * ∑ j : Fin n,
        if g.samplePt j ≤ t then (1 : ℝ) else 0) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      adjointCandidate g α β w v
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with t ht; simp only [adjointCandidate, hP_eval t (Set.Ioo_subset_Icc_self ht)]
  exact ⟨P, hP_eval, hP_grad, hG_top⟩

private lemma integral_adjointCandidate_mul_gradient {n : ℕ} (g : SampleGrid n) (α β : ℝ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1)) {v : DensityW12}
    (hv : HasUnitExpIntegral (evalAt2 v)) (η : DensityW12) :
    ∫ t in (0 : ℝ)..1, adjointCandidate g α β w v t * TauCeti.W1p.gradient η t =
      -(∫ t in (0 : ℝ)..1, adjointIntegrand n α β w v t * evalAt2 η t) +
        (1 / α) * ∑ j : Fin n, evalAt2 η (g.samplePt j) := by
  obtain ⟨P, hP_val, hP_grad, _⟩ := build_adjointCandidate g α β hw v
  have hP0 : evalAt P 0 = 0 := by
    rw [hP_val 0 (Set.left_mem_Icc.2 zero_le_one), intervalIntegral.integral_same (μ := volume)]
  have hP1 : evalAt P 1 = (n : ℝ) / α := by
    rw [hP_val 1 (Set.right_mem_Icc.2 zero_le_one)]
    have hi_vw : IntervalIntegrable (fun τ ↦ β ^ 2 * (evalAt2 v τ - w τ)) volume 0 1 :=
      (((continuousOn_evalAt2 v).sub hw).const_mul (β ^ 2)).intervalIntegrable_of_Icc zero_le_one
    simp only [adjointIntegrand]
    rw [intervalIntegral.integral_add hi_vw ((intervalIntegrable_exp_evalAt2 v).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hasUnitExpIntegral_iff.1 hv, mul_one]
    simp only [adjointGamma]; ring
  have hP_int : ∫ t in (0 : ℝ)..1,
      (∫ τ in (0 : ℝ)..t, adjointIntegrand n α β w v τ) * TauCeti.W1p.gradient η t =
      ((n : ℝ) / α) * evalAt2 η 1 -
        ∫ t in (0 : ℝ)..1, adjointIntegrand n α β w v t * evalAt2 η t := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ evalAt P t * TauCeti.W1p.gradient η t)
        (fun t ht ↦ by dsimp only; rw [hP_val t (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)]),
      integral_evalAt_mul_gradient_eq_sub P η, hP1, hP0, zero_mul, sub_zero,
      integral_congr_densityDomain (by filter_upwards [hP_grad] with t ht; rw [ht])]
  have hi_g : IntegrableOn (TauCeti.W1p.gradient η) (Set.Ioo 0 1) :=
    (Lp.memLp (TauCeti.W1p.gradient η)).integrable (by norm_num)
  have hi_step : ∀ j : Fin n, IntervalIntegrable
      (fun t ↦ (if g.samplePt j ≤ t then (1 : ℝ) else 0) * TauCeti.W1p.gradient η t) volume 0 1 :=
    fun j ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 <|
      hi_g.norm.mono ((Measurable.ite measurableSet_Ici measurable_const measurable_const).mul
        (Lp.stronglyMeasurable _).measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ↦ by split_ifs <;> simp [abs_nonneg])
  have hS_fun : (fun t ↦ ((1 / α) * ∑ j : Fin n, if g.samplePt j ≤ t then (1 : ℝ) else 0) *
      TauCeti.W1p.gradient η t) = fun t ↦ (1 / α) * ∑ j : Fin n,
        (if g.samplePt j ≤ t then (1 : ℝ) else 0) * TauCeti.W1p.gradient η t := by
    ext t; rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  have hS_int : ∫ t in (0 : ℝ)..1,
      ((1 / α) * ∑ j : Fin n, if g.samplePt j ≤ t then (1 : ℝ) else 0) *
        TauCeti.W1p.gradient η t =
      ((n : ℝ) / α) * evalAt2 η 1 - (1 / α) * ∑ j : Fin n, evalAt2 η (g.samplePt j) := by
    rw [hS_fun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun j _ ↦ hi_step j)]
    simp_rw [fun j ↦ integral_step_mul_gradient (g.samplePt_mem_Icc j) η]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have hi_P : IntervalIntegrable (fun t ↦
      (∫ τ in (0 : ℝ)..t, adjointIntegrand n α β w v τ) * TauCeti.W1p.gradient η t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hi_P' : Integrable (fun t ↦ evalAt P t * TauCeti.W1p.gradient η t)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      exact ((memLp_evalAt_top P).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)).integrable_mul
        (Lp.memLp (TauCeti.W1p.gradient η))
    refine hi_P'.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t ht ↦ by rw [hP_val t (Set.Ioc_subset_Icc_self ht)]
  have hi_S : IntervalIntegrable (fun t ↦
      ((1 / α) * ∑ j : Fin n, if g.samplePt j ≤ t then (1 : ℝ) else 0) *
        TauCeti.W1p.gradient η t) volume 0 1 := by
    rw [hS_fun]; simpa only [Finset.sum_apply] using
      (IntervalIntegrable.sum Finset.univ fun j _ ↦ hi_step j).const_mul (1 / α)
  rw [show (fun t ↦ adjointCandidate g α β w v t * TauCeti.W1p.gradient η t) =
      fun t ↦ (∫ τ in (0 : ℝ)..t, adjointIntegrand n α β w v τ) * TauCeti.W1p.gradient η t -
        ((1 / α) * ∑ j : Fin n, if g.samplePt j ≤ t then (1 : ℝ) else 0) *
          TauCeti.W1p.gradient η t from by ext t; simp only [adjointCandidate, sub_mul],
    intervalIntegral.integral_sub hi_P hi_S, hP_int, hS_int]; ring

private lemma ae_eq_zero_of_integral_sq_eq_zero {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (densityDomain : Set ℝ)))
    (hsq : ∫ t in (0 : ℝ)..1, h t ^ 2 = 0) :
    ∀ᵐ t ∂volume.restrict (densityDomain : Set ℝ), h t = 0 := by
  have hsq_int : Integrable (fun t ↦ h t ^ 2) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    change Integrable (fun t ↦ h t ^ 2) (volume.restrict (densityDomain : Set ℝ))
    exact (hh.integrable_mul hh).congr (Filter.Eventually.of_forall fun t ↦ (sq (h t)).symm)
  have hint : ∫ t in Set.Ioo (0 : ℝ) 1, h t ^ 2 = 0 := by
    rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact hsq
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).1 hint
  filter_upwards [hae] with t ht; exact sq_eq_zero_iff.1 ht

private lemma sum_ite_samplePt_eq_cast {n : ℕ} (g : SampleGrid n) {i : Fin (n + 1)} {t : ℝ}
    (ht : t ∈ Set.Ioo (g.pts i.castSucc) (g.pts i.succ)) :
    (∑ j : Fin n, if g.samplePt j ≤ t then (1 : ℝ) else 0) = (i.val : ℝ) := by
  have hiff : ∀ j : Fin n, g.samplePt j ≤ t ↔ j.val < i.val := fun j ↦ ⟨fun hle ↦ by
    by_contra hnot
    have hij : i.succ ≤ j.succ.castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.val_succ]; omega
    exact (ht.2.trans_le (g.strictMono.monotone hij)).not_ge hle, fun hlt ↦ by
    have hji : j.succ.castSucc ≤ i.castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ, Fin.val_castSucc]; omega
    exact (g.strictMono.monotone hji).trans ht.1.le⟩
  simp_rw [hiff]
  have hcard : (Finset.univ.filter (fun j : Fin n ↦ j.val < i.val)).card = i.val := by
    refine Finset.card_eq_of_bijective (fun k hk ↦ ⟨k, hk.trans_le (Nat.lt_succ_iff.1 i.isLt)⟩)
      (fun j hj ↦ ⟨j.val, (Finset.mem_filter.1 hj).2, Fin.ext rfl⟩)
      (fun _ hk ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩) (fun _ _ _ _ h ↦ congrArg Fin.val h)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]

private lemma qmp_affine {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    MeasureTheory.QuasiMeasurePreserving (fun x ↦ c * x + d) volume volume := by
  refine ⟨by fun_prop, ?_⟩
  rw [TauCeti.map_volume_mul_add hc d]
  exact MeasureTheory.Measure.AbsolutelyContinuous.rfl.smul_left _

private lemma ae_restrict_comp_stageTime {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1))
    {P : ℝ → Prop} (hP : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), P t) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1), P (g.stageTime i s) := by
  have hfun : g.stageTime i = fun s ↦ g.stageDuration i * s + g.pts i.castSucc := by
    ext s; rw [SampleGrid.stageTime_def]; ring
  rw [ae_restrict_iff' measurableSet_Ioo] at hP ⊢
  filter_upwards [(hfun ▸ qmp_affine (g.stageDuration_ne_zero i) (g.pts i.castSucc)).ae hP]
    with s hs hm
  exact hs (g.stageTime_mem_Ioo_unit i hm)

private lemma ae_densityDomain_iff_forall_stage {n : ℕ} (g : SampleGrid n) {P : ℝ → Prop} :
    (∀ᵐ t ∂volume.restrict (densityDomain : Set ℝ), P t) ↔
      ∀ i : Fin (n + 1), ∀ᵐ t ∂volume.restrict (Set.Ioo (g.pts i.castSucc) (g.pts i.succ)),
        P t := by
  change (∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), P t) ↔ _
  refine ⟨fun h i ↦ ae_restrict_of_ae_restrict_of_subset
    (Set.Ioo_subset_Ioo (g.pts_mem_Icc i.castSucc).1 (g.pts_mem_Icc i.succ).2) h, fun h ↦ ?_⟩
  have hioc : ∀ i : Fin (n + 1),
      ∀ᵐ t ∂volume.restrict (Set.Ioc (g.pts i.castSucc) (g.pts i.succ)), P t := fun i ↦ by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]; exact h i
  have hall := Filter.eventually_all.2 fun i ↦ (ae_restrict_iff' measurableSet_Ioc).1 (hioc i)
  rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hall] with t ht ht01
  rw [← g.isStrictIntervalSubdivision.isIntervalSubdivision.iUnion_Ioc_castSucc_succ,
    Set.mem_iUnion] at ht01
  obtain ⟨i, hi⟩ := ht01; exact ht i hi

private lemma build_normalAdjoint_of_gradient_ae_eq {n : ℕ} (g : SampleGrid n) {α : ℝ}
    (hα : 0 < α) (β : ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1))
    {x₁ x₂ : DensityW1Inf} {u : DensityLInf} (hadm : IsOCPAdmissible x₁ x₂ u)
    (hgrad : ∀ᵐ t ∂volume.restrict (densityDomain : Set ℝ),
      TauCeti.W1p.gradient x₂ t = adjointCandidate g α β w (toW12 x₂) t) :
    ∃ lam₂ : Fin (n + 1) → DensityW1Inf,
      IsGeneralAdjointSystem g α β w x₁ x₂ u 1 (adjointGamma n α β w (toW12 x₂)) lam₂ ∧
        IsStageAdjointSystem g α β w (fun i ↦ stageRescaleW1Inf g i x₁)
          (fun i ↦ stageRescaleW1Inf g i x₂) (fun i ↦ stageRescaleLInf g i u)
          1 (fun _ ↦ TauCeti.W1p.const (adjointGamma n α β w (toW12 x₂))) lam₂ := by
  obtain ⟨P, hP_val, hP_grad, _⟩ := build_adjointCandidate g α β hw (toW12 x₂)
  let lam₂ : Fin (n + 1) → DensityW1Inf :=
    fun i ↦ -(stageRescaleW1Inf g i P) + TauCeti.W1p.const ((i.val : ℝ) / α)
  have hlam2_eval : ∀ (i : Fin (n + 1)) {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      evalAt (lam₂ i) s =
        -(∫ τ in (0 : ℝ)..g.stageTime i s, adjointIntegrand n α β w (toW12 x₂) τ) +
          (i.val : ℝ) / α := fun i s hs ↦ by
    simp only [lam₂, evalAt_add, evalAt_neg, evalAt_const,
      evalAt_stageRescaleW1Inf g i P hs, hP_val _ (g.stageTime_mem_Icc_unit i hs)]
  have hgen : IsGeneralAdjointSystem g α β w x₁ x₂ u 1
      (adjointGamma n α β w (toW12 x₂)) lam₂ := by
    refine isGeneralAdjointSystem_iff.2 ⟨hadm, zero_le_one,
      fun _ _ _ hzero ↦ one_ne_zero (congrArg Prod.fst hzero), ?_, ?_, ?_, ?_⟩
    · intro i
      have hgrad_lam : TauCeti.W1p.gradient (lam₂ i) =
          -TauCeti.W1p.gradient (stageRescaleW1Inf g i P) := by
        rw [TauCeti.W1p.gradient_add, TauCeti.W1p.gradient_neg, TauCeti.W1p.gradient_const,
          add_zero]
      have hae_neg := hgrad_lam ▸ MeasureTheory.Lp.coeFn_neg
        (TauCeti.W1p.gradient (stageRescaleW1Inf g i P))
      filter_upwards [hae_neg, gradient_stageRescaleW1Inf_ae g i P,
        ae_restrict_comp_stageTime g i hP_grad] with s h1 h2 h3
      rw [h1, Pi.neg_apply, h2, h3]; simp only [adjointIntegrand, evalAt2_toW12]; ring
    · constructor
      · rw [hlam2_eval 0 (Set.left_mem_Icc.2 zero_le_one), g.stageTime_zero, Fin.castSucc_zero,
          g.pts_zero_eq, intervalIntegral.integral_same (μ := volume), Fin.val_zero, Nat.cast_zero,
          zero_div, neg_zero, add_zero]
      · rw [hlam2_eval (Fin.last n) (Set.right_mem_Icc.2 zero_le_one), g.stageTime_one,
          Fin.succ_last, g.pts_last_eq, Fin.val_last]
        have hu := (isOCPAdmissible_iff_evalAt x₁ x₂ u).1 hadm |>.2.1
        have hi_vw : IntervalIntegrable (fun τ ↦ β ^ 2 * (evalAt x₂ τ - w τ)) volume 0 1 :=
          (((continuousOn_evalAt x₂).sub hw).const_mul (β ^ 2)).intervalIntegrable_of_Icc
            zero_le_one
        have hP1 : ∫ τ in (0 : ℝ)..1, adjointIntegrand n α β w (toW12 x₂) τ = (n : ℝ) / α := by
          simp only [adjointIntegrand, evalAt2_toW12]
          rw [intervalIntegral.integral_add hi_vw ((intervalIntegrable_exp_evalAt x₂).const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            hasUnitExpIntegral_iff.1 hu, mul_one]
          simp only [adjointGamma, evalAt2_toW12]; ring
        rw [hP1, neg_add_cancel]
    · intro i
      rw [hlam2_eval i.succ (Set.left_mem_Icc.2 zero_le_one),
        hlam2_eval i.castSucc (Set.right_mem_Icc.2 zero_le_one), g.stageTime_zero,
        g.stageTime_one, Fin.succ_castSucc, Fin.val_succ, Fin.val_castSucc]
      push_cast; ring
    · rw [ae_densityDomain_iff_forall_stage g]; intro i
      have hst := (ae_densityDomain_iff_forall_stage g).1 hgrad i
      have hu := (isOCPAdmissible_iff_evalAt x₁ x₂ u).1 hadm |>.2.2
      filter_upwards [hst, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
      have hs_mem := (g.stageCoord_mem_Icc_iff i t).2 (Set.Ioo_subset_Icc_self ht_mem)
      simp only [adjointCandidate, sum_ite_samplePt_eq_cast g ht_mem] at ht
      rw [one_mul, ← hu, ht, concatStages_eq_evalAt_of_mem_Ioo g lam₂ ht_mem,
        hlam2_eval i hs_mem, g.stageTime_stageCoord]
      have hα_ne : α ≠ 0 := hα.ne'; field_simp [hα_ne]; ring
  exact ⟨lam₂, hgen, (isGeneralAdjointSystem_iff_isStageAdjointSystem g α β w x₁ x₂ u 1
    (adjointGamma n α β w (toW12 x₂)) lam₂).1 hgen |>.2⟩

private lemma orth_of_variational_W12 {n : ℕ} (g : SampleGrid n) (α β : ℝ) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 1)) {v : DensityW12} (hv : HasUnitExpIntegral (evalAt2 v))
    (η : DensityW12)
    (hvar : (∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient v t * TauCeti.W1p.gradient η t) +
      (∫ t in (0 : ℝ)..1, (β ^ 2 * (evalAt2 v t - w t) +
        ((n : ℝ) / α - β ^ 2 * ∫ τ in (0 : ℝ)..1, (evalAt2 v τ - w τ)) *
          Real.exp (evalAt2 v t)) * evalAt2 η t) -
      (1 / α) * ∑ j : Fin n, evalAt2 η (g.samplePt j) = 0) :
    ∫ t in (0 : ℝ)..1,
      (TauCeti.W1p.gradient v t - adjointCandidate g α β w v t) * TauCeti.W1p.gradient η t = 0 := by
  obtain ⟨_, _, _, hG_top⟩ := build_adjointCandidate g α β hw v
  have hi1 := intervalIntegrable_L2_mul (TauCeti.W1p.gradient v) (TauCeti.W1p.gradient η)
  have hi2 : IntervalIntegrable (fun t ↦ adjointCandidate g α β w v t * TauCeti.W1p.gradient η t)
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (hG_top.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)).integrable_mul
      (Lp.memLp (TauCeti.W1p.gradient η))
  have hid := integral_adjointCandidate_mul_gradient g α β hw hv η
  dsimp only [adjointIntegrand, adjointGamma] at hid
  rw [show (fun t ↦ (TauCeti.W1p.gradient v t - adjointCandidate g α β w v t) *
      TauCeti.W1p.gradient η t) = fun t ↦ TauCeti.W1p.gradient v t * TauCeti.W1p.gradient η t -
        adjointCandidate g α β w v t * TauCeti.W1p.gradient η t from by ext t; ring,
    intervalIntegral.integral_sub hi1 hi2, hid]
  linarith

/-- **Adjoint Reconstruction and `W^{1,∞}` Regularity Bootstrap (from `H¹` optimality)**:
every `H¹(0, 1)` minimizer `v` of `ocpObjective2` lifts to `x₂ ∈ W^{1,∞}(0, 1)` and satisfies
both `IsGeneralAdjointSystem` and `IsStageAdjointSystem` with `λ₀ = 1`. -/
theorem exists_normalAdjoint_of_isH1OCPMinimizer {n : ℕ} (g : SampleGrid n) {α : ℝ}
    (hα : 0 < α) (β : ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1)) {v : DensityW12}
    (hv : HasUnitExpIntegral (evalAt2 v))
    (hmin : ∀ y : DensityW12, HasUnitExpIntegral (evalAt2 y) →
      ocpObjective2 g α β w v ≤ ocpObjective2 g α β w y) :
    ∃ (x₁ x₂ : DensityW1Inf) (u : DensityLInf) (γ : ℝ) (lam₂ : Fin (n + 1) → DensityW1Inf),
      toW12 x₂ = v ∧
      γ = (n : ℝ) / α - β ^ 2 * ∫ τ in (0 : ℝ)..1, (evalAt2 v τ - w τ) ∧
      IsGeneralAdjointSystem g α β w x₁ x₂ u 1 γ lam₂ ∧
      IsStageAdjointSystem g α β w (fun i ↦ stageRescaleW1Inf g i x₁)
        (fun i ↦ stageRescaleW1Inf g i x₂) (fun i ↦ stageRescaleLInf g i u)
        1 (fun _ ↦ TauCeti.W1p.const γ) lam₂ := by
  obtain ⟨_, _, _, hG_top⟩ := build_adjointCandidate g α β hw v
  have hh_L2 : MemLp (fun t ↦ TauCeti.W1p.gradient v t - adjointCandidate g α β w v t) 2
      (volume.restrict (densityDomain : Set ℝ)) := (Lp.memLp _).sub (hG_top.mono_exponent le_top)
  obtain ⟨η₁, _, hη₁⟩ := exists_w1p_primitive hh_L2
  have hsq : ∫ t in (0 : ℝ)..1,
      (TauCeti.W1p.gradient v t - adjointCandidate g α β w v t) ^ 2 = 0 := by
    rw [integral_congr_densityDomain
      (f := fun t ↦ (TauCeti.W1p.gradient v t - adjointCandidate g α β w v t) ^ 2)
      (g := fun t ↦ (TauCeti.W1p.gradient v t - adjointCandidate g α β w v t) *
        TauCeti.W1p.gradient η₁ t)
      (by filter_upwards [hη₁] with t ht; rw [ht, sq])]
    exact orth_of_variational_W12 g α β hw hv η₁
      (variationalIdentity_of_isOCPSolution_W12 g hα β hw hv hmin η₁)
  have hgrad_v : ∀ᵐ t ∂volume.restrict (densityDomain : Set ℝ),
      TauCeti.W1p.gradient v t = adjointCandidate g α β w v t := by
    filter_upwards [ae_eq_zero_of_integral_sq_eq_zero hh_L2 hsq] with t ht; exact sub_eq_zero.1 ht
  have hd_eq_G : deriv (evalAt2 v) =ᵐ[volume.restrict (densityDomain : Set ℝ)]
      adjointCandidate g α β w v := by
    filter_upwards [ae_restrict_hasDerivAt_evalAt2 v, hgrad_v] with t ht hg; rw [ht.deriv, hg]
  have hdp := hG_top.ae_eq hd_eq_G.symm
  let x₂ : DensityW1Inf := ofAbsContLInf (absolutelyContinuousOnInterval_evalAt2 v) hdp
  have hx2_eq : toW12 x₂ = v := by
    apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
    rw [← evalRep2_def, ← evalRep2_def, evalRep2_toW12]
    ext ⟨t, ht⟩
    have hx := evalAt_ofAbsContLInf (absolutelyContinuousOnInterval_evalAt2 v) hdp ht
    simpa only [evalAt_def, evalAt2_def, Set.projIcc_of_mem zero_le_one ht] using hx
  have hx2_unit : HasUnitExpIntegral (evalAt x₂) := hasUnitExpIntegral_iff.2 (by
    simpa only [← hx2_eq, evalAt2_toW12] using hasUnitExpIntegral_iff.1 hv)
  obtain ⟨x₁, hadm⟩ := exists_x1_isOCPAdmissible_of_hasUnitExpIntegral hx2_unit
  have hx2_grad : ∀ᵐ t ∂volume.restrict (densityDomain : Set ℝ),
      TauCeti.W1p.gradient x₂ t = adjointCandidate g α β w (toW12 x₂) t := by
    rw [hx2_eq]
    exact (gradient_ofAbsContLInf_ae (absolutelyContinuousOnInterval_evalAt2 v) hdp).trans hd_eq_G
  obtain ⟨lam₂, hgen, hstage⟩ := build_normalAdjoint_of_gradient_ae_eq g hα β hw hadm hx2_grad
  rw [hx2_eq] at hgen hstage
  exact ⟨x₁, x₂, TauCeti.W1p.gradient x₂, adjointGamma n α β w v, lam₂, hx2_eq, rfl, hgen, hstage⟩

/-- **Adjoint Reconstruction for `W^{1,∞}` `(OCP)` Solutions**: every solution `(x₁, x₂, u)` of
Problem `(OCP)` admits a normal adjoint system (`λ₀ = 1`) satisfying both `IsGeneralAdjointSystem`
and `IsStageAdjointSystem` with `γ = n / α - β² ∫₀¹ (x₂ - w)`. -/
theorem exists_normalAdjoint_of_isOCPSolution {n : ℕ} (g : SampleGrid n) {α : ℝ} (hα : 0 < α)
    (β : ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1)) {x₁ x₂ : DensityW1Inf}
    {u : DensityLInf} (hsol : IsOCPSolution g α β w x₁ x₂ u) :
    ∃ (γ : ℝ) (lam₂ : Fin (n + 1) → DensityW1Inf),
      γ = (n : ℝ) / α - β ^ 2 * ∫ τ in (0 : ℝ)..1, (evalAt x₂ τ - w τ) ∧
      IsGeneralAdjointSystem g α β w x₁ x₂ u 1 γ lam₂ ∧
      IsStageAdjointSystem g α β w (fun i ↦ stageRescaleW1Inf g i x₁)
        (fun i ↦ stageRescaleW1Inf g i x₂) (fun i ↦ stageRescaleLInf g i u)
        1 (fun _ ↦ TauCeti.W1p.const γ) lam₂ := by
  have hadm := (isOCPSolution_def g α β w x₁ x₂ u ▸ hsol).1
  have hv : HasUnitExpIntegral (evalAt2 (toW12 x₂)) := hasUnitExpIntegral_iff.2 (by
    simpa only [evalAt2_toW12] using
      hasUnitExpIntegral_iff.1 ((isOCPAdmissible_iff_evalAt x₁ x₂ u).1 hadm).2.1)
  obtain ⟨_, _, _, hG_top⟩ := build_adjointCandidate g α β hw (toW12 x₂)
  have hh_top : MemLp (fun t ↦ TauCeti.W1p.gradient (toW12 x₂) t -
      adjointCandidate g α β w (toW12 x₂) t) ⊤ (volume.restrict (densityDomain : Set ℝ)) :=
    ((Lp.memLp (TauCeti.W1p.gradient x₂)).ae_eq (gradient_toW12_ae x₂).symm).sub hG_top
  obtain ⟨η₁, _, hη₁⟩ := exists_w1p_primitive hh_top
  have horth_η₁ := orth_of_variational_W12 g α β hw hv (toW12 η₁) (by
    simpa only [evalAt2_toW12, integral_gradient_toW12_mul x₂ η₁] using
      variationalIdentity_of_isOCPSolution g hα β hw hsol η₁)
  have hsq : ∫ t in (0 : ℝ)..1,
      (TauCeti.W1p.gradient (toW12 x₂) t - adjointCandidate g α β w (toW12 x₂) t) ^ 2 = 0 := by
    rw [integral_congr_densityDomain
      (f := fun t ↦ (TauCeti.W1p.gradient (toW12 x₂) t -
        adjointCandidate g α β w (toW12 x₂) t) ^ 2)
      (g := fun t ↦ (TauCeti.W1p.gradient (toW12 x₂) t -
        adjointCandidate g α β w (toW12 x₂) t) * TauCeti.W1p.gradient (toW12 η₁) t)
      (by filter_upwards [(gradient_toW12_ae η₁).trans hη₁] with t ht; rw [ht, sq])]
    exact horth_η₁
  have hgrad_x2 : ∀ᵐ t ∂volume.restrict (densityDomain : Set ℝ),
      TauCeti.W1p.gradient x₂ t = adjointCandidate g α β w (toW12 x₂) t := by
    have hae := ae_eq_zero_of_integral_sq_eq_zero (hh_top.mono_exponent le_top) hsq
    filter_upwards [gradient_toW12_ae x₂, hae] with t ht1 ht2
    rw [← ht1, sub_eq_zero.1 ht2]
  obtain ⟨lam₂, hgen, hstage⟩ := build_normalAdjoint_of_gradient_ae_eq g hα β hw hadm hgrad_x2
  exact ⟨adjointGamma n α β w (toW12 x₂), lam₂, by simp only [adjointGamma, evalAt2_toW12],
    hgen, hstage⟩

/-! ### 4. Non-Vacuity Witness -/

/-- Non-vacuity check: for `n = 0`, `β = 0`, `w = 0`, any `g : SampleGrid 0` and `α : ℝ`, the
canonical zero-control trajectory `(intervalCoord, 0, 0)` solves `IsGeneralAdjointSystem` with
`λ₀ = 1`, `γ = 0`, and `λ₂ = 0`. -/
theorem exists_isGeneralAdjointSystem_zero_n0 (g : SampleGrid 0) (α : ℝ) :
    ∃ (x₁ x₂ : DensityW1Inf) (u : DensityLInf) (lam₀ γ : ℝ) (lam₂ : Fin 1 → DensityW1Inf),
      IsGeneralAdjointSystem g α 0 (fun _ ↦ 0) x₁ x₂ u lam₀ γ lam₂ := by
  refine ⟨TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := ⊤), 0, 0, 1, 0, fun _ ↦ 0, ?_⟩
  refine isGeneralAdjointSystem_iff.2 ⟨isOCPAdmissible_zero, zero_le_one,
    fun _ _ _ hzero ↦ one_ne_zero (congrArg Prod.fst hzero), ?_, by simp, fun i ↦ Fin.elim0 i, ?_⟩
  · intro i
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ ⊤
      (volume.restrict (densityDomain : Set ℝ))] with s hs
    simp only [← TauCeti.W1p.gradientL_apply, map_zero, hs, Pi.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero]
  · filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ ⊤
      (volume.restrict (densityDomain : Set ℝ))] with t ht
    rw [one_mul, ht, Pi.zero_apply, concatStages_def]
    split_ifs <;> simp

end Papers.arxiv_2510_00835
