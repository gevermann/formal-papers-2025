module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Huang, Dante Kalise, Hicham
   Kouhkouh, "Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence
   Rates", arXiv:2511.11122, https://arxiv.org/abs/2511.11122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SemiConcave
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2511_11122.Defs
public import Papers.arxiv_2511_11122.RiccatiBounds

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Papers.arxiv_2511_11122.BellmanProps
import Papers.arxiv_2511_11122.CostAndLipschitz
import Papers.arxiv_2511_11122.FeedbackAndLyapunov
import Papers.arxiv_2511_11122.OptimalFeedback
import Papers.arxiv_2511_11122.TrajectoriesAndTurnpike
import Papers.arxiv_2511_11122.VariationalConvergence
import TauCeti.Analysis.Convex.Midpoint

/-!
# Semiconcavity, Everywhere Differentiability Along Optimal Trajectories, and Turnpike Rates

Regularity and turnpike results for the discounted infinite-horizon optimal stabilization problem
(`arXiv:2511.11122`), formalized under standard Lean axioms:

1. **Semiconcavity preservation**: when `f` is `K_f`-semiconcave on `univ`, both
   `valueFun lam M f` and `shiftedValueFun lam M f` are `(K_f / lam)`-semiconcave on `univ`.
2. **Everywhere differentiability along optimal trajectories**: when `f` is `K_f`-semiconcave on
   `univ` and `√(2 * (fHigh - fLow)) ≤ M`, `valueFun lam M f` and `shiftedValueFun lam M f` are
   differentiable at `ctrlTrajectory x α t` for every `t > 0`, yielding pointwise `t ≥ τ` gradient
   decay and existence of an everywhere-feedback optimal control generating the same trajectory.
3. **Turnpike convergence**: exponential `L²` and `L¹` turnpike decay for optimal
   control-trajectory pairs (almost everywhere for arbitrary optimal controls, and for all `t ≥ τ`
   for the value gradient and feedback optimal controls when `f` is semiconcave).

## Source correspondence
- Section 4.3 Remark `\ref{rem: ae}` (`main.tex:1430-1432`, citing Bardi--Kouhkouh Lemma 2 and
  Cannarsa--Sinestrari Theorem 6.4.7).
- Section 4.3 Theorem `\ref{thm: turnpike}` (`main.tex:1468-1497`).

## Formalization notes
None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2511_11122

variable {n : ℕ}

/-! ### 1. Semiconcavity of the Value Function -/

section SemiConcavity

private lemma isSemiConcaveOn_univ_midpoint_le {K : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : TauCeti.IsSemiConcaveOn K univ g) (z h : EuclideanSpace ℝ (Fin n)) :
    g (z + h) + g (z - h) - 2 * g z ≤ K * ‖h‖ ^ 2 := by
  obtain ⟨p, hp⟩ := TauCeti.isSemiConcaveOn_iff.1 hg z (mem_univ z)
  have h1 := hp (z + h) (mem_univ _)
  have h2 := hp (z - h) (mem_univ _)
  rw [add_sub_cancel_left] at h1
  rw [show z - h - z = -h by abel, inner_neg_right, norm_neg] at h2
  linarith

private lemma valueFun_midpoint_sub_le {lam M fLow fHigh K_f : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    (hf : IsNiceObj f fLow fHigh) (hf_sc : TauCeti.IsSemiConcaveOn K_f univ f)
    (z h : EuclideanSpace ℝ (Fin n)) :
    valueFun lam M f (z + h) + valueFun lam M f (z - h) - 2 * valueFun lam M f z ≤
      (K_f / lam) * ‖h‖ ^ 2 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨α, hα, rfl⟩, hcost_lt⟩ := exists_lt_of_csInf_lt (valueFun_nonempty hM z)
    (by rw [← valueFun_def]; exact lt_add_of_pos_right (valueFun lam M f z) (half_pos hε))
  have hle_pos := valueFun_le_costFunctional hlam hf (x := z + h) hα
  have hle_neg := valueFun_le_costFunctional hlam hf (x := z - h) hα
  have hI_pos := hα.costFunctional_integrableOn hlam hf (z + h)
  have hI_neg := hα.costFunctional_integrableOn hlam hf (z - h)
  have hI_zero := hα.costFunctional_integrableOn hlam hf z
  have hI_rhs : IntegrableOn (fun s : ℝ ↦ (K_f * ‖h‖ ^ 2) * Real.exp (-lam * s)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) 0).const_mul (K_f * ‖h‖ ^ 2)
  have htraj_pos (s : ℝ) : ctrlTrajectory (z + h) α s = ctrlTrajectory z α s + h := by
    simp only [ctrlTrajectory_apply]; abel
  have htraj_neg (s : ℝ) : ctrlTrajectory (z - h) α s = ctrlTrajectory z α s - h := by
    simp only [ctrlTrajectory_apply]; abel
  have hmono : ∫ s in Ioi (0 : ℝ),
      (((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory (z + h) α s)) * Real.exp (-lam * s) +
        ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory (z - h) α s)) * Real.exp (-lam * s) -
        2 * (((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory z α s)) * Real.exp (-lam * s))) ≤
      ∫ s in Ioi (0 : ℝ), (K_f * ‖h‖ ^ 2) * Real.exp (-lam * s) := by
    refine setIntegral_mono_on ((hI_pos.add hI_neg).sub (hI_zero.const_mul 2)) hI_rhs
      measurableSet_Ioi fun s _ ↦ ?_
    have hpt := isSemiConcaveOn_univ_midpoint_le hf_sc (ctrlTrajectory z α s) h
    rw [htraj_pos s, htraj_neg s]
    have hfact : ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory z α s + h)) * Real.exp (-lam * s) +
          ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory z α s - h)) * Real.exp (-lam * s) -
          2 * (((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory z α s)) * Real.exp (-lam * s)) =
        (f (ctrlTrajectory z α s + h) + f (ctrlTrajectory z α s - h) -
          2 * f (ctrlTrajectory z α s)) * Real.exp (-lam * s) := by ring
    rw [hfact]
    exact mul_le_mul_of_nonneg_right hpt (Real.exp_pos _).le
  have hcomb : costFunctional lam f (z + h) α + costFunctional lam f (z - h) α -
      2 * costFunctional lam f z α =
      ∫ s in Ioi (0 : ℝ),
        (((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory (z + h) α s)) * Real.exp (-lam * s) +
          ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory (z - h) α s)) * Real.exp (-lam * s) -
          2 * (((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory z α s)) * Real.exp (-lam * s))) := by
    simp only [costFunctional_apply]
    rw [← integral_const_mul 2, ← integral_add hI_pos hI_neg]
    exact (integral_sub (hI_pos.add hI_neg) (hI_zero.const_mul 2)).symm
  have hrhs_eq : ∫ s in Ioi (0 : ℝ), (K_f * ‖h‖ ^ 2) * Real.exp (-lam * s) =
      (K_f / lam) * ‖h‖ ^ 2 := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hlam) 0, mul_zero,
      Real.exp_zero, neg_div_neg_eq, one_div]
    ring
  rw [← hcomb, hrhs_eq] at hmono
  linarith

/-- If the objective `f` is `K_f`-semiconcave on `univ`, then `valueFun lam M f` is
`(K_f / lam)`-semiconcave on `univ`. -/
theorem isSemiConcaveOn_valueFun {lam M fLow fHigh K_f : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    (hf : IsNiceObj f fLow fHigh) (hf_sc : TauCeti.IsSemiConcaveOn K_f univ f) :
    TauCeti.IsSemiConcaveOn (K_f / lam) univ (valueFun lam M f) := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ((K_f / lam) / 2) * ‖z‖ ^ 2 - valueFun lam M f z
  have hg_cont : Continuous g :=
    ((continuous_norm.pow 2).const_mul ((K_f / lam) / 2)).sub (continuous_valueFun hlam hM hf)
  have hg_mid : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin n))),
        g (midpoint ℝ x y) ≤ (g x + g y) / 2 := fun x _ y _ ↦ by
    set z : EuclideanSpace ℝ (Fin n) := midpoint ℝ x y
    set h : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (y - x)
    have hzh_y : z + h = y := by
      dsimp only [z, h]; rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    have hzh_x : z - h = x := by
      dsimp only [z, h]; rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    have hpar : ‖z + h‖ ^ 2 + ‖z - h‖ ^ 2 = 2 * (‖z‖ ^ 2 + ‖h‖ ^ 2) := by
      have hp := parallelogram_law_with_norm ℝ z h
      simpa only [sq] using hp
    rw [hzh_y, hzh_x] at hpar
    have hval := valueFun_midpoint_sub_le hlam hM hf hf_sc z h
    rw [hzh_y, hzh_x] at hval
    have hquad : 2 * (((K_f / lam) / 2) * ‖z‖ ^ 2) -
        (((K_f / lam) / 2) * ‖x‖ ^ 2 + ((K_f / lam) / 2) * ‖y‖ ^ 2) =
        -((K_f / lam) * ‖h‖ ^ 2) := by
      linarith [show (K_f / lam) * (‖y‖ ^ 2 + ‖x‖ ^ 2) =
        (K_f / lam) * (2 * (‖z‖ ^ 2 + ‖h‖ ^ 2)) from congrArg ((K_f / lam) * ·) hpar]
    dsimp only [g]
    linarith
  have hg_conv : ConvexOn ℝ univ g :=
    TauCeti.convexOn_of_midpoint convex_univ hg_cont.continuousOn.upperSemicontinuousOn hg_mid
  exact (TauCeti.isSemiConcaveOn_iff_convexOn isOpen_univ convex_univ).2 hg_conv

/-- If the objective `f` is `K_f`-semiconcave on `univ`, then `shiftedValueFun lam M f` is
`(K_f / lam)`-semiconcave on `univ`. -/
theorem isSemiConcaveOn_shiftedValueFun {lam M fLow fHigh K_f : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    (hf : IsNiceObj f fLow fHigh) (hf_sc : TauCeti.IsSemiConcaveOn K_f univ f) :
    TauCeti.IsSemiConcaveOn (K_f / lam) univ (shiftedValueFun lam M f) := by
  have hbase := (isSemiConcaveOn_valueFun hlam hM hf hf_sc).const_add (-(globalMinVal f / lam))
  rw [TauCeti.isSemiConcaveOn_iff] at hbase ⊢
  intro x hx
  obtain ⟨p, hp⟩ := hbase x hx
  refine ⟨p, fun y hy ↦ ?_⟩
  have h1 := hp y hy
  rw [shiftedValueFun_eq_valueFun_sub hlam hM hf y, shiftedValueFun_eq_valueFun_sub hlam hM hf x]
  linarith

end SemiConcavity

/-! ### 2. Differentiability Along Optimal Trajectories and Feedback Upgrade -/

section DifferentiabilityAlongOptimal

private lemma IsUnboundedCtrl.add_const {lam : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hlam : 0 < lam) (hα : IsUnboundedCtrl lam α) (v : EuclideanSpace ℝ (Fin n)) :
    IsUnboundedCtrl lam (fun s ↦ α s + v) := by
  rw [isUnboundedCtrl_iff]
  refine ⟨hα.measurable.add measurable_const, ?_⟩
  have hbound : IntegrableOn (fun s ↦ 2 * (‖α s‖ ^ 2 * Real.exp (-lam * s)) +
      2 * (‖v‖ ^ 2 * Real.exp (-lam * s))) (Ioi 0) volume :=
    (hα.integrableOn_sq_mul_exp.const_mul 2).add
      (((integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) 0).const_mul (‖v‖ ^ 2)).const_mul 2)
  refine hbound.mono'
    (((hα.measurable.add measurable_const).norm.pow_const 2).mul
      (Continuous.measurable (by fun_prop))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
  have hexp_nn : 0 ≤ Real.exp (-lam * s) := (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hexp_nn)]
  have hnorm_sq : ‖α s + v‖ ^ 2 ≤ 2 * ‖α s‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have h1 := norm_add_le (α s) v
    have h2 : (‖α s‖ + ‖v‖) ^ 2 ≤ 2 * ‖α s‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      nlinarith [sq_nonneg (‖α s‖ - ‖v‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  nlinarith

private lemma IsUnboundedCtrl.sub_const {lam : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hlam : 0 < lam) (hα : IsUnboundedCtrl lam α) (v : EuclideanSpace ℝ (Fin n)) :
    IsUnboundedCtrl lam (fun s ↦ α s - v) := by
  simpa only [sub_eq_add_neg] using hα.add_const hlam (-v)

private lemma valueFun_midpoint_lower_along_opt {lam M fLow fHigh K_f t : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M) (hf_sc : TauCeti.IsSemiConcaveOn K_f univ f)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalCtrl lam M f x α) (ht : 0 < t) (w : EuclideanSpace ℝ (Fin n)) :
    -(Real.exp (lam * t) * t * (t⁻¹ ^ 2 + max K_f 0)) * ‖w‖ ^ 2 ≤
      valueFun lam M f (ctrlTrajectory x α t + w) +
        valueFun lam M f (ctrlTrajectory x α t - w) -
        2 * valueFun lam M f (ctrlTrajectory x α t) := by
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  set z : EuclideanSpace ℝ (Fin n) := ctrlTrajectory x α t
  obtain ⟨β_pos, hβ_pos⟩ := exists_isOptimalCtrl hlam hM0 hf (z + w)
  obtain ⟨β_neg, hβ_neg⟩ := exists_isOptimalCtrl hlam hM0 hf (z - w)
  set v : EuclideanSpace ℝ (Fin n) := t⁻¹ • w
  let α₁_pos : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ α s + v
  let α₁_neg : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ α s - v
  let α_pos : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ if s < t then α₁_pos s else β_pos (s - t)
  let α_neg : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ if s < t then α₁_neg s else β_neg (s - t)
  have hα_u : IsUnboundedCtrl lam α := hopt.admissible.isUnboundedCtrl hlam
  have hα₁_pos_u : IsUnboundedCtrl lam α₁_pos := hα_u.add_const hlam v
  have hα₁_neg_u : IsUnboundedCtrl lam α₁_neg := hα_u.sub_const hlam v
  have hβ_pos_u : IsUnboundedCtrl lam β_pos := hβ_pos.admissible.isUnboundedCtrl hlam
  have hβ_neg_u : IsUnboundedCtrl lam β_neg := hβ_neg.admissible.isUnboundedCtrl hlam
  have hα_pos_u : IsUnboundedCtrl lam α_pos := hα₁_pos_u.piecewise hβ_pos_u ht.le
  have hα_neg_u : IsUnboundedCtrl lam α_neg := hα₁_neg_u.piecewise hβ_neg_u ht.le
  have htraj_pos : ∀ s ≥ 0, ctrlTrajectory x α₁_pos s = ctrlTrajectory x α s + (s * t⁻¹) • w := by
    intro s hs
    simp only [ctrlTrajectory_apply, α₁_pos]
    rw [intervalIntegral.integral_add (hopt.admissible.intervalIntegrable le_rfl hs)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_smul, add_assoc]
  have htraj_neg : ∀ s ≥ 0, ctrlTrajectory x α₁_neg s = ctrlTrajectory x α s - (s * t⁻¹) • w := by
    intro s hs
    simp only [ctrlTrajectory_apply, α₁_neg]
    rw [intervalIntegral.integral_sub (hopt.admissible.intervalIntegrable le_rfl hs)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_smul]
    abel
  have htraj_pos_t : ctrlTrajectory x α₁_pos t = z + w := by
    rw [htraj_pos t ht.le, mul_inv_cancel₀ ht.ne', one_smul]
  have htraj_neg_t : ctrlTrajectory x α₁_neg t = z - w := by
    rw [htraj_neg t ht.le, mul_inv_cancel₀ ht.ne', one_smul]
  have hpw_pos := hα₁_pos_u.costFunctional_piecewise hlam ht.le hf x hβ_pos_u (T := t)
  have hpw_neg := hα₁_neg_u.costFunctional_piecewise hlam ht.le hf x hβ_neg_u (T := t)
  rw [htraj_pos_t, hβ_pos.cost_eq] at hpw_pos
  rw [htraj_neg_t, hβ_neg.cost_eq] at hpw_neg
  have hsplit_opt := costFunctional_split hlam ht.le hf x hopt.admissible
  rw [(hopt.shift hlam hf ht.le).cost_eq] at hsplit_opt
  have hval_le_pos : valueFun lam M f x ≤ costFunctional lam f x α_pos := by
    rw [valueFun_eq_unboundedValueFun hlam hf hM x]
    exact unboundedValueFun_le_costFunctional hlam hf hα_pos_u
  have hval_le_neg : valueFun lam M f x ≤ costFunctional lam f x α_neg := by
    rw [valueFun_eq_unboundedValueFun hlam hf hM x]
    exact unboundedValueFun_le_costFunctional hlam hf hα_neg_u
  have h2val : 2 * costFunctional lam f x α ≤
      costFunctional lam f x α_pos + costFunctional lam f x α_neg := by
    linarith [hopt.cost_eq]
  have hI_pos : IntervalIntegrable (fun s ↦
      ((1 / 2 : ℝ) * ‖α₁_pos s‖ ^ 2 + f (ctrlTrajectory x α₁_pos s)) * Real.exp (-lam * s))
      volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2
      ((hα₁_pos_u.costFunctional_integrableOn hlam hf x).mono_set Ioc_subset_Ioi_self)
  have hI_neg : IntervalIntegrable (fun s ↦
      ((1 / 2 : ℝ) * ‖α₁_neg s‖ ^ 2 + f (ctrlTrajectory x α₁_neg s)) * Real.exp (-lam * s))
      volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2
      ((hα₁_neg_u.costFunctional_integrableOn hlam hf x).mono_set Ioc_subset_Ioi_self)
  have hI_zero : IntervalIntegrable (fun s ↦
      ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2
      ((hα_u.costFunctional_integrableOn hlam hf x).mono_set Ioc_subset_Ioi_self)
  have hint_comb : (∫ s in (0 : ℝ)..t,
        ((1 / 2 : ℝ) * ‖α₁_pos s‖ ^ 2 + f (ctrlTrajectory x α₁_pos s)) * Real.exp (-lam * s)) +
      (∫ s in (0 : ℝ)..t,
        ((1 / 2 : ℝ) * ‖α₁_neg s‖ ^ 2 + f (ctrlTrajectory x α₁_neg s)) * Real.exp (-lam * s)) -
      2 * (∫ s in (0 : ℝ)..t,
        ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)) ≤
      t * (t⁻¹ ^ 2 + max K_f 0) * ‖w‖ ^ 2 := by
    rw [← intervalIntegral.integral_add hI_pos hI_neg, ← intervalIntegral.integral_const_mul 2,
      ← intervalIntegral.integral_sub (hI_pos.add hI_neg) (hI_zero.const_mul 2)]
    have hconst : ∫ _s in (0 : ℝ)..t, (t⁻¹ ^ 2 + max K_f 0) * ‖w‖ ^ 2 =
        t * (t⁻¹ ^ 2 + max K_f 0) * ‖w‖ ^ 2 := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on ht.le ((hI_pos.add hI_neg).sub (hI_zero.const_mul 2))
      intervalIntegrable_const fun s hs ↦ ?_
    have hs0 : 0 ≤ s := hs.1
    have hst : s ≤ t := hs.2
    have hkin : (1 / 2 : ℝ) * ‖α₁_pos s‖ ^ 2 + (1 / 2 : ℝ) * ‖α₁_neg s‖ ^ 2 -
        2 * ((1 / 2 : ℝ) * ‖α s‖ ^ 2) = t⁻¹ ^ 2 * ‖w‖ ^ 2 := by
      have hp := norm_add_sq_real (α s) v
      have hm := norm_sub_sq_real (α s) v
      have hv_norm : ‖v‖ ^ 2 = t⁻¹ ^ 2 * ‖w‖ ^ 2 := by
        dsimp only [v]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), mul_pow]
      dsimp only [α₁_pos, α₁_neg]
      linarith
    have hpot : f (ctrlTrajectory x α₁_pos s) + f (ctrlTrajectory x α₁_neg s) -
        2 * f (ctrlTrajectory x α s) ≤ max K_f 0 * ‖w‖ ^ 2 := by
      rw [htraj_pos s hs0, htraj_neg s hs0]
      have hsc := isSemiConcaveOn_univ_midpoint_le hf_sc (ctrlTrajectory x α s) ((s * t⁻¹) • w)
      have hratio_nn : 0 ≤ s * t⁻¹ := mul_nonneg hs0 (inv_nonneg.2 ht.le)
      have hratio_le : s * t⁻¹ ≤ 1 := by rwa [← div_eq_mul_inv, div_le_one ht]
      have hsq_le : (s * t⁻¹) ^ 2 ≤ 1 := by nlinarith
      have hsmul_norm : ‖(s * t⁻¹) • w‖ ^ 2 = (s * t⁻¹) ^ 2 * ‖w‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hratio_nn, mul_pow]
      rw [hsmul_norm] at hsc
      have hK_le : K_f * ((s * t⁻¹) ^ 2 * ‖w‖ ^ 2) ≤ max K_f 0 * ‖w‖ ^ 2 := by
        calc K_f * ((s * t⁻¹) ^ 2 * ‖w‖ ^ 2)
            ≤ max K_f 0 * ((s * t⁻¹) ^ 2 * ‖w‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (le_max_left K_f 0) (by positivity)
          _ = (max K_f 0 * (s * t⁻¹) ^ 2) * ‖w‖ ^ 2 := by ring
          _ ≤ (max K_f 0 * 1) * ‖w‖ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsq_le (le_max_right K_f 0)) (sq_nonneg _)
          _ = max K_f 0 * ‖w‖ ^ 2 := by ring
      exact hsc.trans hK_le
    have hsum_le : (((1 / 2 : ℝ) * ‖α₁_pos s‖ ^ 2 + f (ctrlTrajectory x α₁_pos s)) +
        ((1 / 2 : ℝ) * ‖α₁_neg s‖ ^ 2 + f (ctrlTrajectory x α₁_neg s)) -
        2 * ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s))) ≤
        (t⁻¹ ^ 2 + max K_f 0) * ‖w‖ ^ 2 := by
      linarith
    have hexp_le : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hfact : ((1 / 2 : ℝ) * ‖α₁_pos s‖ ^ 2 + f (ctrlTrajectory x α₁_pos s)) *
          Real.exp (-lam * s) +
          ((1 / 2 : ℝ) * ‖α₁_neg s‖ ^ 2 + f (ctrlTrajectory x α₁_neg s)) * Real.exp (-lam * s) -
          2 * (((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)) =
        (((1 / 2 : ℝ) * ‖α₁_pos s‖ ^ 2 + f (ctrlTrajectory x α₁_pos s)) +
          ((1 / 2 : ℝ) * ‖α₁_neg s‖ ^ 2 + f (ctrlTrajectory x α₁_neg s)) -
          2 * ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s))) * Real.exp (-lam * s) := by
      ring
    rw [hfact]
    have h1 := mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos (-lam * s)).le
    have h2 : (t⁻¹ ^ 2 + max K_f 0) * ‖w‖ ^ 2 * Real.exp (-lam * s) ≤
        (t⁻¹ ^ 2 + max K_f 0) * ‖w‖ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hexp_le
        (mul_nonneg (add_nonneg (sq_nonneg _) (le_max_right K_f 0)) (sq_nonneg _))
    linarith
  have hexp_ineq : -(t * (t⁻¹ ^ 2 + max K_f 0) * ‖w‖ ^ 2) ≤
      Real.exp (-lam * t) *
        (valueFun lam M f (z + w) + valueFun lam M f (z - w) - 2 * valueFun lam M f z) := by
    change costFunctional lam f x α_pos = _ at hpw_pos
    change costFunctional lam f x α_neg = _ at hpw_neg
    linarith
  have hmul := mul_le_mul_of_nonneg_left hexp_ineq (Real.exp_pos (lam * t)).le
  have hexp_cancel : Real.exp (lam * t) * (Real.exp (-lam * t) *
        (valueFun lam M f (z + w) + valueFun lam M f (z - w) - 2 * valueFun lam M f z)) =
      valueFun lam M f (z + w) + valueFun lam M f (z - w) - 2 * valueFun lam M f z := by
    rw [← mul_assoc, ← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero, one_mul]
  rw [hexp_cancel] at hmul
  linarith

/-- Along any optimal control-trajectory pair starting at `x`, `valueFun lam M f` is
differentiable at `ctrlTrajectory x α t` for every `t > 0` whenever `f` is semiconcave on `univ`
and `√(2 * (fHigh - fLow)) ≤ M`. -/
theorem differentiableAt_valueFun_of_isOptimalCtrl_pos {lam M fLow fHigh K_f t : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M) (hf_sc : TauCeti.IsSemiConcaveOn K_f univ f)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalCtrl lam M f x α) (ht : 0 < t) :
    DifferentiableAt ℝ (valueFun lam M f) (ctrlTrajectory x α t) := by
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  set z : EuclideanSpace ℝ (Fin n) := ctrlTrajectory x α t
  set C_l : ℝ := Real.exp (lam * t) * t * (t⁻¹ ^ 2 + max K_f 0)
  have hCl_nn : 0 ≤ C_l := mul_nonneg (mul_nonneg (Real.exp_pos _).le ht.le)
    (add_nonneg (sq_nonneg _) (le_max_right _ _))
  obtain ⟨p, hp⟩ :=
    (TauCeti.isSemiConcaveOn_iff.1 (isSemiConcaveOn_valueFun hlam hM0 hf hf_sc)) z (mem_univ z)
  set C : ℝ := |(K_f / lam) / 2| + C_l
  have hC_nn : 0 ≤ C := add_nonneg (abs_nonneg _) hCl_nn
  have hquad_bound : ∀ y : EuclideanSpace ℝ (Fin n),
      |valueFun lam M f y - valueFun lam M f z - ⟪p, y - z⟫_ℝ| ≤ C * ‖y - z‖ ^ 2 := by
    intro y
    set w : EuclideanSpace ℝ (Fin n) := y - z
    have hupp := hp y (mem_univ y)
    have hopp := hp (z - w) (mem_univ (z - w))
    rw [show z - w - z = -w by abel, inner_neg_right, norm_neg] at hopp
    have hlow := valueFun_midpoint_lower_along_opt hlam hf hM hf_sc hopt ht w
    have hzw : z + w = y := by dsimp only [w]; abel
    rw [hzw] at hlow
    have hle_abs : (K_f / lam) / 2 ≤ |(K_f / lam) / 2| := le_abs_self _
    have hupp' : valueFun lam M f y - valueFun lam M f z - ⟪p, y - z⟫_ℝ ≤ C * ‖w‖ ^ 2 := by
      have h1 : valueFun lam M f y - valueFun lam M f z - ⟪p, y - z⟫_ℝ ≤
          ((K_f / lam) / 2) * ‖w‖ ^ 2 := by linarith
      have h2 : ((K_f / lam) / 2) * ‖w‖ ^ 2 ≤ C * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      exact h1.trans h2
    have hlow' : -(C * ‖w‖ ^ 2) ≤ valueFun lam M f y - valueFun lam M f z - ⟪p, y - z⟫_ℝ := by
      have h1 : -(((K_f / lam) / 2 + C_l) * ‖w‖ ^ 2) ≤
          valueFun lam M f y - valueFun lam M f z - ⟪p, y - z⟫_ℝ := by linarith
      have h2 : -(C * ‖w‖ ^ 2) ≤ -(((K_f / lam) / 2 + C_l) * ‖w‖ ^ 2) := by
        nlinarith [sq_nonneg ‖w‖]
      exact h2.trans h1
    exact abs_le.2 ⟨hlow', hupp'⟩
  have hgrad : HasGradientAt (valueFun lam M f) p z := by
    rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    refine Metric.eventually_nhds_iff.2 ⟨ε / (C + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
    have hy_norm : ‖y - z‖ ≤ ε / (C + 1) := by
      rw [← dist_eq_norm]; exact (mem_ball.1 hy).le
    have hC_mul : C * ‖y - z‖ ≤ ε := by
      calc C * ‖y - z‖ ≤ (C + 1) * (ε / (C + 1)) :=
            mul_le_mul (by linarith) hy_norm (norm_nonneg _) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by linarith)
    have hbd : |valueFun lam M f y - valueFun lam M f z - ⟪p, y - z⟫_ℝ| ≤ ε * ‖y - z‖ :=
      (hquad_bound y).trans (by
        calc C * ‖y - z‖ ^ 2 = (C * ‖y - z‖) * ‖y - z‖ := by ring
          _ ≤ ε * ‖y - z‖ := mul_le_mul_of_nonneg_right hC_mul (norm_nonneg _))
    simpa only [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] using hbd
  exact hgrad.differentiableAt

/-- Along any optimal control-trajectory pair starting at `x`, `shiftedValueFun lam M f` is
differentiable at `ctrlTrajectory x α t` for every `t > 0` whenever `f` is semiconcave on `univ`
and `√(2 * (fHigh - fLow)) ≤ M`. -/
theorem differentiableAt_shiftedValueFun_of_isOptimalCtrl_pos {lam M fLow fHigh K_f t : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M) (hf_sc : TauCeti.IsSemiConcaveOn K_f univ f)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalCtrl lam M f x α) (ht : 0 < t) :
    DifferentiableAt ℝ (shiftedValueFun lam M f) (ctrlTrajectory x α t) := by
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  have hEq : shiftedValueFun lam M f = fun z ↦ valueFun lam M f z - globalMinVal f / lam :=
    funext fun z ↦ shiftedValueFun_eq_valueFun_sub hlam hM0 hf z
  rw [hEq]
  exact (differentiableAt_valueFun_of_isOptimalCtrl_pos hlam hf hM hf_sc hopt ht).sub_const _

/-- Under semiconcavity of `f` and `√(2 * (fHigh - fLow)) ≤ M`, the squared gradient
`‖gradient (valueFun lam M f) (ctrlTrajectory x α t)‖ ^ 2` decays exponentially for ALL
`t ≥ τ` along every optimal trajectory. -/
theorem forall_sq_gradient_valueFun_le_of_isSemiConcave
    {M fLow fHigh r c₁ c₂ K_f : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ)
    (hcomp : IsCompact (globalMinimizers f)) (hQG : HasQuadGrowth f r c₁ c₂)
    (hM_pos : 0 < M) (hM : √(2 * (fHigh - fLow)) ≤ M)
    (hf_sc : TauCeti.IsSemiConcaveOn K_f univ f) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ lam₀ > 0,
      (∀ {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
        lam ≤ √c₁ / 4 ∧ lam < c₁ / (2 * riccatiCoeff lam c₂)) ∧
      ∀ {lam : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)},
        0 < lam → lam ≤ lam₀ → IsOptimalCtrl lam M f x α →
        ∃ τ > 0,
          (∀ t ≥ τ, Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤
            min (r / 4) (M / (2 * √c₂))) ∧
          let C₁ := riccatiCoeff lam c₁
          let C₂ := riccatiCoeff lam c₂
          let δ := c₁ / (2 * C₂) - lam
          0 < δ ∧
          (∀ t ≥ τ,
            Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
              (C₂ / C₁) * Real.exp (-δ * (t - τ)) *
                Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2) ∧
          (∀ t ≥ τ,
            f (ctrlTrajectory x α t) - globalMinVal f ≤
              (c₂ * (C₂ / C₁) / c₁) * Real.exp (-δ * (t - τ)) *
                (f (ctrlTrajectory x α τ) - globalMinVal f)) ∧
          (∀ t ≥ τ,
            ‖gradient (valueFun lam M f) (ctrlTrajectory x α t)‖ ^ 2 ≤
              c₂ * (C₂ / C₁) * Real.exp (-δ * (t - τ)) *
                Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2) := by
  obtain ⟨hr_pos, hc₁_pos, hc₁_le_c₂, hQG_bd⟩ := hasQuadGrowth_iff.1 hQG
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le_c₂
  obtain ⟨lam₀, hlam₀, hlam_props, hcore⟩ :=
    corollary_conv_of_traj_with_tube hf hmin hgap hcomp hQG hM_pos x
  refine ⟨lam₀, hlam₀, @hlam_props, fun {lam α} hlam hlam_le hopt ↦ ?_⟩
  obtain ⟨τ, hτ_pos, htube, hδ, hd_bd, hf_bd, _⟩ := hcore hlam hlam_le hopt
  refine ⟨τ, hτ_pos, htube, hδ, hd_bd, hf_bd, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := hτ_pos.trans_le ht
  have hdiff := differentiableAt_valueFun_of_isOptimalCtrl_pos hlam hf hM hf_sc hopt ht_pos
  have hhjb := lam_mul_valueFun_add_half_sq_gradient_eq hlam hf hM hdiff
  have hu_nn := shiftedValueFun_nonneg hlam hM_pos.le hf (ctrlTrajectory x α t)
  rw [shiftedValueFun_eq_valueFun_sub hlam hM_pos.le hf] at hu_nn
  have hlam_nn : 0 ≤ lam * valueFun lam M f (ctrlTrajectory x α t) - globalMinVal f := by
    have hmul := mul_le_mul_of_nonneg_left hu_nn hlam.le
    rw [mul_zero, mul_sub, mul_div_cancel₀ _ hlam.ne'] at hmul
    exact hmul
  have ht_r : Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤ r :=
    (htube t ht).trans ((min_le_left _ _).trans (by linarith))
  have hf_le := (hQG_bd _ ht_r).2
  have hsq_d : ‖gradient (valueFun lam M f) (ctrlTrajectory x α t)‖ ^ 2 ≤
      c₂ * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 := by
    linarith
  exact (hsq_d.trans (mul_le_mul_of_nonneg_left (hd_bd t ht) hc₂_pos.le)).trans_eq (by ring)

/-- Given an optimal control `α` when `f` is semiconcave on `univ` and
`√(2 * (fHigh - fLow)) ≤ M`, there exists an optimal feedback control `α'` with the identical
trajectory on `[0, ∞)` satisfying `α' t = -gradient (valueFun lam M f) (ctrlTrajectory x α' t)`
for all `t ≥ 0` (and in particular for all `t > 0`, where `valueFun lam M f` is differentiable
along the trajectory). -/
theorem exists_feedback_isOptimalCtrl_same_traj {lam M fLow fHigh K_f : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M) (hf_sc : TauCeti.IsSemiConcaveOn K_f univ f)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalCtrl lam M f x α) :
    ∃ α' : ℝ → EuclideanSpace ℝ (Fin n),
      IsOptimalCtrl lam M f x α' ∧
      (∀ t ≥ 0, ctrlTrajectory x α' t = ctrlTrajectory x α t) ∧
      (∀ t ≥ 0, α' t = -gradient (valueFun lam M f) (ctrlTrajectory x α' t)) ∧
      (∀ t > 0, DifferentiableAt ℝ (valueFun lam M f) (ctrlTrajectory x α' t)) := by
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ ctrlTrajectory x α (max t 0)
  let α' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ -gradient (valueFun lam M f) (y t)
  have hy_cont : Continuous y :=
    (ctrlTrajectory_continuousOn x hopt.admissible).comp_continuous
      (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  have hgrad_meas : Measurable (gradient (valueFun lam M f)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
      (measurable_fderiv ℝ (valueFun lam M f))
  have hα'_meas : Measurable α' := (hgrad_meas.comp hy_cont.measurable).neg
  have hα'_adm : IsAdmissibleCtrl M α' := isAdmissibleCtrl_iff.2 ⟨hα'_meas, fun t _ ↦ by
    dsimp only [α']; rw [norm_neg]
    exact (norm_gradient_valueFun_le hlam hf hM).trans hM⟩
  have hae_eq : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), α' t = α t := by
    have hne0 : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), t ≠ (0 : ℝ) :=
      ae_restrict_of_ae (volume.ae_ne 0)
    filter_upwards [ae_eq_neg_gradient_valueFun_of_isOptimalCtrl hlam hf hM hopt,
      ae_restrict_mem measurableSet_Ici, hne0] with t hgt ht0 hne
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 hne.symm
    have hdiff := differentiableAt_valueFun_of_isOptimalCtrl_pos hlam hf hM hf_sc hopt ht_pos
    dsimp only [α', y]
    rw [max_eq_left ht0, (hgt hdiff).symm]
  have htraj_eq : ∀ t ≥ 0, ctrlTrajectory x α' t = ctrlTrajectory x α t := fun t ht ↦ by
    simp only [ctrlTrajectory_apply]
    congr 1
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    refine integral_congr_ae (ae_mono (Measure.restrict_mono ?_ le_rfl) hae_eq)
    exact fun _ hs ↦ hs.1.le
  have hopt' : IsOptimalCtrl lam M f x α' := by
    rw [isOptimalCtrl_iff]
    refine ⟨hα'_adm, ?_⟩
    have hae_Ioi : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), α' s = α s :=
      ae_mono (Measure.restrict_mono Ioi_subset_Ici_self le_rfl) hae_eq
    have hcost_eq : costFunctional lam f x α' = costFunctional lam f x α := by
      simp only [costFunctional_apply]
      refine integral_congr_ae ?_
      filter_upwards [hae_Ioi, ae_restrict_mem measurableSet_Ioi] with s hs hs0
      rw [hs, htraj_eq s hs0.out.le]
    rw [hcost_eq, hopt.cost_eq]
  refine ⟨α', hopt', htraj_eq, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only [α', y]
    rw [max_eq_left ht, htraj_eq t ht]
  · rw [htraj_eq t ht.le]
    exact differentiableAt_valueFun_of_isOptimalCtrl_pos hlam hf hM hf_sc hopt ht

/-- For any feedback optimal control `α` satisfying
`∀ t > 0, α t = -gradient (valueFun lam M f) (ctrlTrajectory x α t)` when `f` is semiconcave on
`univ` and `√(2 * (fHigh - fLow)) ≤ M`, the squared control norm `‖α t‖ ^ 2` decays
exponentially for ALL `t ≥ τ`. -/
theorem forall_sq_ctrl_le_of_isSemiConcave_of_feedback
    {M fLow fHigh r c₁ c₂ K_f : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ)
    (hcomp : IsCompact (globalMinimizers f)) (hQG : HasQuadGrowth f r c₁ c₂)
    (hM_pos : 0 < M) (hM : √(2 * (fHigh - fLow)) ≤ M)
    (hf_sc : TauCeti.IsSemiConcaveOn K_f univ f) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ lam₀ > 0, ∀ {lam : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)},
      0 < lam → lam ≤ lam₀ → IsOptimalCtrl lam M f x α →
      (∀ t > 0, α t = -gradient (valueFun lam M f) (ctrlTrajectory x α t)) →
      ∃ τ > 0,
        let C₁ := riccatiCoeff lam c₁
        let C₂ := riccatiCoeff lam c₂
        let δ := c₁ / (2 * C₂) - lam
        0 < δ ∧
        (∀ t ≥ τ,
          ‖α t‖ ^ 2 ≤
            c₂ * (C₂ / C₁) * Real.exp (-δ * (t - τ)) *
              Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2) := by
  obtain ⟨lam₀, hlam₀, _, hcore⟩ :=
    forall_sq_gradient_valueFun_le_of_isSemiConcave hf hmin hgap hcomp hQG hM_pos hM hf_sc x
  refine ⟨lam₀, hlam₀, fun {lam α} hlam hlam_le hopt hfb ↦ ?_⟩
  obtain ⟨τ, hτ_pos, _, hδ, _, _, hgrad_bd⟩ := hcore hlam hlam_le hopt
  refine ⟨τ, hτ_pos, hδ, fun t ht ↦ ?_⟩
  rw [hfb t (hτ_pos.trans_le ht), norm_neg]
  exact hgrad_bd t ht

end DifferentiabilityAlongOptimal

/-! ### 3. Turnpike Exponential Convergence -/

section Turnpike

private lemma norm_add_dist_le_of_sq_bounds {a b c₂ q E D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc₂ : 0 ≤ c₂) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (ha_sq : a ^ 2 ≤ q * Real.exp E * D ^ 2)
    (hb_sq : b ^ 2 ≤ c₂ * q * Real.exp E * D ^ 2) :
    b + a ≤ (1 + √c₂) * √q * Real.exp (E / 2) * D := by
  have hexp_sqrt : √(Real.exp E) = Real.exp (E / 2) := by
    conv_lhs =>
      rw [show E = E / 2 + E / 2 by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  have hrad_eq : √(q * Real.exp E * D ^ 2) = √q * Real.exp (E / 2) * D := by
    rw [Real.sqrt_mul (mul_nonneg hq (Real.exp_pos _).le), Real.sqrt_mul hq, hexp_sqrt,
      Real.sqrt_sq hD]
  have ha_le : a ≤ √q * Real.exp (E / 2) * D := by
    calc a = √(a ^ 2) := (Real.sqrt_sq ha).symm
      _ ≤ √(q * Real.exp E * D ^ 2) := Real.sqrt_le_sqrt ha_sq
      _ = √q * Real.exp (E / 2) * D := hrad_eq
  have hb_le : b ≤ √c₂ * (√q * Real.exp (E / 2) * D) := by
    calc b = √(b ^ 2) := (Real.sqrt_sq hb).symm
      _ ≤ √(c₂ * (q * Real.exp E * D ^ 2)) := Real.sqrt_le_sqrt (hb_sq.trans_eq (by ring))
      _ = √c₂ * √(q * Real.exp E * D ^ 2) := Real.sqrt_mul hc₂ _
      _ = √c₂ * (√q * Real.exp (E / 2) * D) := by rw [hrad_eq]
  linarith

/-- Squared turnpike convergence for any optimal control-trajectory pair (`a.e. t ≥ τ`). -/
theorem turnpike_sq_of_isOptimalCtrl
    {M fLow fHigh r c₁ c₂ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ)
    (hcomp : IsCompact (globalMinimizers f)) (hQG : HasQuadGrowth f r c₁ c₂)
    (hM : 0 < M) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ lam₀ > 0, ∀ {lam : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)},
      0 < lam → lam ≤ lam₀ → IsOptimalCtrl lam M f x α →
      ∃ τ > 0,
        let C₁ := riccatiCoeff lam c₁
        let C₂ := riccatiCoeff lam c₂
        let δ := c₁ / (2 * C₂) - lam
        0 < δ ∧
        ∀ᵐ t ∂volume.restrict (Ici τ),
          ‖α t‖ ^ 2 + Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
            (1 + c₂) * (C₂ / C₁) * Real.exp (-δ * (t - τ)) *
              Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2 := by
  obtain ⟨lam₀, hlam₀, hcore⟩ := corollary_conv_of_traj hf hmin hgap hcomp hQG hM x
  refine ⟨lam₀, hlam₀, fun hlam hlam_le hopt ↦ ?_⟩
  obtain ⟨τ, hτ_pos, hδ, hd_bd, _, hvel_bd⟩ := hcore hlam hlam_le hopt
  refine ⟨τ, hτ_pos, hδ, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici, hvel_bd] with t ht hvel
  linarith [hd_bd t ht]

/-- Norm turnpike convergence for any optimal control-trajectory pair (`a.e. t ≥ τ`). -/
theorem turnpike_norm_of_isOptimalCtrl
    {M fLow fHigh r c₁ c₂ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ)
    (hcomp : IsCompact (globalMinimizers f)) (hQG : HasQuadGrowth f r c₁ c₂)
    (hM : 0 < M) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ lam₀ > 0, ∀ {lam : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)},
      0 < lam → lam ≤ lam₀ → IsOptimalCtrl lam M f x α →
      ∃ τ > 0,
        let C₁ := riccatiCoeff lam c₁
        let C₂ := riccatiCoeff lam c₂
        let δ := c₁ / (2 * C₂) - lam
        0 < δ ∧
        ∀ᵐ t ∂volume.restrict (Ici τ),
          ‖α t‖ + Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤
            (1 + √c₂) * √(C₂ / C₁) * Real.exp (-(δ / 2) * (t - τ)) *
              Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) := by
  obtain ⟨_, hc₁_pos, hc₁_le_c₂, _⟩ := hasQuadGrowth_iff.1 hQG
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le_c₂
  obtain ⟨lam₀, hlam₀, hcore⟩ := corollary_conv_of_traj hf hmin hgap hcomp hQG hM x
  refine ⟨lam₀, hlam₀, fun {lam α} hlam hlam_le hopt ↦ ?_⟩
  obtain ⟨τ, hτ_pos, hδ, hd_bd, _, hvel_bd⟩ := hcore hlam hlam_le hopt
  refine ⟨τ, hτ_pos, hδ, ?_⟩
  have hq_nn : 0 ≤ riccatiCoeff lam c₂ / riccatiCoeff lam c₁ :=
    div_nonneg (riccatiCoeff_pos hc₂_pos).le (riccatiCoeff_pos hc₁_pos).le
  filter_upwards [ae_restrict_mem measurableSet_Ici, hvel_bd] with t ht hvel
  have hbd := norm_add_dist_le_of_sq_bounds Metric.infDist_nonneg (norm_nonneg (α t))
    hc₂_pos.le hq_nn Metric.infDist_nonneg (hd_bd t ht) hvel
  simpa only [show (-(c₁ / (2 * riccatiCoeff lam c₂) - lam) * (t - τ)) / 2 =
    -((c₁ / (2 * riccatiCoeff lam c₂) - lam) / 2) * (t - τ) by ring] using hbd

/-- Unconditional squared turnpike convergence for the value-function gradient and trajectory
distance for ALL `t ≥ τ` when `f` is semiconcave on `univ` and `√(2 * (fHigh - fLow)) ≤ M`. -/
theorem turnpike_sq_gradient_of_isSemiConcave_forall
    {M fLow fHigh r c₁ c₂ K_f : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ)
    (hcomp : IsCompact (globalMinimizers f)) (hQG : HasQuadGrowth f r c₁ c₂)
    (hM_pos : 0 < M) (hM : √(2 * (fHigh - fLow)) ≤ M)
    (hf_sc : TauCeti.IsSemiConcaveOn K_f univ f) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ lam₀ > 0, ∀ {lam : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)},
      0 < lam → lam ≤ lam₀ → IsOptimalCtrl lam M f x α →
      ∃ τ > 0,
        let C₁ := riccatiCoeff lam c₁
        let C₂ := riccatiCoeff lam c₂
        let δ := c₁ / (2 * C₂) - lam
        0 < δ ∧
        ∀ t ≥ τ,
          ‖gradient (valueFun lam M f) (ctrlTrajectory x α t)‖ ^ 2 +
              Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
            (1 + c₂) * (C₂ / C₁) * Real.exp (-δ * (t - τ)) *
              Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2 := by
  obtain ⟨lam₀, hlam₀, _, hcore⟩ :=
    forall_sq_gradient_valueFun_le_of_isSemiConcave hf hmin hgap hcomp hQG hM_pos hM hf_sc x
  refine ⟨lam₀, hlam₀, fun hlam hlam_le hopt ↦ ?_⟩
  obtain ⟨τ, hτ_pos, _, hδ, hd_bd, _, hgrad_bd⟩ := hcore hlam hlam_le hopt
  exact ⟨τ, hτ_pos, hδ, fun t ht ↦ by linarith [hd_bd t ht, hgrad_bd t ht]⟩

/-- Unconditional norm turnpike convergence for the value-function gradient and trajectory
distance for ALL `t ≥ τ` when `f` is semiconcave on `univ` and `√(2 * (fHigh - fLow)) ≤ M`. -/
theorem turnpike_norm_gradient_of_isSemiConcave_forall
    {M fLow fHigh r c₁ c₂ K_f : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ)
    (hcomp : IsCompact (globalMinimizers f)) (hQG : HasQuadGrowth f r c₁ c₂)
    (hM_pos : 0 < M) (hM : √(2 * (fHigh - fLow)) ≤ M)
    (hf_sc : TauCeti.IsSemiConcaveOn K_f univ f) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ lam₀ > 0, ∀ {lam : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)},
      0 < lam → lam ≤ lam₀ → IsOptimalCtrl lam M f x α →
      ∃ τ > 0,
        let C₁ := riccatiCoeff lam c₁
        let C₂ := riccatiCoeff lam c₂
        let δ := c₁ / (2 * C₂) - lam
        0 < δ ∧
        ∀ t ≥ τ,
          ‖gradient (valueFun lam M f) (ctrlTrajectory x α t)‖ +
              Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤
            (1 + √c₂) * √(C₂ / C₁) * Real.exp (-(δ / 2) * (t - τ)) *
              Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) := by
  obtain ⟨_, hc₁_pos, hc₁_le_c₂, _⟩ := hasQuadGrowth_iff.1 hQG
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le_c₂
  obtain ⟨lam₀, hlam₀, _, hcore⟩ :=
    forall_sq_gradient_valueFun_le_of_isSemiConcave hf hmin hgap hcomp hQG hM_pos hM hf_sc x
  refine ⟨lam₀, hlam₀, fun {lam α} hlam hlam_le hopt ↦ ?_⟩
  obtain ⟨τ, hτ_pos, _, hδ, hd_bd, _, hgrad_bd⟩ := hcore hlam hlam_le hopt
  refine ⟨τ, hτ_pos, hδ, fun t ht ↦ ?_⟩
  have hq_nn : 0 ≤ riccatiCoeff lam c₂ / riccatiCoeff lam c₁ :=
    div_nonneg (riccatiCoeff_pos hc₂_pos).le (riccatiCoeff_pos hc₁_pos).le
  have hbd := norm_add_dist_le_of_sq_bounds Metric.infDist_nonneg (norm_nonneg _)
    hc₂_pos.le hq_nn Metric.infDist_nonneg (hd_bd t ht) (hgrad_bd t ht)
  simpa only [show (-(c₁ / (2 * riccatiCoeff lam c₂) - lam) * (t - τ)) / 2 =
    -((c₁ / (2 * riccatiCoeff lam c₂) - lam) / 2) * (t - τ) by ring] using hbd

/-- Squared turnpike convergence for ALL `t ≥ τ` along any feedback optimal control satisfying
`∀ t > 0, α t = -gradient (valueFun lam M f) (ctrlTrajectory x α t)` when `f` is semiconcave on
`univ` and `√(2 * (fHigh - fLow)) ≤ M`. -/
theorem turnpike_sq_of_isSemiConcave_forall
    {M fLow fHigh r c₁ c₂ K_f : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ)
    (hcomp : IsCompact (globalMinimizers f)) (hQG : HasQuadGrowth f r c₁ c₂)
    (hM_pos : 0 < M) (hM : √(2 * (fHigh - fLow)) ≤ M)
    (hf_sc : TauCeti.IsSemiConcaveOn K_f univ f) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ lam₀ > 0, ∀ {lam : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)},
      0 < lam → lam ≤ lam₀ → IsOptimalCtrl lam M f x α →
      (∀ t > 0, α t = -gradient (valueFun lam M f) (ctrlTrajectory x α t)) →
      ∃ τ > 0,
        let C₁ := riccatiCoeff lam c₁
        let C₂ := riccatiCoeff lam c₂
        let δ := c₁ / (2 * C₂) - lam
        0 < δ ∧
        ∀ t ≥ τ,
          ‖α t‖ ^ 2 + Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
            (1 + c₂) * (C₂ / C₁) * Real.exp (-δ * (t - τ)) *
              Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) ^ 2 := by
  obtain ⟨lam₀, hlam₀, hcore⟩ :=
    turnpike_sq_gradient_of_isSemiConcave_forall hf hmin hgap hcomp hQG hM_pos hM hf_sc x
  refine ⟨lam₀, hlam₀, fun hlam hlam_le hopt hfb ↦ ?_⟩
  obtain ⟨τ, hτ_pos, hδ, hgrad⟩ := hcore hlam hlam_le hopt
  refine ⟨τ, hτ_pos, hδ, fun t ht ↦ ?_⟩
  have h1 := hgrad t ht
  rwa [hfb t (hτ_pos.trans_le ht), norm_neg]

/-- Norm turnpike convergence for ALL `t ≥ τ` along any feedback optimal control satisfying
`∀ t > 0, α t = -gradient (valueFun lam M f) (ctrlTrajectory x α t)` when `f` is semiconcave on
`univ` and `√(2 * (fHigh - fLow)) ≤ M`. -/
theorem turnpike_norm_of_isSemiConcave_forall
    {M fLow fHigh r c₁ c₂ K_f : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ)
    (hcomp : IsCompact (globalMinimizers f)) (hQG : HasQuadGrowth f r c₁ c₂)
    (hM_pos : 0 < M) (hM : √(2 * (fHigh - fLow)) ≤ M)
    (hf_sc : TauCeti.IsSemiConcaveOn K_f univ f) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ lam₀ > 0, ∀ {lam : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)},
      0 < lam → lam ≤ lam₀ → IsOptimalCtrl lam M f x α →
      (∀ t > 0, α t = -gradient (valueFun lam M f) (ctrlTrajectory x α t)) →
      ∃ τ > 0,
        let C₁ := riccatiCoeff lam c₁
        let C₂ := riccatiCoeff lam c₂
        let δ := c₁ / (2 * C₂) - lam
        0 < δ ∧
        ∀ t ≥ τ,
          ‖α t‖ + Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤
            (1 + √c₂) * √(C₂ / C₁) * Real.exp (-(δ / 2) * (t - τ)) *
              Metric.infDist (ctrlTrajectory x α τ) (globalMinimizers f) := by
  obtain ⟨lam₀, hlam₀, hcore⟩ :=
    turnpike_norm_gradient_of_isSemiConcave_forall hf hmin hgap hcomp hQG hM_pos hM hf_sc x
  refine ⟨lam₀, hlam₀, fun hlam hlam_le hopt hfb ↦ ?_⟩
  obtain ⟨τ, hτ_pos, hδ, hgrad⟩ := hcore hlam hlam_le hopt
  refine ⟨τ, hτ_pos, hδ, fun t ht ↦ ?_⟩
  have h1 := hgrad t ht
  rwa [hfb t (hτ_pos.trans_le ht), norm_neg]

end Turnpike

end Papers.arxiv_2511_11122
end
