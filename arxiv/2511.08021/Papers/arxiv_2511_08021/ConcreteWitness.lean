module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laurent Mertz, "A control
   variate method based on polynomial approximation of Brownian path", arXiv:2511.08021,
   https://arxiv.org/abs/2511.08021v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08021.ControlVariateOptimization

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi

/-!
# Concrete Non-Vacuity Witness for Control Variate Optimization

This module constructs an explicit infinite-product standard Gaussian probability-space realization
$(\mathbb{R}^{\mathbb{N}}, \bigotimes_{n \in \mathbb{N}} \mathcal{N}(0, 1))$ witnessing joint
satisfiability of all hypotheses of the standard Monte Carlo and control variate estimator, bias,
MSE, and complexity optimization theorems in `ControlVariateOptimization.lean` with strictly
positive target and residual variances.

## Main declarations

- `concrete_gaussian_cv_witness`: joint satisfiability witness instantiating
  `mse_stdMCEstimator_eq`, `estimatorBias_cvEstimator_eq`, `meanSquaredError_cvEstimator_eq`,
  `meanSquaredError_cvEstimator_le`, and `meanSquaredError_cvEstimator_cvOptNat_le`.

## Source correspondence

- Section 3.2, 3.4 (`subsec:MCstandard`, `subsec:optimcv`, `prop:error`): non-vacuity and
  variance/MSE calibration check on an explicit Gaussian realization.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Finset Filter ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2511_08021

private lemma hasLaw_eval_gaussianInfinitePi (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω n) (gaussianReal 0 1)
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) n).hasLaw

private lemma memLp_eval_gaussianInfinitePi (n : ℕ) :
    MemLp (fun ω : ℕ → ℝ ↦ ω n) 2 (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) :=
  (memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) n)

private lemma integral_eval_gaussianInfinitePi (n : ℕ) :
    ∫ ω : ℕ → ℝ, ω n ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) = 0 := by
  have hlaw := hasLaw_eval_gaussianInfinitePi n
  have heq : ∫ ω : ℕ → ℝ, ω n ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) =
      ∫ x, x ∂(gaussianReal 0 1) := by
    change ∫ ω : ℕ → ℝ, id (ω n) ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) =
      ∫ x, id x ∂(gaussianReal 0 1)
    rw [← integral_map hlaw.aemeasurable aestronglyMeasurable_id, hlaw.map_eq]
  simpa [integral_id_gaussianReal] using heq

private lemma variance_eval_gaussianInfinitePi (n : ℕ) :
    variance (fun ω : ℕ → ℝ ↦ ω n) (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) = 1 := by
  have hlaw := hasLaw_eval_gaussianInfinitePi n
  have hid : HasLaw (fun x : ℝ ↦ x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    (MeasurePreserving.id (gaussianReal 0 1)).hasLaw
  have hvar := (hlaw.identDistrib hid).variance_eq
  simpa [variance_id_gaussianReal] using hvar

/-- Concrete non-vacuity witness on an infinite-product standard Gaussian probability space:
for any $\alpha, \beta, \gamma > 0$ with $\beta \le \alpha$ and
$\alpha, \beta > \gamma / (2\gamma + 1)$,
and any cost budget $\mathcal{C} \ge 1$, there exist a probability space $(\Omega, P)$, target $X$,
and coupled approximations $(\check{X}_k, \hat{X}_{k'}, X'_{k'})$ with $F = \mathrm{id}$ satisfying
all hypotheses of `mse_stdMCEstimator_eq`, `estimatorBias_cvEstimator_eq`,
`meanSquaredError_cvEstimator_eq`, `meanSquaredError_cvEstimator_le`, and
`meanSquaredError_cvEstimator_cvOptNat_le`, with strictly positive marginal and residual variances,
exact weak bias `(cvOptHp α γ C) ^ α`, control variate MSE
`≤ 16 * C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1))` under cost `≤ 4 * C`, and
standard MC MSE `(cvOptHp α γ C) ^ (2 * α) + (1 + (cvOptHp α γ C) ^ (2 * β)) / cvOptMpNat α γ C`. -/
theorem concrete_gaussian_cv_witness {α β γ C : ℝ} (hγ : 0 < γ)
    (hα : γ / (2 * γ + 1) < α) (hβ : γ / (2 * γ + 1) < β) (hβα : β ≤ α) (hC : 1 ≤ C) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℝ) (Xcheck Xp Xhat : ℕ → Ω → ℝ),
      0 < variance (Xcheck 0) P ∧
      0 < variance (fun ω ↦ Xp 0 ω - Xhat 0 ω) P ∧
      estimatorBias (fun ω ↦ cvEstimator (cvOptMNat α γ C) (cvOptMpNat α γ C)
          (fun k ↦ Xcheck k ω) (fun k' ↦ Xp k' ω) (fun k' ↦ Xhat k' ω))
        (∫ ω, X ω ∂P) P = (cvOptHp α γ C) ^ α ∧
      meanSquaredError (fun ω ↦ stdMCEstimator (cvOptMpNat α γ C) (fun k' ↦ Xp k' ω))
        (∫ ω, X ω ∂P) P =
        (cvOptHp α γ C) ^ (2 * α) +
          (1 + (cvOptHp α γ C) ^ (2 * β)) / (cvOptMpNat α γ C : ℝ) ∧
      meanSquaredError (fun ω ↦ cvEstimator (cvOptMNat α γ C) (cvOptMpNat α γ C)
          (fun k ↦ Xcheck k ω) (fun k' ↦ Xp k' ω) (fun k' ↦ Xhat k' ω))
        (∫ ω, X ω ∂P) P ≤
        16 * C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) ∧
      cvCost (cvOptH α γ C) (cvOptHp α γ C)
        (cvOptMNat α γ C : ℝ) (cvOptMpNat α γ C : ℝ) ≤ 4 * C := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let h : ℝ := cvOptH α γ C
  let h' : ℝ := cvOptHp α γ C
  let M : ℕ := cvOptMNat α γ C
  let M' : ℕ := cvOptMpNat α γ C
  let X : (ℕ → ℝ) → ℝ := fun ω ↦ ω 1
  let Xcheck : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω (3 * k) + h ^ γ
  let Xhat : ℕ → (ℕ → ℝ) → ℝ := fun k' ω ↦ ω (3 * k' + 1) + h ^ γ
  let Xp : ℕ → (ℕ → ℝ) → ℝ := fun k' ω ↦ ω (3 * k' + 1) + h' ^ α + h' ^ β * ω (3 * k' + 2)
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hH_nn : 0 ≤ h := Real.rpow_nonneg hC0.le _
  have hHp_pos : 0 < h' := Real.rpow_pos_of_pos hC0 _
  have hHp_le_one : h' ≤ 1 := by
    change cvOptHp α γ C ≤ 1
    rw [cvOptHp_apply]
    have hα_pos : 0 < α := lt_trans (div_pos hγ (by linarith)) hα
    exact Real.rpow_le_one_of_one_le_of_nonpos hC
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hindep : iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hFcheck : ∀ k, MemLp (Xcheck k) 2 P := fun k ↦
    (memLp_eval_gaussianInfinitePi (3 * k)).add (memLp_const _)
  have hFhat : ∀ k', MemLp (Xhat k') 2 P := fun k' ↦
    (memLp_eval_gaussianInfinitePi (3 * k' + 1)).add (memLp_const _)
  have hFp : ∀ k', MemLp (Xp k') 2 P := fun k' ↦
    ((memLp_eval_gaussianInfinitePi (3 * k' + 1)).add (memLp_const _)).add
      ((memLp_eval_gaussianInfinitePi (3 * k' + 2)).const_mul _)
  have hFX : Integrable X P := (memLp_eval_gaussianInfinitePi 1).integrable one_le_two
  have hIdent_eval : ∀ i j, IdentDistrib (fun ω : ℕ → ℝ ↦ ω i) (fun ω : ℕ → ℝ ↦ ω j) P P :=
    fun i j ↦ (hasLaw_eval_gaussianInfinitePi i).identDistrib (hasLaw_eval_gaussianInfinitePi j)
  have hIdent_pair : ∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ → j₁ ≠ j₂ →
      IdentDistrib (fun ω : ℕ → ℝ ↦ (ω i₁, ω i₂)) (fun ω : ℕ → ℝ ↦ (ω j₁, ω j₂)) P P := by
    intro i₁ i₂ j₁ j₂ hi hj
    refine ⟨(measurable_pi_apply i₁).prodMk (measurable_pi_apply i₂) |>.aemeasurable,
      (measurable_pi_apply j₁).prodMk (measurable_pi_apply j₂) |>.aemeasurable, ?_⟩
    rw [Measure.infinitePi_map_eval_prod hi, Measure.infinitePi_map_eval_prod hj]
  have hIdent_check : ∀ k, IdentDistrib (Xcheck k) (Xcheck 0) P P := fun k ↦
    (hIdent_eval (3 * k) 0).comp (measurable_add_const (h ^ γ))
  have hIdent_hat : ∀ k', IdentDistrib (Xhat k') (Xhat 0) P P := fun k' ↦
    (hIdent_eval (3 * k' + 1) 1).comp (measurable_add_const (h ^ γ))
  have hIdent_p : ∀ k', IdentDistrib (Xp k') (Xp 0) P P := fun k' ↦
    (hIdent_pair (3 * k' + 1) (3 * k' + 2) 1 2 (by omega) (by omega)).comp
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + h' ^ α + h' ^ β * p.2)
  have hIdent_hat_check : IdentDistrib (Xhat 0) (Xcheck 0) P P :=
    (hIdent_eval 1 0).comp (measurable_add_const (h ^ γ))
  have hdiff_eq : ∀ k', (fun ω ↦ Xp k' ω - Xhat k' ω) =
      fun ω ↦ h' ^ α - h ^ γ + h' ^ β * ω (3 * k' + 2) := fun k' ↦ by
    ext ω; dsimp [Xp, Xhat]; ring
  have hvar_diff : ∀ k', variance (fun ω ↦ Xp k' ω - Xhat k' ω) P =
      variance (fun ω ↦ Xp 0 ω - Xhat 0 ω) P := fun k' ↦ by
    rw [hdiff_eq k', hdiff_eq 0,
      variance_const_add ((measurable_pi_apply _).const_mul _).aestronglyMeasurable,
      variance_const_add ((measurable_pi_apply _).const_mul _).aestronglyMeasurable,
      variance_const_mul, variance_const_mul, variance_eval_gaussianInfinitePi,
      variance_eval_gaussianInfinitePi]
  have hcov_check : ∀ i j, i ≠ j → cov[Xcheck i, Xcheck j; P] = 0 := fun i j hij ↦
    ((hindep.indepFun (by omega : 3 * i ≠ 3 * j)).comp (measurable_add_const (h ^ γ))
      (measurable_add_const (h ^ γ))).covariance_eq_zero (hFcheck i) (hFcheck j)
  have hcov_diff : ∀ i j, i ≠ j →
      cov[fun ω ↦ Xp i ω - Xhat i ω, fun ω ↦ Xp j ω - Xhat j ω; P] = 0 := by
    intro i j hij; rw [hdiff_eq i, hdiff_eq j]
    have hm : Measurable (fun t : ℝ ↦ h' ^ α - h ^ γ + h' ^ β * t) := by fun_prop
    exact ((hindep.indepFun (by omega : 3 * i + 2 ≠ 3 * j + 2)).comp hm hm).covariance_eq_zero
      ((memLp_const _).add ((memLp_eval_gaussianInfinitePi (3 * i + 2)).const_mul _))
      ((memLp_const _).add ((memLp_eval_gaussianInfinitePi (3 * j + 2)).const_mul _))
  have hcov_cross : ∀ k k', cov[Xcheck k, fun ω ↦ Xp k' ω - Xhat k' ω; P] = 0 := by
    intro k k'; rw [hdiff_eq k']
    have hm2 : Measurable (fun t : ℝ ↦ h' ^ α - h ^ γ + h' ^ β * t) := by fun_prop
    exact ((hindep.indepFun (by omega : 3 * k ≠ 3 * k' + 2)).comp
      (measurable_add_const (h ^ γ)) hm2).covariance_eq_zero (hFcheck k)
      ((memLp_const _).add ((memLp_eval_gaussianInfinitePi (3 * k' + 2)).const_mul _))
  have hcov_p : ∀ i j, i ≠ j → cov[Xp i, Xp j; P] = 0 := by
    intro i j hij
    have hdisj : Disjoint ({3 * i + 1, 3 * i + 2} : Finset ℕ) {3 * j + 1, 3 * j + 2} := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; omega
    have hpi := hindep.indepFun_finset {3 * i + 1, 3 * i + 2} {3 * j + 1, 3 * j + 2} hdisj
      (fun k ↦ measurable_pi_apply k)
    have hm1 : Measurable (fun f : ({3 * i + 1, 3 * i + 2} : Finset ℕ) → ℝ ↦
        (f ⟨3 * i + 1, by simp⟩, f ⟨3 * i + 2, by simp⟩)) := by fun_prop
    have hm2 : Measurable (fun f : ({3 * j + 1, 3 * j + 2} : Finset ℕ) → ℝ ↦
        (f ⟨3 * j + 1, by simp⟩, f ⟨3 * j + 2, by simp⟩)) := by fun_prop
    have hmap : Measurable (fun p : ℝ × ℝ ↦ p.1 + h' ^ α + h' ^ β * p.2) := by fun_prop
    exact ((hpi.comp hm1 hm2).comp hmap hmap).covariance_eq_zero (hFp i) (hFp j)
  have hvar_check0 : variance (Xcheck 0) P = 1 := by
    dsimp [Xcheck]
    rw [variance_add_const (measurable_pi_apply 0).aestronglyMeasurable,
      variance_eval_gaussianInfinitePi]
  have hvar_diff0 : variance (fun ω ↦ Xp 0 ω - Xhat 0 ω) P = h' ^ (2 * β) := by
    rw [hdiff_eq 0,
      variance_const_add ((measurable_pi_apply _).const_mul _).aestronglyMeasurable,
      variance_const_mul, variance_eval_gaussianInfinitePi, mul_one,
      ← Real.rpow_natCast (h' ^ β) 2, ← Real.rpow_mul hHp_pos.le]
    congr 1; simp only [Nat.cast_ofNat]; ring
  have hvar_p0 : variance (Xp 0) P = 1 + h' ^ (2 * β) := by
    let Y₁ : (ℕ → ℝ) → ℝ := fun ω ↦ ω 1 + h' ^ α
    let Y₂ : (ℕ → ℝ) → ℝ := fun ω ↦ h' ^ β * ω 2
    have hadd : Xp 0 = fun ω ↦ Y₁ ω + Y₂ ω := by
      ext ω; change ω 1 + h' ^ α + h' ^ β * ω 2 = (ω 1 + h' ^ α) + h' ^ β * ω 2; ring
    have hind0 : IndepFun Y₁ Y₂ P :=
      (hindep.indepFun (by omega : (1 : ℕ) ≠ 2)).comp (measurable_add_const _)
        (measurable_const_mul _)
    have hvar_add : variance (Y₁ + Y₂) P = variance Y₁ P + variance Y₂ P :=
      hind0.variance_add ((memLp_eval_gaussianInfinitePi 1).add (memLp_const _))
        ((memLp_eval_gaussianInfinitePi 2).const_mul _)
    have hvar_Y1 : variance Y₁ P = 1 := by
      dsimp [Y₁]
      rw [variance_add_const (measurable_pi_apply 1).aestronglyMeasurable,
        variance_eval_gaussianInfinitePi]
    have hvar_Y2 : variance Y₂ P = h' ^ (2 * β) := by
      dsimp [Y₂]
      rw [variance_const_mul, variance_eval_gaussianInfinitePi, mul_one,
        ← Real.rpow_natCast (h' ^ β) 2, ← Real.rpow_mul hHp_pos.le]
      congr 1; simp only [Nat.cast_ofNat]; ring
    rw [hadd]
    change variance (Y₁ + Y₂) P = 1 + h' ^ (2 * β)
    rw [hvar_add, hvar_Y1, hvar_Y2]
  have h_xp_sub_x : (fun ω ↦ Xp 0 ω - X ω) = fun ω ↦ h' ^ α + h' ^ β * ω 2 := by
    ext ω; change (ω 1 + h' ^ α + h' ^ β * ω 2) - ω 1 = _; ring
  have h_xhat_sub_x : (fun ω ↦ Xhat 0 ω - X ω) = fun _ ↦ h ^ γ := by
    ext ω; change (ω 1 + h ^ γ) - ω 1 = _; ring
  have hweak_val : ∫ ω, (Xp 0 ω - X ω) ∂P = h' ^ α := by
    rw [h_xp_sub_x, integral_add (integrable_const _)
      (((memLp_eval_gaussianInfinitePi 2).integrable one_le_two).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_eval_gaussianInfinitePi, mul_zero, add_zero]
  have hmean_p0_sub : ∫ ω, Xp 0 ω ∂P - ∫ ω, X ω ∂P = h' ^ α := by
    rw [← integral_sub ((hFp 0).integrable one_le_two) hFX, hweak_val]
  have hint_p_err : Integrable (fun ω ↦ ‖Xp 0 ω - X ω‖ ^ 2) P := by
    have hpt : (fun ω ↦ ‖Xp 0 ω - X ω‖ ^ 2) = fun ω ↦ (h' ^ α + h' ^ β * ω 2) ^ 2 := by
      ext ω; rw [congrFun h_xp_sub_x ω, Real.norm_eq_abs, sq_abs]
    rw [hpt]
    exact ((memLp_const (h' ^ α)).add
      ((memLp_eval_gaussianInfinitePi 2).const_mul (h' ^ β))).integrable_sq
  have hint_hat_err : Integrable (fun ω ↦ ‖Xhat 0 ω - X ω‖ ^ 2) P := by
    have hpt : (fun ω ↦ ‖Xhat 0 ω - X ω‖ ^ 2) = fun _ ↦ ‖h ^ γ‖ ^ 2 := by
      ext ω; rw [congrFun h_xhat_sub_x ω]
    rw [hpt]
    exact integrable_const _
  have hstrong_p : (∫ ω, ‖Xp 0 ω - X ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * h' ^ β := by
    have hsq_int : ∫ ω, ‖Xp 0 ω - X ω‖ ^ 2 ∂P = h' ^ (2 * α) + h' ^ (2 * β) := by
      have hpt : (fun ω ↦ ‖Xp 0 ω - X ω‖ ^ 2) =
          fun ω ↦ (h' ^ α) ^ 2 + 2 * h' ^ α * h' ^ β * ω 2 + (h' ^ β) ^ 2 * (ω 2) ^ 2 := by
        ext ω; rw [congrFun h_xp_sub_x ω, Real.norm_eq_abs, sq_abs]; ring
      have hω2_sq : ∫ ω : ℕ → ℝ, (ω 2) ^ 2 ∂P = 1 := by
        have hv := variance_eval_gaussianInfinitePi 2
        rw [variance_eq_integral (measurable_pi_apply 2).aemeasurable,
          integral_eval_gaussianInfinitePi] at hv
        simpa using hv
      rw [hpt]
      have hi1 : Integrable (fun ω : ℕ → ℝ ↦ (h' ^ α) ^ 2 + 2 * h' ^ α * h' ^ β * ω 2) P :=
        (integrable_const _).add
          (((memLp_eval_gaussianInfinitePi 2).integrable one_le_two).const_mul _)
      have hi2 : Integrable (fun ω : ℕ → ℝ ↦ (h' ^ β) ^ 2 * (ω 2) ^ 2) P :=
        (memLp_eval_gaussianInfinitePi 2).integrable_sq.const_mul _
      change ∫ ω : ℕ → ℝ, ((fun t ↦ (h' ^ α) ^ 2 + 2 * h' ^ α * h' ^ β * t 2) ω +
          (fun t ↦ (h' ^ β) ^ 2 * (t 2) ^ 2) ω) ∂P = _
      rw [integral_add hi1 hi2]
      change (∫ ω : ℕ → ℝ, ((fun _ ↦ (h' ^ α) ^ 2) ω +
            (fun t ↦ 2 * h' ^ α * h' ^ β * t 2) ω) ∂P) +
          ∫ ω : ℕ → ℝ, (h' ^ β) ^ 2 * (ω 2) ^ 2 ∂P = _
      rw [integral_add (integrable_const _)
          (((memLp_eval_gaussianInfinitePi 2).integrable one_le_two).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_eval_gaussianInfinitePi, mul_zero, add_zero, integral_const_mul, hω2_sq,
        mul_one, ← Real.rpow_natCast (h' ^ α) 2, ← Real.rpow_mul hHp_pos.le,
        ← Real.rpow_natCast (h' ^ β) 2, ← Real.rpow_mul hHp_pos.le]
      simp only [Nat.cast_ofNat, mul_comm α 2, mul_comm β 2]
    have hsum_le : ∫ ω, ‖Xp 0 ω - X ω‖ ^ 2 ∂P ≤ 2 * h' ^ (2 * β) := by
      rw [hsq_int]
      linarith [Real.rpow_le_rpow_of_exponent_ge hHp_pos hHp_le_one (by linarith : 2 * β ≤ 2 * α)]
    have hsqrt_eq : (2 * h' ^ (2 * β)) ^ (1 / 2 : ℝ) = Real.sqrt 2 * h' ^ β := by
      rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hHp_pos.le _), ← Real.sqrt_eq_rpow,
        ← Real.rpow_mul hHp_pos.le]
      rw [show 2 * β * (1 / 2 : ℝ) = β by ring]
    calc (∫ ω, ‖Xp 0 ω - X ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)
        ≤ (2 * h' ^ (2 * β)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hsum_le (by norm_num)
      _ = Real.sqrt 2 * h' ^ β := hsqrt_eq
  have hstrong_hat : (∫ ω, ‖Xhat 0 ω - X ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ 1 * h ^ γ := by
    have hsq_int : ∫ ω, ‖Xhat 0 ω - X ω‖ ^ 2 ∂P = (h ^ γ) ^ 2 := by
      have hpt : (fun ω ↦ ‖Xhat 0 ω - X ω‖ ^ 2) = fun _ ↦ (h ^ γ) ^ 2 := by
        ext ω; rw [congrFun h_xhat_sub_x ω, Real.norm_eq_abs, sq_abs]
      rw [hpt, integral_const, probReal_univ, one_smul]
    rw [hsq_int, ← Real.sqrt_eq_rpow, Real.sqrt_sq (Real.rpow_nonneg hH_nn _), one_mul]
  obtain ⟨hM_pos, hMp_pos, -, -⟩ := cvErrorBound_cvOptNat_le (β := β) hγ hα hβ hC
  have hbias : estimatorBias (fun ω ↦ cvEstimator M M' (fun k ↦ Xcheck k ω)
        (fun k' ↦ Xp k' ω) (fun k' ↦ Xhat k' ω)) (∫ ω, X ω ∂P) P = h' ^ α := by
    have hb := estimatorBias_cvEstimator_eq hM_pos hMp_pos (F := id)
      ((hFcheck 0).integrable one_le_two) ((hFp 0).integrable one_le_two)
      ((hFhat 0).integrable one_le_two) hFX
      (fun k _ ↦ hIdent_check k) (fun k' _ ↦ hIdent_p k') (fun k' _ ↦ hIdent_hat k')
      hIdent_hat_check
    change estimatorBias (fun ω ↦ cvEstimator M M' (fun k ↦ Xcheck k ω)
        (fun k' ↦ Xp k' ω) (fun k' ↦ Xhat k' ω)) (∫ ω, X ω ∂P) P = ∫ ω, (Xp 0 ω - X ω) ∂P at hb
    exact hb.trans hweak_val
  have hstd_eq : meanSquaredError (fun ω ↦ stdMCEstimator M' (fun k' ↦ Xp k' ω))
      (∫ ω, X ω ∂P) P = h' ^ (2 * α) + (1 + h' ^ (2 * β)) / (M' : ℝ) := by
    have hstd := mse_stdMCEstimator_eq hMp_pos (F := id) (I := ∫ ω, X ω ∂P)
      (fun k' _ ↦ hFp k') (fun k' _ ↦ (hIdent_p k').integral_eq)
      (fun k' _ ↦ (hIdent_p k').variance_eq) (fun i _ j _ hij ↦ hcov_p i j hij)
    change meanSquaredError (fun ω ↦ stdMCEstimator M' (fun k' ↦ Xp k' ω))
        (∫ ω, X ω ∂P) P =
      (∫ ω, Xp 0 ω ∂P - ∫ ω, X ω ∂P) ^ 2 + variance (Xp 0) P / (M' : ℝ) at hstd
    rw [hstd, hmean_p0_sub, hvar_p0, ← Real.rpow_natCast (h' ^ α) 2, ← Real.rpow_mul hHp_pos.le]
    simp only [Nat.cast_ofNat]; congr 2; ring
  have hweak_id : |∫ ω, id (Xp 0 ω) ∂P - ∫ ω, id (X ω) ∂P| ≤ 1 * h' ^ α := by
    change |∫ ω, Xp 0 ω ∂P - ∫ ω, X ω ∂P| ≤ 1 * h' ^ α
    rw [hmean_p0_sub, abs_of_pos (Real.rpow_pos_of_pos hHp_pos _), one_mul]
  have hmse := meanSquaredError_cvEstimator_cvOptNat_le (X := X) (F := id)
    (L_F := 1) (C_α := 1) (C_β := Real.sqrt 2) (C_γ := 1) (V₀ := 1)
    zero_le_one hγ hα hβ hC (fun x y ↦ by simp [Real.norm_eq_abs])
    (fun k _ ↦ hFcheck k) (fun k' _ ↦ hFp k') (fun k' _ ↦ hFhat k') hFX
    hint_p_err hint_hat_err
    (fun k _ ↦ hIdent_check k) (fun k' _ ↦ hIdent_p k') (fun k' _ ↦ hIdent_hat k')
    hIdent_hat_check (fun k' _ ↦ hvar_diff k') (fun i _ j _ hij ↦ hcov_check i j hij)
    (fun i _ j _ hij ↦ hcov_diff i j hij) (fun k _ k' _ ↦ hcov_cross k k')
    hweak_id hstrong_p hstrong_hat hvar_check0.le
  have hK_le : max ((1 : ℝ) ^ 2)
      (max 1 (2 * (1 : ℝ) ^ 2 * max ((Real.sqrt 2) ^ 2) ((1 : ℝ) ^ 2))) ≤ 4 := by
    rw [Real.sq_sqrt zero_le_two]; norm_num
  have hmse_bound : meanSquaredError (fun ω ↦ cvEstimator M M' (fun k ↦ Xcheck k ω)
        (fun k' ↦ Xp k' ω) (fun k' ↦ Xhat k' ω))
      (∫ ω, X ω ∂P) P ≤
      16 * C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1)) := by
    have h1 : meanSquaredError (fun ω ↦ cvEstimator M M' (fun k ↦ Xcheck k ω)
          (fun k' ↦ Xp k' ω) (fun k' ↦ Xhat k' ω)) (∫ ω, X ω ∂P) P ≤
        max ((1 : ℝ) ^ 2) (max 1 (2 * (1 : ℝ) ^ 2 * max ((Real.sqrt 2) ^ 2) ((1 : ℝ) ^ 2))) *
          (4 * C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1))) := hmse.1
    have h2 : max ((1 : ℝ) ^ 2)
          (max 1 (2 * (1 : ℝ) ^ 2 * max ((Real.sqrt 2) ^ 2) ((1 : ℝ) ^ 2))) *
          (4 * C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1))) ≤
        4 * (4 * C ^ (-(4 * α * γ + 2 * α) / (4 * α * γ + 2 * α + 1))) :=
      mul_le_mul_of_nonneg_right hK_le (by positivity)
    linarith [h1, h2]
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, Xcheck, Xp, Xhat,
    by rw [hvar_check0]; exact zero_lt_one,
    by rw [hvar_diff0]; exact Real.rpow_pos_of_pos hHp_pos _,
    hbias, hstd_eq, hmse_bound, hmse.2⟩

end Papers.arxiv_2511_08021
