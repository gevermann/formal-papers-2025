module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Martins Gomes, "Towards Practical
   Second-Order Optimizers in Deep Learning: Insights from Fisher Information Analysis",
   arXiv:2504.20096 (v1), https://arxiv.org/abs/2504.20096. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20096.EfficientFisher
public import PaperLib.Optimization.FirstOrder.StochasticDiagConvergence

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Convex Stochastic Convergence Analysis of AdaFisher

Formalization of Chapter 4 Section 4.3 (`chapters/Chapter_4.tex`, lines 94–113,
Proposition 4.3.2 `\label{prop:non-convex}`) and its step-by-step Appendix A proof
(`supplements/Appendix_A.tex`, lines 98–150, Eqs. `eq:upper_bound2`, `eq:bound_1`,
`eq:bound_2`, and `eq:gradient_bound`) of `arXiv:2504.20096v1` (*Towards Practical Second-Order
Optimizers in Deep Learning: Insights from Fisher Information Analysis* by Damien Martins Gomes),
under standard Lean axioms. Counterexamples and stochastic witnesses live in
`Papers.«arxiv-2504.20096».NonConvexCounterexamples`.

## Main declarations

- **Appendix A step-by-step bounds (`Appendix_A.tex`, lines 110–150)**:
  `adaFisher_weighted_grad_upper_bound`, `adaFisher_c1_harmonic_term_le`,
  `adaFisher_c1_harmonic_term_unit_le`, `adaFisher_c2_l1_variation_le`,
  `adaFisher_c2_l1_variation_unit_le`, `adaFisher_c3_l2_variation_le`,
  `adaFisher_c3_l2_variation_unit_le`, `adaFisher_combined_rhs_le`,
  `adaFisher_lhs_lower_bound`.
- **Proposition 4.3.2 (`prop:non-convex`, `eq:gradient_bound`)**:
  `prop_nonconvex_general_diag`, `prop_nonconvex_adaFisher_efficientFIM`,
  `prop_nonconvex_adaFisher_biasCorrected`.

## Source correspondence

- `supplements/Appendix_A.tex` lines 111–114 (`\label{eq:upper_bound2}`):
  `adaFisher_weighted_grad_upper_bound`.
- `supplements/Appendix_A.tex` lines 115–137: `adaFisher_c1_harmonic_term_le`,
  `adaFisher_c1_harmonic_term_unit_le`, `adaFisher_c2_l1_variation_le`,
  `adaFisher_c2_l1_variation_unit_le`, `adaFisher_c3_l2_variation_le`,
  `adaFisher_c3_l2_variation_unit_le`.
- `supplements/Appendix_A.tex` lines 139–149 (`\label{eq:bound_1}`, `\label{eq:bound_2}`):
  `adaFisher_combined_rhs_le`, `adaFisher_lhs_lower_bound`.
- `chapters/Chapter_4.tex` lines 96–106 (`\label{prop:non-convex}`) &
  `supplements/Appendix_A.tex` lines 98–108 (`\label{eq:gradient_bound}`):
  `prop_nonconvex_general_diag`, `prop_nonconvex_adaFisher_efficientFIM`,
  `prop_nonconvex_adaFisher_biasCorrected`.
-/

public section

namespace Papers.arxiv_2504_20096

open BigOperators Finset MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal RealInnerProductSpace

section InternalHelpers

private lemma abs_coord_le_of_norm_le {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι} {G : ℝ}
    (hx : ‖x‖ ≤ G) (j : ι) : |x j| ≤ G :=
  (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j : |x j| ≤ ‖x‖).trans hx

private lemma measurable_coord {Ω ι : Type*} [MeasurableSpace Ω]
    {f : Ω → EuclideanSpace ℝ ι} (hf : Measurable f) (j : ι) : Measurable (fun ω ↦ f ω j) :=
  (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (ι → ℝ)).comp hf)

private lemma integrable_of_measurable_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hm : Measurable f) {M : ℝ}
    (hbd : ∀ ω, |f ω| ≤ M) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall fun ω ↦ by
    simpa only [Real.norm_eq_abs] using hbd ω)

private lemma measurable_theta_of_step {Ω ι : Type*} [MeasurableSpace Ω]
    {θ g v : ℕ → Ω → EuclideanSpace ℝ ι} {η β : ℕ → ℝ}
    (hstep : ∀ t ω, θ (t + 1) ω = Optimization.diagPrecondStep (η t)
      (Optimization.adamMomentumSeq β g t ω) (v t ω) (θ t ω))
    (hθ₀ : Measurable (θ 0)) (hg : ∀ t, Measurable (g t)) (hv : ∀ t, Measurable (v t))
    (t : ℕ) : Measurable (θ t) := by
  induction t with
  | zero => exact hθ₀
  | succ t ih =>
    have hm : ∀ k, Measurable (Optimization.adamMomentumSeq β g k) := fun k ↦ by
      induction k with
      | zero =>
        rw [show Optimization.adamMomentumSeq β g 0 = fun _ ↦ 0 from
          funext (Optimization.adamMomentumSeq_zero β g)]
        exact measurable_const
      | succ s ihs =>
        rw [show Optimization.adamMomentumSeq β g (s + 1) = fun ω ↦ WithLp.toLp 2 (fun j ↦
            β (s + 1) * Optimization.adamMomentumSeq β g s ω j +
              (1 - β (s + 1)) * g (s + 1) ω j) by ext ω j; simp]
        exact (WithLp.measurable_toLp 2 (ι → ℝ)).comp (measurable_pi_iff.mpr fun j ↦
          ((measurable_coord ihs j).const_mul (β (s + 1))).add
            ((measurable_coord (hg (s + 1)) j).const_mul (1 - β (s + 1))))
    have heq : θ (t + 1) = fun ω ↦ WithLp.toLp 2 (fun j ↦
        θ t ω j - η t * Optimization.adamMomentumSeq β g t ω j / v t ω j) := by
      ext ω j; simp only [hstep t ω, Optimization.diagPrecondStep_apply]
    rw [heq]
    exact (WithLp.measurable_toLp 2 (ι → ℝ)).comp (measurable_pi_iff.mpr fun j ↦
      (measurable_coord ih j).sub
        (((measurable_coord (hm t) j).const_mul (η t)).div (measurable_coord (hv t) j)))

private lemma measurable_diagMin {Ω k : Type*} [MeasurableSpace Ω] [Fintype k] [Nonempty k]
    {M : Ω → Matrix k k ℝ} (hM : Measurable M) : Measurable (fun ω ↦ diagMin (M ω)) := by
  have hdiag : ∀ i : k, Measurable (fun ω ↦ (M ω).diag i) := fun i ↦
    (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hM)
  have heq : (fun ω ↦ diagMin (M ω)) =
      fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (M ω).diag := by
    ext ω; exact diagMin_def (M ω)
  rw [heq]
  exact Finset.Nonempty.cons_induction
    (motive := fun s hs ↦ Measurable (fun ω ↦ s.inf' hs (M ω).diag))
    (fun a ↦ by simp only [Finset.inf'_singleton]; exact hdiag a)
    (fun a s _ hs ih ↦ by simp only [Finset.inf'_cons hs]; exact (hdiag a).min ih)
    Finset.univ_nonempty

private lemma measurable_diagMax {Ω k : Type*} [MeasurableSpace Ω] [Fintype k] [Nonempty k]
    {M : Ω → Matrix k k ℝ} (hM : Measurable M) : Measurable (fun ω ↦ diagMax (M ω)) := by
  have hdiag : ∀ i : k, Measurable (fun ω ↦ (M ω).diag i) := fun i ↦
    (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hM)
  have heq : (fun ω ↦ diagMax (M ω)) =
      fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (M ω).diag := by
    ext ω; exact diagMax_def (M ω)
  rw [heq]
  exact Finset.Nonempty.cons_induction
    (motive := fun s hs ↦ Measurable (fun ω ↦ s.sup' hs (M ω).diag))
    (fun a ↦ by simp only [Finset.sup'_singleton]; exact hdiag a)
    (fun a s _ hs ih ↦ by simp only [Finset.sup'_cons hs]; exact (hdiag a).max ih)
    Finset.univ_nonempty

private lemma measurable_efficientFIM_diag {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Nonempty m] [DecidableEq m] [Fintype n] [Nonempty n] [DecidableEq n]
    {H : Ω → Matrix m m ℝ} {S : Ω → Matrix n n ℝ} (hH : Measurable H) (hS : Measurable S)
    (lamReg : ℝ) :
    Measurable (fun ω ↦ WithLp.toLp 2 (efficientFIM (H ω) (S ω) lamReg).diag) := by
  have hH_ent : ∀ i j, Measurable (fun ω ↦ H ω i j) := fun i j ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hH)
  have hS_ent : ∀ i j, Measurable (fun ω ↦ S ω i j) := fun i j ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hS)
  have hfun : (fun ω ↦ WithLp.toLp 2 (efficientFIM (H ω) (S ω) lamReg).diag) =
      fun ω ↦ WithLp.toLp 2 (fun ij : m × n ↦
        (H ω ij.1 ij.1 - diagMin (H ω)) / (diagMax (H ω) - diagMin (H ω)) *
          ((S ω ij.2 ij.2 - diagMin (S ω)) / (diagMax (S ω) - diagMin (S ω))) + lamReg) := by
    ext ω ij; simp only [Matrix.diag_apply, efficientFIM_apply, ↓reduceIte, minMaxDiag_apply]
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (m × n → ℝ)).comp (measurable_pi_iff.mpr fun ij ↦ ?_)
  exact ((((hH_ent ij.1 ij.1).sub (measurable_diagMin hH)).div
      ((measurable_diagMax hH).sub (measurable_diagMin hH))).mul
    (((hS_ent ij.2 ij.2).sub (measurable_diagMin hS)).div
      ((measurable_diagMax hS).sub (measurable_diagMin hS)))).add measurable_const

private lemma integrable_sum_sq_div {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g v : ℕ → Ω → EuclideanSpace ℝ ι}
    (hg_meas : ∀ t, Measurable (g t)) (hv_meas : ∀ t, Measurable (v t))
    (η : ℕ → ℝ) {c_min lamGrad : ℝ} (hc_min : 0 < c_min) (hlam : 0 ≤ lamGrad)
    (hη_pos : ∀ t, 1 ≤ t → 0 < η t) (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j)
    (hg_bd : ∀ t, 1 ≤ t → ∀ ω, ‖g t ω‖ ≤ lamGrad) (T : ℕ) :
    Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2) μ := by
  refine integrable_finsetSum _ fun t ht ↦ integrable_finsetSum _ fun j _ ↦
    integrable_of_measurable_bounded
      ((((measurable_coord (hg_meas t) j).const_mul (η t)).div
        (measurable_coord (hv_meas t) j)).pow_const 2) (M := (η t * lamGrad / c_min) ^ 2)
      fun ω ↦ ?_
  have ht1 := (Finset.mem_Icc.mp ht).1
  have habs : |η t * g t ω j / v t ω j| ≤ η t * lamGrad / c_min := by
    rw [abs_div, abs_mul, abs_of_pos (hη_pos t ht1),
      abs_of_pos (hc_min.trans_le (hv_lo t ht1 ω j))]
    exact div_le_div₀ (mul_nonneg (hη_pos t ht1).le hlam)
      (mul_le_mul_of_nonneg_left (abs_coord_le_of_norm_le (hg_bd t ht1 ω) j) (hη_pos t ht1).le)
      hc_min (hv_lo t ht1 ω j)
  dsimp only; rw [abs_sq]
  exact sq_le_sq' (by linarith [neg_le_of_abs_le habs]) (le_trans (le_abs_self _) habs)

private lemma integrable_sum_l1_var {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {v : ℕ → Ω → EuclideanSpace ℝ ι}
    (hv_meas : ∀ t, Measurable (v t)) (η : ℕ → ℝ) {c_min : ℝ} (hc_min : 0 < c_min)
    (hη_pos : ∀ t, 1 ≤ t → 0 < η t) (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j) (T : ℕ) :
    Integrable (fun ω ↦
      ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j|) μ := by
  refine integrable_finsetSum _ fun t ht ↦ integrable_finsetSum _ fun j _ ↦
    integrable_of_measurable_bounded (continuous_abs.measurable.comp
      ((measurable_const.div (measurable_coord (hv_meas t) j)).sub
        (measurable_const.div (measurable_coord (hv_meas (t - 1)) j))))
      (M := η t / c_min + η (t - 1) / c_min) fun ω ↦ ?_
  have ht2 := (Finset.mem_Icc.mp ht).1
  have h1 : |η t / v t ω j| ≤ η t / c_min := by
    rw [abs_div, abs_of_pos (hη_pos t (by omega)),
      abs_of_pos (hc_min.trans_le (hv_lo t (by omega) ω j))]
    exact div_le_div_of_nonneg_left (hη_pos t (by omega)).le hc_min (hv_lo t (by omega) ω j)
  have h2 : |η (t - 1) / v (t - 1) ω j| ≤ η (t - 1) / c_min := by
    rw [abs_div, abs_of_pos (hη_pos (t - 1) (by omega)),
      abs_of_pos (hc_min.trans_le (hv_lo (t - 1) (by omega) ω j))]
    exact div_le_div_of_nonneg_left (hη_pos (t - 1) (by omega)).le hc_min
      (hv_lo (t - 1) (by omega) ω j)
  dsimp only; rw [abs_abs]; linarith [abs_sub (η t / v t ω j) (η (t - 1) / v (t - 1) ω j)]

private lemma integrable_sum_l2_var {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {v : ℕ → Ω → EuclideanSpace ℝ ι}
    (hv_meas : ∀ t, Measurable (v t)) (η : ℕ → ℝ) {c_min : ℝ} (hc_min : 0 < c_min)
    (hη_pos : ∀ t, 1 ≤ t → 0 < η t) (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j) (T : ℕ) :
    Integrable (fun ω ↦
      ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2) μ := by
  refine integrable_finsetSum _ fun t ht ↦ integrable_finsetSum _ fun j _ ↦
    integrable_of_measurable_bounded (((measurable_const.div (measurable_coord (hv_meas t) j)).sub
      (measurable_const.div (measurable_coord (hv_meas (t - 1)) j))).pow_const 2)
      (M := (η t / c_min + η (t - 1) / c_min) ^ 2) fun ω ↦ ?_
  have ht2 := (Finset.mem_Icc.mp ht).1
  have h1 : |η t / v t ω j| ≤ η t / c_min := by
    rw [abs_div, abs_of_pos (hη_pos t (by omega)),
      abs_of_pos (hc_min.trans_le (hv_lo t (by omega) ω j))]
    exact div_le_div_of_nonneg_left (hη_pos t (by omega)).le hc_min (hv_lo t (by omega) ω j)
  have h2 : |η (t - 1) / v (t - 1) ω j| ≤ η (t - 1) / c_min := by
    rw [abs_div, abs_of_pos (hη_pos (t - 1) (by omega)),
      abs_of_pos (hc_min.trans_le (hv_lo (t - 1) (by omega) ω j))]
    exact div_le_div_of_nonneg_left (hη_pos (t - 1) (by omega)).le hc_min
      (hv_lo (t - 1) (by omega) ω j)
  have habs : |η t / v t ω j - η (t - 1) / v (t - 1) ω j| ≤ η t / c_min + η (t - 1) / c_min := by
    linarith [abs_sub (η t / v t ω j) (η (t - 1) / v (t - 1) ω j)]
  dsimp only; rw [abs_sq]
  exact sq_le_sq' (by linarith [neg_le_of_abs_le habs]) (le_trans (le_abs_self _) habs)

private lemma integrable_weighted_grad {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {gradJ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hgrad_meas : Measurable gradJ)
    {θ v : ℕ → Ω → EuclideanSpace ℝ ι} (hθ_meas : ∀ t, Measurable (θ t))
    (hv_meas : ∀ t, Measurable (v t)) (η : ℕ → ℝ) {c_min lamGrad : ℝ} (hc_min : 0 < c_min)
    (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j)
    (hgrad_bd : ∀ t, 1 ≤ t → ∀ ω, ‖gradJ (θ t ω)‖ ≤ lamGrad) (T : ℕ) :
    ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j) μ := fun t ht ↦ by
  have ht1 := (Finset.mem_Icc.mp ht).1
  refine (integrable_finsetSum _ fun j _ ↦ integrable_of_measurable_bounded
    (((measurable_coord (hgrad_meas.comp (hθ_meas t)) j).pow_const 2).div
      (measurable_coord (hv_meas t) j)) (M := lamGrad ^ 2 / c_min) fun ω ↦ ?_).const_mul (η t)
  have hgrj := abs_coord_le_of_norm_le (hgrad_bd t ht1 ω) j
  simp only [Pi.div_apply, Function.comp_apply]
  rw [abs_div, abs_sq, abs_of_pos (hc_min.trans_le (hv_lo t ht1 ω j))]
  exact div_le_div₀ (sq_nonneg lamGrad)
    (sq_le_sq' (by linarith [neg_le_of_abs_le hgrj]) (le_trans (le_abs_self _) hgrj))
    hc_min (hv_lo t ht1 ω j)

end InternalHelpers

/-! ### Section 1: Appendix A Step-by-Step Bounds (`Appendix_A.tex`, L110–150) -/

section AppendixABounds

/-- Appendix A Eq. (`eq:upper_bound2`) (`Appendix_A.tex`, lines 111–114): expected weighted
squared-gradient sum bounded by the `C₁, C₂, C₃, C₄` terms of `StochasticDiagConvergence`. -/
theorem adaFisher_weighted_grad_upper_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : EuclideanSpace ℝ ι → ℝ} {gradJ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {L J_min : ℝ} (hsmooth : HasLipschitzGrad L J gradJ) (hJ_lower : ∀ x, J_min ≤ J x)
    {θ g v : ℕ → Ω → EuclideanSpace ℝ ι} {η β : ℕ → ℝ} {β_max c_min lamGrad : ℝ}
    (hstep : ∀ t ω, θ (t + 1) ω = Optimization.diagPrecondStep (η t)
      (Optimization.adamMomentumSeq β g t ω) (v t ω) (θ t ω))
    (hθ₀_meas : Measurable (θ 0)) (hg_meas : ∀ t, Measurable (g t))
    (hv_meas : ∀ t, Measurable (v t)) (hJ₀_int : Integrable (fun ω ↦ J (θ 0 ω)) μ)
    (hβ0 : ∀ t, 1 ≤ t → 0 ≤ β t) (hβ_anti : ∀ t, 1 ≤ t → β (t + 1) ≤ β t)
    (hβ_le : ∀ t, 1 ≤ t → β t ≤ β_max) (hβ_lt : β_max < 1)
    (hc_min : 0 < c_min) (hlam : 0 ≤ lamGrad) (hη_pos : ∀ t, 1 ≤ t → 0 < η t)
    (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j)
    (hmono : ∀ t, 2 ≤ t → ∀ ω j, v (t - 1) ω j / η (t - 1) ≤ v t ω j / η t)
    (hg_bd : ∀ t, 1 ≤ t → ∀ ω, ‖g t ω‖ ≤ lamGrad)
    (hgrad_bd : ∀ t, 1 ≤ t → ∀ ω, ‖gradJ (θ t ω)‖ ≤ lamGrad)
    (hIndep : ∀ t, 2 ≤ t → IndepFun (fun ω ↦ (θ t ω, v (t - 1) ω))
      (fun ω ↦ g t ω - gradJ (θ t ω)) μ)
    (hMean : ∀ t, 2 ≤ t → ∀ j, ∫ ω, (g t ω j - gradJ (θ t ω) j) ∂μ = 0) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.Icc 1 T, η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j ∂μ ≤
      Optimization.adamDiagC₁ L β_max *
          ∫ ω, ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 ∂μ +
        Optimization.adamDiagC₂ β_max lamGrad *
          ∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j| ∂μ +
        Optimization.adamDiagC₃ L β_max lamGrad *
          ∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2 ∂μ +
        Optimization.adamDiagInitBound μ J (θ 0) J_min β_max c_min lamGrad (η 1) :=
  Optimization.stochasticDiagPrecond_expected_weighted_grad_sq_le hsmooth hJ_lower hstep hθ₀_meas
    hg_meas hv_meas hJ₀_int hβ0 hβ_anti hβ_le hβ_lt hc_min hlam hη_pos hv_lo hmono hg_bd hgrad_bd
    hIndep hMean T

/-- Appendix A lines 115–120 (general `c_min > 0`): harmonic-sum bound on the `C₁` term. -/
theorem adaFisher_c1_harmonic_term_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g v : ℕ → Ω → EuclideanSpace ℝ ι}
    (hg_meas : ∀ t, Measurable (g t)) (hv_meas : ∀ t, Measurable (v t))
    {η : ℕ → ℝ} {η₀ c_min lamGrad : ℝ} (hη₀ : 0 < η₀)
    (hη : ∀ t, 1 ≤ t → η t = η₀ / Real.sqrt (t : ℝ))
    (hc_min : 0 < c_min) (hlam : 0 ≤ lamGrad) (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j)
    (hg_bd : ∀ t, 1 ≤ t → ∀ ω, ‖g t ω‖ ≤ lamGrad) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 ∂μ ≤
      (η₀ ^ 2 * lamGrad ^ 2 / c_min ^ 2) * (1 + Real.log (T : ℝ)) := by
  have hη_pos : ∀ t, 1 ≤ t → 0 < η t := fun t ht ↦
    hη t ht ▸ div_pos hη₀ (Real.sqrt_pos.mpr (by exact_mod_cast ht))
  have hint := integrable_sum_sq_div μ hg_meas hv_meas η hc_min hlam hη_pos hv_lo hg_bd T
  simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul] using integral_mono hint
    (integrable_const ((η₀ ^ 2 * lamGrad ^ 2 / c_min ^ 2) * (1 + Real.log (T : ℝ)))) fun ω ↦ by
      have hterm : ∀ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 ≤
          (η₀ ^ 2 * lamGrad ^ 2 / c_min ^ 2) * ((1 : ℝ) / (t : ℝ)) := fun t ht ↦ by
        simp only [Finset.mem_Icc] at ht
        have hcoord : ∀ j : ι, (η t * g t ω j / v t ω j) ^ 2 ≤
            (η t / c_min) ^ 2 * (g t ω j) ^ 2 := fun j ↦ by
          have hvpos := hc_min.trans_le (hv_lo t ht.1 ω j)
          rw [show (η t * g t ω j / v t ω j) ^ 2 = (η t / v t ω j) ^ 2 * (g t ω j) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (div_nonneg (hη_pos t ht.1).le hvpos.le)
              (div_le_div_of_nonneg_left (hη_pos t ht.1).le hc_min (hv_lo t ht.1 ω j)) 2)
            (sq_nonneg _)
        have hsum : ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 ≤
            ∑ j : ι, (η t / c_min) ^ 2 * (g t ω j) ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
        rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq] at hsum
        have hle := hsum.trans (mul_le_mul_of_nonneg_left
          (sq_le_sq' (by linarith [norm_nonneg (g t ω)]) (hg_bd t ht.1 ω)) (sq_nonneg _))
        rw [hη t ht.1] at hle ⊢
        have halg : ((η₀ / Real.sqrt (t : ℝ)) / c_min) ^ 2 * lamGrad ^ 2 =
            (η₀ ^ 2 * lamGrad ^ 2 / c_min ^ 2) * ((1 : ℝ) / (t : ℝ)) := by
          rw [div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg t)]; ring
        exact hle.trans_eq halg
      exact (Finset.sum_le_sum hterm).trans (by
        rw [← Finset.mul_sum]
        have hpos : 0 ≤ η₀ ^ 2 * lamGrad ^ 2 / c_min ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left (Optimization.sum_inv_nat_le_one_add_log hT) hpos)

/-- Appendix A line 119 verbatim (`c_min = 1`): harmonic bound on the `C₁` term when
`1 ≤ v t ω j`. -/
theorem adaFisher_c1_harmonic_term_unit_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g v : ℕ → Ω → EuclideanSpace ℝ ι}
    (hg_meas : ∀ t, Measurable (g t)) (hv_meas : ∀ t, Measurable (v t))
    {η : ℕ → ℝ} {η₀ lamGrad : ℝ} (hη₀ : 0 < η₀)
    (hη : ∀ t, 1 ≤ t → η t = η₀ / Real.sqrt (t : ℝ))
    (hlam : 0 ≤ lamGrad) (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, (1 : ℝ) ≤ v t ω j)
    (hg_bd : ∀ t, 1 ≤ t → ∀ ω, ‖g t ω‖ ≤ lamGrad) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 ∂μ ≤
      η₀ ^ 2 * lamGrad ^ 2 * (1 + Real.log (T : ℝ)) := by
  simpa only [one_pow, div_one] using
    adaFisher_c1_harmonic_term_le hg_meas hv_meas hη₀ hη zero_lt_one hlam hv_lo hg_bd hT

/-- Appendix A lines 121–127 (general `c_min > 0`): telescoping `ℓ₁` effective step-size variation
bound on the `C₂` term. -/
theorem adaFisher_c2_l1_variation_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : ℕ → Ω → EuclideanSpace ℝ ι}
    (hv_meas : ∀ t, Measurable (v t)) {η : ℕ → ℝ} {η₀ c_min : ℝ} (hη₀ : 0 < η₀)
    (hη : ∀ t, 1 ≤ t → η t = η₀ / Real.sqrt (t : ℝ)) (hc_min : 0 < c_min)
    (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j)
    (hmono : ∀ t, 2 ≤ t → ∀ ω j, v (t - 1) ω j / η (t - 1) ≤ v t ω j / η t) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j| ∂μ ≤
      (Fintype.card ι : ℝ) * (η₀ / c_min) := by
  have hη_pos : ∀ t, 1 ≤ t → 0 < η t := fun t ht ↦
    hη t ht ▸ div_pos hη₀ (Real.sqrt_pos.mpr (by exact_mod_cast ht))
  have hη1 : η 1 = η₀ := by simp [hη 1 le_rfl]
  have hint := integrable_sum_l1_var μ hv_meas η hc_min hη_pos hv_lo T
  simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul] using integral_mono hint
    (integrable_const ((Fintype.card ι : ℝ) * (η₀ / c_min))) fun ω ↦ by
      simpa only [hη1] using Optimization.sum_effectiveStep_l1_le η v hc_min hη_pos hv_lo hmono T ω

/-- Appendix A line 125 verbatim (`c_min = 1`): `ℓ₁` variation bound `≤ d * η₀` when
`1 ≤ v t ω j`. -/
theorem adaFisher_c2_l1_variation_unit_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : ℕ → Ω → EuclideanSpace ℝ ι}
    (hv_meas : ∀ t, Measurable (v t)) {η : ℕ → ℝ} {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hη : ∀ t, 1 ≤ t → η t = η₀ / Real.sqrt (t : ℝ))
    (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, (1 : ℝ) ≤ v t ω j)
    (hmono : ∀ t, 2 ≤ t → ∀ ω j, v (t - 1) ω j / η (t - 1) ≤ v t ω j / η t) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j| ∂μ ≤
      (Fintype.card ι : ℝ) * η₀ := by
  simpa only [div_one] using
    adaFisher_c2_l1_variation_le hv_meas hη₀ hη zero_lt_one hv_lo hmono T

/-- Appendix A lines 129–137 (general `c_min > 0`): telescoping `ℓ₂²` effective step-size
variation bound on the `C₃` term. -/
theorem adaFisher_c3_l2_variation_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : ℕ → Ω → EuclideanSpace ℝ ι}
    (hv_meas : ∀ t, Measurable (v t)) {η : ℕ → ℝ} {η₀ c_min : ℝ} (hη₀ : 0 < η₀)
    (hη : ∀ t, 1 ≤ t → η t = η₀ / Real.sqrt (t : ℝ)) (hc_min : 0 < c_min)
    (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j)
    (hmono : ∀ t, 2 ≤ t → ∀ ω j, v (t - 1) ω j / η (t - 1) ≤ v t ω j / η t) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2 ∂μ ≤
      (Fintype.card ι : ℝ) * (η₀ / c_min) ^ 2 := by
  have hη_pos : ∀ t, 1 ≤ t → 0 < η t := fun t ht ↦
    hη t ht ▸ div_pos hη₀ (Real.sqrt_pos.mpr (by exact_mod_cast ht))
  have hη1 : η 1 = η₀ := by simp [hη 1 le_rfl]
  have hint := integrable_sum_l2_var μ hv_meas η hc_min hη_pos hv_lo T
  simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul] using integral_mono hint
    (integrable_const ((Fintype.card ι : ℝ) * (η₀ / c_min) ^ 2)) fun ω ↦ by
      simpa only [hη1] using Optimization.sum_effectiveStep_l2_sq_le η v hc_min hη_pos hv_lo hmono
        T ω

/-- Appendix A line 136 verbatim (`c_min = 1`): `ℓ₂²` variation bound `≤ d * η₀²` when
`1 ≤ v t ω j`. -/
theorem adaFisher_c3_l2_variation_unit_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : ℕ → Ω → EuclideanSpace ℝ ι}
    (hv_meas : ∀ t, Measurable (v t)) {η : ℕ → ℝ} {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hη : ∀ t, 1 ≤ t → η t = η₀ / Real.sqrt (t : ℝ))
    (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, (1 : ℝ) ≤ v t ω j)
    (hmono : ∀ t, 2 ≤ t → ∀ ω j, v (t - 1) ω j / η (t - 1) ≤ v t ω j / η t) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2 ∂μ ≤
      (Fintype.card ι : ℝ) * η₀ ^ 2 := by
  simpa only [div_one] using
    adaFisher_c3_l2_variation_le hv_meas hη₀ hη zero_lt_one hv_lo hmono T

/-- Appendix A Eq. (`eq:bound_1`) (`Appendix_A.tex`, lines 139–142): combined upper bound on the
`C₁, C₂, C₃, C₄` terms of `adaFisher_weighted_grad_upper_bound`. -/
theorem adaFisher_combined_rhs_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : EuclideanSpace ℝ ι → ℝ} {gradJ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {L J_min : ℝ} (hsmooth : HasLipschitzGrad L J gradJ) (hJ_lower : ∀ x, J_min ≤ J x)
    {θ g v : ℕ → Ω → EuclideanSpace ℝ ι} {η β : ℕ → ℝ} {η₀ β_max c_min lamGrad : ℝ}
    (hη₀ : 0 < η₀) (hη : ∀ t, 1 ≤ t → η t = η₀ / Real.sqrt (t : ℝ))
    (hstep : ∀ t ω, θ (t + 1) ω = Optimization.diagPrecondStep (η t)
      (Optimization.adamMomentumSeq β g t ω) (v t ω) (θ t ω))
    (hθ₀_meas : Measurable (θ 0)) (hg_meas : ∀ t, Measurable (g t))
    (hv_meas : ∀ t, Measurable (v t)) (hJ₀_int : Integrable (fun ω ↦ J (θ 0 ω)) μ)
    (hβ0 : ∀ t, 1 ≤ t → 0 ≤ β t) (hβ_anti : ∀ t, 1 ≤ t → β (t + 1) ≤ β t)
    (hβ_le : ∀ t, 1 ≤ t → β t ≤ β_max) (hβ_lt : β_max < 1)
    (hc_min : 0 < c_min) (hlam : 0 ≤ lamGrad) (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j)
    (hmono : ∀ t, 2 ≤ t → ∀ ω j, v (t - 1) ω j / η (t - 1) ≤ v t ω j / η t)
    (hg_bd : ∀ t, 1 ≤ t → ∀ ω, ‖g t ω‖ ≤ lamGrad)
    (hgrad_bd : ∀ t, 1 ≤ t → ∀ ω, ‖gradJ (θ t ω)‖ ≤ lamGrad)
    (hIndep : ∀ t, 2 ≤ t → IndepFun (fun ω ↦ (θ t ω, v (t - 1) ω))
      (fun ω ↦ g t ω - gradJ (θ t ω)) μ)
    (hMean : ∀ t, 2 ≤ t → ∀ j, ∫ ω, (g t ω j - gradJ (θ t ω) j) ∂μ = 0)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, ∑ t ∈ Finset.Icc 1 T, η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j ∂μ ≤
      (Optimization.adamDiagC₁ L β_max / c_min ^ 2) * η₀ ^ 2 * lamGrad ^ 2 *
          (1 + Real.log (T : ℝ)) +
        (Optimization.adamDiagC₂ β_max lamGrad / c_min) * (Fintype.card ι : ℝ) * η₀ +
        (Optimization.adamDiagC₃ L β_max lamGrad / c_min ^ 2) * (Fintype.card ι : ℝ) * η₀ ^ 2 +
        Optimization.adamDiagInitBound μ J (θ 0) J_min β_max c_min lamGrad η₀ := by
  have hη_pos : ∀ t, 1 ≤ t → 0 < η t := fun t ht ↦
    hη t ht ▸ div_pos hη₀ (Real.sqrt_pos.mpr (by exact_mod_cast ht))
  have hη1 : η 1 = η₀ := by simp [hη 1 le_rfl]
  have hbase := adaFisher_weighted_grad_upper_bound hsmooth hJ_lower hstep hθ₀_meas hg_meas hv_meas
    hJ₀_int hβ0 hβ_anti hβ_le hβ_lt hc_min hlam hη_pos hv_lo hmono hg_bd hgrad_bd hIndep hMean T
  have hs1 := adaFisher_c1_harmonic_term_le (μ := μ) hg_meas hv_meas hη₀ hη hc_min hlam hv_lo
    hg_bd hT
  have hs2 := adaFisher_c2_l1_variation_le (μ := μ) hv_meas hη₀ hη hc_min hv_lo hmono T
  have hs3 := adaFisher_c3_l2_variation_le (μ := μ) hv_meas hη₀ hη hc_min hv_lo hmono T
  have hc1 := mul_le_mul_of_nonneg_left hs1 (Optimization.adamDiagC₁_nonneg hsmooth.nonneg hβ_lt)
  have hc2 := mul_le_mul_of_nonneg_left hs2 (Optimization.adamDiagC₂_nonneg (G := lamGrad) hβ_lt)
  have hc3 := mul_le_mul_of_nonneg_left hs3
    (Optimization.adamDiagC₃_nonneg (β_max := β_max) (G := lamGrad) hsmooth.nonneg)
  have halg : Optimization.adamDiagC₁ L β_max *
          ((η₀ ^ 2 * lamGrad ^ 2 / c_min ^ 2) * (1 + Real.log (T : ℝ))) +
        Optimization.adamDiagC₂ β_max lamGrad * ((Fintype.card ι : ℝ) * (η₀ / c_min)) +
        Optimization.adamDiagC₃ L β_max lamGrad * ((Fintype.card ι : ℝ) * (η₀ / c_min) ^ 2) +
        Optimization.adamDiagInitBound μ J (θ 0) J_min β_max c_min lamGrad (η 1) =
      (Optimization.adamDiagC₁ L β_max / c_min ^ 2) * η₀ ^ 2 * lamGrad ^ 2 *
          (1 + Real.log (T : ℝ)) +
        (Optimization.adamDiagC₂ β_max lamGrad / c_min) * (Fintype.card ι : ℝ) * η₀ +
        (Optimization.adamDiagC₃ L β_max lamGrad / c_min ^ 2) * (Fintype.card ι : ℝ) * η₀ ^ 2 +
        Optimization.adamDiagInitBound μ J (θ 0) J_min β_max c_min lamGrad η₀ := by
    rw [hη1, Optimization.adamDiagInitBound_def]; field_simp [hc_min.ne']
  linarith

/-- Appendix A Eq. (`eq:bound_2`) (`Appendix_A.tex`, lines 143–148): lower bound on the expected
weighted gradient sum in terms of `min_{t ∈ [T]} E[‖∇J(θ^{(t)})‖²]`. -/
theorem adaFisher_lhs_lower_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : EuclideanSpace ℝ ι → ℝ} {gradJ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {L : ℝ} (hsmooth : HasLipschitzGrad L J gradJ) (hL : 0 < L)
    {θ g v : ℕ → Ω → EuclideanSpace ℝ ι} {η β : ℕ → ℝ} {η₀ c_min lamGrad : ℝ}
    (hη₀ : 0 < η₀) (hη : ∀ t, 1 ≤ t → η t = η₀ / Real.sqrt (t : ℝ))
    (hstep : ∀ t ω, θ (t + 1) ω = Optimization.diagPrecondStep (η t)
      (Optimization.adamMomentumSeq β g t ω) (v t ω) (θ t ω))
    (hθ₀_meas : Measurable (θ 0)) (hg_meas : ∀ t, Measurable (g t))
    (hv_meas : ∀ t, Measurable (v t)) (hc_min : 0 < c_min)
    (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j)
    (hv_hi : ∀ t, 1 ≤ t → ∀ ω j, v t ω j ≤ L)
    (hgrad_bd : ∀ t, 1 ≤ t → ∀ ω, ‖gradJ (θ t ω)‖ ≤ lamGrad)
    {T : ℕ} (hT : 1 ≤ T) :
    (η₀ * Real.sqrt (T : ℝ) / L) *
        (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT) (fun t ↦ ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ) ≤
      ∫ ω, ∑ t ∈ Finset.Icc 1 T, η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j ∂μ := by
  have hθ_meas := measurable_theta_of_step hstep hθ₀_meas hg_meas hv_meas
  have hη_pos : ∀ t, 1 ≤ t → 0 < η t := fun t ht ↦
    hη t ht ▸ div_pos hη₀ (Real.sqrt_pos.mpr (by exact_mod_cast ht))
  have hint_w := integrable_weighted_grad μ hsmooth.continuous_grad.measurable hθ_meas hv_meas η
    hc_min hv_lo hgrad_bd T
  have hint_grad : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ‖gradJ (θ t ω)‖ ^ 2) μ := fun t ht ↦
    integrable_of_measurable_bounded
      ((continuous_norm.measurable.comp (hsmooth.continuous_grad.measurable.comp
        (hθ_meas t))).pow_const 2) (M := lamGrad ^ 2) fun ω ↦ by
      rw [abs_sq]
      exact sq_le_sq'
        (by linarith [norm_nonneg (gradJ (θ t ω)), hgrad_bd t (Finset.mem_Icc.mp ht).1 ω])
        (hgrad_bd t (Finset.mem_Icc.mp ht).1 ω)
  rw [integral_finsetSum _ hint_w]
  have hterm_low : ∀ t ∈ Finset.Icc 1 T,
      (η₀ / (L * Real.sqrt (T : ℝ))) * ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ ≤
        ∫ ω, η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j ∂μ := fun t ht ↦ by
    have hm := Finset.mem_Icc.mp ht
    rw [← integral_const_mul]
    refine integral_mono ((hint_grad t ht).const_mul _) (hint_w t ht) fun ω ↦ ?_
    have hη_ge : η₀ / Real.sqrt (T : ℝ) ≤ η t := by
      rw [hη t hm.1]; exact div_le_div_of_nonneg_left hη₀.le
        (Real.sqrt_pos.mpr (by exact_mod_cast hm.1)) (Real.sqrt_le_sqrt (by exact_mod_cast hm.2))
    have hsum_ge : (1 / L) * ‖gradJ (θ t ω)‖ ^ 2 ≤ ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (hc_min.trans_le (hv_lo t hm.1 ω j))
        (hv_hi t hm.1 ω j)
    have hmul := mul_le_mul hη_ge hsum_ge
      (mul_nonneg (one_div_nonneg.mpr hL.le) (sq_nonneg _)) (hη_pos t hm.1).le
    linarith [show (η₀ / Real.sqrt (T : ℝ)) * ((1 / L) * ‖gradJ (θ t ω)‖ ^ 2) =
      (η₀ / (L * Real.sqrt (T : ℝ))) * ‖gradJ (θ t ω)‖ ^ 2 by ring]
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  let mInf := (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
    (fun t ↦ ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ)
  have hsum2 : (T : ℝ) * ((η₀ / (L * Real.sqrt (T : ℝ))) * mInf) ≤
      ∑ t ∈ Finset.Icc 1 T, (η₀ / (L * Real.sqrt (T : ℝ))) * ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ := by
    have hconst : (∑ _t ∈ Finset.Icc 1 T, (η₀ / (L * Real.sqrt (T : ℝ))) * mInf) =
        (T : ℝ) * ((η₀ / (L * Real.sqrt (T : ℝ))) * mInf) := by
      rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]
    rw [← hconst]
    exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
      (Finset.inf'_le (fun s ↦ ∫ ω, ‖gradJ (θ s ω)‖ ^ 2 ∂μ) ht) (by positivity)
  have halg : (T : ℝ) * ((η₀ / (L * Real.sqrt (T : ℝ))) * mInf) =
      (η₀ * Real.sqrt (T : ℝ) / L) * mInf := by
    field_simp [hη₀.ne', hsqrtT_pos.ne', hL.ne']; rw [Real.sq_sqrt hT_pos.le]
  linarith [Finset.sum_le_sum hterm_low]

end AppendixABounds

/-! ### Section 2: Proposition 4.3.2 (`prop:non-convex`, `eq:gradient_bound`) -/

section PropNonConvex

/-- Proposition 4.3.2 (`\label{prop:non-convex}`, `eq:gradient_bound`) for a general diagonal
preconditioner `F_D : ℕ → Ω → EuclideanSpace ℝ (Fin d)` (`0 < d`): with dimension- and
horizon-independent constants `C₁, C₂, C₃` and `T`-independent constant `C₄`,
`min_{t ∈ [T]} E[‖∇J(θ^{(t)})‖₂²] ≤ (L / √T) * (C₁ η₀² λ² (1 + log T) + C₂ d η₀ + C₃ d η₀² + C₄)`.
-/
theorem prop_nonconvex_general_diag {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} (hd : 0 < d)
    {J : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradJ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L J_min : ℝ} (hsmooth : HasLipschitzGrad L J gradJ) (hJ_lower : ∀ x, J_min ≤ J x)
    {θ g F_D : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {η β : ℕ → ℝ}
    {η₀ β_max c_min lamGrad : ℝ} (hη₀ : 0 < η₀)
    (hη : ∀ t, 1 ≤ t → η t = η₀ / Real.sqrt (t : ℝ))
    (hstep : ∀ t ω, θ (t + 1) ω = Optimization.diagPrecondStep (η t)
      (Optimization.adamMomentumSeq β g t ω) (F_D t ω) (θ t ω))
    (hθ₀_meas : Measurable (θ 0)) (hg_meas : ∀ t, Measurable (g t))
    (hFD_meas : ∀ t, Measurable (F_D t)) (hJ₀_int : Integrable (fun ω ↦ J (θ 0 ω)) μ)
    (hβ0 : ∀ t, 1 ≤ t → 0 ≤ β t) (hβ_anti : ∀ t, 1 ≤ t → β (t + 1) ≤ β t)
    (hβ_le : ∀ t, 1 ≤ t → β t ≤ β_max) (hβ_lt : β_max < 1)
    (hc_min : 0 < c_min) (hlam : 0 < lamGrad)
    (hFD_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ F_D t ω j)
    (hFD_hi : ∀ t, 1 ≤ t → ∀ ω j, F_D t ω j < L)
    (hmono : ∀ t, 2 ≤ t → ∀ ω j, F_D (t - 1) ω j / η (t - 1) ≤ F_D t ω j / η t)
    (hg_bd : ∀ t, 1 ≤ t → ∀ ω, ‖g t ω‖ ≤ lamGrad)
    (hgrad_bd : ∀ t, 1 ≤ t → ∀ ω, ‖gradJ (θ t ω)‖ ≤ lamGrad)
    (hIndep : ∀ t, 2 ≤ t → IndepFun (fun ω ↦ (θ t ω, F_D (t - 1) ω))
      (fun ω ↦ g t ω - gradJ (θ t ω)) μ)
    (hMean : ∀ t, 2 ≤ t → ∀ j, ∫ ω, (g t ω j - gradJ (θ t ω) j) ∂μ = 0) :
    let C₁ : ℝ := Optimization.adamCorC₁ L β_max c_min η₀
    let C₂ : ℝ := Optimization.adamCorC₂ β_max c_min lamGrad η₀
    let C₃ : ℝ := Optimization.adamCorC₃ L β_max c_min lamGrad η₀
    let C₄ : ℝ := Optimization.adamCorC₄ μ J (θ 0) J_min β_max c_min lamGrad η₀
    ∀ T : ℕ, (hT : 1 ≤ T) →
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT) (fun t ↦ ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ) ≤
        (L / Real.sqrt (T : ℝ)) *
          (C₁ * η₀ ^ 2 * lamGrad ^ 2 * (1 + Real.log (T : ℝ)) +
            C₂ * (d : ℝ) * η₀ + C₃ * (d : ℝ) * η₀ ^ 2 + C₄) := by
  intro C₁ C₂ C₃ C₄ T hT
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hΩ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure μ
  have hL : 0 < L := hc_min.trans_le
    ((hFD_lo 1 le_rfl (Classical.arbitrary Ω) ⟨0, hd⟩).trans
      (hFD_hi 1 le_rfl (Classical.arbitrary Ω) ⟨0, hd⟩).le)
  have hFD_le : ∀ t, 1 ≤ t → ∀ ω j, F_D t ω j ≤ L := fun t ht ω j ↦ (hFD_hi t ht ω j).le
  have hlhs := adaFisher_lhs_lower_bound (μ := μ) hsmooth hL hη₀ hη hstep hθ₀_meas hg_meas
    hFD_meas hc_min hFD_lo hFD_le hgrad_bd hT
  have hrhs := adaFisher_combined_rhs_le (μ := μ) hsmooth hJ_lower hη₀ hη hstep hθ₀_meas hg_meas
    hFD_meas hJ₀_int hβ0 hβ_anti hβ_le hβ_lt hc_min hlam.le hFD_lo hmono hg_bd hgrad_bd hIndep
    hMean hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hm := mul_le_mul_of_nonneg_left (hlhs.trans hrhs)
    (by positivity : 0 ≤ L / (η₀ * Real.sqrt (T : ℝ)))
  have hleft_eq : (L / (η₀ * Real.sqrt (T : ℝ))) * ((η₀ * Real.sqrt (T : ℝ) / L) *
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT) (fun t ↦ ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ)) =
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT) (fun t ↦ ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ) := by
    field_simp [hη₀.ne', hsqrtT_pos.ne', hL.ne']
  have hright_eq : (L / (η₀ * Real.sqrt (T : ℝ))) *
        ((Optimization.adamDiagC₁ L β_max / c_min ^ 2) * η₀ ^ 2 * lamGrad ^ 2 *
            (1 + Real.log (T : ℝ)) +
          (Optimization.adamDiagC₂ β_max lamGrad / c_min) * (Fintype.card (Fin d) : ℝ) * η₀ +
          (Optimization.adamDiagC₃ L β_max lamGrad / c_min ^ 2) *
            (Fintype.card (Fin d) : ℝ) * η₀ ^ 2 +
          Optimization.adamDiagInitBound μ J (θ 0) J_min β_max c_min lamGrad η₀) =
      (L / Real.sqrt (T : ℝ)) *
        (C₁ * η₀ ^ 2 * lamGrad ^ 2 * (1 + Real.log (T : ℝ)) +
          C₂ * (d : ℝ) * η₀ + C₃ * (d : ℝ) * η₀ ^ 2 + C₄) := by
    simp only [C₁, C₂, C₃, C₄, Fintype.card_fin, Optimization.adamCorC₁_def,
      Optimization.adamCorC₂_def, Optimization.adamCorC₃_def, Optimization.adamCorC₄_def]
    field_simp [hη₀.ne', hsqrtT_pos.ne', hc_min.ne']
  linarith

/-- Proposition 4.3.2 specialized to **AdaFisher's Eq. (`eq:FIMDiag`) diagonal block-Kronecker
preconditioner** `(efficientFIM (H t ω) (S t ω) lamReg).diag`: Proposition 3.3.2
(`efficientFIM_diag_mem_Icc`) automatically supplies both `lamReg ≤ F_D t ω ij` (`c_min = lamReg`)
and `F_D t ω ij ≤ 1 + lamReg < L` (`‖F̃_D^{(t)}‖_∞ < L`) when `0 < lamReg` and `1 + lamReg < L`.
-/
theorem prop_nonconvex_adaFisher_efficientFIM {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Nonempty m] [DecidableEq m] [Fintype n] [Nonempty n] [DecidableEq n]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : EuclideanSpace ℝ (m × n) → ℝ}
    {gradJ : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n)}
    {L J_min lamReg : ℝ} (hsmooth : HasLipschitzGrad L J gradJ) (hJ_lower : ∀ x, J_min ≤ J x)
    (hlamReg : 0 < lamReg) (hL_hi : 1 + lamReg < L)
    (H : ℕ → Ω → Matrix m m ℝ) (S : ℕ → Ω → Matrix n n ℝ)
    {θ g : ℕ → Ω → EuclideanSpace ℝ (m × n)} {η β : ℕ → ℝ} {η₀ β_max lamGrad : ℝ}
    (hη₀ : 0 < η₀) (hη : ∀ t, 1 ≤ t → η t = η₀ / Real.sqrt (t : ℝ))
    (F_D : ℕ → Ω → EuclideanSpace ℝ (m × n))
    (hFD : ∀ t ω, F_D t ω = WithLp.toLp 2 (efficientFIM (H t ω) (S t ω) lamReg).diag)
    (hstep : ∀ t ω, θ (t + 1) ω = Optimization.diagPrecondStep (η t)
      (Optimization.adamMomentumSeq β g t ω) (F_D t ω) (θ t ω))
    (hθ₀_meas : Measurable (θ 0)) (hg_meas : ∀ t, Measurable (g t))
    (hH_meas : ∀ t, Measurable (H t)) (hS_meas : ∀ t, Measurable (S t))
    (hJ₀_int : Integrable (fun ω ↦ J (θ 0 ω)) μ)
    (hβ0 : ∀ t, 1 ≤ t → 0 ≤ β t) (hβ_anti : ∀ t, 1 ≤ t → β (t + 1) ≤ β t)
    (hβ_le : ∀ t, 1 ≤ t → β t ≤ β_max) (hβ_lt : β_max < 1) (hlam : 0 < lamGrad)
    (hmono : ∀ t, 2 ≤ t → ∀ ω ij,
      F_D (t - 1) ω ij / η (t - 1) ≤ F_D t ω ij / η t)
    (hg_bd : ∀ t, 1 ≤ t → ∀ ω, ‖g t ω‖ ≤ lamGrad)
    (hgrad_bd : ∀ t, 1 ≤ t → ∀ ω, ‖gradJ (θ t ω)‖ ≤ lamGrad)
    (hIndep : ∀ t, 2 ≤ t → IndepFun (fun ω ↦ (θ t ω, F_D (t - 1) ω))
      (fun ω ↦ g t ω - gradJ (θ t ω)) μ)
    (hMean : ∀ t, 2 ≤ t → ∀ ij, ∫ ω, (g t ω ij - gradJ (θ t ω) ij) ∂μ = 0) :
    let d : ℕ := Fintype.card (m × n)
    let C₁ : ℝ := Optimization.adamCorC₁ L β_max lamReg η₀
    let C₂ : ℝ := Optimization.adamCorC₂ β_max lamReg lamGrad η₀
    let C₃ : ℝ := Optimization.adamCorC₃ L β_max lamReg lamGrad η₀
    let C₄ : ℝ := Optimization.adamCorC₄ μ J (θ 0) J_min β_max lamReg lamGrad η₀
    ∀ T : ℕ, (hT : 1 ≤ T) →
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT) (fun t ↦ ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ) ≤
        (L / Real.sqrt (T : ℝ)) *
          (C₁ * η₀ ^ 2 * lamGrad ^ 2 * (1 + Real.log (T : ℝ)) +
            C₂ * (d : ℝ) * η₀ + C₃ * (d : ℝ) * η₀ ^ 2 + C₄) := by
  intro d C₁ C₂ C₃ C₄ T hT
  have hFD_meas : ∀ t, Measurable (F_D t) := fun t ↦ by
    have heq : F_D t = fun ω ↦ WithLp.toLp 2 (efficientFIM (H t ω) (S t ω) lamReg).diag :=
      funext (hFD t)
    rw [heq]; exact measurable_efficientFIM_diag (hH_meas t) (hS_meas t) lamReg
  have hFD_lo : ∀ t, 1 ≤ t → ∀ ω ij, lamReg ≤ F_D t ω ij := fun t _ ω ij ↦ by
    rw [hFD t ω]; exact (efficientFIM_diag_mem_Icc (H t ω) (S t ω) lamReg ij).1
  have hFD_hi : ∀ t, 1 ≤ t → ∀ ω ij, F_D t ω ij < L := fun t _ ω ij ↦ by
    rw [hFD t ω]
    exact (efficientFIM_diag_mem_Icc (H t ω) (S t ω) lamReg ij).2.trans_lt hL_hi
  have hFD_le : ∀ t, 1 ≤ t → ∀ ω ij, F_D t ω ij ≤ L := fun t ht ω ij ↦ (hFD_hi t ht ω ij).le
  have hL : 0 < L := hlamReg.trans (by linarith)
  have hlhs := adaFisher_lhs_lower_bound (μ := μ) hsmooth hL hη₀ hη hstep hθ₀_meas hg_meas
    hFD_meas hlamReg hFD_lo hFD_le hgrad_bd hT
  have hrhs := adaFisher_combined_rhs_le (μ := μ) hsmooth hJ_lower hη₀ hη hstep hθ₀_meas hg_meas
    hFD_meas hJ₀_int hβ0 hβ_anti hβ_le hβ_lt hlamReg hlam.le hFD_lo hmono hg_bd hgrad_bd hIndep
    hMean hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hm := mul_le_mul_of_nonneg_left (hlhs.trans hrhs)
    (by positivity : 0 ≤ L / (η₀ * Real.sqrt (T : ℝ)))
  have hleft_eq : (L / (η₀ * Real.sqrt (T : ℝ))) * ((η₀ * Real.sqrt (T : ℝ) / L) *
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT) (fun t ↦ ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ)) =
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT) (fun t ↦ ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ) := by
    field_simp [hη₀.ne', hsqrtT_pos.ne', hL.ne']
  have hright_eq : (L / (η₀ * Real.sqrt (T : ℝ))) *
        ((Optimization.adamDiagC₁ L β_max / lamReg ^ 2) * η₀ ^ 2 * lamGrad ^ 2 *
            (1 + Real.log (T : ℝ)) +
          (Optimization.adamDiagC₂ β_max lamGrad / lamReg) * (d : ℝ) * η₀ +
          (Optimization.adamDiagC₃ L β_max lamGrad / lamReg ^ 2) * (d : ℝ) * η₀ ^ 2 +
          Optimization.adamDiagInitBound μ J (θ 0) J_min β_max lamReg lamGrad η₀) =
      (L / Real.sqrt (T : ℝ)) *
        (C₁ * η₀ ^ 2 * lamGrad ^ 2 * (1 + Real.log (T : ℝ)) +
          C₂ * (d : ℝ) * η₀ + C₃ * (d : ℝ) * η₀ ^ 2 + C₄) := by
    simp only [C₁, C₂, C₃, C₄, Optimization.adamCorC₁_def, Optimization.adamCorC₂_def,
      Optimization.adamCorC₃_def, Optimization.adamCorC₄_def]
    field_simp [hη₀.ne', hsqrtT_pos.ne', hlamReg.ne']
  linarith

/-- Specialization of Proposition 4.3.2 to **Table 4.1 / Algorithm 1 bias-corrected AdaFisher**
with constant first-moment decay `0 ≤ β₁ < 1`: replacing `η t` by
`Optimization.biasCorrectedStepSeq β₁ η t = η t / (1 - β₁ ^ t)` preserves monotonicity of
`F_D / η` (`Optimization.div_biasCorrectedStepSeq_mono`) and bounds `min_{t ∈ [T]} E[‖∇J‖²]`
at rate `O((1 + log T) / √T)`. -/
theorem prop_nonconvex_adaFisher_biasCorrected {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Nonempty m] [DecidableEq m] [Fintype n] [Nonempty n] [DecidableEq n]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : EuclideanSpace ℝ (m × n) → ℝ}
    {gradJ : EuclideanSpace ℝ (m × n) → EuclideanSpace ℝ (m × n)}
    {L J_min lamReg : ℝ} (hsmooth : HasLipschitzGrad L J gradJ) (hJ_lower : ∀ x, J_min ≤ J x)
    (hlamReg : 0 < lamReg) (hL_hi : 1 + lamReg < L)
    (H : ℕ → Ω → Matrix m m ℝ) (S : ℕ → Ω → Matrix n n ℝ)
    {θ g : ℕ → Ω → EuclideanSpace ℝ (m × n)} {η : ℕ → ℝ} {η₀ β₁ lamGrad : ℝ}
    (hη₀ : 0 < η₀) (hη : ∀ t, 1 ≤ t → η t = η₀ / Real.sqrt (t : ℝ))
    (hβ₁0 : 0 ≤ β₁) (hβ₁lt : β₁ < 1)
    (F_D : ℕ → Ω → EuclideanSpace ℝ (m × n))
    (hFD : ∀ t ω, F_D t ω = WithLp.toLp 2 (efficientFIM (H t ω) (S t ω) lamReg).diag)
    (hstep : ∀ t ω, θ (t + 1) ω = Optimization.diagPrecondStep
      (Optimization.biasCorrectedStepSeq β₁ η t)
      (Optimization.adamMomentumSeq (fun _ ↦ β₁) g t ω) (F_D t ω) (θ t ω))
    (hθ₀_meas : Measurable (θ 0)) (hg_meas : ∀ t, Measurable (g t))
    (hH_meas : ∀ t, Measurable (H t)) (hS_meas : ∀ t, Measurable (S t))
    (hJ₀_int : Integrable (fun ω ↦ J (θ 0 ω)) μ) (hlam : 0 < lamGrad)
    (hmono : ∀ t, 2 ≤ t → ∀ ω ij,
      F_D (t - 1) ω ij / η (t - 1) ≤ F_D t ω ij / η t)
    (hg_bd : ∀ t, 1 ≤ t → ∀ ω, ‖g t ω‖ ≤ lamGrad)
    (hgrad_bd : ∀ t, 1 ≤ t → ∀ ω, ‖gradJ (θ t ω)‖ ≤ lamGrad)
    (hIndep : ∀ t, 2 ≤ t → IndepFun (fun ω ↦ (θ t ω, F_D (t - 1) ω))
      (fun ω ↦ g t ω - gradJ (θ t ω)) μ)
    (hMean : ∀ t, 2 ≤ t → ∀ ij, ∫ ω, (g t ω ij - gradJ (θ t ω) ij) ∂μ = 0) :
    let d : ℕ := Fintype.card (m × n)
    let η_hat₀ : ℝ := η₀ / (1 - β₁)
    let C₁ : ℝ := Optimization.adamCorC₁ L β₁ lamReg η_hat₀
    let C₂ : ℝ := Optimization.adamCorC₂ β₁ lamReg lamGrad η_hat₀
    let C₃ : ℝ := Optimization.adamCorC₃ L β₁ lamReg lamGrad η_hat₀
    let C₄ : ℝ := Optimization.adamCorC₄ μ J (θ 0) J_min β₁ lamReg lamGrad η_hat₀
    ∀ T : ℕ, (hT : 1 ≤ T) →
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT) (fun t ↦ ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ) ≤
        ((L / (1 - β₁)) / Real.sqrt (T : ℝ)) *
          (C₁ * η_hat₀ ^ 2 * lamGrad ^ 2 * (1 + Real.log (T : ℝ)) +
            C₂ * (d : ℝ) * η_hat₀ + C₃ * (d : ℝ) * η_hat₀ ^ 2 + C₄) := by
  intro d η_hat₀ C₁ C₂ C₃ C₄ T hT
  let η_bc : ℕ → ℝ := Optimization.biasCorrectedStepSeq β₁ η
  have h1β : 0 < 1 - β₁ := sub_pos.mpr hβ₁lt
  have hη_pos : ∀ t, 1 ≤ t → 0 < η t := fun t ht ↦
    hη t ht ▸ div_pos hη₀ (Real.sqrt_pos.mpr (by exact_mod_cast ht))
  have hη_bc_pos : ∀ t, 1 ≤ t → 0 < η_bc t := fun t ht ↦
    Optimization.biasCorrectedStepSeq_pos hβ₁0 hβ₁lt ht (hη_pos t ht)
  have hη_bc_ge : ∀ t, 1 ≤ t → η t ≤ η_bc t := fun t ht ↦
    Optimization.le_biasCorrectedStepSeq hβ₁0 hβ₁lt ht (hη_pos t ht).le
  have hη_bc_le : ∀ t, 1 ≤ t → η_bc t ≤ η t / (1 - β₁) := fun t ht ↦
    Optimization.biasCorrectedStepSeq_le hβ₁0 hβ₁lt ht (hη_pos t ht).le
  have hη_bc1 : η_bc 1 = η_hat₀ := by
    simp [η_bc, η_hat₀, hη 1 le_rfl]
  have hη_bc_mono : ∀ t, 2 ≤ t → ∀ ω ij,
      F_D (t - 1) ω ij / η_bc (t - 1) ≤ F_D t ω ij / η_bc t := fun t ht ω ij ↦ by
    refine Optimization.div_biasCorrectedStepSeq_mono hβ₁0 hβ₁lt ht ?_
      (hη_pos (t - 1) (by omega)) (hmono t ht ω ij)
    rw [hFD (t - 1) ω]
    exact hlamReg.le.trans (efficientFIM_diag_mem_Icc (H (t - 1) ω) (S (t - 1) ω) lamReg ij).1
  have hFD_meas : ∀ t, Measurable (F_D t) := fun t ↦ by
    have heq : F_D t = fun ω ↦ WithLp.toLp 2 (efficientFIM (H t ω) (S t ω) lamReg).diag :=
      funext (hFD t)
    rw [heq]; exact measurable_efficientFIM_diag (hH_meas t) (hS_meas t) lamReg
  have hFD_lo : ∀ t, 1 ≤ t → ∀ ω ij, lamReg ≤ F_D t ω ij := fun t _ ω ij ↦ by
    rw [hFD t ω]; exact (efficientFIM_diag_mem_Icc (H t ω) (S t ω) lamReg ij).1
  have hFD_hi : ∀ t, 1 ≤ t → ∀ ω ij, F_D t ω ij ≤ 1 + lamReg := fun t _ ω ij ↦ by
    rw [hFD t ω]; exact (efficientFIM_diag_mem_Icc (H t ω) (S t ω) lamReg ij).2
  have hθ_meas := measurable_theta_of_step hstep hθ₀_meas hg_meas hFD_meas
  have hbase := adaFisher_weighted_grad_upper_bound hsmooth hJ_lower hstep hθ₀_meas hg_meas hFD_meas
    hJ₀_int (fun _ _ ↦ hβ₁0) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hβ₁lt hlamReg hlam.le
    hη_bc_pos hFD_lo hη_bc_mono hg_bd hgrad_bd hIndep hMean T
  have hs1 : ∫ ω, ∑ t ∈ Finset.Icc 1 T, ∑ j : m × n, (η_bc t * g t ω j / F_D t ω j) ^ 2 ∂μ ≤
      (η_hat₀ ^ 2 * lamGrad ^ 2 / lamReg ^ 2) * (1 + Real.log (T : ℝ)) := by
    have hint := integrable_sum_sq_div μ hg_meas hFD_meas η_bc hlamReg hlam.le
      hη_bc_pos hFD_lo hg_bd T
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul] using integral_mono hint
      (integrable_const ((η_hat₀ ^ 2 * lamGrad ^ 2 / lamReg ^ 2) * (1 + Real.log (T : ℝ))))
      fun ω ↦ by
        have hterm : ∀ t ∈ Finset.Icc 1 T, ∑ j : m × n, (η_bc t * g t ω j / F_D t ω j) ^ 2 ≤
            (η_hat₀ ^ 2 * lamGrad ^ 2 / lamReg ^ 2) * ((1 : ℝ) / (t : ℝ)) := fun t ht ↦ by
          simp only [Finset.mem_Icc] at ht
          have hcoord : ∀ j : m × n, (η_bc t * g t ω j / F_D t ω j) ^ 2 ≤
              (η_bc t / lamReg) ^ 2 * (g t ω j) ^ 2 := fun j ↦ by
            have hvpos := hlamReg.trans_le (hFD_lo t ht.1 ω j)
            rw [show (η_bc t * g t ω j / F_D t ω j) ^ 2 =
                (η_bc t / F_D t ω j) ^ 2 * (g t ω j) ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (div_nonneg (hη_bc_pos t ht.1).le hvpos.le)
                (div_le_div_of_nonneg_left (hη_bc_pos t ht.1).le hlamReg (hFD_lo t ht.1 ω j)) 2)
              (sq_nonneg _)
          have hsum : ∑ j : m × n, (η_bc t * g t ω j / F_D t ω j) ^ 2 ≤
              ∑ j : m × n, (η_bc t / lamReg) ^ 2 * (g t ω j) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hcoord j
          rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq] at hsum
          have hle := hsum.trans (mul_le_mul_of_nonneg_left
            (sq_le_sq' (by linarith [norm_nonneg (g t ω)]) (hg_bd t ht.1 ω)) (sq_nonneg _))
          have hη_sq : (η_bc t / lamReg) ^ 2 ≤ (η_hat₀ / Real.sqrt (t : ℝ) / lamReg) ^ 2 := by
            refine pow_le_pow_left₀ (div_nonneg (hη_bc_pos t ht.1).le hlamReg.le) ?_ 2
            refine div_le_div_of_nonneg_right ?_ hlamReg.le
            calc η_bc t ≤ η t / (1 - β₁) := hη_bc_le t ht.1
              _ = η_hat₀ / Real.sqrt (t : ℝ) := by rw [hη t ht.1]; simp only [η_hat₀]; ring
          have hmul2 := hle.trans (mul_le_mul_of_nonneg_right hη_sq (sq_nonneg lamGrad))
          have halg : (η_hat₀ / Real.sqrt (t : ℝ) / lamReg) ^ 2 * lamGrad ^ 2 =
              (η_hat₀ ^ 2 * lamGrad ^ 2 / lamReg ^ 2) * ((1 : ℝ) / (t : ℝ)) := by
            rw [div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg t)]; ring
          exact hmul2.trans_eq halg
        exact (Finset.sum_le_sum hterm).trans (by
          rw [← Finset.mul_sum]
          have hpos : 0 ≤ η_hat₀ ^ 2 * lamGrad ^ 2 / lamReg ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left (Optimization.sum_inv_nat_le_one_add_log hT) hpos)
  have hs2 : ∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : m × n,
        |η_bc t / F_D t ω j - η_bc (t - 1) / F_D (t - 1) ω j| ∂μ ≤
      (d : ℝ) * (η_hat₀ / lamReg) := by
    have hint := integrable_sum_l1_var μ hFD_meas η_bc hlamReg hη_bc_pos hFD_lo T
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul] using integral_mono hint (integrable_const ((d : ℝ) * (η_hat₀ / lamReg)))
      fun ω ↦ by simpa only [hη_bc1, d] using
        Optimization.sum_effectiveStep_l1_le η_bc F_D hlamReg hη_bc_pos hFD_lo hη_bc_mono T ω
  have hs3 : ∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : m × n,
        (η_bc t / F_D t ω j - η_bc (t - 1) / F_D (t - 1) ω j) ^ 2 ∂μ ≤
      (d : ℝ) * (η_hat₀ / lamReg) ^ 2 := by
    have hint := integrable_sum_l2_var μ hFD_meas η_bc hlamReg hη_bc_pos hFD_lo T
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul] using integral_mono hint (integrable_const ((d : ℝ) * (η_hat₀ / lamReg) ^ 2))
      fun ω ↦ by simpa only [hη_bc1, d] using
        Optimization.sum_effectiveStep_l2_sq_le η_bc F_D hlamReg hη_bc_pos hFD_lo hη_bc_mono T ω
  have hL : 0 < L := hlamReg.trans (by linarith)
  have hint_w := integrable_weighted_grad μ hsmooth.continuous_grad.measurable hθ_meas hFD_meas
    η_bc hlamReg hFD_lo hgrad_bd T
  have hint_grad : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ‖gradJ (θ t ω)‖ ^ 2) μ := fun t ht ↦
    integrable_of_measurable_bounded
      ((continuous_norm.measurable.comp (hsmooth.continuous_grad.measurable.comp
        (hθ_meas t))).pow_const 2) (M := lamGrad ^ 2) fun ω ↦ by
      rw [abs_sq]; exact sq_le_sq' (by linarith [norm_nonneg (gradJ (θ t ω))])
        (hgrad_bd t (Finset.mem_Icc.mp ht).1 ω)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  let mInf := (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
    (fun t ↦ ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ)
  have hlhs_low : (η₀ * Real.sqrt (T : ℝ) / L) * mInf ≤
      ∫ ω, ∑ t ∈ Finset.Icc 1 T, η_bc t * ∑ j : m × n, gradJ (θ t ω) j ^ 2 / F_D t ω j ∂μ := by
    rw [integral_finsetSum _ hint_w]
    have hterm_low : ∀ t ∈ Finset.Icc 1 T,
        (η₀ / (L * Real.sqrt (T : ℝ))) * ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ ≤
          ∫ ω, η_bc t * ∑ j : m × n, gradJ (θ t ω) j ^ 2 / F_D t ω j ∂μ := fun t ht ↦ by
      have hm := Finset.mem_Icc.mp ht
      rw [← integral_const_mul]
      refine integral_mono ((hint_grad t ht).const_mul _) (hint_w t ht) fun ω ↦ ?_
      have hη_ge : η₀ / Real.sqrt (T : ℝ) ≤ η_bc t := by
        calc η₀ / Real.sqrt (T : ℝ) ≤ η t := by
              rw [hη t hm.1]; exact div_le_div_of_nonneg_left hη₀.le
                (Real.sqrt_pos.mpr (by exact_mod_cast hm.1))
                (Real.sqrt_le_sqrt (by exact_mod_cast hm.2))
          _ ≤ η_bc t := hη_bc_ge t hm.1
      have hsum_ge : (1 / L) * ‖gradJ (θ t ω)‖ ^ 2 ≤
          ∑ j : m × n, gradJ (θ t ω) j ^ 2 / F_D t ω j := by
        rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (hlamReg.trans_le (hFD_lo t hm.1 ω j))
          ((hFD_hi t hm.1 ω j).trans hL_hi.le)
      have hmul := mul_le_mul hη_ge hsum_ge
        (mul_nonneg (one_div_nonneg.mpr hL.le) (sq_nonneg _)) (hη_bc_pos t hm.1).le
      linarith [show (η₀ / Real.sqrt (T : ℝ)) * ((1 / L) * ‖gradJ (θ t ω)‖ ^ 2) =
        (η₀ / (L * Real.sqrt (T : ℝ))) * ‖gradJ (θ t ω)‖ ^ 2 by ring]
    have hsum2 : (T : ℝ) * ((η₀ / (L * Real.sqrt (T : ℝ))) * mInf) ≤
        ∑ t ∈ Finset.Icc 1 T, (η₀ / (L * Real.sqrt (T : ℝ))) * ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ := by
      have hconst : (∑ _t ∈ Finset.Icc 1 T, (η₀ / (L * Real.sqrt (T : ℝ))) * mInf) =
          (T : ℝ) * ((η₀ / (L * Real.sqrt (T : ℝ))) * mInf) := by
        rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]
      rw [← hconst]
      exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
        (Finset.inf'_le (fun s ↦ ∫ ω, ‖gradJ (θ s ω)‖ ^ 2 ∂μ) ht) (by positivity)
    have halg : (T : ℝ) * ((η₀ / (L * Real.sqrt (T : ℝ))) * mInf) =
        (η₀ * Real.sqrt (T : ℝ) / L) * mInf := by
      field_simp [hη₀.ne', hsqrtT_pos.ne', hL.ne']; rw [Real.sq_sqrt hT_pos.le]
    linarith [Finset.sum_le_sum hterm_low]
  have hc1 := mul_le_mul_of_nonneg_left hs1 (Optimization.adamDiagC₁_nonneg hsmooth.nonneg hβ₁lt)
  have hc2 := mul_le_mul_of_nonneg_left hs2 (Optimization.adamDiagC₂_nonneg (G := lamGrad) hβ₁lt)
  have hc3 := mul_le_mul_of_nonneg_left hs3
    (Optimization.adamDiagC₃_nonneg (β_max := β₁) (G := lamGrad) hsmooth.nonneg)
  have hrhs_up : ∫ ω, ∑ t ∈ Finset.Icc 1 T, η_bc t *
        ∑ j : m × n, gradJ (θ t ω) j ^ 2 / F_D t ω j ∂μ ≤
      (Optimization.adamDiagC₁ L β₁ / lamReg ^ 2) * η_hat₀ ^ 2 * lamGrad ^ 2 *
          (1 + Real.log (T : ℝ)) +
        (Optimization.adamDiagC₂ β₁ lamGrad / lamReg) * (d : ℝ) * η_hat₀ +
        (Optimization.adamDiagC₃ L β₁ lamGrad / lamReg ^ 2) * (d : ℝ) * η_hat₀ ^ 2 +
        Optimization.adamDiagInitBound μ J (θ 0) J_min β₁ lamReg lamGrad η_hat₀ := by
    have halg : Optimization.adamDiagC₁ L β₁ *
            ((η_hat₀ ^ 2 * lamGrad ^ 2 / lamReg ^ 2) * (1 + Real.log (T : ℝ))) +
          Optimization.adamDiagC₂ β₁ lamGrad * ((d : ℝ) * (η_hat₀ / lamReg)) +
          Optimization.adamDiagC₃ L β₁ lamGrad * ((d : ℝ) * (η_hat₀ / lamReg) ^ 2) +
          Optimization.adamDiagInitBound μ J (θ 0) J_min β₁ lamReg lamGrad (η_bc 1) =
        (Optimization.adamDiagC₁ L β₁ / lamReg ^ 2) * η_hat₀ ^ 2 * lamGrad ^ 2 *
            (1 + Real.log (T : ℝ)) +
          (Optimization.adamDiagC₂ β₁ lamGrad / lamReg) * (d : ℝ) * η_hat₀ +
          (Optimization.adamDiagC₃ L β₁ lamGrad / lamReg ^ 2) * (d : ℝ) * η_hat₀ ^ 2 +
          Optimization.adamDiagInitBound μ J (θ 0) J_min β₁ lamReg lamGrad η_hat₀ := by
      rw [hη_bc1, Optimization.adamDiagInitBound_def]; field_simp [hlamReg.ne']
    linarith
  have hm := mul_le_mul_of_nonneg_left (hlhs_low.trans hrhs_up)
    (by positivity : 0 ≤ L / (η₀ * Real.sqrt (T : ℝ)))
  have hleft_eq : (L / (η₀ * Real.sqrt (T : ℝ))) *
      ((η₀ * Real.sqrt (T : ℝ) / L) * mInf) = mInf := by
    field_simp [hη₀.ne', hsqrtT_pos.ne', hL.ne']
  have hright_eq : (L / (η₀ * Real.sqrt (T : ℝ))) *
        ((Optimization.adamDiagC₁ L β₁ / lamReg ^ 2) * η_hat₀ ^ 2 * lamGrad ^ 2 *
            (1 + Real.log (T : ℝ)) +
          (Optimization.adamDiagC₂ β₁ lamGrad / lamReg) * (d : ℝ) * η_hat₀ +
          (Optimization.adamDiagC₃ L β₁ lamGrad / lamReg ^ 2) * (d : ℝ) * η_hat₀ ^ 2 +
          Optimization.adamDiagInitBound μ J (θ 0) J_min β₁ lamReg lamGrad η_hat₀) =
      ((L / (1 - β₁)) / Real.sqrt (T : ℝ)) *
        (C₁ * η_hat₀ ^ 2 * lamGrad ^ 2 * (1 + Real.log (T : ℝ)) +
          C₂ * (d : ℝ) * η_hat₀ + C₃ * (d : ℝ) * η_hat₀ ^ 2 + C₄) := by
    simp only [C₁, C₂, C₃, C₄, η_hat₀, Optimization.adamCorC₁_def, Optimization.adamCorC₂_def,
      Optimization.adamCorC₃_def, Optimization.adamCorC₄_def]
    field_simp [hη₀.ne', hsqrtT_pos.ne', hlamReg.ne', h1β.ne']
  linarith

end PropNonConvex

end Papers.arxiv_2504_20096

end
