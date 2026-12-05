module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Le Corre, Julien Cardinal, Ana
   Bušić, "Moment Constrained Optimal Transport for Thermostatically Controlled Loads",
   arXiv:2508.20059, https://arxiv.org/abs/2508.20059. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20059.Defs
public import Papers.arxiv_2508_20059.DualCalculus
public import Papers.arxiv_2508_20059.DonskerVaradhan
public import Papers.arxiv_2508_20059.Duality
public import Papers.arxiv_2508_20059.DualSmoothness
public import Papers.arxiv_2508_20059.MonteCarlo
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Dual Stochastic Gradient Descent Algorithm for MCOT-C

Formalization of Algorithm 1 (`\label{a:MCOT}`, Section 4.2, `main.tex:445-461`): literal update
`sgdStepLiteral`, sign analysis (`hasDerivAt_rescaledDual_sgdStepLiteral`), dual descent update
`sgdStepAscent`, projected nonnegativity-preserving update `sgdStepProjected`, and unconditional
one-step expected descent bounds on `rescaledDual` (`sgdStepAscent_expected_descent` and
`sgdStepAscent_expected_descent_var`).

## Source correspondence

* `main.tex` (`arXiv:2508.20059`), Section 4.2, Algorithm 1
  (`\label{a:MCOT}`, lines 445–461).

## Formalization Notes

* Algorithm 1 (`main.tex:458`) writes `\lambda_{k+1} \gets \lambda_k - \rho_k G_k` due to the
  opposite gradient sign in Proposition 2 (`main.tex:382`); `hasDerivAt_rescaledDual_sgdStepLiteral`
  shows this moves uphill on `rescaledDual`, while `sgdStepAscent` and `sgdStepProjected` step
  in the descent direction `-\nabla \mathcal{J}`.
-/

public section

open MeasureTheory Filter Real Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace Papers.arxiv_2508_20059

private lemma integrable_sum_dualSGD {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_dualSGD {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, ∑ i ∈ s, g i x ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (integral_add (hg a (Finset.mem_insert_self a s)) (integrable_sum_dualSGD fun i hi ↦
      hg i (Finset.mem_insert_of_mem hi))).trans
      (by rw [ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)])

section Algorithm1

variable {A : ℕ}

/-- Literal Algorithm 1 SGD update `\lambda_{k+1} = \lambda_k - \rho_k G_k`
(`main.tex`, Algorithm 1). -/
@[expose] def sgdStepLiteral (lam : Fin A → ℝ) (rho : ℝ) (g : Fin A → ℝ) (a : Fin A) : ℝ :=
  lam a - rho * g a

/-- Unfolding equation for `sgdStepLiteral`. -/
theorem sgdStepLiteral_def (lam : Fin A → ℝ) (rho : ℝ) (g : Fin A → ℝ) (a : Fin A) :
    sgdStepLiteral lam rho g a = lam a - rho * g a := rfl

/-- Sign-corrected dual descent / `\varphi^*`-ascent update `\zeta_{k+1} = \zeta_k + \rho_k G_k`
moving in `-\nabla \mathcal{J}` (`main.tex`, Algorithm 1). -/
@[expose] def sgdStepAscent (lam : Fin A → ℝ) (rho : ℝ) (g : Fin A → ℝ) (a : Fin A) : ℝ :=
  lam a + rho * g a

/-- Unfolding equation for `sgdStepAscent`. -/
theorem sgdStepAscent_def (lam : Fin A → ℝ) (rho : ℝ) (g : Fin A → ℝ) (a : Fin A) :
    sgdStepAscent lam rho g a = lam a + rho * g a := rfl

/-- Sign-corrected projected dual ascent update `\lambda_{k+1,a} = \max(0, \lambda_{k,a} +
\rho_k G_{k,a})` preserving dual nonnegativity `\lambda \in \mathbb{R}_+^A`. -/
@[expose] def sgdStepProjected (lam : Fin A → ℝ) (rho : ℝ) (g : Fin A → ℝ) (a : Fin A) : ℝ :=
  max 0 (lam a + rho * g a)

/-- Unfolding equation for `sgdStepProjected`. -/
theorem sgdStepProjected_def (lam : Fin A → ℝ) (rho : ℝ) (g : Fin A → ℝ) (a : Fin A) :
    sgdStepProjected lam rho g a = max 0 (lam a + rho * g a) := rfl

/-- Every coordinate of `sgdStepProjected` is nonnegative. -/
theorem sgdStepProjected_nonneg (lam : Fin A → ℝ) (rho : ℝ) (g : Fin A → ℝ) (a : Fin A) :
    0 ≤ sgdStepProjected lam rho g a := le_max_left 0 _

/-- Nonexpansive projection bound for `sgdStepProjected` relative to dual-feasible
`\lambda^* \in \mathbb{R}_+^A`. -/
theorem sgdStepProjected_dist_sq_le (lam lamStar : Fin A → ℝ) (hstar : ∀ a, 0 ≤ lamStar a)
    (rho : ℝ) (g : Fin A → ℝ) :
    ∑ a : Fin A, (sgdStepProjected lam rho g a - lamStar a) ^ 2 ≤
      ∑ a : Fin A, (lam a - lamStar a) ^ 2 +
        2 * rho * ∑ a : Fin A, (lam a - lamStar a) * g a +
        rho ^ 2 * ∑ a : Fin A, (g a) ^ 2 := by
  have hcoord : ∀ a : Fin A, (sgdStepProjected lam rho g a - lamStar a) ^ 2 ≤
      (lam a - lamStar a) ^ 2 + 2 * rho * ((lam a - lamStar a) * g a) + rho ^ 2 * (g a) ^ 2 := by
    intro a; change (max 0 (lam a + rho * g a) - lamStar a) ^ 2 ≤ _
    have hproj : (max 0 (lam a + rho * g a) - lamStar a) ^ 2 ≤
        (lam a + rho * g a - lamStar a) ^ 2 := by
      rcases le_total 0 (lam a + rho * g a) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h]; nlinarith [hstar a]
    linarith [show (lam a + rho * g a - lamStar a) ^ 2 =
      (lam a - lamStar a) ^ 2 + 2 * rho * ((lam a - lamStar a) * g a) + rho ^ 2 * (g a) ^ 2 by ring]
  calc ∑ a : Fin A, (sgdStepProjected lam rho g a - lamStar a) ^ 2
      ≤ ∑ a : Fin A, ((lam a - lamStar a) ^ 2 + 2 * rho * ((lam a - lamStar a) * g a) +
          rho ^ 2 * (g a) ^ 2) := Finset.sum_le_sum fun a _ ↦ hcoord a
    _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]

variable {𝒳 𝒳₀ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒳₀]

/-- Unbiasedness of the Algorithm 1 stochastic gradient `G_k` at `\lambda = \varepsilon \zeta`. -/
theorem stochasticGrad_unbiased {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (zeta : Fin A → ℝ) {Y : ℕ → Ω → 𝒳} (hY_meas : ∀ k, Measurable (Y k))
    (hY_map : ∀ k, P.map (Y k) = μ₂) (Z : ℕ) (a : Fin A) :
    ∫ ω, isEstimator initState μ₁ μ₂ c f ε (fun b ↦ ε * zeta b) Y (Z + 1) ω a ∂P =
      ∫ y, f y a ∂gibbsMarginal initState μ₁ μ₂ c f ε (fun b ↦ ε * zeta b) :=
  prop3_isEstimator_unbiased hreg (fun b ↦ ε * zeta b) hY_meas hY_map Z a

/-- Literal Algorithm 1 update `\zeta - t \langle \mu^{\varepsilon\zeta}, f \rangle` has positive
directional derivative `+\|\langle \mu^{\varepsilon\zeta}, f \rangle\|_2^2 \ge 0` on
`rescaledDual` at `t = 0` (`main.tex:458`). -/
theorem hasDerivAt_rescaledDual_sgdStepLiteral {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    (zeta : Fin A → ℝ) :
    let gradF : Fin A → ℝ :=
      fun a ↦ ∫ y, f y a ∂gibbsMarginal initState μ₁ μ₂ c f ε (fun b ↦ ε * zeta b)
    HasDerivAt (fun t : ℝ ↦ rescaledDual initState μ₁ μ₂ c f ε (sgdStepLiteral zeta t gradF))
      (∑ a : Fin A, (gradF a) ^ 2) 0 := by
  intro gradF
  have hpath : HasDerivAt (fun t : ℝ ↦ sgdStepLiteral zeta t gradF) (-gradF) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (-gradF)).const_add zeta
    convert h1 using 1
    · ext t a; simp [sgdStepLiteral, sub_eq_add_neg]
    · simp
  have h0 : sgdStepLiteral zeta 0 gradF = zeta := by ext a; simp [sgdStepLiteral]
  have hf0 : HasFDerivAt (rescaledDual initState μ₁ μ₂ c f ε)
      (rescaledDualGrad initState μ₁ μ₂ c f ε zeta) (sgdStepLiteral zeta 0 gradF) := by
    rw [h0]; exact hasFDerivAt_rescaledDual hreg hlog zeta
  have hcomp := hf0.comp_hasDerivAt 0 hpath
  change HasDerivAt (fun t : ℝ ↦ rescaledDual initState μ₁ μ₂ c f ε
      (sgdStepLiteral zeta t gradF)) ((rescaledDualGrad initState μ₁ μ₂ c f ε zeta) (-gradF)) 0
    at hcomp
  convert hcomp using 1
  rw [rescaledDualGrad_apply hreg]
  have : IsProbabilityMeasure (gibbsMarginal initState μ₁ μ₂ c f ε (fun b ↦ ε * zeta b)) :=
    gibbsMarginal_isProbabilityMeasure hreg _
  obtain ⟨M_f, _, hMf⟩ := hreg.feat_bdd
  have hint : ∀ a : Fin A, Integrable (fun y ↦ (-gradF a) * f y a)
      (gibbsMarginal initState μ₁ μ₂ c f ε (fun b ↦ ε * zeta b)) := fun a ↦
    (Integrable.of_bound ((measurable_pi_apply a).comp hreg.meas_feat).aestronglyMeasurable
      M_f (Filter.Eventually.of_forall fun y ↦ Real.norm_eq_abs _ ▸ hMf y a)).const_mul _
  simp only [Pi.neg_apply]
  rw [integral_finsetSum Finset.univ fun a _ ↦ hint a, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_const_mul]
  dsimp only [gradF]
  ring

/-- Unconditional one-step expected descent of `rescaledDual` under the sign-corrected Algorithm 1
update `sgdStepAscent`, using `rescaledDual_quadratic_upper_bound` with Lipschitz gradient constant
`L = A * M_f^2` (`main.tex`). -/
theorem sgdStepAscent_expected_descent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    (zeta : Fin A → ℝ) {Y : ℕ → Ω → 𝒳} (hY_meas : ∀ k, Measurable (Y k))
    (hY_map : ∀ k, P.map (Y k) = μ₂) (Z : ℕ) (rho : ℝ)
    (hL2 : ∀ a : Fin A, Integrable (fun y ↦ (f y a) ^ 2 *
      importanceWeight initState μ₁ μ₂ c f ε (fun b ↦ ε * zeta b) y)
      (gibbsMarginal initState μ₁ μ₂ c f ε (fun b ↦ ε * zeta b))) :
    ∫ ω, rescaledDual initState μ₁ μ₂ c f ε (sgdStepAscent zeta rho
        (fun a ↦ isEstimator initState μ₁ μ₂ c f ε (fun b ↦ ε * zeta b) Y (Z + 1) ω a)) ∂P ≤
      rescaledDual initState μ₁ μ₂ c f ε zeta - rho * ∑ a : Fin A,
          (∫ y, f y a ∂gibbsMarginal initState μ₁ μ₂ c f ε (fun b ↦ ε * zeta b)) ^ 2 +
        (((A : ℝ) * hreg.feat_bdd.choose ^ 2) / 2) * rho ^ 2 * ∑ a : Fin A,
          ∫ ω, (isEstimator initState μ₁ μ₂ c f ε (fun b ↦ ε * zeta b) Y (Z + 1) ω a) ^ 2 ∂P := by
  set lam : Fin A → ℝ := fun b ↦ ε * zeta b
  set grad : Fin A → ℝ := fun a ↦ ∫ y, f y a ∂gibbsMarginal initState μ₁ μ₂ c f ε lam
  set G : Ω → Fin A → ℝ := fun ω a ↦ isEstimator initState μ₁ μ₂ c f ε lam Y (Z + 1) ω a
  set M_f := hreg.feat_bdd.choose
  set L : ℝ := (A : ℝ) * M_f ^ 2
  have hG_meas (a : Fin A) : Measurable (fun ω ↦ G ω a) :=
    isEstimator_measurable hreg lam hY_meas (Z + 1) a
  have hG_int (a : Fin A) : Integrable (fun ω ↦ G ω a) P :=
    isEstimator_integrable hreg lam hY_meas hY_map (Z + 1) a
  have hG_memLp (a : Fin A) : MemLp (fun ω ↦ G ω a) 2 P :=
    isEstimator_memLp hreg lam hY_meas hY_map (Z + 1) a (hL2 a)
  have hG_sq_int (a : Fin A) : Integrable (fun ω ↦ (G ω a) ^ 2) P :=
    (memLp_two_iff_integrable_sq (hG_meas a).aestronglyMeasurable).mp (hG_memLp a)
  have hJ_cont : Continuous (rescaledDual initState μ₁ μ₂ c f ε) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasFDerivAt_rescaledDual hreg hlog z).continuousAt
  have hJ_meas : Measurable (fun ω ↦ rescaledDual initState μ₁ μ₂ c f ε
      (sgdStepAscent zeta rho (G ω))) :=
    hJ_cont.measurable.comp (measurable_pi_iff.mpr fun a ↦
      measurable_const.add (measurable_const.mul (hG_meas a)))
  have hJ_int : Integrable (fun ω ↦ rescaledDual initState μ₁ μ₂ c f ε
      (sgdStepAscent zeta rho (G ω))) P := by
    let B : Ω → ℝ := fun ω ↦ |rescaledDual initState μ₁ μ₂ c f ε zeta| +
      (A : ℝ) * M_f * |rho| * ∑ a : Fin A, |G ω a|
    have hB_int : Integrable B P :=
      (integrable_const _).add ((integrable_sum_dualSGD fun a _ ↦ (hG_int a).abs).const_mul _)
    refine hB_int.mono' hJ_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hlip := rescaledDual_abs_sub_le hreg hlog zeta (sgdStepAscent zeta rho (G ω))
    have hnorm : ‖sgdStepAscent zeta rho (G ω) - zeta‖ ≤ |rho| * ∑ a : Fin A, |G ω a| := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).mpr fun a ↦ ?_
      change |sgdStepAscent zeta rho (G ω) a - zeta a| ≤ _
      rw [sgdStepAscent_def, add_sub_cancel_left, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun b _ ↦ abs_nonneg (G ω b)) (Finset.mem_univ a)) (abs_nonneg _)
    have hMf0 : 0 ≤ M_f := hreg.feat_bdd.choose_spec.1
    have hsub : |rescaledDual initState μ₁ μ₂ c f ε (sgdStepAscent zeta rho (G ω))| -
        |rescaledDual initState μ₁ μ₂ c f ε zeta| ≤
          |rescaledDual initState μ₁ μ₂ c f ε (sgdStepAscent zeta rho (G ω)) -
            rescaledDual initState μ₁ μ₂ c f ε zeta| :=
      abs_sub_abs_le_abs_sub _ _
    have hmul : (A : ℝ) * M_f * ‖sgdStepAscent zeta rho (G ω) - zeta‖ ≤
        (A : ℝ) * M_f * (|rho| * ∑ a : Fin A, |G ω a|) :=
      mul_le_mul_of_nonneg_left hnorm (mul_nonneg (Nat.cast_nonneg _) hMf0)
    rw [Real.norm_eq_abs]
    dsimp only [B]
    linarith
  have h_pt : ∀ ω, rescaledDual initState μ₁ μ₂ c f ε (sgdStepAscent zeta rho (G ω)) ≤
      rescaledDual initState μ₁ μ₂ c f ε zeta - rho * (∑ a : Fin A, grad a * G ω a) +
        (L / 2) * rho ^ 2 * ∑ a : Fin A, (G ω a) ^ 2 := fun ω ↦ by
    have hsm := rescaledDual_quadratic_upper_bound hreg hlog zeta (fun a ↦ rho * G ω a)
    have h1 : ∑ a : Fin A, (-grad a) * (rho * G ω a) = -rho * ∑ a : Fin A, grad a * G ω a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    have h2 : ∑ a : Fin A, (rho * G ω a) ^ 2 = rho ^ 2 * ∑ a : Fin A, (G ω a) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h1, h2] at hsm
    change rescaledDual initState μ₁ μ₂ c f ε (fun a ↦ zeta a + rho * G ω a) ≤ _
    linarith
  have hterm1 : Integrable (fun ω ↦ rho * ∑ a : Fin A, grad a * G ω a) P :=
    (integrable_sum_dualSGD fun a _ ↦ (hG_int a).const_mul (grad a)).const_mul rho
  have hterm2 : Integrable (fun ω ↦ (L / 2) * rho ^ 2 * ∑ a : Fin A, (G ω a) ^ 2) P :=
    (integrable_sum_dualSGD fun a _ ↦ hG_sq_int a).const_mul ((L / 2) * rho ^ 2)
  have hlin : ∫ ω, (rescaledDual initState μ₁ μ₂ c f ε zeta - rho * (∑ a : Fin A, grad a * G ω a) +
      (L / 2) * rho ^ 2 * ∑ a : Fin A, (G ω a) ^ 2) ∂P =
      rescaledDual initState μ₁ μ₂ c f ε zeta - rho * ∑ a : Fin A, (grad a) ^ 2 +
        (L / 2) * rho ^ 2 * ∑ a : Fin A, ∫ ω, (G ω a) ^ 2 ∂P :=
    (integral_add ((integrable_const _).sub hterm1) hterm2).trans (by
      dsimp only [Pi.sub_apply]
      rw [integral_sub (integrable_const _) hterm1, integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_const_mul,
        integral_sum_dualSGD fun a _ ↦ (hG_int a).const_mul (grad a),
        integral_sum_dualSGD fun a _ ↦ hG_sq_int a]
      have hgrad_sum : ∑ a : Fin A, ∫ ω, grad a * G ω a ∂P = ∑ a : Fin A, (grad a) ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [integral_const_mul, stochasticGrad_unbiased hreg zeta hY_meas hY_map Z a, sq]
      rw [hgrad_sum])
  exact (integral_mono hJ_int (((integrable_const _).sub hterm1).add hterm2) h_pt).trans_eq hlin

/-- Variance-decomposed expected descent of `rescaledDual` for i.i.d. importance-sampling draws
showing exact step-size improvement `-\rho (1 - L\rho/2)\|\nabla \mathcal{J}\|^2 + O(\rho^2/Z)`. -/
theorem sgdStepAscent_expected_descent_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    (zeta : Fin A → ℝ) {Y : ℕ → Ω → 𝒳} (hY_meas : ∀ k, Measurable (Y k))
    (hY_indep : Pairwise (fun i j ↦ ProbabilityTheory.IndepFun (Y i) (Y j) P))
    (hY_map : ∀ k, P.map (Y k) = μ₂) (Z : ℕ) (rho : ℝ)
    (hL2 : ∀ a : Fin A, Integrable (fun y ↦ (f y a) ^ 2 *
      importanceWeight initState μ₁ μ₂ c f ε (fun b ↦ ε * zeta b) y)
      (gibbsMarginal initState μ₁ μ₂ c f ε (fun b ↦ ε * zeta b))) :
    let lam := fun b ↦ ε * zeta b
    let μL := gibbsMarginal initState μ₁ μ₂ c f ε lam
    let L := (A : ℝ) * hreg.feat_bdd.choose ^ 2
    ∫ ω, rescaledDual initState μ₁ μ₂ c f ε (sgdStepAscent zeta rho
        (fun a ↦ isEstimator initState μ₁ μ₂ c f ε lam Y (Z + 1) ω a)) ∂P ≤
      rescaledDual initState μ₁ μ₂ c f ε zeta -
        rho * (1 - (L / 2) * rho) * ∑ a : Fin A, (∫ y, f y a ∂μL) ^ 2 +
        (L / 2) * rho ^ 2 / (Z + 1 : ℝ) * ∑ a : Fin A,
          ((∫ y, (f y a) ^ 2 * importanceWeight initState μ₁ μ₂ c f ε lam y ∂μL) -
            (∫ y, f y a ∂μL) ^ 2) := by
  dsimp only
  set lam : Fin A → ℝ := fun b ↦ ε * zeta b
  set μL := gibbsMarginal initState μ₁ μ₂ c f ε lam
  set L : ℝ := (A : ℝ) * hreg.feat_bdd.choose ^ 2
  have hdesc := sgdStepAscent_expected_descent hreg hlog zeta hY_meas hY_map Z rho hL2
  have hmom2 (a : Fin A) :
      ∫ ω, (isEstimator initState μ₁ μ₂ c f ε lam Y (Z + 1) ω a) ^ 2 ∂P =
        (∫ y, f y a ∂μL) ^ 2 + ((Z + 1 : ℕ) : ℝ)⁻¹ *
          ((∫ y, (f y a) ^ 2 * importanceWeight initState μ₁ μ₂ c f ε lam y ∂μL) -
            (∫ y, f y a ∂μL) ^ 2) := by
    have hG_memLp : MemLp
        (fun ω ↦ isEstimator initState μ₁ μ₂ c f ε lam Y (Z + 1) ω a) 2 P :=
      isEstimator_memLp hreg lam hY_meas hY_map (Z + 1) a (hL2 a)
    have hvar := ProbabilityTheory.variance_eq_sub hG_memLp
    simp only [Pi.pow_apply] at hvar
    rw [prop3_isEstimator_variance hreg lam hY_meas hY_indep hY_map (Nat.succ_pos Z) a (hL2 a),
      stochasticGrad_unbiased hreg zeta hY_meas hY_map Z a] at hvar
    linarith
  have hsum_mom : ∑ a : Fin A, ∫ ω, (isEstimator initState μ₁ μ₂ c f ε lam Y (Z + 1) ω a) ^ 2 ∂P =
      (∑ a : Fin A, (∫ y, f y a ∂μL) ^ 2) + ((Z + 1 : ℝ))⁻¹ *
        ∑ a : Fin A, ((∫ y, (f y a) ^ 2 * importanceWeight initState μ₁ μ₂ c f ε lam y ∂μL) -
          (∫ y, f y a ∂μL) ^ 2) := by
    simp_rw [hmom2, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_add, Nat.cast_one]
  rw [hsum_mom] at hdesc
  have hrew : rescaledDual initState μ₁ μ₂ c f ε zeta -
      rho * ∑ a : Fin A, (∫ y, f y a ∂μL) ^ 2 +
      (L / 2) * rho ^ 2 * ((∑ a : Fin A, (∫ y, f y a ∂μL) ^ 2) + ((Z + 1 : ℝ))⁻¹ *
        ∑ a : Fin A, ((∫ y, (f y a) ^ 2 * importanceWeight initState μ₁ μ₂ c f ε lam y ∂μL) -
          (∫ y, f y a ∂μL) ^ 2)) =
      rescaledDual initState μ₁ μ₂ c f ε zeta -
        rho * (1 - (L / 2) * rho) * ∑ a : Fin A, (∫ y, f y a ∂μL) ^ 2 +
        (L / 2) * rho ^ 2 / (Z + 1 : ℝ) * ∑ a : Fin A,
          ((∫ y, (f y a) ^ 2 * importanceWeight initState μ₁ μ₂ c f ε lam y ∂μL) -
            (∫ y, f y a ∂μL) ^ 2) := by
    rw [div_eq_mul_inv]; ring
  exact hdesc.trans_eq hrew

end Algorithm1

end Papers.arxiv_2508_20059
