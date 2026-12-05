module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.Assumptions
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import PaperLib.Analysis.Matrix.DissipativeExponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import PaperLib.Optimization.FirstOrder.ConvexGradient
import TauCeti.Analysis.Calculus.Gradient

/-!
# Bayesian Logistic Regression Potential and Verification of `(A.1)–(A.4)`

This module formalizes the Bayesian logistic regression model from Section 4 of `arXiv:2508.16485v1`
(`eq:log_reg_likelihood`, `eq:bayes_rule`, `eq:gaussian_prior`, `eq:log_potential`):
* coordinate projections separating `(θ, b)` on `EuclideanSpace ℝ (Fin (d + 1))`,
* empirical mean and variance `datasetMean`, `datasetVar` (with strict positivity `datasetVar_pos`
  on distinct features),
* logistic likelihood `logisticLikelihood`, Bayes posterior identity, and log-potential
  `logisticPotential` (plus the literal parenthesization variant `logisticPotentialLiteral`),
* proofs that both variants satisfy all four standing assumptions `(A.1)–(A.4)` (`HasPotentialA1`
  .. `HasPotentialA4`), and a concrete multi-dimensional witness showing strict positivity of
  `datasetVar` and all regularity constants.

## Source correspondence

* Section `sect:experiments`, `eq:log_reg_likelihood`, `eq:bayes_rule`, `eq:gaussian_prior`,
  `eq:log_potential`, and the unnumbered remark at lines 513–515 of `arXiv:2508.16485v1`.

## Formalization notes

* Line 511 (`eq:log_potential`) writes `1 / (4 Var({x_i})) ‖θ‖²` for the negative log prior
  (corresponding to prior variance `2 Var({x_i}) I_d` rather than `1 / (2 Var({x_i})) I_d` in
  line 506 `eq:gaussian_prior`), and places the closing parenthesis before `+ b` inside
  `-y_i (⟨θ, x_i⟩) + b`. Both variants satisfy `(A.1)–(A.4)`.
-/

public section

namespace Papers.arxiv_2508_16485

open Real MeasureTheory
open scoped NNReal RealInnerProductSpace BigOperators

/-! ### Scalar derivative bounds for `Real.softplus` and `Real.sigmoid` -/

private lemma sigmoid_eq_exp_div (t : ℝ) : Real.sigmoid t = Real.exp t / (1 + Real.exp t) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  have he : 0 < Real.exp t := Real.exp_pos t
  field_simp
  ring

private lemma hasDerivAt_softplus_sigmoid (t : ℝ) :
    HasDerivAt Real.softplus (Real.sigmoid t) t := by
  simpa [sigmoid_eq_exp_div] using Real.hasDerivAt_softplus t

private lemma sigmoid_mul_one_sub_nonneg (t : ℝ) :
    0 ≤ Real.sigmoid t * (1 - Real.sigmoid t) :=
  mul_nonneg (Real.sigmoid_nonneg t) (sub_nonneg.mpr (Real.sigmoid_le_one t))

private lemma sigmoid_mul_one_sub_le (t : ℝ) :
    Real.sigmoid t * (1 - Real.sigmoid t) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (Real.sigmoid t - 1 / 2)]

private lemma hasDerivAt_sigmoid_deriv (t : ℝ) :
    HasDerivAt (fun x ↦ Real.sigmoid x * (1 - Real.sigmoid x))
      (Real.sigmoid t * (1 - Real.sigmoid t) * (1 - 2 * Real.sigmoid t)) t := by
  have hd := Real.hasDerivAt_sigmoid t
  have h1 := (hasDerivAt_const t (1 : ℝ)).fun_sub hd
  convert hd.fun_mul h1 using 1
  ring

private lemma abs_sigmoid_second_deriv_le (t : ℝ) :
    |Real.sigmoid t * (1 - Real.sigmoid t) * (1 - 2 * Real.sigmoid t)| ≤ 1 / 4 := by
  have hs0 : 0 ≤ Real.sigmoid t := Real.sigmoid_nonneg t
  have hs1 : Real.sigmoid t ≤ 1 := Real.sigmoid_le_one t
  have hab : |1 - 2 * Real.sigmoid t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_nonneg (sigmoid_mul_one_sub_nonneg t)]
  calc Real.sigmoid t * (1 - Real.sigmoid t) * |1 - 2 * Real.sigmoid t|
      ≤ (1 / 4) * 1 := mul_le_mul (sigmoid_mul_one_sub_le t) hab (abs_nonneg _) (by positivity)
    _ = 1 / 4 := mul_one _

private lemma hasDerivAt_sigmoid_third_deriv (t : ℝ) :
    HasDerivAt (fun x ↦ Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x))
      (Real.sigmoid t * (1 - Real.sigmoid t) *
        (1 - 6 * (Real.sigmoid t * (1 - Real.sigmoid t)))) t := by
  have hd2 := hasDerivAt_sigmoid_deriv t
  have hdlin : HasDerivAt (fun x ↦ 1 - 2 * Real.sigmoid x)
      (-2 * (Real.sigmoid t * (1 - Real.sigmoid t))) t := by
    convert (hasDerivAt_const t (1 : ℝ)).fun_sub ((Real.hasDerivAt_sigmoid t).const_mul 2) using 1
    ring
  convert hd2.fun_mul hdlin using 1
  ring

private lemma abs_sigmoid_third_deriv_le (t : ℝ) :
    |Real.sigmoid t * (1 - Real.sigmoid t) *
        (1 - 6 * (Real.sigmoid t * (1 - Real.sigmoid t)))| ≤ 1 / 4 := by
  have hs20 : 0 ≤ Real.sigmoid t * (1 - Real.sigmoid t) := sigmoid_mul_one_sub_nonneg t
  have hs21 : Real.sigmoid t * (1 - Real.sigmoid t) ≤ 1 / 4 := sigmoid_mul_one_sub_le t
  have hab : |1 - 6 * (Real.sigmoid t * (1 - Real.sigmoid t))| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_nonneg hs20]
  calc Real.sigmoid t * (1 - Real.sigmoid t) *
        |1 - 6 * (Real.sigmoid t * (1 - Real.sigmoid t))|
      ≤ (1 / 4) * 1 := mul_le_mul hs21 hab (abs_nonneg _) (by positivity)
    _ = 1 / 4 := mul_one _

private lemma sigmoid_sub_le (a b : ℝ) :
    |Real.sigmoid a - Real.sigmoid b| ≤ (1 / 4 : ℝ) * |a - b| := by
  have hd : ∀ x, HasDerivAt Real.sigmoid (Real.sigmoid x * (1 - Real.sigmoid x)) x :=
    Real.hasDerivAt_sigmoid
  have hmv := lipschitzWith_of_nnNorm_deriv_le (C := (1 / 4 : ℝ≥0))
    (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ by
      rw [(hd x).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
        Real.norm_of_nonneg (sigmoid_mul_one_sub_nonneg x)]
      simpa [one_div] using sigmoid_mul_one_sub_le x)
  simpa [Real.dist_eq, one_div] using hmv.dist_le_mul a b

private lemma sigmoid_mul_one_sub_sub_le (a b : ℝ) :
    |Real.sigmoid a * (1 - Real.sigmoid a) - Real.sigmoid b * (1 - Real.sigmoid b)| ≤
      (1 / 4 : ℝ) * |a - b| := by
  let g : ℝ → ℝ := fun x ↦ Real.sigmoid x * (1 - Real.sigmoid x)
  let g' : ℝ → ℝ := fun x ↦ Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x)
  have hd : ∀ x, HasDerivAt g (g' x) x := hasDerivAt_sigmoid_deriv
  have hmv := lipschitzWith_of_nnNorm_deriv_le (C := (1 / 4 : ℝ≥0))
    (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ by
      rw [(hd x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      simpa [g', one_div] using abs_sigmoid_second_deriv_le x)
  simpa [g, Real.dist_eq, one_div] using hmv.dist_le_mul a b

private lemma sigmoid_third_deriv_sub_le (a b : ℝ) :
    |Real.sigmoid a * (1 - Real.sigmoid a) * (1 - 2 * Real.sigmoid a) -
        Real.sigmoid b * (1 - Real.sigmoid b) * (1 - 2 * Real.sigmoid b)| ≤
      (1 / 4 : ℝ) * |a - b| := by
  let g : ℝ → ℝ := fun x ↦ Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x)
  let g' : ℝ → ℝ := fun x ↦
    Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 6 * (Real.sigmoid x * (1 - Real.sigmoid x)))
  have hd : ∀ x, HasDerivAt g (g' x) x := hasDerivAt_sigmoid_third_deriv
  have hmv := lipschitzWith_of_nnNorm_deriv_le (C := (1 / 4 : ℝ≥0))
    (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ by
      rw [(hd x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      simpa [g', one_div] using abs_sigmoid_third_deriv_le x)
  simpa [g, Real.dist_eq, one_div] using hmv.dist_le_mul a b

/-! ### Parameter Splitting `(θ, b)` on `EuclideanSpace ℝ (Fin (d + 1))` -/

section ParameterSplit

/-- Projection onto the weight vector `θ ∈ ℝ^d` from `(θ, b) ∈ ℝ^(d + 1)`. -/
noncomputable def weightProj (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun i : Fin d ↦ z i.castSucc
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun r x ↦ by ext i; simp }

/-- Projection onto the scalar bias `b ∈ ℝ` from `(θ, b) ∈ ℝ^(d + 1)`. -/
noncomputable def biasProj (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (Fin.last d)

/-- Embedding `(θ, b) ↦ (θ₀, …, θ_{d-1}, b)` into `EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def paramPair {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc θ.ofLp b)

@[simp]
theorem weightProj_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    weightProj d z i = z i.castSucc := by
  simp [weightProj]

@[simp]
theorem biasProj_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    biasProj d z = z (Fin.last d) := by
  simp [biasProj]

@[simp]
theorem weightProj_paramPair {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    weightProj d (paramPair θ b) = θ := by
  ext i
  simp [paramPair, Fin.snoc]

theorem biasProj_paramPair {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    biasProj d (paramPair θ b) = b := by
  simp [paramPair, Fin.snoc]

theorem norm_sq_eq_weight_add_bias {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖z‖ ^ 2 = ‖weightProj d z‖ ^ 2 + (biasProj d z) ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_castSucc]
  simp [weightProj_apply, biasProj_apply]

theorem inner_paramPair {d : ℕ} (θ c : EuclideanSpace ℝ (Fin d)) (b a : ℝ) :
    ⟪paramPair θ b, paramPair c a⟫ = ⟪θ, c⟫ + b * a := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_castSucc]
  simp [paramPair, Fin.snoc, mul_comm]

theorem paramPair_weightProj_biasProj {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    paramPair (weightProj d z) (biasProj d z) = z := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [paramPair, Fin.snoc]
  · simp [paramPair, Fin.snoc]

private lemma inner_paramPair_left_zero {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪paramPair θ 0, u⟫ = ⟪θ, weightProj d u⟫ := by
  conv_lhs => rw [← paramPair_weightProj_biasProj u]
  rw [inner_paramPair, zero_mul, add_zero]

private lemma inner_paramPair_right_zero {d : ℕ} (b : ℝ)
    (u : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪paramPair (0 : EuclideanSpace ℝ (Fin d)) b, u⟫ = b * biasProj d u := by
  conv_lhs => rw [← paramPair_weightProj_biasProj u]
  rw [inner_paramPair, inner_zero_left, zero_add]

end ParameterSplit

/-! ### Ridge Softplus Building Blocks and `(A.1)–(A.4)` Verification -/

section LogisticCore

open PaperLib.Optimization.FirstOrder

variable {d m : ℕ}

/-- Linearized logistic log-loss + weighted ridge potential
`f(z) = ∑ i, Real.softplus ⟪c i, z⟫ + α * ‖weightProj d z‖² + β * (biasProj d z)²`. -/
noncomputable def logisticCorePotential (c : Fin m → EuclideanSpace ℝ (Fin (d + 1)))
    (α β : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  (∑ i : Fin m, Real.softplus ⟪c i, z⟫) + α * ‖weightProj d z‖ ^ 2 + β * (biasProj d z) ^ 2

theorem logisticCorePotential_def (c : Fin m → EuclideanSpace ℝ (Fin (d + 1)))
    (α β : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    logisticCorePotential c α β z =
      (∑ i : Fin m, Real.softplus ⟪c i, z⟫) +
        α * ‖weightProj d z‖ ^ 2 + β * (biasProj d z) ^ 2 := by
  rw [logisticCorePotential]

private lemma hasGradientAt_softplus_inner (v z : EuclideanSpace ℝ (Fin (d + 1))) :
    HasGradientAt (fun w ↦ Real.softplus ⟪v, w⟫) (Real.sigmoid ⟪v, z⟫ • v) z := by
  have hl : HasGradientAt (fun w ↦ ⟪v, w⟫) v z :=
    (hasGradientAt_iff_hasFDerivAt_innerSL).mpr (innerSL ℝ v).hasFDerivAt
  exact (hasDerivAt_softplus_sigmoid ⟪v, z⟫).comp_hasGradientAt hl

private lemma hasGradientAt_ridge (α β : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    HasGradientAt (fun w ↦ α * ‖weightProj d w‖ ^ 2 + β * (biasProj d w) ^ 2)
      ((2 * α) • paramPair (weightProj d z) 0 + (2 * β) • paramPair 0 (biasProj d z)) z := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hw := (((weightProj d).hasFDerivAt (x := z)).norm_sq).const_mul α
  have hb := ((((biasProj d).hasFDerivAt (x := z)).pow 2)).const_mul β
  refine (hw.fun_add hb).congr_fderiv ?_
  ext u
  simp only [map_add, map_smul, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    inner_paramPair_left_zero, inner_paramPair_right_zero, smul_eq_mul]
  ring

private lemma hasGradientAt_logisticCorePotential
    (c : Fin m → EuclideanSpace ℝ (Fin (d + 1)))
    (α β : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    HasGradientAt (logisticCorePotential c α β)
      ((∑ i : Fin m, Real.sigmoid ⟪c i, z⟫ • c i) +
        ((2 * α) • paramPair (weightProj d z) 0 + (2 * β) • paramPair 0 (biasProj d z))) z := by
  have heq : logisticCorePotential c α β =
      fun w ↦ (∑ i : Fin m, Real.softplus ⟪c i, w⟫) +
        (α * ‖weightProj d w‖ ^ 2 + β * (biasProj d w) ^ 2) := by
    funext w
    rw [logisticCorePotential_def, add_assoc]
  rw [heq]
  have hg1 : HasFDerivAt (fun w ↦ ∑ i : Fin m, Real.softplus ⟪c i, w⟫)
      (innerSL ℝ (∑ i : Fin m, Real.sigmoid ⟪c i, z⟫ • c i)) z := by
    have hs := HasFDerivAt.fun_sum (u := Finset.univ) (A := fun i w ↦ Real.softplus ⟪c i, w⟫)
      (A' := fun i ↦ innerSL ℝ (Real.sigmoid ⟪c i, z⟫ • c i))
      fun i _ ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_softplus_inner (c i) z)
    refine hs.congr_fderiv ?_
    ext u
    simp
  have hg2 : HasFDerivAt (fun w ↦ α * ‖weightProj d w‖ ^ 2 + β * (biasProj d w) ^ 2)
      (innerSL ℝ ((2 * α) • paramPair (weightProj d z) 0 + (2 * β) • paramPair 0 (biasProj d z)))
      z := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_ridge α β z)
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  refine (hg1.fun_add hg2).congr_fderiv ?_
  ext u
  simp [map_add]

/-- Gradient of `logisticCorePotential c α β`. -/
theorem gradient_logisticCorePotential (c : Fin m → EuclideanSpace ℝ (Fin (d + 1)))
    (α β : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    gradient (logisticCorePotential c α β) z =
      (∑ i : Fin m, Real.sigmoid ⟪c i, z⟫ • c i) +
        ((2 * α) • paramPair (weightProj d z) 0 + (2 * β) • paramPair 0 (biasProj d z)) :=
  (hasGradientAt_logisticCorePotential c α β z).gradient

private noncomputable def ridgeGradCLM (d : ℕ) (α β : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦
        (2 * α) • paramPair (weightProj d z) 0 + (2 * β) • paramPair 0 (biasProj d z)
      map_add' := fun x y ↦ by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [paramPair, Fin.snoc] <;> ring
      map_smul' := fun r x ↦ by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [paramPair, Fin.snoc] <;> ring }

private lemma ridgeGradCLM_apply (α β : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    ridgeGradCLM d α β z =
      (2 * α) • paramPair (weightProj d z) 0 + (2 * β) • paramPair 0 (biasProj d z) := by
  simp [ridgeGradCLM]

private lemma weightProj_ridgeGradCLM (α β : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    weightProj d (ridgeGradCLM d α β z) = (2 * α) • weightProj d z := by
  rw [ridgeGradCLM_apply, map_add, map_smul, map_smul, weightProj_paramPair,
    weightProj_paramPair, smul_zero, add_zero]

private lemma biasProj_ridgeGradCLM (α β : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    biasProj d (ridgeGradCLM d α β z) = 2 * β * biasProj d z := by
  rw [ridgeGradCLM_apply, map_add, map_smul, map_smul, biasProj_paramPair,
    biasProj_paramPair, smul_eq_mul, mul_zero, zero_add, smul_eq_mul]

private lemma norm_ridgeGradCLM_apply_le (α β : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖ridgeGradCLM d α β z‖ ≤ 2 * max |α| |β| * ‖z‖ := by
  have hz : ‖z‖ ^ 2 = ‖weightProj d z‖ ^ 2 + (biasProj d z) ^ 2 := norm_sq_eq_weight_add_bias z
  have hsq : ‖ridgeGradCLM d α β z‖ ^ 2 ≤ (2 * max |α| |β| * ‖z‖) ^ 2 := by
    rw [norm_sq_eq_weight_add_bias (ridgeGradCLM d α β z), weightProj_ridgeGradCLM,
      biasProj_ridgeGradCLM, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hα : α ^ 2 ≤ (max |α| |β|) ^ 2 := by
      rw [← sq_abs α]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have hβ : β ^ 2 ≤ (max |α| |β|) ^ 2 := by
      rw [← sq_abs β]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    nlinarith [sq_nonneg ‖weightProj d z‖, sq_nonneg (biasProj d z)]
  have h0 : 0 ≤ 2 * max |α| |β| * ‖z‖ := by positivity
  exact (sq_le_sq₀ (norm_nonneg _) h0).mp hsq

private lemma hasFDerivAt_softplus_grad (v z : EuclideanSpace ℝ (Fin (d + 1))) :
    HasFDerivAt (fun w ↦ Real.sigmoid ⟪v, w⟫ • v)
      (((Real.sigmoid ⟪v, z⟫ * (1 - Real.sigmoid ⟪v, z⟫)) • innerSL ℝ v).smulRight v) z := by
  have hs : HasDerivAt Real.sigmoid
      (Real.sigmoid ⟪v, z⟫ * (1 - Real.sigmoid ⟪v, z⟫)) ⟪v, z⟫ :=
    Real.hasDerivAt_sigmoid ⟪v, z⟫
  have hf : HasFDerivAt (fun w ↦ Real.sigmoid ⟪v, w⟫)
      ((Real.sigmoid ⟪v, z⟫ * (1 - Real.sigmoid ⟪v, z⟫)) • innerSL ℝ v) z := by
    refine (hs.comp_hasFDerivAt z (innerSL ℝ v).hasFDerivAt).congr_fderiv ?_
    ext u
    simp [smul_eq_mul, mul_comm]
  exact hf.smul_const v

private lemma hessian_logisticCorePotential (c : Fin m → EuclideanSpace ℝ (Fin (d + 1)))
    (α β : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    hessian (logisticCorePotential c α β) z =
      (∑ i : Fin m,
        ((Real.sigmoid ⟪c i, z⟫ * (1 - Real.sigmoid ⟪c i, z⟫)) • innerSL ℝ (c i)).smulRight
          (c i)) + ridgeGradCLM d α β := by
  have hgrad : gradient (logisticCorePotential c α β) =
      fun w ↦ (∑ i : Fin m, Real.sigmoid ⟪c i, w⟫ • c i) + ridgeGradCLM d α β w := by
    funext w
    rw [gradient_logisticCorePotential, ridgeGradCLM_apply]
  rw [hessian_def, hgrad]
  have hs := HasFDerivAt.fun_sum (u := Finset.univ)
    (A := fun i w ↦ Real.sigmoid ⟪c i, w⟫ • c i)
    (A' := fun i ↦
      ((Real.sigmoid ⟪c i, z⟫ * (1 - Real.sigmoid ⟪c i, z⟫)) • innerSL ℝ (c i)).smulRight (c i))
    fun i _ ↦ hasFDerivAt_softplus_grad (c i) z
  exact (hs.fun_add (ridgeGradCLM d α β).hasFDerivAt).fderiv

private lemma hasFDerivAt_softplus_hess (v z : EuclideanSpace ℝ (Fin (d + 1))) :
    HasFDerivAt
      (fun w ↦ ((Real.sigmoid ⟪v, w⟫ * (1 - Real.sigmoid ⟪v, w⟫)) • innerSL ℝ v).smulRight v)
      (((Real.sigmoid ⟪v, z⟫ * (1 - Real.sigmoid ⟪v, z⟫) * (1 - 2 * Real.sigmoid ⟪v, z⟫)) •
        innerSL ℝ v).smulRight ((innerSL ℝ v).smulRight v)) z := by
  have hs := hasDerivAt_sigmoid_deriv ⟪v, z⟫
  have hf : HasFDerivAt (fun w ↦ Real.sigmoid ⟪v, w⟫ * (1 - Real.sigmoid ⟪v, w⟫))
      ((Real.sigmoid ⟪v, z⟫ * (1 - Real.sigmoid ⟪v, z⟫) * (1 - 2 * Real.sigmoid ⟪v, z⟫)) •
        innerSL ℝ v) z := by
    refine (hs.comp_hasFDerivAt z (innerSL ℝ v).hasFDerivAt).congr_fderiv ?_
    ext u
    simp [smul_eq_mul, mul_comm]
  have heq :
      (fun w ↦ ((Real.sigmoid ⟪v, w⟫ * (1 - Real.sigmoid ⟪v, w⟫)) • innerSL ℝ v).smulRight v) =
      fun w ↦ (Real.sigmoid ⟪v, w⟫ * (1 - Real.sigmoid ⟪v, w⟫)) • (innerSL ℝ v).smulRight v := by
    ext w u i
    simp [ContinuousLinearMap.smulRight_apply, mul_assoc]
  rw [heq]
  exact hf.smul_const ((innerSL ℝ v).smulRight v)

/-- `logisticCorePotential c α β` satisfies `(A.1)` with `m₀ = 2 * min α β` whenever `0 < α, β`. -/
theorem hasPotentialA1_logisticCorePotential (c : Fin m → EuclideanSpace ℝ (Fin (d + 1)))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    HasPotentialA1 (2 * min α β) (logisticCorePotential c α β) := by
  rw [hasPotentialA1_def]
  have hdiff : Differentiable ℝ (logisticCorePotential c α β) :=
    fun z ↦ (hasGradientAt_logisticCorePotential c α β z).differentiableAt
  refine ⟨by positivity, hdiff, ?_⟩
  rw [strongConvexOn_iff_convex]
  have hsplit : (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦
        logisticCorePotential c α β z - (2 * min α β) / 2 * ‖z‖ ^ 2) =
      (fun z ↦ ∑ i : Fin m, Real.softplus ⟪c i, z⟫) +
      (fun z ↦ (α - min α β) * ‖weightProj d z‖ ^ 2 + (β - min α β) * (biasProj d z) ^ 2) := by
    ext z
    rw [logisticCorePotential_def, Pi.add_apply, norm_sq_eq_weight_add_bias z]
    ring
  rw [hsplit]
  refine ConvexOn.add ?_ ?_
  · have hsum_conv : ∀ s : Finset (Fin m),
        ConvexOn ℝ Set.univ (fun z ↦ ∑ i ∈ s, Real.softplus ⟪c i, z⟫) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simpa using convexOn_const (0 : ℝ) convex_univ
      | @insert i s hi ih =>
        have heq : (fun z ↦ ∑ j ∈ insert i s, Real.softplus ⟪c j, z⟫) =
            (fun z ↦ Real.softplus ⟪c i, z⟫) + fun z ↦ ∑ j ∈ s, Real.softplus ⟪c j, z⟫ := by
          ext z
          simp [Finset.sum_insert hi]
        rw [heq]
        exact (Real.convexOn_softplus.comp_linearMap (innerSL ℝ (c i)).toLinearMap).add ih
    exact hsum_conv Finset.univ
  · have h1 : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦
        (α - min α β) * ‖weightProj d z‖ ^ 2) :=
      ((convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2).comp_linearMap
        (weightProj d).toLinearMap |>.smul (sub_nonneg.mpr (min_le_left _ _))
    have h2 : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦
        (β - min α β) * (biasProj d z) ^ 2) :=
      ((Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).comp_linearMap
        (biasProj d).toLinearMap).smul (sub_nonneg.mpr (min_le_right _ _))
    exact h1.add h2

/-- `logisticCorePotential c α β` satisfies `(A.2)` with
`M₁ = 2 * max α β + (1/4) * ∑ i, ‖c i‖²`. -/
theorem hasPotentialA2_logisticCorePotential (c : Fin m → EuclideanSpace ℝ (Fin (d + 1)))
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    HasPotentialA2 (2 * max α β + (1 / 4 : ℝ) * ∑ i : Fin m, ‖c i‖ ^ 2)
      (logisticCorePotential c α β) := by
  rw [hasPotentialA2_def]
  have hdiff : Differentiable ℝ (logisticCorePotential c α β) :=
    fun z ↦ (hasGradientAt_logisticCorePotential c α β z).differentiableAt
  refine ⟨hdiff, by positivity, fun x y ↦ ?_⟩
  rw [gradient_logisticCorePotential, gradient_logisticCorePotential]
  have hsub : ((∑ i : Fin m, Real.sigmoid ⟪c i, x⟫ • c i) +
      ((2 * α) • paramPair (weightProj d x) 0 + (2 * β) • paramPair 0 (biasProj d x))) -
      ((∑ i : Fin m, Real.sigmoid ⟪c i, y⟫ • c i) +
      ((2 * α) • paramPair (weightProj d y) 0 + (2 * β) • paramPair 0 (biasProj d y))) =
      (∑ i : Fin m, (Real.sigmoid ⟪c i, x⟫ - Real.sigmoid ⟪c i, y⟫) • c i) +
      ridgeGradCLM d α β (x - y) := by
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sub_smul]
    · rw [map_sub]
      simp only [ridgeGradCLM_apply]
  rw [hsub]
  have hsum : ‖∑ i : Fin m, (Real.sigmoid ⟪c i, x⟫ - Real.sigmoid ⟪c i, y⟫) • c i‖ ≤
      ((1 / 4 : ℝ) * ∑ i : Fin m, ‖c i‖ ^ 2) * ‖x - y‖ := by
    calc ‖∑ i : Fin m, (Real.sigmoid ⟪c i, x⟫ - Real.sigmoid ⟪c i, y⟫) • c i‖
        ≤ ∑ i : Fin m, ‖(Real.sigmoid ⟪c i, x⟫ - Real.sigmoid ⟪c i, y⟫) • c i‖ :=
          norm_sum_le _ _
      _ = ∑ i : Fin m, |Real.sigmoid ⟪c i, x⟫ - Real.sigmoid ⟪c i, y⟫| * ‖c i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin m, ((1 / 4 : ℝ) * ‖c i‖ ^ 2 * ‖x - y‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsig := sigmoid_sub_le ⟪c i, x⟫ ⟪c i, y⟫
          have hcs : |⟪c i, x⟫ - ⟪c i, y⟫| ≤ ‖c i‖ * ‖x - y‖ := by
            rw [← inner_sub_right]
            exact abs_real_inner_le_norm (c i) (x - y)
          calc |Real.sigmoid ⟪c i, x⟫ - Real.sigmoid ⟪c i, y⟫| * ‖c i‖
              ≤ ((1 / 4 : ℝ) * (‖c i‖ * ‖x - y‖)) * ‖c i‖ :=
                mul_le_mul_of_nonneg_right
                  (hsig.trans (mul_le_mul_of_nonneg_left hcs (by positivity))) (norm_nonneg _)
            _ = (1 / 4 : ℝ) * ‖c i‖ ^ 2 * ‖x - y‖ := by ring
      _ = ((1 / 4 : ℝ) * ∑ i : Fin m, ‖c i‖ ^ 2) * ‖x - y‖ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hridge : ‖ridgeGradCLM d α β (x - y)‖ ≤ 2 * max α β * ‖x - y‖ := by
    simpa [abs_of_nonneg hα, abs_of_nonneg hβ] using norm_ridgeGradCLM_apply_le α β (x - y)
  calc ‖(∑ i : Fin m, (Real.sigmoid ⟪c i, x⟫ - Real.sigmoid ⟪c i, y⟫) • c i) +
        ridgeGradCLM d α β (x - y)‖
      ≤ ‖∑ i : Fin m, (Real.sigmoid ⟪c i, x⟫ - Real.sigmoid ⟪c i, y⟫) • c i‖ +
        ‖ridgeGradCLM d α β (x - y)‖ := norm_add_le _ _
    _ ≤ ((1 / 4 : ℝ) * ∑ i : Fin m, ‖c i‖ ^ 2) * ‖x - y‖ + 2 * max α β * ‖x - y‖ :=
        add_le_add hsum hridge
    _ = (2 * max α β + (1 / 4 : ℝ) * ∑ i : Fin m, ‖c i‖ ^ 2) * ‖x - y‖ := by ring

/-- `logisticCorePotential c α β` satisfies `(A.3)` with `M₂ = (1/4) * ∑ i, ‖c i‖³`. -/
theorem hasPotentialA3_logisticCorePotential (c : Fin m → EuclideanSpace ℝ (Fin (d + 1)))
    (α β : ℝ) :
    HasPotentialA3 ((1 / 4 : ℝ) * ∑ i : Fin m, ‖c i‖ ^ 3) (logisticCorePotential c α β) := by
  rw [hasPotentialA3_def]
  have hgrad_eq : gradient (logisticCorePotential c α β) =
      fun w ↦ (∑ i : Fin m, Real.sigmoid ⟪c i, w⟫ • c i) + ridgeGradCLM d α β w := by
    funext w
    rw [gradient_logisticCorePotential, ridgeGradCLM_apply]
  have hdiff_grad : Differentiable ℝ (gradient (logisticCorePotential c α β)) := fun z ↦ by
    rw [hgrad_eq]
    have hs := HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun i w ↦ Real.sigmoid ⟪c i, w⟫ • c i)
      (A' := fun i ↦
        ((Real.sigmoid ⟪c i, z⟫ * (1 - Real.sigmoid ⟪c i, z⟫)) • innerSL ℝ (c i)).smulRight (c i))
      fun i _ ↦ hasFDerivAt_softplus_grad (c i) z
    exact (hs.fun_add (ridgeGradCLM d α β).hasFDerivAt).differentiableAt
  have hdiff_f : Differentiable ℝ (logisticCorePotential c α β) :=
    fun z ↦ (hasGradientAt_logisticCorePotential c α β z).differentiableAt
  refine ⟨hdiff_f, hdiff_grad, by positivity, fun x y v ↦ ?_⟩
  rw [hessian_logisticCorePotential, hessian_logisticCorePotential]
  have hsub : (((∑ i : Fin m,
        ((Real.sigmoid ⟪c i, x⟫ * (1 - Real.sigmoid ⟪c i, x⟫)) • innerSL ℝ (c i)).smulRight
          (c i)) + ridgeGradCLM d α β) v) -
      (((∑ i : Fin m,
        ((Real.sigmoid ⟪c i, y⟫ * (1 - Real.sigmoid ⟪c i, y⟫)) • innerSL ℝ (c i)).smulRight
          (c i)) + ridgeGradCLM d α β) v) =
      ∑ i : Fin m, ((Real.sigmoid ⟪c i, x⟫ * (1 - Real.sigmoid ⟪c i, x⟫) -
        Real.sigmoid ⟪c i, y⟫ * (1 - Real.sigmoid ⟪c i, y⟫)) * ⟪c i, v⟫) • c i := by
    simp only [add_apply, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, sub_mul]
  rw [hsub]
  calc ‖∑ i : Fin m, ((Real.sigmoid ⟪c i, x⟫ * (1 - Real.sigmoid ⟪c i, x⟫) -
          Real.sigmoid ⟪c i, y⟫ * (1 - Real.sigmoid ⟪c i, y⟫)) * ⟪c i, v⟫) • c i‖
      ≤ ∑ i : Fin m, ‖((Real.sigmoid ⟪c i, x⟫ * (1 - Real.sigmoid ⟪c i, x⟫) -
          Real.sigmoid ⟪c i, y⟫ * (1 - Real.sigmoid ⟪c i, y⟫)) * ⟪c i, v⟫) • c i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin m, ((1 / 4 : ℝ) * ‖c i‖ ^ 3 * ‖x - y‖ * ‖v‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hd := sigmoid_mul_one_sub_sub_le ⟪c i, x⟫ ⟪c i, y⟫
        have hcs1 : |⟪c i, x⟫ - ⟪c i, y⟫| ≤ ‖c i‖ * ‖x - y‖ := by
          rw [← inner_sub_right]
          exact abs_real_inner_le_norm (c i) (x - y)
        have hcs2 : |⟪c i, v⟫| ≤ ‖c i‖ * ‖v‖ := abs_real_inner_le_norm (c i) v
        calc |Real.sigmoid ⟪c i, x⟫ * (1 - Real.sigmoid ⟪c i, x⟫) -
                Real.sigmoid ⟪c i, y⟫ * (1 - Real.sigmoid ⟪c i, y⟫)| * |⟪c i, v⟫| * ‖c i‖
            ≤ ((1 / 4 : ℝ) * (‖c i‖ * ‖x - y‖)) * (‖c i‖ * ‖v‖) * ‖c i‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (hd.trans (mul_le_mul_of_nonneg_left hcs1 (by positivity))) hcs2
                  (abs_nonneg _) (by positivity))
                (norm_nonneg _)
          _ = (1 / 4 : ℝ) * ‖c i‖ ^ 3 * ‖x - y‖ * ‖v‖ := by ring
    _ = ((1 / 4 : ℝ) * ∑ i : Fin m, ‖c i‖ ^ 3) * ‖x - y‖ * ‖v‖ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]

/-- `logisticCorePotential c α β` satisfies `(A.4)` with `M₃ = (1/4) * ∑ i, ‖c i‖⁴`. -/
theorem hasPotentialA4_logisticCorePotential (c : Fin m → EuclideanSpace ℝ (Fin (d + 1)))
    (α β : ℝ) :
    HasPotentialA4 ((1 / 4 : ℝ) * ∑ i : Fin m, ‖c i‖ ^ 4) (logisticCorePotential c α β) := by
  rw [hasPotentialA4_def]
  have ha3 := hasPotentialA3_logisticCorePotential c α β
  have hhess_eq : hessian (logisticCorePotential c α β) =
      fun w ↦ (∑ i : Fin m,
        ((Real.sigmoid ⟪c i, w⟫ * (1 - Real.sigmoid ⟪c i, w⟫)) • innerSL ℝ (c i)).smulRight
          (c i)) + ridgeGradCLM d α β :=
    funext fun w ↦ hessian_logisticCorePotential c α β w
  have hdiff_hess : Differentiable ℝ (hessian (logisticCorePotential c α β)) := fun z ↦ by
    rw [hhess_eq]
    have hs := HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun i w ↦
        ((Real.sigmoid ⟪c i, w⟫ * (1 - Real.sigmoid ⟪c i, w⟫)) • innerSL ℝ (c i)).smulRight (c i))
      (A' := fun i ↦
        ((Real.sigmoid ⟪c i, z⟫ * (1 - Real.sigmoid ⟪c i, z⟫) * (1 - 2 * Real.sigmoid ⟪c i, z⟫)) •
          innerSL ℝ (c i)).smulRight ((innerSL ℝ (c i)).smulRight (c i)))
      fun i _ ↦ hasFDerivAt_softplus_hess (c i) z
    exact (hs.add_const (ridgeGradCLM d α β)).differentiableAt
  have hthird : ∀ z u v : EuclideanSpace ℝ (Fin (d + 1)),
      thirdDeriv (logisticCorePotential c α β) z v u =
        ∑ i : Fin m,
          (Real.sigmoid ⟪c i, z⟫ * (1 - Real.sigmoid ⟪c i, z⟫) * (1 - 2 * Real.sigmoid ⟪c i, z⟫) *
            ⟪c i, v⟫ * ⟪c i, u⟫) • c i := by
    intro z u v
    have hs := HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun i w ↦
        ((Real.sigmoid ⟪c i, w⟫ * (1 - Real.sigmoid ⟪c i, w⟫)) • innerSL ℝ (c i)).smulRight (c i))
      (A' := fun i ↦
        ((Real.sigmoid ⟪c i, z⟫ * (1 - Real.sigmoid ⟪c i, z⟫) * (1 - 2 * Real.sigmoid ⟪c i, z⟫)) •
          innerSL ℝ (c i)).smulRight ((innerSL ℝ (c i)).smulRight (c i)))
      fun i _ ↦ hasFDerivAt_softplus_hess (c i) z
    have hfd : thirdDeriv (logisticCorePotential c α β) z =
        ∑ i : Fin m,
          ((Real.sigmoid ⟪c i, z⟫ * (1 - Real.sigmoid ⟪c i, z⟫) * (1 - 2 * Real.sigmoid ⟪c i, z⟫)) •
            innerSL ℝ (c i)).smulRight ((innerSL ℝ (c i)).smulRight (c i)) := by
      rw [thirdDeriv_def, hhess_eq]
      exact (hs.add_const (ridgeGradCLM d α β)).fderiv
    rw [hfd]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
  refine ⟨ha3.differentiable, ha3.differentiable_gradient, hdiff_hess, by positivity,
    fun x y v u ↦ ?_⟩
  rw [hthird x u v, hthird y u v, ← Finset.sum_sub_distrib]
  calc ‖∑ i : Fin m,
        ((Real.sigmoid ⟪c i, x⟫ * (1 - Real.sigmoid ⟪c i, x⟫) * (1 - 2 * Real.sigmoid ⟪c i, x⟫) *
            ⟪c i, v⟫ * ⟪c i, u⟫) • c i -
          (Real.sigmoid ⟪c i, y⟫ * (1 - Real.sigmoid ⟪c i, y⟫) * (1 - 2 * Real.sigmoid ⟪c i, y⟫) *
            ⟪c i, v⟫ * ⟪c i, u⟫) • c i)‖
      ≤ ∑ i : Fin m,
        ‖(Real.sigmoid ⟪c i, x⟫ * (1 - Real.sigmoid ⟪c i, x⟫) * (1 - 2 * Real.sigmoid ⟪c i, x⟫) *
            ⟪c i, v⟫ * ⟪c i, u⟫) • c i -
          (Real.sigmoid ⟪c i, y⟫ * (1 - Real.sigmoid ⟪c i, y⟫) * (1 - 2 * Real.sigmoid ⟪c i, y⟫) *
            ⟪c i, v⟫ * ⟪c i, u⟫) • c i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin m, ((1 / 4 : ℝ) * ‖c i‖ ^ 4 * ‖x - y‖ * ‖v‖ * ‖u‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        have hfac :
            Real.sigmoid ⟪c i, x⟫ * (1 - Real.sigmoid ⟪c i, x⟫) * (1 - 2 * Real.sigmoid ⟪c i, x⟫) *
              ⟪c i, v⟫ * ⟪c i, u⟫ -
            Real.sigmoid ⟪c i, y⟫ * (1 - Real.sigmoid ⟪c i, y⟫) * (1 - 2 * Real.sigmoid ⟪c i, y⟫) *
              ⟪c i, v⟫ * ⟪c i, u⟫ =
            (Real.sigmoid ⟪c i, x⟫ * (1 - Real.sigmoid ⟪c i, x⟫) * (1 - 2 * Real.sigmoid ⟪c i, x⟫) -
              Real.sigmoid ⟪c i, y⟫ * (1 - Real.sigmoid ⟪c i, y⟫) *
                (1 - 2 * Real.sigmoid ⟪c i, y⟫)) *
              (⟪c i, v⟫ * ⟪c i, u⟫) := by ring
        rw [hfac, abs_mul, abs_mul]
        have hd := sigmoid_third_deriv_sub_le ⟪c i, x⟫ ⟪c i, y⟫
        have hcs1 : |⟪c i, x⟫ - ⟪c i, y⟫| ≤ ‖c i‖ * ‖x - y‖ := by
          rw [← inner_sub_right]
          exact abs_real_inner_le_norm (c i) (x - y)
        have hcsv : |⟪c i, v⟫| ≤ ‖c i‖ * ‖v‖ := abs_real_inner_le_norm (c i) v
        have hcsu : |⟪c i, u⟫| ≤ ‖c i‖ * ‖u‖ := abs_real_inner_le_norm (c i) u
        calc |Real.sigmoid ⟪c i, x⟫ * (1 - Real.sigmoid ⟪c i, x⟫) *
                (1 - 2 * Real.sigmoid ⟪c i, x⟫) -
              Real.sigmoid ⟪c i, y⟫ * (1 - Real.sigmoid ⟪c i, y⟫) *
                (1 - 2 * Real.sigmoid ⟪c i, y⟫)| *
              (|⟪c i, v⟫| * |⟪c i, u⟫|) * ‖c i‖
            ≤ ((1 / 4 : ℝ) * (‖c i‖ * ‖x - y‖)) * ((‖c i‖ * ‖v‖) * (‖c i‖ * ‖u‖)) * ‖c i‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (hd.trans (mul_le_mul_of_nonneg_left hcs1 (by positivity)))
                  (mul_le_mul hcsv hcsu (abs_nonneg _) (by positivity))
                  (by positivity) (by positivity))
                (norm_nonneg _)
          _ = (1 / 4 : ℝ) * ‖c i‖ ^ 4 * ‖x - y‖ * ‖v‖ * ‖u‖ := by ring
    _ = ((1 / 4 : ℝ) * ∑ i : Fin m, ‖c i‖ ^ 4) * ‖x - y‖ * ‖v‖ * ‖u‖ := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]

end LogisticCore

/-! ### Bayesian Logistic Regression Model (`eq:log_reg_likelihood`–`eq:log_potential`) -/

section BayesianLogisticRegression

variable {d m : ℕ}

/-- Empirical mean `(1 / m) • ∑ i, x i` of feature vectors `x : Fin m → E`
(totalized to `0` at `m = 0`). -/
noncomputable def datasetMean (x : Fin m → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((m : ℝ)⁻¹) • ∑ i : Fin m, x i

/-- Empirical variance `(1 / m) * ∑ i, ‖x i - datasetMean x‖²` of feature vectors. -/
noncomputable def datasetVar (x : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((m : ℝ)⁻¹) * ∑ i : Fin m, ‖x i - datasetMean x‖ ^ 2

theorem datasetVar_nonneg (x : Fin m → EuclideanSpace ℝ (Fin d)) : 0 ≤ datasetVar x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Strict positivity of `datasetVar x` whenever `0 < m` and two feature vectors are distinct. -/
theorem datasetVar_pos (hm : 0 < m) {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {i j : Fin m} (hij : x i ≠ x j) : 0 < datasetVar x := by
  rw [datasetVar]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hm)) ?_
  have hne : x i - datasetMean x ≠ 0 ∨ x j - datasetMean x ≠ 0 := by
    by_contra h
    push Not at h
    exact hij (by rw [sub_eq_zero.mp h.1, sub_eq_zero.mp h.2])
  have hk : ∃ k : Fin m, 0 < ‖x k - datasetMean x‖ ^ 2 := by
    rcases hne with hi | hj
    · exact ⟨i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
    · exact ⟨j, sq_pos_of_pos (norm_pos_iff.mpr hj)⟩
  rcases hk with ⟨k, hk⟩
  have hle : ‖x k - datasetMean x‖ ^ 2 ≤ ∑ l : Fin m, ‖x l - datasetMean x‖ ^ 2 :=
    Finset.single_le_sum (f := fun l : Fin m ↦ ‖x l - datasetMean x‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  linarith

/-- Logistic conditional probability `P_{θ,b}(y = 1 | x) = 1 / (1 + exp(-(⟨θ, x⟩ + b)))`. -/
noncomputable def logisticProb (θ x : EuclideanSpace ℝ (Fin d)) (b : ℝ) : ℝ :=
  Real.sigmoid (⟪θ, x⟫ + b)

/-- Logistic regression dataset likelihood `p(D | θ, b)` (`eq:log_reg_likelihood`). -/
noncomputable def logisticLikelihood (x : Fin m → EuclideanSpace ℝ (Fin d)) (y : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (b : ℝ) : ℝ :=
  ∏ i : Fin m, (1 + Real.exp (-y i * (⟪θ, x i⟫ + b)))⁻¹

theorem logisticLikelihood_pos (x : Fin m → EuclideanSpace ℝ (Fin d)) (y : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (b : ℝ) : 0 < logisticLikelihood x y θ b :=
  Finset.prod_pos fun _ _ ↦ by positivity

/-- Negative log-posterior logistic regression potential (`eq:log_potential`, with
likelihood-consistent parenthesization `-y_i (⟨θ, x_i⟩ + b)`), parameterized by `vₓ > 0`:
`∑ i, log (1 + exp (-y_i * (⟨θ, x_i⟩ + b))) + (1 / (4 * vₓ)) * ‖θ‖² + (1 / 2) * b²`. -/
noncomputable def logisticPotential (x : Fin m → EuclideanSpace ℝ (Fin d)) (y : Fin m → ℝ)
    (vₓ : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  (∑ i : Fin m, Real.softplus (-y i * (⟪weightProj d z, x i⟫ + biasProj d z))) +
    (1 / (4 * vₓ)) * ‖weightProj d z‖ ^ 2 + (1 / 2 : ℝ) * (biasProj d z) ^ 2

theorem logisticPotential_def (x : Fin m → EuclideanSpace ℝ (Fin d)) (y : Fin m → ℝ)
    (vₓ : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    logisticPotential x y vₓ z =
      (∑ i : Fin m, Real.softplus (-y i * (⟪weightProj d z, x i⟫ + biasProj d z))) +
        (1 / (4 * vₓ)) * ‖weightProj d z‖ ^ 2 + (1 / 2 : ℝ) * (biasProj d z) ^ 2 := by
  rw [logisticPotential]

theorem logisticPotential_eq_core (x : Fin m → EuclideanSpace ℝ (Fin d)) (y : Fin m → ℝ)
    (vₓ : ℝ) :
    logisticPotential x y vₓ =
      logisticCorePotential (fun i ↦ (-y i) • paramPair (x i) 1) (1 / (4 * vₓ)) (1 / 2) := by
  ext z
  simp only [logisticPotential_def, logisticCorePotential_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  conv_rhs => rw [← paramPair_weightProj_biasProj z]
  rw [inner_smul_left, RCLike.conj_to_real, inner_paramPair, real_inner_comm (x i)]
  ring

/-- Bayes' rule negative log-posterior identity (`eq:bayes_rule`): with Gaussian prior density
proportional to `exp (-((1 / (4 * vₓ)) * ‖θ‖² + (1 / 2) * b²))`,
`logisticLikelihood x y θ b * exp (-((1 / (4 * vₓ)) * ‖θ‖² + (1 / 2) * b²)) / Z =`
`exp (-logisticPotential x y vₓ (paramPair θ b)) / Z`. -/
theorem logisticLikelihood_mul_prior_eq_exp_neg_potential
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (y : Fin m → ℝ) (vₓ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (b : ℝ) (Z : ℝ) :
    logisticLikelihood x y θ b *
        Real.exp (-((1 / (4 * vₓ)) * ‖θ‖ ^ 2 + (1 / 2 : ℝ) * b ^ 2)) / Z =
      Real.exp (-logisticPotential x y vₓ (paramPair θ b)) / Z := by
  congr 1
  rw [logisticPotential_def, weightProj_paramPair, biasProj_paramPair, logisticLikelihood]
  have hprod : ∏ i : Fin m, (1 + Real.exp (-y i * (⟪θ, x i⟫ + b)))⁻¹ =
      Real.exp (-∑ i : Fin m, Real.softplus (-y i * (⟪θ, x i⟫ + b))) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.exp_neg, Real.exp_softplus]
  rw [hprod, ← Real.exp_add]
  congr 1
  ring

/-- The Bayesian logistic regression potential `logisticPotential x y vₓ` satisfies all four
standing assumptions `(A.1)–(A.4)` whenever `0 < vₓ` (`sect:experiments` remark). -/
theorem logisticPotential_satisfies_A1_to_A4
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (y : Fin m → ℝ) {vₓ : ℝ} (hv : 0 < vₓ) :
    let c : Fin m → EuclideanSpace ℝ (Fin (d + 1)) := fun i ↦ (-y i) • paramPair (x i) 1
    HasPotentialA1 (2 * min (1 / (4 * vₓ)) (1 / 2)) (logisticPotential x y vₓ) ∧
    HasPotentialA2 (2 * max (1 / (4 * vₓ)) (1 / 2) + (1 / 4 : ℝ) * ∑ i : Fin m, ‖c i‖ ^ 2)
      (logisticPotential x y vₓ) ∧
    HasPotentialA3 ((1 / 4 : ℝ) * ∑ i : Fin m, ‖c i‖ ^ 3) (logisticPotential x y vₓ) ∧
    HasPotentialA4 ((1 / 4 : ℝ) * ∑ i : Fin m, ‖c i‖ ^ 4) (logisticPotential x y vₓ) := by
  dsimp only
  rw [logisticPotential_eq_core]
  exact ⟨hasPotentialA1_logisticCorePotential _ (by positivity) (by positivity),
    hasPotentialA2_logisticCorePotential _ (by positivity) (by positivity),
    hasPotentialA3_logisticCorePotential _ _ _,
    hasPotentialA4_logisticCorePotential _ _ _⟩

/-- Literal printed form of `eq:log_potential` in `arXiv:2508.16485v1` (line 511), where
the bias term `+ b` sits outside `-y_i (⟨θ, x_i⟩)`. -/
noncomputable def logisticPotentialLiteral (x : Fin m → EuclideanSpace ℝ (Fin d)) (y : Fin m → ℝ)
    (vₓ : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  (∑ i : Fin m, Real.softplus (-y i * ⟪weightProj d z, x i⟫ + biasProj d z)) +
    (1 / (4 * vₓ)) * ‖weightProj d z‖ ^ 2 + (1 / 2 : ℝ) * (biasProj d z) ^ 2

theorem logisticPotentialLiteral_eq_core (x : Fin m → EuclideanSpace ℝ (Fin d)) (y : Fin m → ℝ)
    (vₓ : ℝ) :
    logisticPotentialLiteral x y vₓ =
      logisticCorePotential (fun i ↦ paramPair ((-y i) • x i) 1) (1 / (4 * vₓ)) (1 / 2) := by
  ext z
  simp only [logisticPotentialLiteral, logisticCorePotential_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  conv_rhs => rw [← paramPair_weightProj_biasProj z]
  rw [inner_paramPair, real_inner_smul_left, real_inner_comm]
  ring

/-- The literal `eq:log_potential` expression also satisfies `(A.1)–(A.4)` whenever `0 < vₓ`. -/
theorem logisticPotentialLiteral_satisfies_A1_to_A4
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (y : Fin m → ℝ) {vₓ : ℝ} (hv : 0 < vₓ) :
    let c : Fin m → EuclideanSpace ℝ (Fin (d + 1)) := fun i ↦ paramPair ((-y i) • x i) 1
    HasPotentialA1 (2 * min (1 / (4 * vₓ)) (1 / 2)) (logisticPotentialLiteral x y vₓ) ∧
    HasPotentialA2 (2 * max (1 / (4 * vₓ)) (1 / 2) + (1 / 4 : ℝ) * ∑ i : Fin m, ‖c i‖ ^ 2)
      (logisticPotentialLiteral x y vₓ) ∧
    HasPotentialA3 ((1 / 4 : ℝ) * ∑ i : Fin m, ‖c i‖ ^ 3) (logisticPotentialLiteral x y vₓ) ∧
    HasPotentialA4 ((1 / 4 : ℝ) * ∑ i : Fin m, ‖c i‖ ^ 4) (logisticPotentialLiteral x y vₓ) := by
  dsimp only
  rw [logisticPotentialLiteral_eq_core]
  exact ⟨hasPotentialA1_logisticCorePotential _ (by positivity) (by positivity),
    hasPotentialA2_logisticCorePotential _ (by positivity) (by positivity),
    hasPotentialA3_logisticCorePotential _ _ _,
    hasPotentialA4_logisticCorePotential _ _ _⟩

end BayesianLogisticRegression

/-! ### Non-vacuous multi-dimensional logistic regression witness -/

section Witness

/-- Concrete 2-feature, 2-sample dataset `x₀ = (1, 0), x₁ = (-1, 0)` with labels `y₀ = 1, y₁ = -1`
verifying strict positivity of `datasetVar` and joint satisfiability of `(A.1)–(A.4)` on `ℝ^(2+1)`
with strictly positive parameters. -/
theorem logisticPotential_witness_nonvacuous :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → ℝ) (m₀ M₁ M₂ M₃ : ℝ),
      0 < datasetVar x ∧ 0 < m₀ ∧ 0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧
      HasPotentialA1 m₀ (logisticPotential x y (datasetVar x)) ∧
      HasPotentialA2 M₁ (logisticPotential x y (datasetVar x)) ∧
      HasPotentialA3 M₂ (logisticPotential x y (datasetVar x)) ∧
      HasPotentialA4 M₃ (logisticPotential x y (datasetVar x)) := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if i = 0 then EuclideanSpace.single 0 (1 : ℝ) else EuclideanSpace.single 0 (-1 : ℝ)
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hij : x 0 ≠ x 1 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x] at h0
    norm_num at h0
  have hv : 0 < datasetVar x := datasetVar_pos (by decide : 0 < 2) hij
  have hsat := logisticPotential_satisfies_A1_to_A4 x y hv
  let c : Fin 2 → EuclideanSpace ℝ (Fin (2 + 1)) := fun i ↦ (-y i) • paramPair (x i) 1
  have hc0 : 0 < ‖c 0‖ := by
    rw [norm_pos_iff]
    intro h0
    have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ biasProj 2 v) h0
    dsimp only [c, y] at hz
    rw [map_smul, biasProj_paramPair, map_zero] at hz
    norm_num at hz
  refine ⟨x, y,
    2 * min (1 / (4 * datasetVar x)) (1 / 2),
    2 * max (1 / (4 * datasetVar x)) (1 / 2) + (1 / 4 : ℝ) * ∑ i : Fin 2, ‖c i‖ ^ 2,
    (1 / 4 : ℝ) * ∑ i : Fin 2, ‖c i‖ ^ 3,
    (1 / 4 : ℝ) * ∑ i : Fin 2, ‖c i‖ ^ 4,
    hv, by positivity, by positivity, ?_, ?_, hsat.1, hsat.2.1, hsat.2.2.1, hsat.2.2.2⟩
  · have hpos : ‖c 0‖ ^ 3 ≤ ∑ i : Fin 2, ‖c i‖ ^ 3 :=
      Finset.single_le_sum (fun _ _ ↦ pow_nonneg (norm_nonneg _) 3) (Finset.mem_univ 0)
    have : 0 < ‖c 0‖ ^ 3 := pow_pos hc0 3
    linarith
  · have hpos : ‖c 0‖ ^ 4 ≤ ∑ i : Fin 2, ‖c i‖ ^ 4 :=
      Finset.single_le_sum (fun _ _ ↦ pow_nonneg (norm_nonneg _) 4) (Finset.mem_univ 0)
    have : 0 < ‖c 0‖ ^ 4 := pow_pos hc0 4
    linarith

end Witness

end Papers.arxiv_2508_16485

end
