module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hardy Pinto, Tiago Roux Oliveira, Liu Hsu,
   "Sliding Mode Control for Uncertain Systems with Time-Varying Delays via Predictor Feedback
   and Super-Twisting Observer", arXiv:2507.21281, https://arxiv.org/abs/2507.21281. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21281.PlantAndPredictor

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Time Differentiation of the Delay Predictor and Lumped Uncertainty Terms

Formalization of the predictor differentiation and lumped uncertainty perturbation definitions from
Pinto, Oliveira, and Hsu (`arXiv:2507.21281v1`, Section 4.1):

1. **Matrix exponential and interval-integral calculus**: exponential splitting identities for
   scalar multiples of a square matrix, product rule for time-dependent `mulVecE` actions, and
   the Leibniz/FTC differentiation rule for 1D interval integrals with differentiable endpoints.
2. **Closed-form time derivative of the delay predictor (`hasDerivAt_predictorX2`)**: factoring
   `NormedSpace.exp (s • A₂₂)` out of the variation-of-constants integral in `predictorX2`,
   differentiating via 1D FTC and the chain rule on `s ↦ s - τ s`, substituting the `x₂`-plant
   dynamics at `t - τ t`, and cancelling the `(1 - deriv τ t) • exp(τ t • A₂₂) A₂₁ x₁(t - τ t)`
   terms (`eqn:dotxhat2`).
3. **Lumped uncertainty signals (`zetaOne`, `zetaTwo`) and norm bounds**: definitions of
   `ζ₁(x, t) = D₁ δ(x, t)` and `ζ₂(x, t) = (1 - τ̇(t)) exp(τ(t) A₂₂) D₂ δ(x(t - τ(t)), t - τ(t))`
   (`eqn:def_zeta`), together with uniform norm bounds `norm_zetaOne_le` and `norm_zetaTwo_le`
   under `IsAdmissibleDelay` and `IsMatchedParamUncertainty`.

## Main declarations

- `exp_sub_smul_eq_mul`, `hasDerivAt_mulVecE_apply`, `integral_hasDerivAt_variable_bounds`.
- `predictorX2_integral_factor`, `hasDerivAt_predictorX2_boundary`,
  `hasDerivAt_predictorX2_integral`, `hasDerivAt_predictorX2_expanded`, `hasDerivAt_predictorX2`,
  `hasDerivAt_predictorX2_of_zero_uncertainty`.
- `zetaOne`, `zetaTwo`, `hasDerivAt_predictorX2_eq_zetaTwo`, `norm_zetaOne_le`, `norm_zetaTwo_le`,
  `norm_zetaTwo_le_of_delayed_bound`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2507_21281

/-! ### Section 1: Matrix Exponential and Interval-Integral Calculus Helpers -/

section CalculusHelpers

/-- Splitting `exp ((s - θ) • A) = exp (s • A) * exp ((-θ) • A)` for a real square matrix `A`. -/
lemma exp_sub_smul_eq_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (s θ : ℝ) :
    NormedSpace.exp ((s - θ) • A) =
      NormedSpace.exp (s • A) * NormedSpace.exp ((-θ) • A) := by
  have hcomm : Commute (s • A) ((-θ) • A) :=
    ((Commute.refl A).smul_left s).smul_right (-θ)
  rw [sub_eq_add_neg, add_smul, Matrix.exp_add_of_commute (s • A) ((-θ) • A) hcomm]

/-- Product identity `exp (t • A) * exp ((-(t - d)) • A) = exp (d • A)`. -/
lemma exp_mul_exp_neg_sub {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t d : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp ((-(t - d)) • A) =
      NormedSpace.exp (d • A) := by
  have h := exp_sub_smul_eq_mul A t (t - d)
  have hsub : t - (t - d) = d := by ring
  rw [hsub] at h
  exact h.symm

/-- Cancellation identity `exp (t • A) * exp ((-t) • A) = 1`. -/
private lemma exp_mul_exp_neg_self {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
  simpa using exp_mul_exp_neg_sub A t 0

/-- Commutativity of `exp (r • A)` with `A`. -/
lemma exp_smul_comm_self {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (r : ℝ) :
    NormedSpace.exp (r • A) * A = A * NormedSpace.exp (r • A) :=
  ((Commute.refl A).smul_left r).exp_left

/-- Product rule for a time-varying matrix `M(s)` acting on a time-varying Euclidean vector
`v(s)` via `mulVecECLM`. -/
lemma hasDerivAt_mulVecECLM_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ}
    {v : ℝ → EuclideanSpace ℝ n} {v' : EuclideanSpace ℝ n} {t : ℝ}
    (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ mulVecECLM (M s) (v s))
      (mulVecECLM M' (v t) + mulVecECLM (M t) v') t := by
  let eL := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : m ↦ ℝ)).symm
  let pL := PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)
  have hsum : ∀ i : m, HasDerivAt (fun s ↦ ∑ j : n, M s i j * v s j)
      (∑ j : n, (M' i j * v t j + M t i j * v' j)) t := by
    intro i
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hMij : HasDerivAt (fun s ↦ M s i j) (M' i j) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt t
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ n → ℝ) i).hasFDerivAt.comp_hasDerivAt
          t hM)
    have hvj : HasDerivAt (fun s ↦ v s j) (v' j) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt t
        (pL.hasFDerivAt.comp_hasDerivAt t hv)
    exact hMij.mul hvj
  have hcoord : HasFDerivAt (fun s (i : m) ↦ ∑ j : n, M s i j * v s j) _ t :=
    hasFDerivAt_pi.mpr fun i ↦ (hsum i).hasFDerivAt
  have hcomp := eL.hasFDerivAt.comp_hasDerivAt t hcoord.hasDerivAt
  refine hcomp.congr_deriv ?_
  ext i
  simp [eL, mulVecECLM_apply, mulVecE_def, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

/-- Leibniz differentiation rule for a 1D interval integral `s ↦ ∫ θ in (a s)..(b s), g θ` with
continuous integrand `g` and differentiable endpoints `a, b`. -/
lemma integral_hasDerivAt_variable_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E} {a b : ℝ → ℝ} {a' b' t : ℝ}
    (hg : Continuous g) (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ ∫ θ in (a s)..(b s), g θ) (b' • g (b t) - a' • g (a t)) t := by
  have hright : HasDerivAt (fun s ↦ ∫ θ in (0 : ℝ)..(b s), g θ) (b' • g (b t)) t := by
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 (b t))
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg.continuousAt
    simpa [Function.comp_def] using hftc.scomp t hb
  have hleft : HasDerivAt (fun s ↦ ∫ θ in (a s)..(0 : ℝ), g θ) (-(a' • g (a t))) t := by
    have hftc := intervalIntegral.integral_hasDerivAt_left
      (hg.intervalIntegrable (a t) 0)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg.continuousAt
    simpa [Function.comp_def, smul_neg] using hftc.scomp t ha
  have hsum : HasDerivAt
      (fun s ↦ (∫ θ in (a s)..(0 : ℝ), g θ) + (∫ θ in (0 : ℝ)..(b s), g θ))
      (-(a' • g (a t)) + b' • g (b t)) t :=
    hleft.add hright
  have heq : (fun s ↦ (∫ θ in (a s)..(0 : ℝ), g θ) + (∫ θ in (0 : ℝ)..(b s), g θ)) =
      fun s ↦ ∫ θ in (a s)..(b s), g θ := by
    ext s
    exact intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (a s) 0) (hg.intervalIntegrable 0 (b s))
  rw [heq, add_comm, ← sub_eq_add_neg] at hsum
  exact hsum

end CalculusHelpers

/-! ### Section 2: Factorization and Time Differentiation of the Delay Predictor -/

section PredictorDerivative

/-- Factor `NormedSpace.exp (s • A₂₂)` out of the convolution integral in `predictorX2` using
`NormedSpace.exp ((s - θ) • A₂₂) = NormedSpace.exp (s • A₂₂) * NormedSpace.exp ((-θ) • A₂₂)` and
`(mulVecECLM (NormedSpace.exp (s • A₂₂))).intervalIntegral_comp_comm`. -/
theorem predictorX2_integral_factor {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    {x₁ : ℝ → EuclideanSpace ℝ n₁} {a b : ℝ}
    (hint : IntervalIntegrable
      (fun θ ↦ mulVecE (NormedSpace.exp ((-θ) • A₂₂) * A₂₁) (x₁ θ)) volume a b) :
    (∫ θ in a..b, mulVecE (NormedSpace.exp ((b - θ) • A₂₂) * A₂₁) (x₁ θ)) =
      mulVecE (NormedSpace.exp (b • A₂₂))
        (∫ θ in a..b, mulVecE (NormedSpace.exp ((-θ) • A₂₂) * A₂₁) (x₁ θ)) := by
  have hcongr :
      (fun θ ↦ mulVecE (NormedSpace.exp ((b - θ) • A₂₂) * A₂₁) (x₁ θ)) =
      fun θ ↦ mulVecECLM (NormedSpace.exp (b • A₂₂))
        (mulVecE (NormedSpace.exp ((-θ) • A₂₂) * A₂₁) (x₁ θ)) := by
    ext θ
    rw [exp_sub_smul_eq_mul, Matrix.mul_assoc, ← mulVecE_mulVecE, mulVecECLM_apply]
  rw [hcongr]
  exact (mulVecECLM (NormedSpace.exp (b • A₂₂))).intervalIntegral_comp_comm hint

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun θ ↦ ∑ i ∈ s, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have heq : (fun θ ↦ ∑ i ∈ insert a t, f i θ) = fun θ ↦ f a θ + ∑ i ∈ t, f i θ := by
      ext θ; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of the transformed integrand `θ ↦ exp ((-θ) • A₂₂) * A₂₁ *ᵥ x₁(θ)` whenever
`x₁` is continuous. -/
lemma continuous_transformed_integrand {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    {x₁ : ℝ → EuclideanSpace ℝ n₁} (hx₁ : Continuous x₁) :
    Continuous fun θ ↦ mulVecE (NormedSpace.exp ((-θ) • A₂₂) * A₂₁) (x₁ θ) := by
  let eL : (n₂ → ℝ) ≃L[ℝ] EuclideanSpace ℝ n₂ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n₂ ↦ ℝ)).symm
  have hexp : Continuous fun θ : ℝ ↦ NormedSpace.exp ((-θ) • A₂₂) :=
    continuous_iff_continuousAt.mpr fun θ ↦
      ((hasDerivAt_exp_smul_const A₂₂ (-θ)).scomp θ (hasDerivAt_neg θ)).continuousAt
  have hcoord : Continuous fun θ (i : n₂) ↦
      ∑ j : n₁, (NormedSpace.exp ((-θ) • A₂₂) * A₂₁) i j * x₁ θ j := by
    refine continuous_pi fun i ↦ continuous_sum_finset Finset.univ fun j _ ↦ ?_
    have hMij : Continuous fun θ : ℝ ↦ (NormedSpace.exp ((-θ) • A₂₂) * A₂₁) i j := by
      simp only [Matrix.mul_apply]
      refine continuous_sum_finset Finset.univ fun k _ ↦ ?_
      exact ((continuous_apply k).comp ((continuous_apply i).comp hexp)).mul continuous_const
    have hx₁j : Continuous fun θ : ℝ ↦ x₁ θ j :=
      (continuous_apply j).comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : n₁ ↦ ℝ)).continuous.comp hx₁)
    exact hMij.mul hx₁j
  exact eL.continuous.comp hcoord

/-- Derivative of the boundary term `s ↦ mulVecE (NormedSpace.exp (τ s • A₂₂)) (x₂ (s - τ s))`
at time `t`. -/
lemma hasDerivAt_predictorX2_boundary {n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    (A₂₂ : Matrix n₂ n₂ ℝ) {τ : ℝ → ℝ} {x₂ : ℝ → EuclideanSpace ℝ n₂}
    {x₂' : EuclideanSpace ℝ n₂} {t : ℝ}
    (hτ : DifferentiableAt ℝ τ t) (hx₂ : HasDerivAt x₂ x₂' (t - τ t)) :
    HasDerivAt (fun s ↦ mulVecE (NormedSpace.exp (τ s • A₂₂)) (x₂ (s - τ s)))
      (deriv τ t • mulVecE (A₂₂ * NormedSpace.exp (τ t • A₂₂)) (x₂ (t - τ t)) +
        (1 - deriv τ t) • mulVecE (NormedSpace.exp (τ t • A₂₂)) x₂') t := by
  have hexp : HasDerivAt (fun s ↦ NormedSpace.exp (τ s • A₂₂))
      (deriv τ t • (A₂₂ * NormedSpace.exp (τ t • A₂₂))) t := by
    simpa [Function.comp_def] using
      (hasDerivAt_exp_smul_const' A₂₂ (τ t)).scomp t hτ.hasDerivAt
  have hdel : HasDerivAt (fun s ↦ s - τ s) (1 - deriv τ t) t :=
    (hasDerivAt_id t).sub hτ.hasDerivAt
  have hx₂_del : HasDerivAt (fun s ↦ x₂ (s - τ s)) ((1 - deriv τ t) • x₂') t := by
    simpa [Function.comp_def] using hx₂.scomp t hdel
  refine (hasDerivAt_mulVecECLM_apply hexp hx₂_del).congr_deriv ?_
  simp only [mulVecECLM_apply, smul_mulVecE, mulVecE_smul]

/-- Derivative of the convolution integral term
`s ↦ ∫ θ in (s - τ s)..s, mulVecE (NormedSpace.exp ((s - θ) • A₂₂) * A₂₁) (x₁ θ)` at time `t`. -/
lemma hasDerivAt_predictorX2_integral {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    {τ : ℝ → ℝ} {x₁ : ℝ → EuclideanSpace ℝ n₁} {t : ℝ}
    (hτ : DifferentiableAt ℝ τ t) (hx₁ : Continuous x₁) :
    HasDerivAt
      (fun s ↦ ∫ θ in (s - τ s)..s, mulVecE (NormedSpace.exp ((s - θ) • A₂₂) * A₂₁) (x₁ θ))
      (mulVecE A₂₁ (x₁ t) -
        (1 - deriv τ t) • mulVecE (NormedSpace.exp (τ t • A₂₂) * A₂₁) (x₁ (t - τ t)) +
        mulVecE A₂₂
          (∫ θ in (t - τ t)..t, mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * A₂₁) (x₁ θ))) t := by
  let g : ℝ → EuclideanSpace ℝ n₂ :=
    fun θ ↦ mulVecE (NormedSpace.exp ((-θ) • A₂₂) * A₂₁) (x₁ θ)
  have hg : Continuous g := continuous_transformed_integrand A₂₁ A₂₂ hx₁
  have hdel : HasDerivAt (fun s ↦ s - τ s) (1 - deriv τ t) t :=
    (hasDerivAt_id t).sub hτ.hasDerivAt
  have hI : HasDerivAt (fun s ↦ ∫ θ in (s - τ s)..s, g θ)
      (g t - (1 - deriv τ t) • g (t - τ t)) t := by
    simpa [one_smul] using integral_hasDerivAt_variable_bounds hg hdel (hasDerivAt_id t)
  have hexp : HasDerivAt (fun s ↦ NormedSpace.exp (s • A₂₂))
      (A₂₂ * NormedSpace.exp (t • A₂₂)) t :=
    hasDerivAt_exp_smul_const' A₂₂ t
  have hprod := hasDerivAt_mulVecECLM_apply hexp hI
  simp only [mulVecECLM_apply] at hprod
  have heq : (fun s ↦ mulVecE (NormedSpace.exp (s • A₂₂)) (∫ θ in (s - τ s)..s, g θ)) =
      fun s ↦ ∫ θ in (s - τ s)..s, mulVecE (NormedSpace.exp ((s - θ) • A₂₂) * A₂₁) (x₁ θ) := by
    funext s
    exact (predictorX2_integral_factor A₂₁ A₂₂ (hg.intervalIntegrable (s - τ s) s)).symm
  rw [heq] at hprod
  refine hprod.congr_deriv ?_
  have hterm1 :
      mulVecE (A₂₂ * NormedSpace.exp (t • A₂₂)) (∫ θ in (t - τ t)..t, g θ) =
      mulVecE A₂₂
        (∫ θ in (t - τ t)..t, mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * A₂₁) (x₁ θ)) := by
    rw [← mulVecE_mulVecE, ← predictorX2_integral_factor A₂₁ A₂₂ (hg.intervalIntegrable _ _)]
  have hterm2 :
      mulVecE (NormedSpace.exp (t • A₂₂)) (g t) = mulVecE A₂₁ (x₁ t) := by
    dsimp only [g]
    rw [mulVecE_mulVecE, ← Matrix.mul_assoc, exp_mul_exp_neg_self, Matrix.one_mul]
  have hterm3 :
      mulVecE (NormedSpace.exp (t • A₂₂)) ((1 - deriv τ t) • g (t - τ t)) =
      (1 - deriv τ t) • mulVecE (NormedSpace.exp (τ t • A₂₂) * A₂₁) (x₁ (t - τ t)) := by
    dsimp only [g]
    rw [mulVecE_smul, mulVecE_mulVecE, ← Matrix.mul_assoc, exp_mul_exp_neg_sub]
  rw [mulVecE_sub, hterm1, hterm2, hterm3]
  abel

/-- Intermediate Leibniz expansion for `x̂̇₂(t)` prior to substituting the `x₂`-dynamics
(Eq. (`eqn:xh2_VOC`) differentiated before substitution). -/
theorem hasDerivAt_predictorX2_expanded {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    {τ : ℝ → ℝ} {x₁ : ℝ → EuclideanSpace ℝ n₁} {x₂ : ℝ → EuclideanSpace ℝ n₂}
    {x₂' : EuclideanSpace ℝ n₂} {t : ℝ}
    (hτ : DifferentiableAt ℝ τ t) (hx₁ : Continuous x₁) (hx₂ : HasDerivAt x₂ x₂' (t - τ t)) :
    HasDerivAt (predictorX2 A₂₁ A₂₂ τ x₁ (fun s ↦ x₂ (s - τ s)))
      ((1 - deriv τ t) • mulVecE (NormedSpace.exp (τ t • A₂₂)) x₂' +
        deriv τ t • mulVecE (A₂₂ * NormedSpace.exp (τ t • A₂₂)) (x₂ (t - τ t)) +
        mulVecE A₂₁ (x₁ t) -
        (1 - deriv τ t) • mulVecE (NormedSpace.exp (τ t • A₂₂) * A₂₁) (x₁ (t - τ t)) +
        mulVecE A₂₂
          (∫ θ in (t - τ t)..t, mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * A₂₁) (x₁ θ))) t := by
  have heq : predictorX2 A₂₁ A₂₂ τ x₁ (fun s ↦ x₂ (s - τ s)) =
      fun s ↦ mulVecE (NormedSpace.exp (τ s • A₂₂)) (x₂ (s - τ s)) +
        ∫ θ in (s - τ s)..s, mulVecE (NormedSpace.exp ((s - θ) • A₂₂) * A₂₁) (x₁ θ) := by
    ext s
    rw [predictorX2_def]
  rw [heq]
  refine ((hasDerivAt_predictorX2_boundary A₂₂ hτ hx₂).add
    (hasDerivAt_predictorX2_integral A₂₁ A₂₂ hτ hx₁)).congr_deriv ?_
  abel

/-- Closed-form time derivative of the delay predictor `x̂₂(t)` along trajectories of the
partitioned system (`eqn:dotxhat2`):
`x̂̇₂(t) = A₂₁ x₁(t) + A₂₂ x̂₂(t) + (1 - τ̇(t)) exp(τ(t) • A₂₂) D₂ δ(x(t - τ(t)), t - τ(t))`. -/
theorem hasDerivAt_predictorX2 {n₁ n₂ h : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype h] (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ)
    {τ : ℝ → ℝ} {x₁ : ℝ → EuclideanSpace ℝ n₁} {x₂ : ℝ → EuclideanSpace ℝ n₂}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h} {t : ℝ}
    (hτ : DifferentiableAt ℝ τ t) (hx₁ : Continuous x₁)
    (hx₂ : HasDerivAt x₂
      (mulVecE A₂₁ (x₁ (t - τ t)) + mulVecE A₂₂ (x₂ (t - τ t)) +
        mulVecE D₂ (δ (packState (x₁ (t - τ t)) (x₂ (t - τ t))) (t - τ t)))
      (t - τ t)) :
    HasDerivAt (predictorX2 A₂₁ A₂₂ τ x₁ (fun s ↦ x₂ (s - τ s)))
      (mulVecE A₂₁ (x₁ t) +
        mulVecE A₂₂ (predictorX2 A₂₁ A₂₂ τ x₁ (fun s ↦ x₂ (s - τ s)) t) +
        (1 - deriv τ t) • mulVecE (NormedSpace.exp (τ t • A₂₂) * D₂)
          (δ (packState (x₁ (t - τ t)) (x₂ (t - τ t))) (t - τ t))) t := by
  refine (hasDerivAt_predictorX2_expanded A₂₁ A₂₂ hτ hx₁ hx₂).congr_deriv ?_
  rw [predictorX2_def, mulVecE_add]
  have hcomm :
      mulVecE (NormedSpace.exp (τ t • A₂₂)) (mulVecE A₂₂ (x₂ (t - τ t))) =
      mulVecE (A₂₂ * NormedSpace.exp (τ t • A₂₂)) (x₂ (t - τ t)) := by
    rw [mulVecE_mulVecE, exp_smul_comm_self]
  have hcomb :
      (1 - deriv τ t) • mulVecE (NormedSpace.exp (τ t • A₂₂)) (mulVecE A₂₂ (x₂ (t - τ t))) +
        deriv τ t • mulVecE (A₂₂ * NormedSpace.exp (τ t • A₂₂)) (x₂ (t - τ t)) =
      mulVecE A₂₂ (mulVecE (NormedSpace.exp (τ t • A₂₂)) (x₂ (t - τ t))) := by
    rw [hcomm, ← add_smul, sub_add_cancel, one_smul, mulVecE_mulVecE]
  simp only [mulVecE_add, smul_add, mulVecE_mulVecE] at hcomb ⊢
  calc
    (1 - deriv τ t) • mulVecE (NormedSpace.exp (τ t • A₂₂) * A₂₁) (x₁ (t - τ t)) +
          (1 - deriv τ t) • mulVecE (NormedSpace.exp (τ t • A₂₂) * A₂₂) (x₂ (t - τ t)) +
        (1 - deriv τ t) • mulVecE (NormedSpace.exp (τ t • A₂₂) * D₂)
          (δ (packState (x₁ (t - τ t)) (x₂ (t - τ t))) (t - τ t)) +
      deriv τ t • mulVecE (A₂₂ * NormedSpace.exp (τ t • A₂₂)) (x₂ (t - τ t)) +
    mulVecE A₂₁ (x₁ t) -
    (1 - deriv τ t) • mulVecE (NormedSpace.exp (τ t • A₂₂) * A₂₁) (x₁ (t - τ t)) +
    mulVecE A₂₂
      (∫ θ in (t - τ t)..t, mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * A₂₁) (x₁ θ))
      = mulVecE A₂₁ (x₁ t) +
          ((1 - deriv τ t) •
              mulVecE (NormedSpace.exp (τ t • A₂₂) * A₂₂) (x₂ (t - τ t)) +
            deriv τ t • mulVecE (A₂₂ * NormedSpace.exp (τ t • A₂₂)) (x₂ (t - τ t))) +
          mulVecE A₂₂
            (∫ θ in (t - τ t)..t, mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * A₂₁) (x₁ θ)) +
          (1 - deriv τ t) • mulVecE (NormedSpace.exp (τ t • A₂₂) * D₂)
            (δ (packState (x₁ (t - τ t)) (x₂ (t - τ t))) (t - τ t)) := by
        abel
    _ = mulVecE A₂₁ (x₁ t) +
          (mulVecE (A₂₂ * NormedSpace.exp (τ t • A₂₂)) (x₂ (t - τ t)) +
            mulVecE A₂₂
              (∫ θ in (t - τ t)..t, mulVecE (NormedSpace.exp ((t - θ) • A₂₂) * A₂₁) (x₁ θ))) +
          (1 - deriv τ t) • mulVecE (NormedSpace.exp (τ t • A₂₂) * D₂)
            (δ (packState (x₁ (t - τ t)) (x₂ (t - τ t))) (t - τ t)) := by
        rw [hcomb]
        abel

/-- In the absence of parametric uncertainties (`δ = 0`), the predictor satisfies the nominal
linear dynamics `x̂̇₂(t) = A₂₁ x₁(t) + A₂₂ x̂₂(t)`. -/
theorem hasDerivAt_predictorX2_of_zero_uncertainty {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₂] (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    {τ : ℝ → ℝ} {x₁ : ℝ → EuclideanSpace ℝ n₁} {x₂ : ℝ → EuclideanSpace ℝ n₂} {t : ℝ}
    (hτ : DifferentiableAt ℝ τ t) (hx₁ : Continuous x₁)
    (hx₂ : HasDerivAt x₂ (mulVecE A₂₁ (x₁ (t - τ t)) + mulVecE A₂₂ (x₂ (t - τ t))) (t - τ t)) :
    HasDerivAt (predictorX2 A₂₁ A₂₂ τ x₁ (fun s ↦ x₂ (s - τ s)))
      (mulVecE A₂₁ (x₁ t) +
        mulVecE A₂₂ (predictorX2 A₂₁ A₂₂ τ x₁ (fun s ↦ x₂ (s - τ s)) t)) t := by
  have hd := hasDerivAt_predictorX2 A₂₁ A₂₂ (0 : Matrix n₂ Unit ℝ) (δ := 0) hτ hx₁
    (by simpa using hx₂)
  simpa using hd

end PredictorDerivative

/-! ### Section 3: Lumped Parametric Uncertainty Perturbations `ζ₁` and `ζ₂` -/

section LumpedUncertainties

/-- Lumped parametric uncertainty term `ζ₁(x, t) := D₁ δ(x, t)` entering the `x₁`-dynamics
(`eqn:def_zeta`). -/
def zetaOne {n₁ n₂ h : Type*} [Fintype h]
    (D₁ : Matrix n₁ h ℝ)
    (δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h)
    (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) (t : ℝ) : EuclideanSpace ℝ n₁ :=
  mulVecE D₁ (δ x t)

theorem zetaOne_def {n₁ n₂ h : Type*} [Fintype h]
    (D₁ : Matrix n₁ h ℝ)
    (δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h)
    (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) (t : ℝ) :
    zetaOne D₁ δ x t = mulVecE D₁ (δ x t) := rfl

/-- Lumped delayed parametric uncertainty term
`ζ₂(x, t) := (1 - τ̇(t)) exp(τ(t) • A₂₂) D₂ δ(x(t - τ(t)), t - τ(t))`
entering the `x̂₂`-dynamics (`eqn:def_zeta`). -/
noncomputable def zetaTwo {n₁ n₂ h : Type*} [Fintype n₂] [DecidableEq n₂] [Fintype h]
    (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ) (τ : ℝ → ℝ)
    (δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h)
    (x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂)) (t : ℝ) : EuclideanSpace ℝ n₂ :=
  (1 - deriv τ t) • mulVecE (NormedSpace.exp (τ t • A₂₂) * D₂) (δ (x (t - τ t)) (t - τ t))

theorem zetaTwo_def {n₁ n₂ h : Type*} [Fintype n₂] [DecidableEq n₂] [Fintype h]
    (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ) (τ : ℝ → ℝ)
    (δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h)
    (x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂)) (t : ℝ) :
    zetaTwo A₂₂ D₂ τ δ x t =
      (1 - deriv τ t) • mulVecE (NormedSpace.exp (τ t • A₂₂) * D₂)
        (δ (x (t - τ t)) (t - τ t)) := rfl

/-- Restating the predictor derivative (`eqn:dotxhat2`) in terms of `zetaTwo` (`eqn:def_zeta`). -/
theorem hasDerivAt_predictorX2_eq_zetaTwo {n₁ n₂ h : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₂] [Fintype h]
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ)
    {τ : ℝ → ℝ} {x₁ : ℝ → EuclideanSpace ℝ n₁} {x₂ : ℝ → EuclideanSpace ℝ n₂}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h} {t : ℝ}
    (hτ : DifferentiableAt ℝ τ t) (hx₁ : Continuous x₁)
    (hx₂ : HasDerivAt x₂
      (mulVecE A₂₁ (x₁ (t - τ t)) + mulVecE A₂₂ (x₂ (t - τ t)) +
        mulVecE D₂ (δ (packState (x₁ (t - τ t)) (x₂ (t - τ t))) (t - τ t)))
      (t - τ t)) :
    HasDerivAt (predictorX2 A₂₁ A₂₂ τ x₁ (fun s ↦ x₂ (s - τ s)))
      (mulVecE A₂₁ (x₁ t) +
        mulVecE A₂₂ (predictorX2 A₂₁ A₂₂ τ x₁ (fun s ↦ x₂ (s - τ s)) t) +
        zetaTwo A₂₂ D₂ τ δ (fun s ↦ packState (x₁ s) (x₂ s)) t) t :=
  hasDerivAt_predictorX2 A₂₁ A₂₂ D₂ hτ hx₁ hx₂

@[simp]
lemma zetaOne_zero {n₁ n₂ h : Type*} [Fintype h]
    (D₁ : Matrix n₁ h ℝ) (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) (t : ℝ) :
    zetaOne D₁ (0 : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h) x t = 0 := by
  simp [zetaOne]

@[simp]
lemma zetaTwo_zero {n₁ n₂ h : Type*} [Fintype n₂] [DecidableEq n₂] [Fintype h]
    (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ) (τ : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂)) (t : ℝ) :
    zetaTwo A₂₂ D₂ τ (0 : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h) x t = 0 := by
  simp [zetaTwo]

/-- Norm bound on `ζ₁(x, t)` under Assumption (`hip:A4`) (`IsMatchedParamUncertainty`). -/
theorem norm_zetaOne_le {n₁ n₂ h : Type*} [Fintype n₁] [Fintype n₂] [Fintype h] [DecidableEq h]
    (D₁ : Matrix n₁ h ℝ)
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h} {deltaBar : ℝ}
    (hδ : IsMatchedParamUncertainty δ deltaBar)
    (x : EuclideanSpace ℝ (n₁ ⊕ n₂)) (t : ℝ) :
    ‖zetaOne D₁ δ x t‖ ≤ deltaBar * ‖D₁‖ * ‖x‖ := by
  calc
    ‖zetaOne D₁ δ x t‖ = ‖mulVecE D₁ (δ x t)‖ := rfl
    _ ≤ ‖D₁‖ * ‖δ x t‖ := norm_mulVecE_le D₁ (δ x t)
    _ ≤ ‖D₁‖ * (deltaBar * ‖x‖) :=
      mul_le_mul_of_nonneg_left (hδ.2 x t) (norm_nonneg D₁)
    _ = deltaBar * ‖D₁‖ * ‖x‖ := by ring

/-- Uniform norm bound on `ζ₂(x, t)` under Assumptions (`hip:A5`) (`IsAdmissibleDelay`) and
(`hip:A4`) (`IsMatchedParamUncertainty`). -/
theorem norm_zetaTwo_le {n₁ n₂ h : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype h] [DecidableEq h]
    (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ)
    {τ : ℝ → ℝ} {rBar : ℝ}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h} {deltaBar : ℝ}
    (hτ : IsAdmissibleDelay τ rBar) (hδ : IsMatchedParamUncertainty δ deltaBar)
    (x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂)) (t : ℝ) :
    ‖zetaTwo A₂₂ D₂ τ δ x t‖ ≤
      deltaBar * (1 + rBar) * ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * ‖x (t - τ t)‖ := by
  have hr_nonneg : 0 ≤ 1 + rBar := by linarith [hτ.1]
  have hrate : ‖1 - deriv τ t‖ ≤ 1 + rBar := by
    calc
      ‖1 - deriv τ t‖ ≤ ‖(1 : ℝ)‖ + ‖deriv τ t‖ := norm_sub_le (1 : ℝ) (deriv τ t)
      _ = 1 + ‖deriv τ t‖ := by rw [norm_one]
      _ ≤ 1 + rBar := add_le_add_right (hτ.2.2.2.2 t) 1
  calc
    ‖zetaTwo A₂₂ D₂ τ δ x t‖
      = ‖1 - deriv τ t‖ *
          ‖mulVecE (NormedSpace.exp (τ t • A₂₂) * D₂) (δ (x (t - τ t)) (t - τ t))‖ := by
        rw [zetaTwo_def, norm_smul]
    _ ≤ (1 + rBar) *
          (‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * ‖δ (x (t - τ t)) (t - τ t)‖) :=
        mul_le_mul hrate (norm_mulVecE_le _ _) (norm_nonneg _) hr_nonneg
    _ ≤ (1 + rBar) *
          (‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * (deltaBar * ‖x (t - τ t)‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ hr_nonneg
        exact mul_le_mul_of_nonneg_left (hδ.2 (x (t - τ t)) (t - τ t)) (norm_nonneg _)
    _ = deltaBar * (1 + rBar) * ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * ‖x (t - τ t)‖ := by
        ring

/-- Razumikhin-style bound on `ζ₂(x, t)` when the delayed state obeys `‖x(t - τ(t))‖ ≤ φ ‖x(t)‖`
(`eqn:condRzmk`, `eqn:Vdot_final`). -/
theorem norm_zetaTwo_le_of_delayed_bound {n₁ n₂ h : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₂] [Fintype h] [DecidableEq h]
    (A₂₂ : Matrix n₂ n₂ ℝ) (D₂ : Matrix n₂ h ℝ)
    {τ : ℝ → ℝ} {rBar : ℝ}
    {δ : EuclideanSpace ℝ (n₁ ⊕ n₂) → ℝ → EuclideanSpace ℝ h} {deltaBar φ : ℝ}
    (hτ : IsAdmissibleDelay τ rBar) (hδ : IsMatchedParamUncertainty δ deltaBar)
    (x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂)) (t : ℝ)
    (hdelay : ‖x (t - τ t)‖ ≤ φ * ‖x t‖) :
    ‖zetaTwo A₂₂ D₂ τ δ x t‖ ≤
      φ * deltaBar * (1 + rBar) * ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * ‖x t‖ := by
  have hbase := norm_zetaTwo_le A₂₂ D₂ hτ hδ x t
  have hcoeff : 0 ≤ deltaBar * (1 + rBar) * ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ := by
    have : 0 < deltaBar := hδ.1
    have : 0 < rBar := hτ.1
    positivity
  calc
    ‖zetaTwo A₂₂ D₂ τ δ x t‖
      ≤ deltaBar * (1 + rBar) * ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * ‖x (t - τ t)‖ := hbase
    _ ≤ deltaBar * (1 + rBar) * ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * (φ * ‖x t‖) :=
        mul_le_mul_of_nonneg_left hdelay hcoeff
    _ = φ * deltaBar * (1 + rBar) * ‖NormedSpace.exp (τ t • A₂₂) * D₂‖ * ‖x t‖ := by
        ring

end LumpedUncertainties

end Papers.arxiv_2507_21281
