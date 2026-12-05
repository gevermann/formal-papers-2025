module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Limin Xu, Zhen Huang, Zhennan Zhou, "Frozen
   Gaussian sampling algorithms for simulating Markovian open quantum systems in the
   semiclassical regime", arXiv:2512.14015 (v1), https://arxiv.org/abs/2512.14015v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2512_14015.Defs
public import Papers.arxiv_2512_14015.TrajectorySensitivity
public import Papers.arxiv_2512_14015.WavepacketDynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2512_14015.SamplingDecomposition
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Formal Counterexamples to Source Discrepancies

This module proves formal counterexamples on canonical carriers under standard Lean axioms for
three Case-1 source discrepancies in Xu, Huang, and Zhou (`arXiv:2512.14015v1`,
`FGS_lindblad.tex`):

1. **Dissipative operator sign discrepancy** (`eq:dissipative_operator`): the printed momentum
   drift coefficient `-Im γ + μ` contradicts Appendix A and Appendix B (`Im γ - μ`), which
   produce `-2` rather than `+2` on the standard Gaussian Wigner function at `(0, 0)` with
   `γ = i`, `μ = -1`.
2. **Lamb-shift block-matrix discrepancy** (`eq:Sigma_dynamics_open`, Theorem 3.1): writing
   `\mathcal{M}` (or its block-diagonal lift `diag(M, M)`) in place of
   `\widetilde{\mathcal{M}} = diag(-M, M)` contradicts the covariance evolution `Σ(t) = G(t)⁻¹`
   at `t = 0` for the Example 1 parameters.
3. **Subquadratic potential regularity discrepancy** (Theorem 4.1(i)–(ii)): the concrete `C²`
   potential `V''(q) = min(√|q|, 1)` satisfies `sup |V''| ≤ 1` without local Lipschitzness of
   `V''`, and produces Monte Carlo variance of order `√(1 - ε)` rather than `O(1 - ε)` for both
   the quadratic observable `a(x, ξ) = ξ²` and the `1`-Lipschitz observable `a(x, ξ) = |ξ|`.

## Main results

* `Papers.arxiv_2512_14015.corrected_dissipative_drift_eq_appendixA_appendixB`,
  `Papers.arxiv_2512_14015.erratum_dissipative_operator_sign_counterexample`
* `Papers.arxiv_2512_14015.erratum_sigma_dynamics_lamb_shift_counterexample`
* `Papers.arxiv_2512_14015.counterexampleV''`, `counterexampleV'`, `counterexampleV`,
  `continuous_counterexampleV''`, `abs_counterexampleV''_le_one`,
  `hasDerivAt_counterexampleV'`, `hasDerivAt_counterexampleV`, `lipschitzWith_abs_momentum`
* `Papers.arxiv_2512_14015.erratum_thm41_quadratic_counterexample`,
  `Papers.arxiv_2512_14015.erratum_thm41_lipschitz_counterexample`
-/

public section

namespace Papers.arxiv_2512_14015

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Operator MatrixOrder NNReal ENNReal

/-! ### Erratum 1: Dissipative operator sign error (`eq:dissipative_operator`) -/

/-- The corrected dissipative drift `-((Im γ + μ) ∂_x(x W) + (Im γ - μ) ∂_ξ(ξ W))` agrees
identically with the expanded Appendix A / Appendix B expression. -/
theorem corrected_dissipative_drift_eq_appendixA_appendixB
    {W : ℝ → ℝ → ℝ} {x ξ : ℝ} (γ : ℂ) (μ : ℝ)
    (hx : DifferentiableAt ℝ (fun u ↦ W u ξ) x)
    (hξ : DifferentiableAt ℝ (fun v ↦ W x v) ξ) :
    -((γ.im + μ) * deriv (fun u ↦ u * W u ξ) x +
      (γ.im - μ) * deriv (fun v ↦ v * W x v) ξ) =
      -(γ.im * (2 * W x ξ + x * deriv (fun u ↦ W u ξ) x +
        ξ * deriv (fun v ↦ W x v) ξ)) +
        μ * (-x * deriv (fun u ↦ W u ξ) x + ξ * deriv (fun v ↦ W x v) ξ) := by
  have hdx : deriv (fun u ↦ u * W u ξ) x = W x ξ + x * deriv (fun u ↦ W u ξ) x := by
    have h := (hasDerivAt_id' x).fun_mul hx.hasDerivAt
    simpa [one_mul, add_comm] using h.deriv
  have hdξ : deriv (fun v ↦ v * W x v) ξ = W x ξ + ξ * deriv (fun v ↦ W x v) ξ := by
    have h := (hasDerivAt_id' ξ).fun_mul hξ.hasDerivAt
    simpa [one_mul, add_comm] using h.deriv
  rw [hdx, hdξ]
  ring

/-- Counterexample to the printed sign in `eq:dissipative_operator`: on the smooth Gaussian
Wigner function `W(x, ξ) = exp(-(x² + ξ²)/2)` with `γ = i` and `μ = -1`, at `(0, 0)` the printed
drift evaluates to `+2` whereas the Appendix A / Appendix B drift evaluates to `-2`. -/
theorem erratum_dissipative_operator_sign_counterexample :
    let W : ℝ → ℝ → ℝ := fun x ξ ↦ Real.exp (-(x ^ 2 + ξ ^ 2) / 2)
    let γ : ℂ := Complex.I
    let μ : ℝ := -1
    let printedDrift : ℝ :=
      -((γ.im + μ) * deriv (fun u ↦ u * W u 0) 0 +
        (-γ.im + μ) * deriv (fun v ↦ v * W 0 v) 0)
    let correctedDrift : ℝ :=
      -((γ.im + μ) * deriv (fun u ↦ u * W u 0) 0 +
        (γ.im - μ) * deriv (fun v ↦ v * W 0 v) 0)
    printedDrift = 2 ∧ correctedDrift = -2 ∧ printedDrift ≠ correctedDrift := by
  intro W γ μ printedDrift correctedDrift
  have hx_diff : DifferentiableAt ℝ (fun u ↦ W u 0) 0 := by
    refine DifferentiableAt.exp ?_
    exact (((differentiableAt_id.pow 2).add (differentiableAt_const _)).neg).div_const 2
  have hξ_diff : DifferentiableAt ℝ (fun v ↦ W 0 v) 0 := by
    refine DifferentiableAt.exp ?_
    exact (((differentiableAt_const _).add (differentiableAt_id.pow 2)).neg).div_const 2
  have hdx : deriv (fun u ↦ u * W u 0) 0 = 1 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).fun_mul hx_diff.hasDerivAt).deriv
    simpa [W] using h
  have hdξ : deriv (fun v ↦ v * W 0 v) 0 = 1 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).fun_mul hξ_diff.hasDerivAt).deriv
    simpa [W] using h
  have hpr : printedDrift = 2 := by
    simp only [printedDrift, γ, μ, Complex.I_im, hdx, hdξ]
    norm_num
  have hcor : correctedDrift = -2 := by
    simp only [correctedDrift, γ, μ, Complex.I_im, hdx, hdξ]
    norm_num
  refine ⟨hpr, hcor, ?_⟩
  rw [hpr, hcor]
  norm_num

/-! ### Erratum 2: Lamb-shift block-matrix mismatch (`eq:Sigma_dynamics_open`) -/

/-- Counterexample to the printed `\mathcal{M}` term in `eq:Sigma_dynamics_open` (Theorem 3.1):
for the Example 1 parameters, `covEvolution` satisfies the repaired Lyapunov ODE with
`lambShiftTildeMatrix μ = diag(-M, M)` at `t = 0`, whereas substituting the block-diagonal lift
`Mblock = diag(M, M)` shifts the `(inl 0, inl 0)` derivative entry by `+20 ≠ 0`. -/
theorem erratum_sigma_dynamics_lamb_shift_counterexample :
    let α : Fin 1 → ℝ := fun _ ↦ 0.4
    let β : Fin 1 → ℝ := fun _ ↦ 0.1
    let γ : Fin 1 → ℂ := fun _ ↦ Complex.I
    let μ : Fin 1 → ℝ := fun _ ↦ -1
    let H : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.diagonal (fun _ ↦ (5 : ℝ))
    let Mblock : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (Matrix.diagonal μ) 0 0 (Matrix.diagonal μ)
    let trueDeriv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      -S₀ * (gammaTwoMatrix γ + lambShiftTildeMatrix μ - (hamiltonianCMatrix (H 0))ᵀ) -
        (gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix (H 0)) * S₀ -
        (gammaOneMatrix γ - diffusionBMatrix α β)
    let printedDeriv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      -S₀ * (gammaTwoMatrix γ + Mblock - (hamiltonianCMatrix (H 0))ᵀ) -
        (gammaTwoMatrix γ + Mblock - hamiltonianCMatrix (H 0)) * S₀ -
        (gammaOneMatrix γ - diffusionBMatrix α β)
    HasDerivAt (covEvolution α β γ μ H S₀) trueDeriv 0 ∧
      printedDeriv (Sum.inl 0) (Sum.inl 0) - trueDeriv (Sum.inl 0) (Sum.inl 0) = 20 ∧
      ¬ HasDerivAt (covEvolution α β γ μ H S₀) printedDeriv 0 := by
  intro α β γ μ H S₀ Mblock trueDeriv printedDeriv
  have htrue : HasDerivAt (covEvolution α β γ μ H S₀) trueDeriv 0 := by
    have h := hasDerivAt_covEvolution α β γ μ (continuous_const : Continuous H) S₀ 0
    simpa [covEvolution_zero, trueDeriv] using h
  have hdiff :
      printedDeriv (Sum.inl 0) (Sum.inl 0) - trueDeriv (Sum.inl 0) (Sum.inl 0) = 20 := by
    have hsub : printedDeriv - trueDeriv =
        -S₀ * (Mblock - lambShiftTildeMatrix μ) - (Mblock - lambShiftTildeMatrix μ) * S₀ := by
      simp only [printedDeriv, trueDeriv]
      noncomm_ring
    have hentry : printedDeriv (Sum.inl 0) (Sum.inl 0) - trueDeriv (Sum.inl 0) (Sum.inl 0) =
        (printedDeriv - trueDeriv) (Sum.inl 0) (Sum.inl 0) := rfl
    rw [hentry, hsub]
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, S₀, Mblock, μ,
      Matrix.diagonal_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, lambShiftTildeMatrix_inl_inl, lambShiftTildeMatrix_inl_inr,
      lambShiftTildeMatrix_inr_inl]
    norm_num
  refine ⟨htrue, hdiff, fun hpr ↦ ?_⟩
  have heq := hpr.unique htrue
  rw [heq, sub_self] at hdiff
  norm_num at hdiff

/-! ### Erratum 3: Subquadratic `C²` potential counterexample to literal Theorem 4.1(i)–(ii) -/

/-- Bounded continuous second derivative `V''(q) = min(√|q|, 1)`, which is Hölder-`1/2` but not
locally Lipschitz at `q = 0`. -/
noncomputable def counterexampleV'' (q : ℝ) : ℝ :=
  min (Real.sqrt |q|) 1

/-- First derivative `V'(q) = ∫₀^q min(√|u|, 1) du` of the counterexample potential. -/
noncomputable def counterexampleV' (q : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..q, counterexampleV'' u

/-- Concrete `C²` subquadratic potential `V(q) = ∫₀^q V'(u) du` with `sup |V''| ≤ 1`. -/
noncomputable def counterexampleV (q : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..q, counterexampleV' u

theorem counterexampleV''_def :
    counterexampleV'' = fun q ↦ min (Real.sqrt |q|) 1 :=
  (rfl)

@[simp]
theorem counterexampleV''_apply (q : ℝ) :
    counterexampleV'' q = min (Real.sqrt |q|) 1 :=
  (rfl)

theorem counterexampleV'_def :
    counterexampleV' = fun q ↦ ∫ u in (0 : ℝ)..q, counterexampleV'' u :=
  (rfl)

theorem counterexampleV'_apply (q : ℝ) :
    counterexampleV' q = ∫ u in (0 : ℝ)..q, counterexampleV'' u :=
  (rfl)

theorem counterexampleV_def :
    counterexampleV = fun q ↦ ∫ u in (0 : ℝ)..q, counterexampleV' u :=
  (rfl)

theorem counterexampleV_apply (q : ℝ) :
    counterexampleV q = ∫ u in (0 : ℝ)..q, counterexampleV' u :=
  (rfl)

/-- Continuity of `counterexampleV''`. -/
theorem continuous_counterexampleV'' : Continuous counterexampleV'' := by
  rw [counterexampleV''_def]
  exact (Real.continuous_sqrt.comp continuous_abs).min continuous_const

/-- Uniform subquadratic bound `|V''(q)| ≤ 1` for all `q ∈ ℝ`. -/
theorem abs_counterexampleV''_le_one (q : ℝ) : |counterexampleV'' q| ≤ 1 := by
  rw [counterexampleV''_apply]
  have hnonneg : 0 ≤ min (Real.sqrt |q|) 1 := le_min (Real.sqrt_nonneg _) zero_le_one
  rw [abs_of_nonneg hnonneg]
  exact min_le_right _ _

/-- Fundamental theorem of calculus: `V'` has derivative `V''` everywhere. -/
theorem hasDerivAt_counterexampleV' (q : ℝ) :
    HasDerivAt counterexampleV' (counterexampleV'' q) q := by
  rw [counterexampleV'_def]
  exact intervalIntegral.integral_hasDerivAt_right
    (continuous_counterexampleV''.intervalIntegrable 0 q)
    (continuous_counterexampleV''.stronglyMeasurableAtFilter _ _)
    continuous_counterexampleV''.continuousAt

/-- Fundamental theorem of calculus: `V` has derivative `V'` everywhere. -/
theorem hasDerivAt_counterexampleV (q : ℝ) :
    HasDerivAt counterexampleV (counterexampleV' q) q := by
  have hcont : Continuous counterexampleV' :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_counterexampleV' r).continuousAt
  rw [counterexampleV_def]
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 q)
    (hcont.stronglyMeasurableAtFilter _ _)
    hcont.continuousAt

/-- The momentum-magnitude observable `y ↦ |y (inr 0)|` is globally `1`-Lipschitz. -/
theorem lipschitzWith_abs_momentum :
    LipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ |y (Sum.inr 0)|) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  calc |(|y₁ (Sum.inr 0)| - |y₂ (Sum.inr 0)|)|
      ≤ |y₁ (Sum.inr 0) - y₂ (Sum.inr 0)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = ‖(y₁ - y₂) (Sum.inr 0)‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖y₁ - y₂‖ := PiLp.norm_apply_le (y₁ - y₂) (Sum.inr 0)

/-! ### Private analytic helpers for Erratum 3 -/

private lemma norm_euclidean1D_le_abs_sum_err (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    ‖v‖ ≤ |v (Sum.inl 0)| + |v (Sum.inr 0)| := by
  have hsq : ‖v‖ ^ 2 = (v (Sum.inl 0)) ^ 2 + (v (Sum.inr 0)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fintype.sum_sum_type]
  have hnn : 0 ≤ |v (Sum.inl 0)| + |v (Sum.inr 0)| := by positivity
  nlinarith [sq_nonneg (‖v‖ - (|v (Sum.inl 0)| + |v (Sum.inr 0)|)),
    sq_abs (v (Sum.inl 0)), sq_abs (v (Sum.inr 0)),
    mul_nonneg (abs_nonneg (v (Sum.inl 0))) (abs_nonneg (v (Sum.inr 0))), norm_nonneg v]

private lemma abs_entry_le_linfty_opNorm
    (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (i j : Fin 1 ⊕ Fin 1) :
    |M i j| ≤ ‖M‖ := by
  have h1 : ‖M i j‖₊ ≤ ∑ k : Fin 1 ⊕ Fin 1, ‖M i k‖₊ :=
    Finset.single_le_sum (f := fun k ↦ ‖M i k‖₊) (fun _ _ ↦ bot_le) (Finset.mem_univ j)
  have h2 : ∑ k : Fin 1 ⊕ Fin 1, ‖M i k‖₊ ≤
      Finset.univ.sup fun r ↦ ∑ k : Fin 1 ⊕ Fin 1, ‖M r k‖₊ :=
    Finset.le_sup (f := fun r ↦ ∑ k : Fin 1 ⊕ Fin 1, ‖M r k‖₊) (Finset.mem_univ i)
  have h3 : (‖M i j‖₊ : ℝ) ≤
      ((Finset.univ.sup fun r ↦ ∑ k : Fin 1 ⊕ Fin 1, ‖M r k‖₊ : ℝ≥0) : ℝ) := by
    exact_mod_cast h1.trans h2
  rw [Matrix.linfty_opNorm_def]
  simpa [Real.norm_eq_abs] using h3

private lemma abs_counterexampleV'_le (q : ℝ) :
    |counterexampleV' q| ≤ |q| * Real.sqrt |q| := by
  rw [counterexampleV'_apply]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) q, ‖counterexampleV'' u‖ ≤ Real.sqrt |q| := by
    intro u hu
    rw [Real.norm_eq_abs, counterexampleV''_apply]
    have hnn : 0 ≤ min (Real.sqrt |u|) 1 := le_min (Real.sqrt_nonneg _) zero_le_one
    rw [abs_of_nonneg hnn]
    refine (min_le_left _ _).trans (Real.sqrt_le_sqrt ?_)
    rcases le_total 0 q with hq | hq
    · rw [Set.uIoc_of_le hq] at hu
      rw [abs_of_nonneg hu.1.le, abs_of_nonneg hq]
      exact hu.2
    · rw [Set.uIoc_of_ge hq] at hu
      rw [abs_of_nonpos hu.2, abs_of_nonpos hq]
      linarith [hu.1]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, sub_zero, mul_comm] at hint
  exact hint

private lemma counterexampleV'_zero : counterexampleV' 0 = 0 := by
  rw [counterexampleV'_apply, intervalIntegral.integral_same]

private lemma centerFlow1D_counterexample_zero
    {K : ℝ≥0} (hL : LipschitzWith K (centerField1D counterexampleV' 0 0)) (s : ℝ) :
    centerFlow1D counterexampleV' 0 0 hL 0 s = 0 := by
  have hconst : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)))
      (centerField1D counterexampleV' 0 0 0) t := by
    intro t
    have hz : centerField1D counterexampleV' 0 0 0 = 0 := by
      ext i
      rcases i with i | i
      · fin_cases i; simp [centerField1D_inl]
      · fin_cases i; simp [centerField1D_inr, counterexampleV'_zero]
    rw [hz]
    exact hasDerivAt_const t 0
  have heq := eq_centerFlow1D counterexampleV' 0 0 hL hconst
  exact (congrFun heq s).symm

private lemma norm_centerFlow1D_counterexample_le
    {K : ℝ≥0} (hL : LipschitzWith K (centerField1D counterexampleV' 0 0))
    (hK : (K : ℝ) = 2)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    ‖centerFlow1D counterexampleV' 0 0 hL z s‖ ≤ 3 * ‖z‖ := by
  have h := norm_centerFlow1D_sub_le counterexampleV' 0 0 hL z 0 s
  rw [centerFlow1D_counterexample_zero hL s, sub_zero, sub_zero, hK] at h
  have hexp : Real.exp (2 * |s|) ≤ 3 := by
    have hval : 2 * |s| ≤ 1 := by
      rw [abs_of_nonneg hs0]
      linarith
    exact (Real.exp_le_exp.mpr hval).trans (by linarith [Real.exp_one_lt_d9])
  exact h.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg z))

private lemma covFlow1D_counterexample_entry_bound
    {K : ℝ≥0} (hL : LipschitzWith K (centerField1D counterexampleV' 0 0))
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (i j : Fin 1 ⊕ Fin 1) :
    |covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z s i j| ≤ 8 := by
  have hnorm := norm_covFlow1D_le 0 0 hL continuous_counterexampleV''
    abs_counterexampleV''_le_one 1 z s
  have h1 : ‖(1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)‖ = 1 := by
    rw [Matrix.linfty_opNorm_def]
    have hrow : ∀ r : Fin 1 ⊕ Fin 1,
        ∑ k : Fin 1 ⊕ Fin 1, ‖(1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) r k‖₊ = 1 := by
      intro r
      rcases r with r | r <;> fin_cases r <;>
        simp [Fintype.sum_sum_type, Matrix.one_apply]
    simp [hrow, Finset.sup_const]
  have hD : diffusionDiffMatrix (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ))
      (fun _ : Fin 1 ↦ (0 : ℂ)) = 0 := by
    ext r c
    rcases r with r | r <;> rcases c with c | c <;> fin_cases r <;> fin_cases c <;>
      simp [diffusionDiffMatrix_inl_inl, diffusionDiffMatrix_inl_inr,
        diffusionDiffMatrix_inr_inl, diffusionDiffMatrix_inr_inr]
  have hbound : covFlowBound1D 0 0 0 0 1 1 s ≤ 8 := by
    rw [covFlowBound1D_def, h1, hD, norm_zero, zero_mul, add_zero, one_mul, driftBound1D_def]
    have harg : 2 * (|(0 : ℂ).im + 0| + |(0 : ℂ).im - 0| + 1 + max (1 : ℝ) 0) * |s| ≤ 2 := by
      rw [abs_of_nonneg hs0]
      simp only [Complex.zero_im, add_zero, sub_zero, abs_zero, zero_add]
      rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
      linarith
    have hexp2 : Real.exp 2 ≤ 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have he1 := Real.exp_one_lt_d9
      have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith
    exact (Real.exp_le_exp.mpr harg).trans hexp2
  exact (abs_entry_le_linfty_opNorm _ i j).trans (hnorm.trans hbound)

private lemma continuous_matrix_entry {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hf : Continuous f)
    (i j : Fin 1 ⊕ Fin 1) :
    Continuous (fun x ↦ f x i j) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendsto_nhds.mp hf.continuousAt ε hε] with y hy
  rw [Real.dist_eq]
  exact (abs_entry_le_linfty_opNorm (f y - f x) i j).trans_lt (by simpa [dist_eq_norm] using hy)

private lemma hasDerivAt_matrix_entry
    {f : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    {f' : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (i j : Fin 1 ⊕ Fin 1) :
    HasDerivAt (fun t ↦ f t i j) (f' i j) s :=
  hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) j

private lemma hasDerivAt_covFlow1D_counterexample_s12
    {K : ℝ≥0} (hL : LipschitzWith K (centerField1D counterexampleV' 0 0))
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (s : ℝ) :
    HasDerivAt
      (fun t ↦ covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z t
        (Sum.inl 0) (Sum.inr 0))
      (covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z s (Sum.inr 0) (Sum.inr 0) -
        counterexampleV'' (centerFlow1D counterexampleV' 0 0 hL z s (Sum.inl 0)) *
          covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z s (Sum.inl 0) (Sum.inl 0))
      s := by
  have hd := hasDerivAt_matrix_entry
    (hasDerivAt_covFlow1D 0 0 hL continuous_counterexampleV'' 1 z s) (Sum.inl 0) (Sum.inr 0)
  refine hd.congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    lyapunovDriftMatrix_inl_inl, lyapunovDriftMatrix_inl_inr,
    lyapunovDriftMatrix_inr_inl, lyapunovDriftMatrix_inr_inr,
    diffusionDiffMatrix_inl_inr, Matrix.of_apply, Complex.zero_im, Complex.zero_re, ↓reduceIte]
  ring

private lemma hasDerivAt_covFlow1D_counterexample_s22
    {K : ℝ≥0} (hL : LipschitzWith K (centerField1D counterexampleV' 0 0))
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (s : ℝ) :
    HasDerivAt
      (fun t ↦ covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z t
        (Sum.inr 0) (Sum.inr 0))
      (-2 * counterexampleV'' (centerFlow1D counterexampleV' 0 0 hL z s (Sum.inl 0)) *
        covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z s (Sum.inl 0) (Sum.inr 0))
      s := by
  have hd := hasDerivAt_matrix_entry
    (hasDerivAt_covFlow1D 0 0 hL continuous_counterexampleV'' 1 z s) (Sum.inr 0) (Sum.inr 0)
  have hsym : covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z s
      (Sum.inr 0) (Sum.inl 0) =
      covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z s
        (Sum.inl 0) (Sum.inr 0) := by
    have hs := isSymm_covFlow1D 0 0 hL continuous_counterexampleV''
      (Matrix.isSymm_one : (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).IsSymm) z s
    exact congrFun (congrFun hs (Sum.inl 0)) (Sum.inr 0)
  refine hd.congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    lyapunovDriftMatrix_inr_inl, lyapunovDriftMatrix_inr_inr,
    diffusionDiffMatrix_inr_inr, Matrix.of_apply, Complex.zero_im, ↓reduceIte]
  rw [hsym]
  ring

private lemma lower_bound_of_hasDerivAt_ge {f : ℝ → ℝ} {c a b : ℝ}
    (hab : a ≤ b)
    (hf : ∀ s ∈ Set.Icc a b, ∃ d, HasDerivAt f d s ∧ c ≤ d) :
    f a + c * (b - a) ≤ f b := by
  let g : ℝ → ℝ := fun s ↦ f s - c * s
  have hg_has : ∀ s ∈ Set.Icc a b, ∃ d, HasDerivAt g (d - c) s ∧ c ≤ d := fun s hs ↦ by
    rcases hf s hs with ⟨d, hd, hcd⟩
    refine ⟨d, ?_, hcd⟩
    have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c s := by
      simpa using (hasDerivAt_id s).const_mul c
    exact hd.sub hlin
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun s hs ↦ by
    rcases hg_has s hs with ⟨_, hd, _⟩
    exact hd.continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc a b)) := fun s hs ↦ by
    rcases hg_has s (interior_subset hs) with ⟨_, hd, _⟩
    exact hd.differentiableAt.differentiableWithinAt
  have hg_deriv : ∀ s ∈ interior (Set.Icc a b), 0 ≤ deriv g s := fun s hs ↦ by
    rcases hg_has s (interior_subset hs) with ⟨d, hd, hcd⟩
    rw [hd.deriv]
    linarith
  have hmono : MonotoneOn g (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hg_cont hg_diff hg_deriv
  have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only [g] at hle
  linarith

private def boxA1 : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :=
  {g | |g (Sum.inl 0)| ≤ (1 : ℝ) / 10 ^ 6 ∧ |g (Sum.inr 0)| ≤ (1 : ℝ) / 10 ^ 6}

private def boxA2 : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :=
  {g | 1 ≤ g (Sum.inl 0) ∧ g (Sum.inl 0) ≤ 2 ∧ 0 ≤ g (Sum.inr 0) ∧ g (Sum.inr 0) ≤ 1}

private lemma measurableSet_boxA1 : MeasurableSet boxA1 := by
  have h1 : Measurable (fun g : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ |g (Sum.inl 0)|) :=
    continuous_abs.measurable.comp (EuclideanSpace.proj (Sum.inl 0)).continuous.measurable
  have h2 : Measurable (fun g : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ |g (Sum.inr 0)|) :=
    continuous_abs.measurable.comp (EuclideanSpace.proj (Sum.inr 0)).continuous.measurable
  exact (h1 measurableSet_Iic).inter (h2 measurableSet_Iic)

private lemma measurableSet_boxA2 : MeasurableSet boxA2 := by
  have h1 : Measurable (fun g : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ g (Sum.inl 0)) :=
    (EuclideanSpace.proj (Sum.inl 0)).continuous.measurable
  have h2 : Measurable (fun g : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ g (Sum.inr 0)) :=
    (EuclideanSpace.proj (Sum.inr 0)).continuous.measurable
  exact (h1 measurableSet_Ici).inter
    ((h1 measurableSet_Iic).inter ((h2 measurableSet_Ici).inter (h2 measurableSet_Iic)))

private lemma stdGaussian_real_pos_of_open_subset
    {A U : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hUA : U ⊆ A) :
    0 < (stdGaussian (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))).real A := by
  have hdens := TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin 1 ⊕ Fin 1)
  have hvol : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hposU : 0 < stdGaussian (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) U := by
    rw [hdens, MeasureTheory.withDensity_apply _ hU_open.measurableSet]
    refine (MeasureTheory.setLIntegral_pos_iff ?_).mpr ?_
    · refine ENNReal.measurable_ofReal.comp ?_
      exact measurable_const.mul (Real.continuous_exp.measurable.comp
        (((continuous_norm.pow 2).neg).div_const 2).measurable)
    · have hsupp : Function.support (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
          ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin 1 ⊕ Fin 1) : ℝ) / 2) *
            Real.exp (-‖x‖ ^ 2 / 2))) = Set.univ := by
        ext x
        simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq, ENNReal.ofReal_eq_zero,
          not_le]
        positivity
      rw [hsupp, Set.univ_inter]
      exact hvol
  have hposA : 0 < stdGaussian (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) A :=
    lt_of_lt_of_le hposU (measure_mono hUA)
  exact ENNReal.toReal_pos hposA.ne' (measure_ne_top _ _)

private lemma stdGaussian_real_boxA1_pos :
    0 < (stdGaussian (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))).real boxA1 := by
  let U : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :=
    {g | |g (Sum.inl 0)| < (1 : ℝ) / 10 ^ 6 ∧ |g (Sum.inr 0)| < (1 : ℝ) / 10 ^ 6}
  have hopen : IsOpen U :=
    (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (Sum.inl 0)).continuous)
      continuous_const).inter
    (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (Sum.inr 0)).continuous)
      continuous_const)
  have hne : U.Nonempty := ⟨0, by simp [U]⟩
  have hsub : U ⊆ boxA1 := fun g ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩
  exact stdGaussian_real_pos_of_open_subset hopen hne hsub

private lemma stdGaussian_real_boxA2_pos :
    0 < (stdGaussian (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))).real boxA2 := by
  let U : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :=
    {g | 1 < g (Sum.inl 0) ∧ g (Sum.inl 0) < 2 ∧ 0 < g (Sum.inr 0) ∧ g (Sum.inr 0) < 1}
  have hopen : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (Sum.inl 0)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (Sum.inl 0)).continuous continuous_const).inter
        ((isOpen_lt continuous_const (EuclideanSpace.proj (Sum.inr 0)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (Sum.inr 0)).continuous continuous_const)))
  let g₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    (3 / 2 : ℝ) • EuclideanSpace.single (Sum.inl 0) 1 +
      (1 / 2 : ℝ) • EuclideanSpace.single (Sum.inr 0) 1
  have hne : U.Nonempty := ⟨g₀, by simp [U, g₀]; norm_num⟩
  have hsub : U ⊆ boxA2 := fun g ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.le, h2.le, h3.le, h4.le⟩
  exact stdGaussian_real_pos_of_open_subset hopen hne hsub

private lemma s22_lower_on_boxA1
    {K : ℝ≥0} (hL : LipschitzWith K (centerField1D counterexampleV' 0 0)) (hK : (K : ℝ) = 2)
    {σ : ℝ} (hσ : 0 < σ) {g : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)} (hg : g ∈ boxA1) :
    1 - (1 / 24 : ℝ) * Real.sqrt σ ≤
      covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 (σ • g) (1 / 2)
        (Sum.inr 0) (Sum.inr 0) := by
  have hg_norm : ‖g‖ ≤ 2 / 10 ^ 6 := by
    have := norm_euclidean1D_le_abs_sum_err g
    linarith [hg.1, hg.2]
  have hz_norm : ‖σ • g‖ ≤ 2 / 10 ^ 6 * σ := by
    rw [norm_smul, Real.norm_of_nonneg hσ.le]
    nlinarith
  have hconst : 16 * Real.sqrt (6 / 10 ^ 6) ≤ (1 / 12 : ℝ) := by
    have hsq : (16 * Real.sqrt (6 / 10 ^ 6)) ^ 2 ≤ ((1 / 12 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg (6 / 10 ^ 6)]
  have hstep := lower_bound_of_hasDerivAt_ge (a := 0) (b := 1 / 2)
    (c := -(1 / 12 : ℝ) * Real.sqrt σ) (by norm_num) fun s ⟨hs0, hs1⟩ ↦ by
    refine ⟨_, hasDerivAt_covFlow1D_counterexample_s22 hL (σ • g) s, ?_⟩
    have hq_abs : |centerFlow1D counterexampleV' 0 0 hL (σ • g) s (Sum.inl 0)| ≤
        6 / 10 ^ 6 * σ := by
      have h1 := PiLp.norm_apply_le (centerFlow1D counterexampleV' 0 0 hL (σ • g) s) (Sum.inl 0)
      rw [Real.norm_eq_abs] at h1
      linarith [norm_centerFlow1D_counterexample_le hL hK (σ • g) hs0 hs1]
    have hh_nn :
        0 ≤ counterexampleV'' (centerFlow1D counterexampleV' 0 0 hL (σ • g) s (Sum.inl 0)) :=
      le_min (Real.sqrt_nonneg _) zero_le_one
    have hh_le : counterexampleV'' (centerFlow1D counterexampleV' 0 0 hL (σ • g) s (Sum.inl 0)) ≤
        Real.sqrt (6 / 10 ^ 6) * Real.sqrt σ := by
      rw [counterexampleV''_apply, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6 / 10 ^ 6)]
      exact (min_le_left _ _).trans (Real.sqrt_le_sqrt hq_abs)
    have hs12_abs :
        |covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 (σ • g) s
          (Sum.inl 0) (Sum.inr 0)| ≤ 8 :=
      covFlow1D_counterexample_entry_bound hL (σ • g) hs0 hs1 (Sum.inl 0) (Sum.inr 0)
    have hs12_le :
        covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 (σ • g) s
          (Sum.inl 0) (Sum.inr 0) ≤ 8 := (le_abs_self _).trans hs12_abs
    have hprod :
        2 * counterexampleV'' (centerFlow1D counterexampleV' 0 0 hL (σ • g) s (Sum.inl 0)) *
          covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 (σ • g) s
            (Sum.inl 0) (Sum.inr 0) ≤ (1 / 12 : ℝ) * Real.sqrt σ := by
      have h1 :
          2 * counterexampleV'' (centerFlow1D counterexampleV' 0 0 hL (σ • g) s (Sum.inl 0)) *
            covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 (σ • g) s
              (Sum.inl 0) (Sum.inr 0) ≤
            2 * (Real.sqrt (6 / 10 ^ 6) * Real.sqrt σ) * 8 := by
        nlinarith [Real.sqrt_nonneg σ]
      nlinarith [Real.sqrt_nonneg σ]
    linarith
  have hinit : covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 (σ • g) 0
      (Sum.inr 0) (Sum.inr 0) = 1 := by
    simp [covFlow1D_zero]
  rw [hinit] at hstep
  linarith

private lemma center_and_s22_bounds_on_boxA2
    {K : ℝ≥0} (hL : LipschitzWith K (centerField1D counterexampleV' 0 0)) (hK : (K : ℝ) = 2)
    {σ : ℝ} (hσ : 0 < σ) (hσ_small : Real.sqrt σ ≤ 1 / 96)
    {g : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)} (hg : g ∈ boxA2) :
    |centerFlow1D counterexampleV' 0 0 hL (σ • g) (1 / 2) (Sum.inr 0)| ≤ 9 * σ ∧
      covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 (σ • g) (1 / 2)
        (Sum.inr 0) (Sum.inr 0) ≤ 1 - (1 / 12 : ℝ) * Real.sqrt σ := by
  set z := σ • g
  have hsqrt_nn : 0 ≤ Real.sqrt σ := Real.sqrt_nonneg σ
  have hσ_le1 : σ ≤ 1 := by
    have : (Real.sqrt σ) ^ 2 ≤ (1 / 96 : ℝ) ^ 2 := by nlinarith
    rw [Real.sq_sqrt hσ.le] at this
    linarith
  have hg_norm : ‖g‖ ≤ 3 := by
    have := norm_euclidean1D_le_abs_sum_err g
    rw [abs_of_nonneg (by linarith [hg.1] : 0 ≤ g (Sum.inl 0)),
      abs_of_nonneg hg.2.2.1] at this
    linarith [hg.2.1, hg.2.2.2]
  have hz_norm : ‖z‖ ≤ 3 * σ := by
    rw [norm_smul, Real.norm_of_nonneg hσ.le]
    nlinarith
  have hq_abs_all : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      |centerFlow1D counterexampleV' 0 0 hL z s (Sum.inl 0)| ≤ 9 * σ := fun s ⟨hs0, hs1⟩ ↦ by
    have h1 := PiLp.norm_apply_le (centerFlow1D counterexampleV' 0 0 hL z s) (Sum.inl 0)
    rw [Real.norm_eq_abs] at h1
    linarith [norm_centerFlow1D_counterexample_le hL hK z hs0 hs1]
  have hp_abs_half : |centerFlow1D counterexampleV' 0 0 hL z (1 / 2) (Sum.inr 0)| ≤ 9 * σ := by
    have h1 := PiLp.norm_apply_le (centerFlow1D counterexampleV' 0 0 hL z (1 / 2)) (Sum.inr 0)
    rw [Real.norm_eq_abs] at h1
    linarith [norm_centerFlow1D_counterexample_le hL hK z (by norm_num) le_rfl]
  have hp_ge : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      -14 * σ * Real.sqrt σ ≤ centerFlow1D counterexampleV' 0 0 hL z s (Sum.inr 0) := by
    intro s ⟨hs0, hs1⟩
    have hstep := lower_bound_of_hasDerivAt_ge (a := 0) (b := s)
      (c := -27 * σ * Real.sqrt σ) hs0 fun t ⟨ht0, hts⟩ ↦ by
      have ht1 : t ≤ 1 / 2 := hts.trans hs1
      refine ⟨_, hasDerivAt_centerFlow1D_p counterexampleV' 0 0 hL z t, ?_⟩
      simp only [Complex.zero_im, sub_zero, zero_mul, add_zero]
      have hqt := hq_abs_all t ⟨ht0, ht1⟩
      have hV' := abs_counterexampleV'_le (centerFlow1D counterexampleV' 0 0 hL z t (Sum.inl 0))
      have hsq : Real.sqrt |centerFlow1D counterexampleV' 0 0 hL z t (Sum.inl 0)| ≤
          3 * Real.sqrt σ := by
        have h9 : Real.sqrt (9 * σ) = 3 * Real.sqrt σ := by
          rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        exact (Real.sqrt_le_sqrt hqt).trans_eq h9
      have hmul : |counterexampleV' (centerFlow1D counterexampleV' 0 0 hL z t (Sum.inl 0))| ≤
          27 * σ * Real.sqrt σ := by
        calc |counterexampleV' (centerFlow1D counterexampleV' 0 0 hL z t (Sum.inl 0))|
            ≤ |centerFlow1D counterexampleV' 0 0 hL z t (Sum.inl 0)| *
                Real.sqrt |centerFlow1D counterexampleV' 0 0 hL z t (Sum.inl 0)| := hV'
          _ ≤ (9 * σ) * (3 * Real.sqrt σ) :=
              mul_le_mul hqt hsq (Real.sqrt_nonneg _) (by positivity)
          _ = 27 * σ * Real.sqrt σ := by ring
      linarith [(le_abs_self _).trans hmul]
    have hp0 : 0 ≤ centerFlow1D counterexampleV' 0 0 hL z 0 (Sum.inr 0) := by
      simp only [centerFlow1D_zero, z, PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg hσ.le hg.2.2.1
    have hprod_nn : 0 ≤ σ * Real.sqrt σ := mul_nonneg hσ.le hsqrt_nn
    have hs_bound : -14 * (σ * Real.sqrt σ) ≤ -27 * (σ * Real.sqrt σ) * (s - 0) := by nlinarith
    linarith
  have hq_ge : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      σ / 2 ≤ centerFlow1D counterexampleV' 0 0 hL z s (Sum.inl 0) := by
    intro s ⟨hs0, hs1⟩
    have hstep := lower_bound_of_hasDerivAt_ge (a := 0) (b := s)
      (c := -14 * σ * Real.sqrt σ) hs0 fun t ⟨ht0, hts⟩ ↦ by
      refine ⟨_, hasDerivAt_centerFlow1D_q counterexampleV' 0 0 hL z t, ?_⟩
      simp only [Complex.zero_im, add_zero, zero_mul]
      exact hp_ge t ⟨ht0, hts.trans hs1⟩
    have hq0 : σ ≤ centerFlow1D counterexampleV' 0 0 hL z 0 (Sum.inl 0) := by
      simp only [centerFlow1D_zero, z, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hg.1]
    have hprod_nn : 0 ≤ σ * Real.sqrt σ := mul_nonneg hσ.le hsqrt_nn
    have hs_bound : -7 * (σ * Real.sqrt σ) ≤ -14 * (σ * Real.sqrt σ) * (s - 0) := by nlinarith
    have hsmall : 7 * (σ * Real.sqrt σ) ≤ σ / 2 := by nlinarith
    linarith
  have hh_bounds : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      Real.sqrt (σ / 2) ≤
        counterexampleV'' (centerFlow1D counterexampleV' 0 0 hL z s (Sum.inl 0)) ∧
      counterexampleV'' (centerFlow1D counterexampleV' 0 0 hL z s (Sum.inl 0)) ≤
        3 * Real.sqrt σ := by
    intro s hs
    rw [counterexampleV''_apply]
    constructor
    · refine le_min ?_ ?_
      · refine Real.sqrt_le_sqrt ?_
        exact (hq_ge s hs).trans (le_abs_self _)
      · rw [Real.sqrt_le_one]
        linarith
    · refine (min_le_left _ _).trans ?_
      have h9 : Real.sqrt (9 * σ) = 3 * Real.sqrt σ := by
        rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      exact (Real.sqrt_le_sqrt (hq_abs_all s hs)).trans_eq h9
  have hs22_ge : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      3 / 4 ≤ covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z s
        (Sum.inr 0) (Sum.inr 0) := by
    intro s ⟨hs0, hs1⟩
    have hstep := lower_bound_of_hasDerivAt_ge (a := 0) (b := s)
      (c := -48 * Real.sqrt σ) hs0 fun t ⟨ht0, hts⟩ ↦ by
      refine ⟨_, hasDerivAt_covFlow1D_counterexample_s22 hL z t, ?_⟩
      have hht := (hh_bounds t ⟨ht0, hts.trans hs1⟩).2
      have hht_nn :
          0 ≤ counterexampleV'' (centerFlow1D counterexampleV' 0 0 hL z t (Sum.inl 0)) :=
        le_min (Real.sqrt_nonneg _) zero_le_one
      have hs12_le :
          covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z t (Sum.inl 0) (Sum.inr 0) ≤
            8 :=
        (le_abs_self _).trans
          (covFlow1D_counterexample_entry_bound hL z ht0 (hts.trans hs1) (Sum.inl 0) (Sum.inr 0))
      nlinarith
    have h0 : covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z 0
        (Sum.inr 0) (Sum.inr 0) = 1 := by
      simp [covFlow1D_zero]
    rw [h0] at hstep
    nlinarith
  have hs12_ge : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      s / 2 ≤ covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z s
        (Sum.inl 0) (Sum.inr 0) := by
    intro s ⟨hs0, hs1⟩
    have hstep := lower_bound_of_hasDerivAt_ge (a := 0) (b := s)
      (c := (1 / 2 : ℝ)) hs0 fun t ⟨ht0, hts⟩ ↦ by
      have ht1 : t ≤ 1 / 2 := hts.trans hs1
      refine ⟨_, hasDerivAt_covFlow1D_counterexample_s12 hL z t, ?_⟩
      have hs22t := hs22_ge t ⟨ht0, ht1⟩
      have hht := (hh_bounds t ⟨ht0, ht1⟩).2
      have hht_nn :
          0 ≤ counterexampleV'' (centerFlow1D counterexampleV' 0 0 hL z t (Sum.inl 0)) :=
        le_min (Real.sqrt_nonneg _) zero_le_one
      have hs11_le :
          covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z t (Sum.inl 0) (Sum.inl 0) ≤
            8 :=
        (le_abs_self _).trans
          (covFlow1D_counterexample_entry_bound hL z ht0 ht1 (Sum.inl 0) (Sum.inl 0))
      nlinarith
    have h0 : covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z 0
        (Sum.inl 0) (Sum.inr 0) = 0 := by
      simp [covFlow1D_zero]
    rw [h0] at hstep
    linarith
  let aux : ℝ → ℝ := fun s ↦
    covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z s (Sum.inr 0) (Sum.inr 0) +
      (1 / 2 : ℝ) * Real.sqrt (σ / 2) * s ^ 2
  have haux_deriv : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt aux
        (-2 * counterexampleV'' (centerFlow1D counterexampleV' 0 0 hL z s (Sum.inl 0)) *
            covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z s (Sum.inl 0) (Sum.inr 0) +
          Real.sqrt (σ / 2) * s) s := fun s _ ↦ by
    have h1 := hasDerivAt_covFlow1D_counterexample_s22 hL z s
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sqrt (σ / 2) * t ^ 2)
        (Real.sqrt (σ / 2) * s) s := by
      have h := ((hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * Real.sqrt (σ / 2)))
      refine h.congr_deriv ?_
      ring
    exact h1.add h2
  have haux_anti : AntitoneOn aux (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
      (fun s hs ↦ (haux_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (haux_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hs' := interior_subset hs
    rw [(haux_deriv s hs').deriv]
    have hlo := (hh_bounds s hs').1
    have hs12 := hs12_ge s hs'
    have hprod : Real.sqrt (σ / 2) * s ≤
        2 * counterexampleV'' (centerFlow1D counterexampleV' 0 0 hL z s (Sum.inl 0)) *
          covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z s
            (Sum.inl 0) (Sum.inr 0) := by
      have hmul := mul_le_mul hlo hs12 (by linarith [hs'.1])
        (le_min (Real.sqrt_nonneg _) zero_le_one)
      linarith
    linarith
  have haux_le := haux_anti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have haux0 : aux 0 = 1 := by
    simp [aux, covFlow1D_zero]
  rw [haux0] at haux_le
  have hcomp : (1 / 12 : ℝ) * Real.sqrt σ ≤ (1 / 8 : ℝ) * Real.sqrt (σ / 2) := by
    have hsq : ((1 / 12 : ℝ) * Real.sqrt σ) ^ 2 ≤ ((1 / 8 : ℝ) * Real.sqrt (σ / 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt (by linarith)]
      linarith
    nlinarith [Real.sqrt_nonneg σ, Real.sqrt_nonneg (σ / 2)]
  refine ⟨hp_abs_half, ?_⟩
  simp only [aux] at haux_le
  linarith

private lemma samplingMeasure_eq_map_smul_stdGaussian {ε : ℝ} (hε : ε < 1) :
    samplingMeasure ε 0 (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      (stdGaussian (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))).map
        (fun g ↦ Real.sqrt (1 - ε) • g) := by
  rw [samplingMeasure_def, multivariateGaussian]
  have hpos : 0 ≤ 1 - ε := by linarith
  have h1nn : (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ≤ 1 := Matrix.PosSemidef.one.nonneg
  have hsqrt1 : CFC.sqrt (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) = 1 := by
    rw [CFC.sqrt_eq_iff (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) 1 h1nn h1nn, mul_one]
  have hsqrt : CFC.sqrt ((1 - ε) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) =
      Real.sqrt (1 - ε) • 1 := by
    rw [cfcSqrt_smul_eq hpos Matrix.PosSemidef.one, hsqrt1]
  have hfun : (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) +
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (CFC.sqrt ((1 - ε) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ))) x) =
      fun g ↦ Real.sqrt (1 - ε) • g := by
    ext g i
    rw [hsqrt, zero_add, map_smul, FunLike.coe_smul, Pi.smul_apply,
      PiLp.smul_apply, Matrix.toEuclideanCLM_apply_apply]
    simp [Matrix.one_apply]
  rw [hfun]

private lemma variance_ge_of_two_sets {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f 2 μ) {E₁ E₂ : Set Ω} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hgap : ∀ x ∈ E₁, ∀ y ∈ E₂, Δ ≤ f x - f y) :
    min (μ.real E₁) (μ.real E₂) * (Δ / 2) ^ 2 ≤ variance f μ := by
  set m := ∫ x, f x ∂μ
  have hvar : variance f μ = ∫ x, (f x - m) ^ 2 ∂μ :=
    variance_eq_integral hf.aestronglyMeasurable.aemeasurable
  have hint_sq : Integrable (fun x ↦ (f x - m) ^ 2) μ := by
    have hsub : MemLp (fun x ↦ f x - m) 2 μ := hf.sub (memLp_const m)
    exact (MeasureTheory.memLp_two_iff_integrable_sq hsub.aestronglyMeasurable).mp hsub
  rw [hvar]
  by_cases hcase : ∃ x₀ ∈ E₁, f x₀ - m < Δ / 2
  · rcases hcase with ⟨x₀, hx₀, hx₀m⟩
    have hlow : min (μ.real E₁) (μ.real E₂) * (Δ / 2) ^ 2 ≤ μ.real E₂ * (Δ / 2) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    refine hlow.trans ?_
    have hset : μ.real E₂ * (Δ / 2) ^ 2 = ∫ _ in E₂, (Δ / 2) ^ 2 ∂μ := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    rw [hset]
    refine (MeasureTheory.setIntegral_mono_on (integrableOn_const (measure_ne_top μ E₂))
      hint_sq.integrableOn hE₂ fun y hy ↦ ?_).trans
      (MeasureTheory.setIntegral_le_integral hint_sq
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _))
    have hdiff : Δ / 2 ≤ m - f y := by linarith [hgap x₀ hx₀ y hy]
    nlinarith [sq_nonneg ((f y - m) + Δ / 2)]
  · push Not at hcase
    have hlow : min (μ.real E₁) (μ.real E₂) * (Δ / 2) ^ 2 ≤ μ.real E₁ * (Δ / 2) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    refine hlow.trans ?_
    have hset : μ.real E₁ * (Δ / 2) ^ 2 = ∫ _ in E₁, (Δ / 2) ^ 2 ∂μ := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    rw [hset]
    refine (MeasureTheory.setIntegral_mono_on (integrableOn_const (measure_ne_top μ E₁))
      hint_sq.integrableOn hE₁ fun x hx ↦ ?_).trans
      (MeasureTheory.setIntegral_le_integral hint_sq
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _))
    have hdiff : Δ / 2 ≤ f x - m := hcase x hx
    nlinarith

private lemma no_sqrt_rate_of_sqrt_sigma_gap
    (f : ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ)
    {r₀ c_gap : ℝ} (hr₀ : 0 < r₀) (hc_gap : 0 < c_gap)
    (hmem : ∀ ε, 1 / 2 ≤ ε → ε < 1 → MemLp (f ε) 2 (samplingMeasure ε 0 1))
    (hgap : ∀ ε, 1 / 2 ≤ ε → ε < 1 → Real.sqrt (Real.sqrt (1 - ε)) ≤ r₀ →
      ∀ g₁ ∈ boxA1, ∀ g₂ ∈ boxA2,
        c_gap * Real.sqrt (Real.sqrt (1 - ε)) ≤
          f ε (Real.sqrt (1 - ε) • g₁) - f ε (Real.sqrt (1 - ε) • g₂)) :
    ¬ ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 →
      monteCarloRMSE (samplingMeasure ε 0 1) 1 (f ε) ≤ C * Real.sqrt ((1 - ε) / (1 : ℕ)) := by
  rintro ⟨C, hC⟩
  set p := min ((stdGaussian (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))).real boxA1)
    ((stdGaussian (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))).real boxA2)
  have hp : 0 < p := lt_min stdGaussian_real_boxA1_pos stdGaussian_real_boxA2_pos
  set c_var : ℝ := p * (c_gap / 2) ^ 2
  have hc_var : 0 < c_var := by positivity
  set σ : ℝ := min (r₀ ^ 2) (min (1 / 2) (c_var / (2 * (C ^ 2 + 1))))
  have hσ_pos : 0 < σ := lt_min (sq_pos_of_pos hr₀) (lt_min (by norm_num) (by positivity))
  have hσ_le_half : σ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hσ_le_r0sq : σ ≤ r₀ ^ 2 := min_le_left _ _
  have hσ_le_c : σ ≤ c_var / (2 * (C ^ 2 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  set ε : ℝ := 1 - σ ^ 2
  have hε_half : 1 / 2 ≤ ε := by nlinarith
  have hε_pos : 0 < ε := by linarith
  have hε_lt1 : ε < 1 := by nlinarith
  have h1mε : 1 - ε = σ ^ 2 := by ring
  have hsqrt1mε : Real.sqrt (1 - ε) = σ := by
    rw [h1mε, Real.sqrt_sq hσ_pos.le]
  have hsqrtσ_le : Real.sqrt (Real.sqrt (1 - ε)) ≤ r₀ := by
    rw [hsqrt1mε]
    exact (Real.sqrt_le_sqrt hσ_le_r0sq).trans_eq (Real.sqrt_sq hr₀.le)
  have : IsProbabilityMeasure (samplingMeasure (n := 1) ε 0 1) := by
    rw [samplingMeasure_def]
    infer_instance
  let E₁ : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) := (fun z ↦ σ⁻¹ • z) ⁻¹' boxA1
  let E₂ : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) := (fun z ↦ σ⁻¹ • z) ⁻¹' boxA2
  have hcont_inv : Continuous (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ σ⁻¹ • z) :=
    continuous_const_smul σ⁻¹
  have hE₁ : MeasurableSet E₁ := hcont_inv.measurable measurableSet_boxA1
  have hE₂ : MeasurableSet E₂ := hcont_inv.measurable measurableSet_boxA2
  have hmeas_eq : ∀ {A : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))}, MeasurableSet A →
      (samplingMeasure ε 0 1).real ((fun z ↦ σ⁻¹ • z) ⁻¹' A) =
        (stdGaussian (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))).real A := by
    intro A hA
    rw [samplingMeasure_eq_map_smul_stdGaussian hε_lt1, hsqrt1mε, Measure.real, Measure.real,
      Measure.map_apply (continuous_const_smul σ).measurable (hcont_inv.measurable hA)]
    have hpre : (fun g : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ σ • g) ⁻¹'
        ((fun z ↦ σ⁻¹ • z) ⁻¹' A) = A := by
      ext g
      simp [Set.mem_preimage, smul_smul, inv_mul_cancel₀ hσ_pos.ne']
    rw [hpre]
  have hprob : min ((samplingMeasure ε 0 1).real E₁) ((samplingMeasure ε 0 1).real E₂) = p := by
    rw [hmeas_eq measurableSet_boxA1, hmeas_eq measurableSet_boxA2]
  have hvar_low : c_var * σ ≤ variance (f ε) (samplingMeasure ε 0 1) := by
    have hv := variance_ge_of_two_sets (hmem ε hε_half hε_lt1) hE₁ hE₂
      (Δ := c_gap * Real.sqrt σ) (by positivity) fun x hx y hy ↦ by
        have hx' : x = Real.sqrt (1 - ε) • (σ⁻¹ • x) := by
          rw [hsqrt1mε, smul_smul, mul_inv_cancel₀ hσ_pos.ne', one_smul]
        have hy' : y = Real.sqrt (1 - ε) • (σ⁻¹ • y) := by
          rw [hsqrt1mε, smul_smul, mul_inv_cancel₀ hσ_pos.ne', one_smul]
        rw [hx', hy']
        simpa [hsqrt1mε] using hgap ε hε_half hε_lt1 hsqrtσ_le (σ⁻¹ • x) hx (σ⁻¹ • y) hy
    rw [hprob] at hv
    have hsq : p * (c_gap * Real.sqrt σ / 2) ^ 2 = c_var * σ := by
      have : (c_gap * Real.sqrt σ / 2) ^ 2 = (c_gap / 2) ^ 2 * (Real.sqrt σ) ^ 2 := by ring
      rw [this, Real.sq_sqrt hσ_pos.le]
      ring
    linarith
  have hrmse := hC ε hε_pos hε_lt1
  rw [monteCarloRMSE_eq_sqrt_variance_div (by norm_num : 0 < 1) (hmem ε hε_half hε_lt1),
    Nat.cast_one, div_one, div_one, hsqrt1mε] at hrmse
  have hrmse_nn : 0 ≤ Real.sqrt (variance (f ε) (samplingMeasure ε 0 1)) := Real.sqrt_nonneg _
  have hsq_le : variance (f ε) (samplingMeasure ε 0 1) ≤ C ^ 2 * σ ^ 2 := by
    have h1 : (Real.sqrt (variance (f ε) (samplingMeasure ε 0 1))) ^ 2 ≤ (C * σ) ^ 2 := by
      nlinarith
    rw [Real.sq_sqrt (variance_nonneg _ _)] at h1
    linarith
  have hcontr : c_var * σ ≤ C ^ 2 * σ ^ 2 := hvar_low.trans hsq_le
  have hcontr' : c_var ≤ C ^ 2 * σ := by nlinarith
  have hC2_lt : C ^ 2 * (c_var / (2 * (C ^ 2 + 1))) < c_var := by
    have hden : 0 < 2 * (C ^ 2 + 1) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith
  have hC2_le : C ^ 2 * σ ≤ C ^ 2 * (c_var / (2 * (C ^ 2 + 1))) :=
    mul_le_mul_of_nonneg_left hσ_le_c (sq_nonneg C)
  linarith

private lemma packetObservable_sq_momentum {ε : ℝ}
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    {S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    (hε : 0 ≤ ε) (hS : S.PosSemidef) :
    packetObservable ε z S (fun y ↦ (y (Sum.inr 0)) ^ 2) =
      (z (Sum.inr 0)) ^ 2 + ε * S (Sum.inr 0) (Sum.inr 0) := by
  let Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.single (Sum.inr 0) (Sum.inr 0) 1
  have hquad : (fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ (y (Sum.inr 0)) ^ 2) =
      fun y ↦ inner ℝ y (Q.toEuclideanLin y) +
        inner ℝ (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) y + 0 := by
    ext y
    simp only [inner_zero_left, add_zero, PiLp.inner_apply, Fintype.sum_sum_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    change (y (Sum.inr 0)) ^ 2 =
      (Q *ᵥ y.ofLp) (Sum.inl 0) * y (Sum.inl 0) +
        (Q *ᵥ y.ofLp) (Sum.inr 0) * y (Sum.inr 0)
    simp [Q, Matrix.mulVec, dotProduct, Matrix.single]
    ring
  rw [hquad, packetObservable_quadratic z hε hS Q 0 0]
  have htr : (Q * S).trace = S (Sum.inr 0) (Sum.inr 0) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type, Q, Matrix.single]
  have hz : inner ℝ z (Q.toEuclideanLin z) = (z (Sum.inr 0)) ^ 2 := by
    have := congrFun hquad z
    simpa using this.symm
  rw [hz, htr]
  simp

private lemma packetObservable_abs_momentum_eq_gaussianReal {ε : ℝ}
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    {S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    (hε : 0 ≤ ε) (hS : S.PosSemidef) :
    packetObservable ε z S (fun y ↦ |y (Sum.inr 0)|) =
      ∫ u : ℝ, |z (Sum.inr 0) + Real.sqrt (ε * S (Sum.inr 0) (Sum.inr 0)) * u|
        ∂(gaussianReal 0 1) := by
  rw [packetObservable_def, wavepacketMeasure_def]
  have hεS : (ε • S).PosSemidef := hS.smul hε
  have hmp := measurePreserving_eval_multivariateGaussian (μ := z) hεS (i := Sum.inr 0)
  have h1 : ∫ y, |y (Sum.inr 0)| ∂(multivariateGaussian z (ε • S)) =
      ∫ x : ℝ, |x|
        ∂(gaussianReal (z (Sum.inr 0)) ((ε • S) (Sum.inr 0) (Sum.inr 0)).toNNReal) := by
    have h := MeasureTheory.integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact continuous_abs.aestronglyMeasurable)
    rw [hmp.map_eq] at h
    exact h.symm
  rw [h1]
  have hS_nn : 0 ≤ S (Sum.inr 0) (Sum.inr 0) := by
    have := hS.dotProduct_mulVec_nonneg (Pi.single (Sum.inr 0) 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
  have hεS_nn : 0 ≤ ε * S (Sum.inr 0) (Sum.inr 0) := mul_nonneg hε hS_nn
  set r : ℝ := Real.sqrt (ε * S (Sum.inr 0) (Sum.inr 0))
  have hmap : (gaussianReal 0 1).map (fun u ↦ z (Sum.inr 0) + r * u) =
      gaussianReal (z (Sum.inr 0)) ((ε • S) (Sum.inr 0) (Sum.inr 0)).toNNReal := by
    have hcomp : (fun u : ℝ ↦ z (Sum.inr 0) + r * u) = (z (Sum.inr 0) + ·) ∘ (r * ·) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · ext
      simp only [Matrix.smul_apply, smul_eq_mul, mul_one, Real.coe_toNNReal _ hεS_nn,
        NNReal.coe_mk, r, Real.sq_sqrt hεS_nn]
  rw [← hmap]
  exact MeasureTheory.integral_map
    ((continuous_const.add (continuous_const.mul continuous_id)).measurable.aemeasurable)
    continuous_abs.aestronglyMeasurable

private lemma gaussianReal_abs_shift_bounds (p r : ℝ) (hr : 0 ≤ r) :
    r * (∫ u : ℝ, |u| ∂(gaussianReal 0 1)) ≤
      ∫ u : ℝ, |p + r * u| ∂(gaussianReal 0 1) ∧
    ∫ u : ℝ, |p + r * u| ∂(gaussianReal 0 1) ≤
      r * (∫ u : ℝ, |u| ∂(gaussianReal 0 1)) + |p| := by
  have hint_id : Integrable (fun u : ℝ ↦ |u|) (gaussianReal 0 1) :=
    (IsGaussian.integrable_id (μ := gaussianReal 0 1)).norm
  have hint_shift : ∀ c : ℝ, Integrable (fun u : ℝ ↦ |p + c * u|) (gaussianReal 0 1) := fun c ↦ by
    refine Integrable.mono' ((integrable_const |p|).add (hint_id.const_mul |c|))
      (continuous_abs.comp
        (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    calc |p + c * u| ≤ |p| + |c * u| := abs_add_le _ _
      _ = |p| + |c| * |u| := by rw [abs_mul]
  constructor
  · have hsym : ∫ u : ℝ, |p + r * u| ∂(gaussianReal 0 1) =
        ∫ u : ℝ, |p + r * (-u)| ∂(gaussianReal 0 1) := by
      have hneg : (gaussianReal (0 : ℝ) 1).map (fun u ↦ -u) = gaussianReal 0 1 := by
        simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
      conv_lhs => rw [← hneg]
      exact MeasureTheory.integral_map measurable_neg.aemeasurable
        (continuous_abs.comp
          (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
    have h2 : ∫ u : ℝ, (2 * r * |u|) ∂(gaussianReal 0 1) ≤
        ∫ u : ℝ, (|p + r * u| + |p + r * (-u)|) ∂(gaussianReal 0 1) := by
      refine MeasureTheory.integral_mono (hint_id.const_mul (2 * r))
        ((hint_shift r).add (by simpa [mul_neg] using hint_shift (-r))) fun u ↦ ?_
      have htri : |2 * r * u| ≤ |p + r * u| + |p + r * (-u)| := by
        calc |2 * r * u|
            = |(p + r * u) + (-(p + r * (-u)))| := by ring_nf
          _ ≤ |p + r * u| + |-(p + r * (-u))| := abs_add_le _ _
          _ = |p + r * u| + |p + r * (-u)| := by rw [abs_neg]
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)),
        abs_of_nonneg hr] at htri
      linarith
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add (hint_shift r) (by simpa [mul_neg] using hint_shift (-r)),
      ← hsym] at h2
    linarith
  · have hle : ∫ u : ℝ, |p + r * u| ∂(gaussianReal 0 1) ≤
        ∫ u : ℝ, (r * |u| + |p|) ∂(gaussianReal 0 1) := by
      refine MeasureTheory.integral_mono (hint_shift r)
        ((hint_id.const_mul r).add (integrable_const |p|)) fun u ↦ ?_
      calc |p + r * u| ≤ |p| + |r * u| := abs_add_le _ _
        _ = r * |u| + |p| := by rw [abs_mul, abs_of_nonneg hr]; ring
    refine hle.trans_eq ?_
    rw [MeasureTheory.integral_add (hint_id.const_mul r) (integrable_const |p|),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const]
    simp

private lemma integral_abs_gaussianReal_pos :
    0 < ∫ u : ℝ, |u| ∂(gaussianReal 0 1) := by
  have hint : Integrable (fun u : ℝ ↦ |u|) (gaussianReal 0 1) :=
    (IsGaussian.integrable_id (μ := gaussianReal 0 1)).norm
  have hmeas_pos : 0 < (gaussianReal 0 1).real (Set.Ioi (1 : ℝ)) := by
    have hpos : 0 < gaussianReal 0 1 (Set.Ioi (1 : ℝ)) := by
      rw [gaussianReal_of_var_ne_zero (0 : ℝ) one_ne_zero,
        MeasureTheory.withDensity_apply _ measurableSet_Ioi]
      refine (MeasureTheory.setLIntegral_pos_iff (measurable_gaussianPDF 0 1)).mpr ?_
      have hsupp : Function.support (gaussianPDF (0 : ℝ) 1) = Set.univ := by
        ext x
        simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq, gaussianPDF,
          ENNReal.ofReal_eq_zero, not_le]
        exact gaussianPDFReal_pos (0 : ℝ) (1 : ℝ≥0) x one_ne_zero
      rw [hsupp, Set.univ_inter]
      exact isOpen_Ioi.measure_pos volume ⟨2, by norm_num⟩
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hlow : (gaussianReal 0 1).real (Set.Ioi (1 : ℝ)) ≤
      ∫ u : ℝ, |u| ∂(gaussianReal 0 1) := by
    have hconst : (gaussianReal 0 1).real (Set.Ioi (1 : ℝ)) =
        ∫ _ in Set.Ioi (1 : ℝ), (1 : ℝ) ∂(gaussianReal 0 1) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    rw [hconst]
    refine (MeasureTheory.setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
      hint.integrableOn measurableSet_Ioi fun u hu ↦ ?_).trans
      (MeasureTheory.setIntegral_le_integral hint
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _))
    rw [abs_of_pos (by linarith [Set.mem_Ioi.mp hu] : 0 < u)]
    exact (Set.mem_Ioi.mp hu).le
  linarith

/-! ### Public disproof theorems for Erratum 3 (Theorem 4.1(i)–(ii)) -/

/-- Formal disproof of literal Theorem 4.1(ii) under `sup |V''| ≤ C_V` alone (without local
Lipschitzness of `V''`): for `V''(q) = min(√|q|, 1)`, `α = β = μ = 0`, `γ = 0`, `S₀ = I`,
`z₀ = 0`, `t = 1/2`, `M = 1`, and `a(x, ξ) = ξ²`, the Monte Carlo RMSE cannot satisfy an
`O(√(1 - ε))` upper bound as `ε → 1⁻`. -/
theorem erratum_thm41_quadratic_counterexample :
    let hL := lipschitzWith_centerField1D
      (lipschitzWith_of_abs_deriv_le (by norm_num : (0 : ℝ) ≤ 1)
        hasDerivAt_counterexampleV' abs_counterexampleV''_le_one) 0 0
    ¬ ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 →
      monteCarloRMSE (samplingMeasure ε 0 1) 1
        (fun z ↦ packetObservable ε
          (centerFlow1D counterexampleV' 0 0 hL z (1 / 2))
          (covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z (1 / 2))
          (fun y ↦ (y (Sum.inr 0)) ^ 2)) ≤
        C * Real.sqrt ((1 - ε) / (1 : ℕ)) := by
  intro hL
  have hK : (centerFieldLipConst ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ) 0 0 : ℝ) = 2 := by
    rw [coe_centerFieldLipConst, driftBound1D_def]
    simp only [Complex.zero_im, add_zero, sub_zero, abs_zero, zero_add]
    norm_num
  let f : ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun ε z ↦
    packetObservable ε
      (centerFlow1D counterexampleV' 0 0 hL z (1 / 2))
      (covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z (1 / 2))
      (fun y ↦ (y (Sum.inr 0)) ^ 2)
  have hf_eq : ∀ ε, 0 ≤ ε → ∀ z,
      f ε z = (centerFlow1D counterexampleV' 0 0 hL z (1 / 2) (Sum.inr 0)) ^ 2 +
        ε * covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z (1 / 2)
          (Sum.inr 0) (Sum.inr 0) := fun ε hε z ↦
    packetObservable_sq_momentum _ hε
      (posDef_covFlow1D hL continuous_counterexampleV'' Matrix.PosDef.one
        le_rfl le_rfl (by simp) z (by norm_num)).posSemidef
  refine no_sqrt_rate_of_sqrt_sigma_gap f (r₀ := 1 / 96) (c_gap := 1 / 96)
    (by norm_num) (by norm_num) ?_ ?_
  · intro ε hε _
    have hcont : Continuous (f ε) := by
      have heq : f ε = fun z ↦
          (centerFlow1D counterexampleV' 0 0 hL z (1 / 2) (Sum.inr 0)) ^ 2 +
          ε * covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z (1 / 2)
            (Sum.inr 0) (Sum.inr 0) := funext (hf_eq ε (by linarith))
      rw [heq]
      have hp : Continuous (fun z ↦ centerFlow1D counterexampleV' 0 0 hL z (1 / 2) (Sum.inr 0)) :=
        (EuclideanSpace.proj (Sum.inr 0)).continuous.comp
          (continuous_centerFlow1D_init counterexampleV' 0 0 hL (1 / 2))
      have hs : Continuous (fun z ↦ covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z
          (1 / 2) (Sum.inr 0) (Sum.inr 0)) :=
        continuous_matrix_entry
          (continuous_covFlow1D_init 0 0 hL continuous_counterexampleV'' 1 (1 / 2))
          (Sum.inr 0) (Sum.inr 0)
      exact (hp.pow 2).add (continuous_const.mul hs)
    refine memLp_two_of_quadratic_bound_samplingMeasure hcont.aestronglyMeasurable
      (C₀ := 8 * ε) (C₁ := 0) (C₂ := 9) fun z ↦ ?_
    rw [hf_eq ε (by linarith) z, Real.norm_eq_abs, zero_mul, add_zero, sub_zero]
    have hp_abs : |centerFlow1D counterexampleV' 0 0 hL z (1 / 2) (Sum.inr 0)| ≤ 3 * ‖z‖ := by
      have h1 := PiLp.norm_apply_le (centerFlow1D counterexampleV' 0 0 hL z (1 / 2)) (Sum.inr 0)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (norm_centerFlow1D_counterexample_le hL hK z (by norm_num) le_rfl)
    have hs_abs : |covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z (1 / 2)
        (Sum.inr 0) (Sum.inr 0)| ≤ 8 :=
      covFlow1D_counterexample_entry_bound hL z (by norm_num) le_rfl (Sum.inr 0) (Sum.inr 0)
    have hp_sq : (centerFlow1D counterexampleV' 0 0 hL z (1 / 2) (Sum.inr 0)) ^ 2 ≤
        9 * ‖z‖ ^ 2 := by
      have hsq : |centerFlow1D counterexampleV' 0 0 hL z (1 / 2) (Sum.inr 0)| ^ 2 ≤
          (3 * ‖z‖) ^ 2 := by
        nlinarith [abs_nonneg (centerFlow1D counterexampleV' 0 0 hL z (1 / 2) (Sum.inr 0)),
          norm_nonneg z]
      rw [sq_abs] at hsq
      linarith
    have htri := abs_add_le ((centerFlow1D counterexampleV' 0 0 hL z (1 / 2) (Sum.inr 0)) ^ 2)
      (ε * covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z (1 / 2)
        (Sum.inr 0) (Sum.inr 0))
    rw [abs_of_nonneg (sq_nonneg (centerFlow1D counterexampleV' 0 0 hL z (1 / 2) (Sum.inr 0))),
      abs_mul, abs_of_nonneg (by linarith : 0 ≤ ε)] at htri
    nlinarith
  · intro ε hε_half hε_lt1 hσ_small g₁ hg₁ g₂ hg₂
    set σ := Real.sqrt (1 - ε)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by linarith)
    rw [hf_eq ε (by linarith) (σ • g₁), hf_eq ε (by linarith) (σ • g₂)]
    have h1 := s22_lower_on_boxA1 hL hK hσ_pos hg₁
    have ⟨hp2, h2⟩ := center_and_s22_bounds_on_boxA2 hL hK hσ_pos hσ_small hg₂
    have hp2_sq : (centerFlow1D counterexampleV' 0 0 hL (σ • g₂) (1 / 2) (Sum.inr 0)) ^ 2 ≤
        81 * σ ^ 2 := by
      have hsq : |centerFlow1D counterexampleV' 0 0 hL (σ • g₂) (1 / 2) (Sum.inr 0)| ^ 2 ≤
          (9 * σ) ^ 2 := by
        nlinarith [abs_nonneg (centerFlow1D counterexampleV' 0 0 hL (σ • g₂) (1 / 2) (Sum.inr 0)),
          hσ_pos.le]
      rw [sq_abs] at hsq
      linarith
    have hσ_sq_small : 81 * σ ^ 2 ≤ (1 / 96 : ℝ) * Real.sqrt σ := by
      have hcube : (Real.sqrt σ) ^ 3 ≤ (1 / 96 : ℝ) ^ 3 := by
        have hsq : (Real.sqrt σ) ^ 2 ≤ (1 / 96 : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg σ]
        nlinarith [Real.sqrt_nonneg σ]
      calc 81 * σ ^ 2
          = 81 * ((Real.sqrt σ) ^ 2) ^ 2 := by rw [Real.sq_sqrt hσ_pos.le]
        _ = (81 * (Real.sqrt σ) ^ 3) * Real.sqrt σ := by ring
        _ ≤ (81 * (1 / 96 : ℝ) ^ 3) * Real.sqrt σ := by nlinarith [Real.sqrt_nonneg σ]
        _ ≤ (1 / 96 : ℝ) * Real.sqrt σ := by nlinarith [Real.sqrt_nonneg σ]
    have hgap_s22 : (1 / 24 : ℝ) * Real.sqrt σ ≤
        covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 (σ • g₁) (1 / 2)
          (Sum.inr 0) (Sum.inr 0) -
        covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 (σ • g₂) (1 / 2)
          (Sum.inr 0) (Sum.inr 0) := by linarith
    have heps_gap : (1 / 48 : ℝ) * Real.sqrt σ ≤
        ε * (covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 (σ • g₁) (1 / 2)
          (Sum.inr 0) (Sum.inr 0) -
        covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 (σ • g₂) (1 / 2)
          (Sum.inr 0) (Sum.inr 0)) := by nlinarith [Real.sqrt_nonneg σ]
    nlinarith [sq_nonneg (centerFlow1D counterexampleV' 0 0 hL (σ • g₁) (1 / 2) (Sum.inr 0))]

/-- Formal disproof of literal Theorem 4.1(i) under `sup |V''| ≤ C_V` alone (without local
Lipschitzness of `V''`): for the same `C²` potential `V''(q) = min(√|q|, 1)` and the `1`-Lipschitz
observable `a(x, ξ) = |ξ|`, the Monte Carlo RMSE cannot satisfy an `O(√(1 - ε))` upper bound as
`ε → 1⁻`. -/
theorem erratum_thm41_lipschitz_counterexample :
    let hL := lipschitzWith_centerField1D
      (lipschitzWith_of_abs_deriv_le (by norm_num : (0 : ℝ) ≤ 1)
        hasDerivAt_counterexampleV' abs_counterexampleV''_le_one) 0 0
    ¬ ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 →
      monteCarloRMSE (samplingMeasure ε 0 1) 1
        (fun z ↦ packetObservable ε
          (centerFlow1D counterexampleV' 0 0 hL z (1 / 2))
          (covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z (1 / 2))
          (fun y ↦ |y (Sum.inr 0)|)) ≤
        C * Real.sqrt ((1 - ε) / (1 : ℕ)) := by
  intro hL
  have hK : (centerFieldLipConst ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ) 0 0 : ℝ) = 2 := by
    rw [coe_centerFieldLipConst, driftBound1D_def]
    simp only [Complex.zero_im, add_zero, sub_zero, abs_zero, zero_add]
    norm_num
  let f : ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun ε z ↦
    packetObservable ε
      (centerFlow1D counterexampleV' 0 0 hL z (1 / 2))
      (covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z (1 / 2))
      (fun y ↦ |y (Sum.inr 0)|)
  set I_G : ℝ := ∫ u : ℝ, |u| ∂(gaussianReal 0 1)
  have hIG_pos : 0 < I_G := integral_abs_gaussianReal_pos
  have hf_eq : ∀ ε, 0 ≤ ε → ∀ z,
      f ε z = ∫ u : ℝ,
        |centerFlow1D counterexampleV' 0 0 hL z (1 / 2) (Sum.inr 0) +
          Real.sqrt (ε * covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z (1 / 2)
            (Sum.inr 0) (Sum.inr 0)) * u| ∂(gaussianReal 0 1) := fun ε hε z ↦
    packetObservable_abs_momentum_eq_gaussianReal _ hε
      (posDef_covFlow1D hL continuous_counterexampleV'' Matrix.PosDef.one
        le_rfl le_rfl (by simp) z (by norm_num)).posSemidef
  refine no_sqrt_rate_of_sqrt_sigma_gap f
    (r₀ := min (1 / 96) (I_G / 6000)) (c_gap := I_G / 576)
    (lt_min (by norm_num) (by positivity)) (by positivity) ?_ ?_
  · intro ε hε _
    have hcont : Continuous (f ε) := by
      have hp_cont : Continuous
          (fun z ↦ centerFlow1D counterexampleV' 0 0 hL z (1 / 2) (Sum.inr 0)) :=
        (EuclideanSpace.proj (Sum.inr 0)).continuous.comp
          (continuous_centerFlow1D_init counterexampleV' 0 0 hL (1 / 2))
      have hr_cont : Continuous (fun z ↦
          Real.sqrt (ε * covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z (1 / 2)
            (Sum.inr 0) (Sum.inr 0))) :=
        Real.continuous_sqrt.comp (continuous_const.mul
          (continuous_matrix_entry
            (continuous_covFlow1D_init 0 0 hL continuous_counterexampleV'' 1 (1 / 2))
            (Sum.inr 0) (Sum.inr 0)))
      have hint_id : Integrable (fun u : ℝ ↦ |u|) (gaussianReal 0 1) :=
        (IsGaussian.integrable_id (μ := gaussianReal 0 1)).norm
      rw [continuous_iff_continuousAt]
      intro z₀
      rw [Metric.continuousAt_iff]
      intro δ hδ
      have hδ1 : 0 < δ / 2 := by linarith
      have hδ2 : 0 < δ / (2 * I_G) := by positivity
      rcases Metric.continuousAt_iff.mp hp_cont.continuousAt (δ / 2) hδ1 with ⟨η₁, hη₁, h1⟩
      rcases Metric.continuousAt_iff.mp hr_cont.continuousAt (δ / (2 * I_G)) hδ2 with
        ⟨η₂, hη₂, h2⟩
      refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun z hz ↦ ?_⟩
      have hz1 := h1 (lt_of_lt_of_le hz (min_le_left _ _))
      have hz2 := h2 (lt_of_lt_of_le hz (min_le_right _ _))
      rw [Real.dist_eq] at hz1 hz2 ⊢
      rw [hf_eq ε (by linarith) z, hf_eq ε (by linarith) z₀]
      set p₁ := centerFlow1D counterexampleV' 0 0 hL z (1 / 2) (Sum.inr 0)
      set p₀ := centerFlow1D counterexampleV' 0 0 hL z₀ (1 / 2) (Sum.inr 0)
      set r₁ := Real.sqrt (ε * covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z (1 / 2)
        (Sum.inr 0) (Sum.inr 0))
      set r₀' := Real.sqrt (ε * covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z₀
        (1 / 2) (Sum.inr 0) (Sum.inr 0))
      have hint_shift : ∀ p r : ℝ, Integrable (fun u : ℝ ↦ |p + r * u|) (gaussianReal 0 1) :=
        fun p r ↦ Integrable.mono' ((integrable_const |p|).add (hint_id.const_mul |r|))
          (continuous_abs.comp
            (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            calc |p + r * u| ≤ |p| + |r * u| := abs_add_le _ _
              _ = |p| + |r| * |u| := by rw [abs_mul])
      rw [← MeasureTheory.integral_sub (hint_shift p₁ r₁) (hint_shift p₀ r₀')]
      have hdiff_le : |∫ u : ℝ, (|p₁ + r₁ * u| - |p₀ + r₀' * u|) ∂(gaussianReal 0 1)| ≤
          |p₁ - p₀| + |r₁ - r₀'| * I_G := by
        calc |∫ u : ℝ, (|p₁ + r₁ * u| - |p₀ + r₀' * u|) ∂(gaussianReal 0 1)|
            = ‖∫ u : ℝ, (|p₁ + r₁ * u| - |p₀ + r₀' * u|) ∂(gaussianReal 0 1)‖ :=
                (Real.norm_eq_abs _).symm
          _ ≤ ∫ u : ℝ, ‖|p₁ + r₁ * u| - |p₀ + r₀' * u|‖ ∂(gaussianReal 0 1) :=
                MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ u : ℝ, (|p₁ - p₀| + |r₁ - r₀'| * |u|) ∂(gaussianReal 0 1) := by
                refine MeasureTheory.integral_mono
                  ((hint_shift p₁ r₁).sub (hint_shift p₀ r₀')).norm
                  ((integrable_const _).add (hint_id.const_mul _)) fun u ↦ ?_
                rw [Real.norm_eq_abs]
                calc |(|p₁ + r₁ * u| - |p₀ + r₀' * u|)|
                    ≤ |(p₁ + r₁ * u) - (p₀ + r₀' * u)| := abs_abs_sub_abs_le_abs_sub _ _
                  _ = |(p₁ - p₀) + (r₁ - r₀') * u| := by ring_nf
                  _ ≤ |p₁ - p₀| + |(r₁ - r₀') * u| := abs_add_le _ _
                  _ = |p₁ - p₀| + |r₁ - r₀'| * |u| := by rw [abs_mul]
          _ = |p₁ - p₀| + |r₁ - r₀'| * I_G := by
                rw [MeasureTheory.integral_add (integrable_const _) (hint_id.const_mul _),
                  MeasureTheory.integral_const, MeasureTheory.integral_const_mul]
                simp [I_G]
      have hmul : |r₁ - r₀'| * I_G < δ / 2 := by
        have h := mul_lt_mul_of_pos_right hz2 hIG_pos
        have hsimp : δ / (2 * I_G) * I_G = δ / 2 := by field_simp [hIG_pos.ne']
        linarith
      linarith
    refine memLp_two_of_linear_bound_samplingMeasure hcont.aestronglyMeasurable
      (C₀ := Real.sqrt (8 * ε) * I_G) (C₁ := 3) fun z ↦ ?_
    rw [hf_eq ε (by linarith) z, Real.norm_eq_abs, sub_zero]
    have hnn : 0 ≤ ∫ u : ℝ,
        |centerFlow1D counterexampleV' 0 0 hL z (1 / 2) (Sum.inr 0) +
          Real.sqrt (ε * covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z (1 / 2)
            (Sum.inr 0) (Sum.inr 0)) * u| ∂(gaussianReal 0 1) :=
      MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
    rw [abs_of_nonneg hnn]
    have hup := (gaussianReal_abs_shift_bounds
      (centerFlow1D counterexampleV' 0 0 hL z (1 / 2) (Sum.inr 0))
      (Real.sqrt (ε * covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z (1 / 2)
        (Sum.inr 0) (Sum.inr 0))) (Real.sqrt_nonneg _)).2
    have hp_abs : |centerFlow1D counterexampleV' 0 0 hL z (1 / 2) (Sum.inr 0)| ≤ 3 * ‖z‖ := by
      have h1 := PiLp.norm_apply_le (centerFlow1D counterexampleV' 0 0 hL z (1 / 2)) (Sum.inr 0)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (norm_centerFlow1D_counterexample_le hL hK z (by norm_num) le_rfl)
    have hs_le : covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z (1 / 2)
        (Sum.inr 0) (Sum.inr 0) ≤ 8 :=
      (le_abs_self _).trans
        (covFlow1D_counterexample_entry_bound hL z (by norm_num) le_rfl (Sum.inr 0) (Sum.inr 0))
    have hsqrt_le : Real.sqrt (ε * covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 z
        (1 / 2) (Sum.inr 0) (Sum.inr 0)) ≤ Real.sqrt (8 * ε) :=
      Real.sqrt_le_sqrt (by nlinarith)
    nlinarith
  · intro ε hε_half hε_lt1 hσ_small g₁ hg₁ g₂ hg₂
    set σ := Real.sqrt (1 - ε)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by linarith)
    have hσ_96 : Real.sqrt σ ≤ 1 / 96 := hσ_small.trans (min_le_left _ _)
    have hσ_IG : Real.sqrt σ ≤ I_G / 6000 := hσ_small.trans (min_le_right _ _)
    rw [hf_eq ε (by linarith) (σ • g₁), hf_eq ε (by linarith) (σ • g₂)]
    set s1 := covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 (σ • g₁) (1 / 2)
      (Sum.inr 0) (Sum.inr 0)
    set s2 := covFlow1D 0 0 0 0 counterexampleV' counterexampleV'' hL 1 (σ • g₂) (1 / 2)
      (Sum.inr 0) (Sum.inr 0)
    have hs1_nn : 0 ≤ s1 := by
      have hpd := posDef_covFlow1D hL continuous_counterexampleV'' Matrix.PosDef.one
        le_rfl le_rfl (by simp) (σ • g₁) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have := hpd.posSemidef.dotProduct_mulVec_nonneg (Pi.single (Sum.inr 0) 1)
      simpa [s1, dotProduct, Matrix.mulVec, Pi.single_apply] using this
    have hs2_nn : 0 ≤ s2 := by
      have hpd := posDef_covFlow1D hL continuous_counterexampleV'' Matrix.PosDef.one
        le_rfl le_rfl (by simp) (σ • g₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have := hpd.posSemidef.dotProduct_mulVec_nonneg (Pi.single (Sum.inr 0) 1)
      simpa [s2, dotProduct, Matrix.mulVec, Pi.single_apply] using this
    have hs1_le8 : s1 ≤ 8 :=
      (le_abs_self _).trans (covFlow1D_counterexample_entry_bound hL (σ • g₁)
        (by norm_num) le_rfl (Sum.inr 0) (Sum.inr 0))
    have hs2_le8 : s2 ≤ 8 :=
      (le_abs_self _).trans (covFlow1D_counterexample_entry_bound hL (σ • g₂)
        (by norm_num) le_rfl (Sum.inr 0) (Sum.inr 0))
    have hlow1 := (gaussianReal_abs_shift_bounds
      (centerFlow1D counterexampleV' 0 0 hL (σ • g₁) (1 / 2) (Sum.inr 0))
      (Real.sqrt (ε * s1)) (Real.sqrt_nonneg _)).1
    have hup2 := (gaussianReal_abs_shift_bounds
      (centerFlow1D counterexampleV' 0 0 hL (σ • g₂) (1 / 2) (Sum.inr 0))
      (Real.sqrt (ε * s2)) (Real.sqrt_nonneg _)).2
    have h1 := s22_lower_on_boxA1 hL hK hσ_pos hg₁
    have ⟨hp2, h2⟩ := center_and_s22_bounds_on_boxA2 hL hK hσ_pos hσ_96 hg₂
    have hdiff_s : (1 / 24 : ℝ) * Real.sqrt σ ≤ s1 - s2 := by linarith
    have hsq1_le3 : Real.sqrt s1 ≤ 3 :=
      (Real.sqrt_le_sqrt (by linarith : s1 ≤ 9)).trans_eq (by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have hsq2_le3 : Real.sqrt s2 ≤ 3 :=
      (Real.sqrt_le_sqrt (by linarith : s2 ≤ 9)).trans_eq (by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have hsq_diff : (1 / 144 : ℝ) * Real.sqrt σ ≤ Real.sqrt s1 - Real.sqrt s2 := by
      have hmul : (Real.sqrt s1 + Real.sqrt s2) * (Real.sqrt s1 - Real.sqrt s2) = s1 - s2 := by
        nlinarith [Real.sq_sqrt hs1_nn, Real.sq_sqrt hs2_nn]
      have hge0 : 0 ≤ Real.sqrt s1 - Real.sqrt s2 := by
        have : s2 ≤ s1 := by linarith [Real.sqrt_nonneg σ]
        exact sub_nonneg.mpr (Real.sqrt_le_sqrt this)
      nlinarith [Real.sqrt_nonneg s1, Real.sqrt_nonneg s2]
    have hsqrt_eps : (1 / 2 : ℝ) ≤ Real.sqrt ε := by
      have : Real.sqrt ((1 / 2 : ℝ) ^ 2) ≤ Real.sqrt ε := Real.sqrt_le_sqrt (by linarith)
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hr_diff : (1 / 288 : ℝ) * Real.sqrt σ ≤ Real.sqrt (ε * s1) - Real.sqrt (ε * s2) := by
      rw [Real.sqrt_mul (by linarith), Real.sqrt_mul (by linarith), ← mul_sub]
      nlinarith [Real.sqrt_nonneg σ]
    have h9σ : 9 * σ ≤ (I_G / 576) * Real.sqrt σ := by
      calc 9 * σ = (9 * Real.sqrt σ) * Real.sqrt σ := by
            rw [mul_assoc, Real.mul_self_sqrt hσ_pos.le]
        _ ≤ (9 * (I_G / 6000)) * Real.sqrt σ := by nlinarith [Real.sqrt_nonneg σ]
        _ ≤ (I_G / 576) * Real.sqrt σ := by nlinarith [Real.sqrt_nonneg σ]
    nlinarith

end Papers.arxiv_2512_14015
