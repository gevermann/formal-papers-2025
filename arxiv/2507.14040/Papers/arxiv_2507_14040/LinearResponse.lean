module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Santos Gutierrez, Niccolo Zagli,
   Giulia Carigi, "Markov matrix perturbations to optimize dynamical and entropy functionals",
   arXiv:2507.14040, https://arxiv.org/abs/2507.14040. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.FundamentalMatrix
public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2507_14040.DobrushinErgodicity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Instances.Matrix

/-!
# Finite-Time and Asymptotic Linear Response of Perturbed Markov Matrices

Formalization of Section 2 (`\label{sec:pert_markov}`, lines 430–525) of
`revised_arxiv.tex` (`arXiv:2507.14040v2`), proved under standard
Lean axioms:

1. Termwise-deflated finite-time response operator `deflatedPowSum` and generalized inverse
   `genInv` (`\eqref{eq:def:G}`), with transpose identification against `Matrix.IsUnichain`
   fundamental and deviation matrices and probability-mass conservation (`1ᵀ v₁ = 0`).
2. Exact Schweitzer perturbation identity, quadratic `O(‖P‖₁²)` bounds for both finite-time
   transient evolution (`v(t) = u + v₁(t) + O(‖P‖²)`) and asymptotic steady-state response,
   convergence `lim_{t → ∞} (M + P)^t u = v`, and differentiability of the exact perturbed
   stationary curve `perturbedStationary` at `ε = 0`.
3. Finite-time derivative (`\eqref{eq:linear_response_time_dependent}`) and asymptotic convergence
   (`\eqref{eq:assympt_linearresponse}`) for probability distributions and coarse-grained
   observables, plus concrete `Fin 2` joint-satisfiability witnesses.

## Main declarations

* `deflatedPowSum`, `deflatedPowSum_def`, `deflatedPowSum_apply`, `genInv`, `genInv_def`
* `deflatedPowSum_mulVec_of_sum_eq_zero`, `deflatedPowSum_mulVec_of_colSum_eq_zero`,
  `stationary_eq_of_isUnichain_transpose`, `isUnit_one_sub_add_constCol`,
  `genInv_sub_constCol_mulVec_of_colSum_eq_zero`, `one_vecMul_genInv`, `sum_genInv_mulVec_eq_zero`
* `l1VecNorm_mulVec_le_l1OpNorm`, `l1OpNorm_eq_one_of_mem_colStochastic`,
  `schweitzer_perturbation_identity`, `l1VecNorm_schweitzer_remainder_le`,
  `l1VecNorm_pow_succ_sub_deflatedPowSum_le`, `l1VecNorm_pow_sub_sum_le`,
  `tendsto_pow_mulVec_of_prop_ergodicity_bound`
* `perturbedStationary`, `perturbedStationary_def`, `perturbedStationary_zero`,
  `perturbedStationary_spec`, `perturbedStationary_sub_eq`, `hasDerivAt_perturbedStationary_at_zero`
* `hasDerivAt_pow_succ_mulVec_at_zero`, `hasDerivAt_dotProduct_pow_succ_mulVec_at_zero`,
  `hasDerivAt_dotProduct_perturbedStationary_at_zero`,
  `tendsto_deflatedPowSum_of_isAperiodic_on_closedClass`,
  `tendsto_deflatedPowSum_mulVec_of_isAperiodic_on_closedClass`,
  `tendsto_dotProduct_deflatedPowSum_mulVec_of_isAperiodic_on_closedClass`,
  `tendsto_deflatedPowSum_of_ergCoeff_lt_one`,
  `tendsto_deflatedPowSum_mulVec_of_ergCoeff_lt_one`,
  `tendsto_dotProduct_deflatedPowSum_mulVec_of_ergCoeff_lt_one`
* `finTwoRevMixingWitness`, `finTwoColOneWitness`, `finTwoErgCoeffEqNormWitness`,
  `finTwoObservableLinearResponseWitness`

## Source correspondence

Corresponds to `arXiv:2507.14040v2` (`revised_arxiv.tex`),
Section 2 (`\label{sec:pert_markov}`, lines 430–525):
* Lines 430–495 (`\eqref{eq:wepsn}`–`\eqref{eq:unif_bound_w1}`): finite-time perturbed evolution,
  quadratic `O(ε²)` remainder, convergence `w_ε(n) → v`, and exact finite-time linear response
  `w₁(n) = ∑_{k=0}^{n-1} (M^k - u 1ᵀ) P u`.
* Lines 497–525 (`\eqref{eq:def:G}`, `\eqref{eq:assympt_linearresponse}`): termwise-deflated
  partial sums `∑_{k=0}^t (M^k - u 1ᵀ)`, generalized inverse
  `G = u 1ᵀ + ∑_{k=0}^∞ (M^k - u 1ᵀ) = (I - M + u 1ᵀ)⁻¹`, asymptotic linear response
  `v₁ = G P u`, and observable response `Ψᵀ w₁(n) → Ψᵀ G P u`.
-/

public section

open Filter ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2507_14040

/-! ### 1. Deflated power sums, generalized inverse, and Schweitzer theory -/

section LinearResponse

variable {ι : Type*} [Fintype ι]

/-- Operator-norm submultiplicativity `‖A x‖₁ ≤ ‖A‖₁ ‖x‖₁` for `Matrix.l1OpNorm`. -/
theorem l1VecNorm_mulVec_le_l1OpNorm [Nonempty ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    Matrix.l1VecNorm (A *ᵥ x) ≤ Matrix.l1OpNorm A * Matrix.l1VecNorm x := by
  simp only [Matrix.l1VecNorm_def, Matrix.mulVec, dotProduct]
  calc ∑ i : ι, |∑ j : ι, A i j * x j|
      ≤ ∑ i : ι, ∑ j : ι, |A i j| * |x j| :=
        Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun j _ => abs_mul (A i j) (x j))
    _ = ∑ j : ι, (∑ i : ι, |A i j|) * |x j| := by
        rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    _ ≤ ∑ j : ι, Matrix.l1OpNorm A * |x j| :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (Matrix.l1OpNorm_eq_sup'_colSum A ▸
            Finset.le_sup' (f := fun k : ι => ∑ i : ι, |A i k|) (Finset.mem_univ j))
          (abs_nonneg (x j))
    _ = Matrix.l1OpNorm A * ∑ j : ι, |x j| := by rw [← Finset.mul_sum]

variable [DecidableEq ι]

/-- Every column-stochastic matrix on a nonempty finite state space has `‖M‖₁ = 1`. -/
theorem l1OpNorm_eq_one_of_mem_colStochastic [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) : Matrix.l1OpNorm M = 1 := by
  rw [Matrix.l1OpNorm_eq_sup'_colSum]
  have hcol (j : ι) : ∑ i : ι, |M i j| = 1 := by
    rw [Finset.sum_congr rfl fun i _ => abs_of_nonneg (Matrix.nonneg_of_mem_colStochastic hM)]
    exact Matrix.sum_col_of_mem_colStochastic hM j
  simp_rw [hcol]
  exact le_antisymm (Finset.sup'_le _ _ fun _ _ => le_rfl)
    (Finset.le_sup' (f := fun _ : ι => (1 : ℝ)) (Finset.mem_univ (Classical.arbitrary ι)))

/-- Under the Dobrushin perturbation bound `‖P‖₁ < 1 - ergCoeff M`, the perturbed evolution
`((M + P) ^ t) *ᵥ w` converges as `t → ∞` to the unique stationary vector `v` of `M + P`. -/
theorem tendsto_pow_mulVec_of_prop_ergodicity_bound [Nonempty ι] {M P : Matrix ι ι ℝ}
    {v w : ι → ℝ} (hM : M ∈ Matrix.colStochastic ℝ ι) (hMP : M + P ∈ Matrix.colStochastic ℝ ι)
    (hP : Matrix.l1OpNorm P < 1 - ergCoeff M) (hv_prob : IsProbDist v)
    (hv_fix : (M + P) *ᵥ v = v) (hw_prob : IsProbDist w) :
    Tendsto (fun t : ℕ => ((M + P) ^ t) *ᵥ w) atTop (𝓝 v) := by
  obtain ⟨-, hτMP, -, hgeom, -⟩ := ergodicity_bound_of_l1OpNorm_lt hM hMP hP
  have hτ_nn : 0 ≤ ergCoeff (M + P) := ergCoeff_nonneg hMP
  have hl1 : Tendsto (fun t : ℕ => Matrix.l1VecNorm (((M + P) ^ t) *ᵥ w - v)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Matrix.l1VecNorm_nonneg _)
      (hgeom v hv_prob hv_fix w hw_prob)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hτ_nn hτMP).mul_const _)
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hsub : Tendsto (fun t : ℕ => (((M + P) ^ t) *ᵥ w) i - v i) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun t => by
      rw [Real.norm_eq_abs, Matrix.l1VecNorm_def]
      exact Finset.single_le_sum (fun j _ => abs_nonneg ((((M + P) ^ t) *ᵥ w - v) j))
        (Finset.mem_univ i)) hl1)
  simpa using hsub.add_const (v i)

/-- Repaired finite-time deflated power sum `∑ s < t + 1, (M ^ s - u 1ᵀ)`. -/
def deflatedPowSum (M : Matrix ι ι ℝ) (u : ι → ℝ) (t : ℕ) : Matrix ι ι ℝ :=
  ∑ s ∈ Finset.range (t + 1), (M ^ s - Matrix.of fun i (_ : ι) => u i)

/-- Definitional equality for `deflatedPowSum`. -/
theorem deflatedPowSum_def (M : Matrix ι ι ℝ) (u : ι → ℝ) (t : ℕ) :
    deflatedPowSum M u t =
      ∑ s ∈ Finset.range (t + 1), (M ^ s - Matrix.of fun i (_ : ι) => u i) := by
  rfl

/-- Entrywise formula for `deflatedPowSum`. -/
@[simp, grind =]
theorem deflatedPowSum_apply (M : Matrix ι ι ℝ) (u : ι → ℝ) (t : ℕ) (i j : ι) :
    deflatedPowSum M u t i j = ∑ s ∈ Finset.range (t + 1), ((M ^ s) i j - u i) := by
  simp [deflatedPowSum_def, Matrix.sum_apply]

/-- Generalized inverse `G = (I - M + u 1ᵀ)⁻¹`. -/
noncomputable def genInv (M : Matrix ι ι ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  (1 - M + Matrix.of fun i (_ : ι) => u i)⁻¹

/-- Definitional equality for `genInv`. -/
theorem genInv_def (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    genInv M u = (1 - M + Matrix.of fun i (_ : ι) => u i)⁻¹ := by
  rfl

/-- Applying `deflatedPowSum M u t` to any zero-sum vector `w` equals applying `∑ s ≤ t, M ^ s` to
`w`. -/
theorem deflatedPowSum_mulVec_of_sum_eq_zero (M : Matrix ι ι ℝ) (u : ι → ℝ) (t : ℕ)
    {w : ι → ℝ} (hw : ∑ i : ι, w i = 0) :
    deflatedPowSum M u t *ᵥ w = (∑ s ∈ Finset.range (t + 1), M ^ s) *ᵥ w := by
  rw [deflatedPowSum_def, Matrix.sum_mulVec, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun s _ => by
    rw [Matrix.sub_mulVec, constCol_mulVec_eq_zero hw, sub_zero]

/-- On `P *ᵥ u` when columns of `P` sum to `0`, `deflatedPowSum M u t *ᵥ (P *ᵥ u)` agrees with
`(∑ s ∈ Finset.range (t + 1), M ^ s) *ᵥ (P *ᵥ u)`. -/
theorem deflatedPowSum_mulVec_of_colSum_eq_zero (M P : Matrix ι ι ℝ) (u : ι → ℝ) (t : ℕ)
    (hP : ∀ j : ι, ∑ i : ι, P i j = 0) :
    deflatedPowSum M u t *ᵥ (P *ᵥ u) = (∑ s ∈ Finset.range (t + 1), M ^ s) *ᵥ (P *ᵥ u) :=
  deflatedPowSum_mulVec_of_sum_eq_zero M u t (sum_mulVec_eq_zero_of_colSum_eq_zero hP u)

/-- Any normalized fixed vector `u` of `M` with `hMT : Mᵀ.IsUnichain` equals `hMT.stationary`. -/
theorem stationary_eq_of_isUnichain_transpose {M : Matrix ι ι ℝ} {u : ι → ℝ}
    (hMT : Mᵀ.IsUnichain) (hMu : M *ᵥ u = u) (hu_sum : ∑ i : ι, u i = 1) :
    u = hMT.stationary := by
  let B : Matrix ι ι ℝ := 1 - M + (hMT.stationaryMatrix)ᵀ
  have hBT : Bᵀ = 1 - Mᵀ + hMT.stationaryMatrix := by
    ext i j; simp only [B, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_transpose]
  have hB_unit : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose, hBT, ← Matrix.isUnit_iff_isUnit_det]
    exact hMT.isUnit_one_sub_add_stationaryMatrix
  have hstat_fix : M *ᵥ hMT.stationary = hMT.stationary :=
    (mulVec_eq_iff_isStationaryMeasure_transpose M hMT.stationary).mpr
      hMT.isStationaryMeasure_stationary
  have hmat : hMT.stationaryMatrixᵀ = Matrix.of fun i (_ : ι) => hMT.stationary i := by
    ext i j; rfl
  have hB_diff : B *ᵥ (u - hMT.stationary) = 0 := by
    have hsum_diff : ∑ i : ι, (u - hMT.stationary) i = 0 := by
      simp [Finset.sum_sub_distrib, hu_sum, hMT.isProbDist_stationary.sum_eq_one]
    calc B *ᵥ (u - hMT.stationary)
        = (u - hMT.stationary) - M *ᵥ (u - hMT.stationary) +
            (Matrix.of fun i (_ : ι) => hMT.stationary i) *ᵥ (u - hMT.stationary) := by
          simp [B, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hmat]
      _ = (u - hMT.stationary) - (M *ᵥ u - M *ᵥ hMT.stationary) + 0 := by
          rw [Matrix.mulVec_sub, constCol_mulVec_eq_zero hsum_diff]
      _ = 0 := by rw [hMu, hstat_fix, sub_self, add_zero]
  have hmul := congrArg (B⁻¹ *ᵥ ·) hB_diff
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB_unit),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  exact sub_eq_zero.mp hmul

/-- Invertibility of `1 - M + u 1ᵀ` and identification of `genInv M u` and
`genInv M u - u 1ᵀ` with the transposes of `hMT.fundamentalMatrix` and `hMT.deviationMatrix`. -/
theorem isUnit_one_sub_add_constCol {M : Matrix ι ι ℝ} {u : ι → ℝ}
    (hMT : Mᵀ.IsUnichain) (hMu : M *ᵥ u = u) (hu_sum : ∑ i : ι, u i = 1) :
    IsUnit (1 - M + Matrix.of fun i (_ : ι) => u i) ∧
      (genInv M u)ᵀ = hMT.fundamentalMatrix ∧
      (genInv M u - Matrix.of fun i (_ : ι) => u i)ᵀ = hMT.deviationMatrix := by
  have hu_eq : u = hMT.stationary := stationary_eq_of_isUnichain_transpose hMT hMu hu_sum
  have hT : (1 - M + Matrix.of fun i (_ : ι) => u i)ᵀ = 1 - Mᵀ + hMT.stationaryMatrix := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, hMT.stationaryMatrix_def, hu_eq]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hunit : IsUnit (1 - M + Matrix.of fun i (_ : ι) => u i) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose, hT, ← Matrix.isUnit_iff_isUnit_det]
    exact hMT.isUnit_one_sub_add_stationaryMatrix
  have hgenT : (genInv M u)ᵀ = hMT.fundamentalMatrix := by
    rw [genInv_def, Matrix.transpose_nonsing_inv, hT, hMT.fundamentalMatrix_def]
  have hdevT : (genInv M u - Matrix.of fun i (_ : ι) => u i)ᵀ = hMT.deviationMatrix := by
    rw [Matrix.transpose_sub, hgenT, hMT.deviationMatrix_def]; congr 1; ext i j; simp [hu_eq]
  exact ⟨hunit, hgenT, hdevT⟩

/-- Applying `genInv M u - u 1ᵀ` to `P *ᵥ u` equals `genInv M u *ᵥ (P *ᵥ u)`. -/
theorem genInv_sub_constCol_mulVec_of_colSum_eq_zero (M P : Matrix ι ι ℝ) (u : ι → ℝ)
    (hP : ∀ j : ι, ∑ i : ι, P i j = 0) :
    (genInv M u - Matrix.of fun i (_ : ι) => u i) *ᵥ (P *ᵥ u) = genInv M u *ᵥ (P *ᵥ u) := by
  rw [Matrix.sub_mulVec, constCol_mulVec_eq_zero (sum_mulVec_eq_zero_of_colSum_eq_zero hP u),
    sub_zero]

/-- `1 ᵥ* genInv M u = 1`. -/
theorem one_vecMul_genInv {M : Matrix ι ι ℝ} {u : ι → ℝ} (hMT : Mᵀ.IsUnichain)
    (hMu : M *ᵥ u = u) (hu_sum : ∑ i : ι, u i = 1) :
    (1 : ι → ℝ) ᵥ* genInv M u = 1 := by
  rw [← Matrix.mulVec_transpose, (isUnit_one_sub_add_constCol hMT hMu hu_sum).2.1]
  exact hMT.fundamentalMatrix_mulVec_one

/-- Mass conservation of the asymptotic linear response vector:
`∑ i, (genInv M u *ᵥ (P *ᵥ u)) i = 0`. -/
theorem sum_genInv_mulVec_eq_zero {M P : Matrix ι ι ℝ} {u : ι → ℝ}
    (hMT : Mᵀ.IsUnichain) (hMu : M *ᵥ u = u) (hu_sum : ∑ i : ι, u i = 1)
    (hP : ∀ j : ι, ∑ i : ι, P i j = 0) :
    ∑ i : ι, (genInv M u *ᵥ (P *ᵥ u)) i = 0 := by
  calc ∑ i : ι, (genInv M u *ᵥ (P *ᵥ u)) i
      = ((1 : ι → ℝ) ᵥ* genInv M u) ⬝ᵥ (P *ᵥ u) := by
        simpa [dotProduct] using Matrix.dotProduct_mulVec (1 : ι → ℝ) (genInv M u) (P *ᵥ u)
    _ = ∑ i : ι, (P *ᵥ u) i := by rw [one_vecMul_genInv hMT hMu hu_sum]; simp [dotProduct]
    _ = 0 := sum_mulVec_eq_zero_of_colSum_eq_zero hP u

/-- **Exact Schweitzer perturbation identity**: `v - u = G P v` and
`v - u - G P u = G P (v - u)`. -/
theorem schweitzer_perturbation_identity {M P : Matrix ι ι ℝ} {u v : ι → ℝ}
    (hMT : Mᵀ.IsUnichain) (hMu : M *ᵥ u = u) (hu_sum : ∑ i : ι, u i = 1)
    (hMPv : (M + P) *ᵥ v = v) (hv_sum : ∑ i : ι, v i = 1) :
    v - u = genInv M u *ᵥ (P *ᵥ v) ∧
      v - u - genInv M u *ᵥ (P *ᵥ u) = genInv M u *ᵥ (P *ᵥ (v - u)) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_add_constCol hMT hMu hu_sum).1
  have hsum_diff : ∑ i : ι, (v - u) i = 0 := by simp [Finset.sum_sub_distrib, hv_sum, hu_sum]
  have hBv : (1 - M + Matrix.of fun i (_ : ι) => u i) *ᵥ (v - u) = P *ᵥ v := by
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, hMu,
      constCol_mulVec_eq_zero hsum_diff, add_zero]
    rw [Matrix.add_mulVec] at hMPv
    ext i; have hi := congrFun hMPv i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
  have h1 : v - u = genInv M u *ᵥ (P *ᵥ v) := by
    have hmul := congrArg (genInv M u *ᵥ ·) hBv
    rwa [genInv_def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul
  refine ⟨h1, ?_⟩
  calc v - u - genInv M u *ᵥ (P *ᵥ u)
      = genInv M u *ᵥ (P *ᵥ v) - genInv M u *ᵥ (P *ᵥ u) := by rw [h1]
    _ = genInv M u *ᵥ (P *ᵥ (v - u)) := by rw [← Matrix.mulVec_sub, ← Matrix.mulVec_sub]

/-- **Quadratic Schweitzer remainder bound**: the nonlinear steady-state response remainder
`v - u - G P u` is bounded in `ℓ¹` by `‖G‖₁² ‖P‖₁²`. -/
theorem l1VecNorm_schweitzer_remainder_le [Nonempty ι] {M P : Matrix ι ι ℝ} {u v : ι → ℝ}
    (hMT : Mᵀ.IsUnichain) (hMu : M *ᵥ u = u) (hu_sum : ∑ i : ι, u i = 1)
    (hMPv : (M + P) *ᵥ v = v) (hv_prob : IsProbDist v) :
    Matrix.l1VecNorm (v - u - genInv M u *ᵥ (P *ᵥ u)) ≤
      Matrix.l1OpNorm (genInv M u) ^ 2 * Matrix.l1OpNorm P ^ 2 := by
  obtain ⟨h1, h2⟩ := schweitzer_perturbation_identity hMT hMu hu_sum hMPv hv_prob.sum_eq_one
  rw [h2, h1]
  have hv_norm : Matrix.l1VecNorm v = 1 :=
    (Matrix.l1VecNorm_eq_sum_of_nonneg hv_prob.nonneg).trans hv_prob.sum_eq_one
  have hb1 := l1VecNorm_mulVec_le_l1OpNorm (genInv M u)
    (P *ᵥ (genInv M u *ᵥ (P *ᵥ v)))
  have hb2 := l1VecNorm_mulVec_le_l1OpNorm P (genInv M u *ᵥ (P *ᵥ v))
  have hb3 := l1VecNorm_mulVec_le_l1OpNorm (genInv M u) (P *ᵥ v)
  have hb4 : Matrix.l1VecNorm (P *ᵥ v) ≤ Matrix.l1OpNorm P := by
    simpa [hv_norm] using l1VecNorm_mulVec_le_l1OpNorm P v
  have hG_nn := Matrix.l1OpNorm_nonneg (genInv M u)
  have hP_nn := Matrix.l1OpNorm_nonneg P
  calc Matrix.l1VecNorm (genInv M u *ᵥ (P *ᵥ (genInv M u *ᵥ (P *ᵥ v))))
      ≤ Matrix.l1OpNorm (genInv M u) * Matrix.l1VecNorm (P *ᵥ (genInv M u *ᵥ (P *ᵥ v))) := hb1
    _ ≤ Matrix.l1OpNorm (genInv M u) *
          (Matrix.l1OpNorm P * Matrix.l1VecNorm (genInv M u *ᵥ (P *ᵥ v))) :=
        mul_le_mul_of_nonneg_left hb2 hG_nn
    _ ≤ Matrix.l1OpNorm (genInv M u) *
          (Matrix.l1OpNorm P * (Matrix.l1OpNorm (genInv M u) * Matrix.l1VecNorm (P *ᵥ v))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb3 hP_nn) hG_nn
    _ ≤ Matrix.l1OpNorm (genInv M u) *
          (Matrix.l1OpNorm P * (Matrix.l1OpNorm (genInv M u) * Matrix.l1OpNorm P)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb4 hG_nn) hP_nn) hG_nn
    _ = Matrix.l1OpNorm (genInv M u) ^ 2 * Matrix.l1OpNorm P ^ 2 := by ring

/-- **Finite-time quadratic remainder bound** (`v(t) = u + v₁(t) + O(‖P‖₁²)`): for
`M, M + P ∈ colStochastic` and stationary probability distribution `u`,
`‖((M + P)^(t + 1)) u - u - G(t) P u‖₁ ≤ (t (t + 1) / 2) ‖P‖₁²`. -/
theorem l1VecNorm_pow_succ_sub_deflatedPowSum_le [Nonempty ι] {M P : Matrix ι ι ℝ} {u : ι → ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) (hMP : M + P ∈ Matrix.colStochastic ℝ ι)
    (hu_prob : IsProbDist u) (hMu : M *ᵥ u = u) (t : ℕ) :
    Matrix.l1VecNorm (((M + P) ^ (t + 1)) *ᵥ u - u - deflatedPowSum M u t *ᵥ (P *ᵥ u)) ≤
      ((t * (t + 1) : ℕ) : ℝ) / 2 * Matrix.l1OpNorm P ^ 2 := by
  have hP_col : ∀ j : ι, ∑ i : ι, P i j = 0 := sum_col_eq_zero_of_mem_colStochastic_add hM hMP
  rw [deflatedPowSum_mulVec_of_colSum_eq_zero M P u t hP_col]
  have hM_norm : Matrix.l1OpNorm M = 1 := l1OpNorm_eq_one_of_mem_colStochastic hM
  have hMP_norm : Matrix.l1OpNorm (M + P) = 1 := l1OpNorm_eq_one_of_mem_colStochastic hMP
  have hu_norm : Matrix.l1VecNorm u = 1 :=
    (Matrix.l1VecNorm_eq_sum_of_nonneg hu_prob.nonneg).trans hu_prob.sum_eq_one
  have htri (a b : ι → ℝ) : Matrix.l1VecNorm (a + b) ≤ Matrix.l1VecNorm a + Matrix.l1VecNorm b := by
    simp only [Matrix.l1VecNorm_def, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_add_le (a i) (b i)
  have hd_le : ∀ n : ℕ, Matrix.l1VecNorm (((M + P) ^ n) *ᵥ u - u) ≤ n * Matrix.l1OpNorm P := by
    intro n; induction n with
    | zero => simp [Matrix.l1VecNorm_def]
    | succ n ih =>
      have hrec : ((M + P) ^ (n + 1)) *ᵥ u - u =
          (M + P) *ᵥ (((M + P) ^ n) *ᵥ u - u) + P *ᵥ u := by
        rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.add_mulVec,
          Matrix.add_mulVec, hMu]
        ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
      have h1 : Matrix.l1VecNorm ((M + P) *ᵥ (((M + P) ^ n) *ᵥ u - u)) ≤ n * Matrix.l1OpNorm P :=
        (l1VecNorm_mulVec_le_l1OpNorm (M + P) _).trans (by rw [hMP_norm, one_mul]; exact ih)
      have h2 : Matrix.l1VecNorm (P *ᵥ u) ≤ Matrix.l1OpNorm P :=
        (l1VecNorm_mulVec_le_l1OpNorm P u).trans_eq (by rw [hu_norm, mul_one])
      rw [hrec, Nat.cast_succ]
      linarith [htri ((M + P) *ᵥ (((M + P) ^ n) *ᵥ u - u)) (P *ᵥ u)]
  have hR_le : ∀ n : ℕ,
      Matrix.l1VecNorm (((M + P) ^ n) *ᵥ u - u - (∑ s ∈ Finset.range n, M ^ s) *ᵥ (P *ᵥ u)) ≤
        ((n * (n - 1) : ℕ) : ℝ) / 2 * Matrix.l1OpNorm P ^ 2 := by
    intro n; induction n with
    | zero => simp [Matrix.l1VecNorm_def]
    | succ n ih =>
      set R_n := ((M + P) ^ n) *ᵥ u - u - (∑ s ∈ Finset.range n, M ^ s) *ᵥ (P *ᵥ u)
      set d_n := ((M + P) ^ n) *ᵥ u - u
      have hrec : ((M + P) ^ (n + 1)) *ᵥ u - u - (∑ s ∈ Finset.range (n + 1), M ^ s) *ᵥ (P *ᵥ u) =
          M *ᵥ R_n + P *ᵥ d_n := by
        have hsum_step : (∑ s ∈ Finset.range (n + 1), M ^ s) *ᵥ (P *ᵥ u) =
            P *ᵥ u + M *ᵥ ((∑ s ∈ Finset.range n, M ^ s) *ᵥ (P *ᵥ u)) := by
          rw [Finset.sum_range_succ', pow_zero, Matrix.add_mulVec, Matrix.one_mulVec, add_comm]
          congr 1
          rw [Matrix.mulVec_mulVec (P *ᵥ u) M, Matrix.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun s _ => pow_succ' M s
        rw [hsum_step, pow_succ', ← Matrix.mulVec_mulVec]
        simp only [R_n, d_n, Matrix.mulVec_sub, Matrix.add_mulVec, hMu]
        ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
      have hM_R : Matrix.l1VecNorm (M *ᵥ R_n) ≤
          ((n * (n - 1) : ℕ) : ℝ) / 2 * Matrix.l1OpNorm P ^ 2 :=
        (l1VecNorm_mulVec_le_l1OpNorm M R_n).trans (by rw [hM_norm, one_mul]; exact ih)
      have hP_d : Matrix.l1VecNorm (P *ᵥ d_n) ≤ n * Matrix.l1OpNorm P ^ 2 := by
        calc Matrix.l1VecNorm (P *ᵥ d_n)
            ≤ Matrix.l1OpNorm P * Matrix.l1VecNorm d_n := l1VecNorm_mulVec_le_l1OpNorm P d_n
          _ ≤ Matrix.l1OpNorm P * (n * Matrix.l1OpNorm P) :=
              mul_le_mul_of_nonneg_left (hd_le n) (Matrix.l1OpNorm_nonneg P)
          _ = n * Matrix.l1OpNorm P ^ 2 := by ring
      have hnat : (((n + 1) * n : ℕ) : ℝ) / 2 = ((n * (n - 1) : ℕ) : ℝ) / 2 + n := by
        cases n with
        | zero => norm_num
        | succ k => push_cast; ring
      rw [hrec, Nat.add_sub_cancel, hnat, add_mul]
      exact (htri (M *ᵥ R_n) (P *ᵥ d_n)).trans (add_le_add hM_R hP_d)
  simpa [Nat.mul_comm (t + 1) t] using hR_le (t + 1)

/-- **General-time quadratic remainder bound**: for `M, M + P ∈ colStochastic`, stationary
probability distribution `u`, and any `t : ℕ` (including `t = 0`),
`‖((M + P)^t) u - u - ∑_{k=1}^t M^{t-k} P (M^{k-1} u)‖₁ ≤ (t (t - 1) / 2) ‖P‖₁²`. -/
theorem l1VecNorm_pow_sub_sum_le [Nonempty ι] {M P : Matrix ι ι ℝ} {u : ι → ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) (hMP : M + P ∈ Matrix.colStochastic ℝ ι)
    (hu_prob : IsProbDist u) (hMu : M *ᵥ u = u) (t : ℕ) :
    Matrix.l1VecNorm (((M + P) ^ t) *ᵥ u - u -
        ∑ k ∈ Finset.Ico 1 (t + 1), (M ^ (t - k)) *ᵥ (P *ᵥ (M ^ (k - 1) *ᵥ u))) ≤
      ((t * (t - 1) : ℕ) : ℝ) / 2 * Matrix.l1OpNorm P ^ 2 := by
  cases t with
  | zero =>
    simp [Matrix.l1VecNorm_def]
  | succ n =>
    have hMp_u : ∀ m : ℕ, M ^ m *ᵥ u = u := fun m => by
      induction m with
      | zero => simp
      | succ k ihk => rw [pow_succ', ← Matrix.mulVec_mulVec, ihk, hMu]
    have hsum_eq :
        (∑ k ∈ Finset.Ico 1 (n + 2), (M ^ (n + 1 - k)) *ᵥ (P *ᵥ (M ^ (k - 1) *ᵥ u))) =
          deflatedPowSum M u n *ᵥ (P *ᵥ u) := by
      have hP_col : ∀ j : ι, ∑ i : ι, P i j = 0 := sum_col_eq_zero_of_mem_colStochastic_add hM hMP
      rw [deflatedPowSum_mulVec_of_colSum_eq_zero M P u n hP_col, Matrix.sum_mulVec]
      have h1 : (∑ k ∈ Finset.Ico 1 (n + 2), (M ^ (n + 1 - k)) *ᵥ (P *ᵥ (M ^ (k - 1) *ᵥ u))) =
          ∑ k ∈ Finset.Ico 1 (n + 2), (M ^ (n + 1 - k)) *ᵥ (P *ᵥ u) :=
        Finset.sum_congr rfl fun k _ => by rw [hMp_u (k - 1)]
      rw [h1]
      refine Finset.sum_bij (fun k _ => n + 1 - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Ico] at hk₁ hk₂
        omega
      · intro s hs
        rw [Finset.mem_range] at hs
        refine ⟨n + 1 - s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _
        rfl
    rw [hsum_eq, Nat.add_sub_cancel, Nat.mul_comm (n + 1) n]
    exact l1VecNorm_pow_succ_sub_deflatedPowSum_le hM hMP hu_prob hMu n

/-- Exact perturbed stationary curve `v(ε) = (I - (M + ε P) + u 1ᵀ)⁻¹ u` solving
`(M + ε P) v(ε) = v(ε)` and `1ᵀ v(ε) = 1` whenever `I - (M + ε P) + u 1ᵀ` is invertible. -/
noncomputable def perturbedStationary (M P : Matrix ι ι ℝ) (u : ι → ℝ) (ε : ℝ) : ι → ℝ :=
  (1 - (M + ε • P) + Matrix.of fun i (_ : ι) => u i)⁻¹ *ᵥ u

/-- Definitional unfolding of `perturbedStationary`. -/
theorem perturbedStationary_def (M P : Matrix ι ι ℝ) (u : ι → ℝ) (ε : ℝ) :
    perturbedStationary M P u ε =
      (1 - (M + ε • P) + Matrix.of fun i (_ : ι) => u i)⁻¹ *ᵥ u := by
  rfl

/-- At `ε = 0`, `perturbedStationary M P u 0 = u` whenever `Mᵀ` is unichain and `M u = u`. -/
theorem perturbedStationary_zero {M P : Matrix ι ι ℝ} {u : ι → ℝ}
    (hMT : Mᵀ.IsUnichain) (hMu : M *ᵥ u = u) (hu_sum : ∑ i : ι, u i = 1) :
    perturbedStationary M P u 0 = u := by
  rw [perturbedStationary_def, zero_smul, add_zero]
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_add_constCol hMT hMu hu_sum).1
  have hBu : (1 - M + Matrix.of fun i (_ : ι) => u i) *ᵥ u = u := by
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hMu, sub_self, zero_add]
    ext i; simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum, hu_sum]
  calc (1 - M + Matrix.of fun i (_ : ι) => u i)⁻¹ *ᵥ u
      = (1 - M + Matrix.of fun i (_ : ι) => u i)⁻¹ *ᵥ
          ((1 - M + Matrix.of fun i (_ : ι) => u i) *ᵥ u) := by rw [hBu]
    _ = u := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Whenever `1 - (M + ε • P) + u 1ᵀ` is invertible, `perturbedStationary M P u ε` is normalized
(`∑ i, v(ε) i = 1`) and fixed by `M + ε • P` (`(M + ε • P) *ᵥ v(ε) = v(ε)`). -/
theorem perturbedStationary_spec {M P : Matrix ι ι ℝ} {u : ι → ℝ} {ε : ℝ}
    (hM_col : ∀ j : ι, ∑ i : ι, M i j = 1) (hP_col : ∀ j : ι, ∑ i : ι, P i j = 0)
    (hu_sum : ∑ i : ι, u i = 1)
    (hUnit : IsUnit (1 - (M + ε • P) + Matrix.of fun i (_ : ι) => u i)) :
    (∑ i : ι, perturbedStationary M P u ε i = 1) ∧
      (M + ε • P) *ᵥ perturbedStationary M P u ε = perturbedStationary M P u ε := by
  set B : Matrix ι ι ℝ := 1 - (M + ε • P) + Matrix.of fun i (_ : ι) => u i
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hUnit
  have h1B : (1 : ι → ℝ) ᵥ* B = 1 := by
    ext j
    simp only [B, Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Pi.one_apply, one_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hM_col j, hP_col j, hu_sum, mul_zero]
    rw [show (∑ x : ι, (1 : Matrix ι ι ℝ) x j) = 1 from by simp [Matrix.one_apply]]
    ring
  have h1Binv : (1 : ι → ℝ) ᵥ* B⁻¹ = 1 := by
    calc (1 : ι → ℝ) ᵥ* B⁻¹ = ((1 : ι → ℝ) ᵥ* B) ᵥ* B⁻¹ := by rw [h1B]
      _ = (1 : ι → ℝ) ᵥ* (B * B⁻¹) := by rw [Matrix.vecMul_vecMul]
      _ = 1 := by rw [Matrix.mul_nonsing_inv B hdet, Matrix.vecMul_one]
  have hsum : ∑ i : ι, perturbedStationary M P u ε i = 1 := by
    calc ∑ i : ι, (B⁻¹ *ᵥ u) i
        = ((1 : ι → ℝ) ᵥ* B⁻¹) ⬝ᵥ u := by simpa [dotProduct] using Matrix.dotProduct_mulVec 1 B⁻¹ u
      _ = 1 := by rw [h1Binv]; simpa [dotProduct] using hu_sum
  refine ⟨hsum, ?_⟩
  have hBv : B *ᵥ perturbedStationary M P u ε = u := by
    rw [perturbedStationary_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hdet,
      Matrix.one_mulVec]
  have hU_v : (Matrix.of fun i (_ : ι) => u i) *ᵥ perturbedStationary M P u ε = u := by
    ext i; simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum, hsum]
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hU_v] at hBv
  ext i
  have hi := congrFun hBv i
  simp only [Pi.add_apply, Pi.sub_apply] at hi
  linarith

/-- Second-order Schweitzer expansion along `perturbedStationary`: whenever `1 - (M + ε P) + u 1ᵀ`
is invertible, `v(ε) - u = ε • G P v(ε)` and
`v(ε) - u - ε • G P u = ε² • G P G P v(ε)`. -/
theorem perturbedStationary_sub_eq {M P : Matrix ι ι ℝ} {u : ι → ℝ} {ε : ℝ}
    (hMT : Mᵀ.IsUnichain) (hM_col : ∀ j : ι, ∑ i : ι, M i j = 1) (hMu : M *ᵥ u = u)
    (hu_sum : ∑ i : ι, u i = 1) (hP_col : ∀ j : ι, ∑ i : ι, P i j = 0)
    (hUnit : IsUnit (1 - (M + ε • P) + Matrix.of fun i (_ : ι) => u i)) :
    perturbedStationary M P u ε - u =
        ε • (genInv M u *ᵥ (P *ᵥ perturbedStationary M P u ε)) ∧
      perturbedStationary M P u ε - u - ε • (genInv M u *ᵥ (P *ᵥ u)) =
        (ε ^ 2) • (genInv M u *ᵥ (P *ᵥ (genInv M u *ᵥ (P *ᵥ perturbedStationary M P u ε)))) := by
  obtain ⟨hv_sum, hv_fix⟩ := perturbedStationary_spec hM_col hP_col hu_sum hUnit
  obtain ⟨h1, h2⟩ := schweitzer_perturbation_identity hMT hMu hu_sum hv_fix hv_sum
  have hsmul1 : genInv M u *ᵥ ((ε • P) *ᵥ perturbedStationary M P u ε) =
      ε • (genInv M u *ᵥ (P *ᵥ perturbedStationary M P u ε)) := by
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
  rw [hsmul1] at h1
  refine ⟨h1, ?_⟩
  have hsmul_u : genInv M u *ᵥ ((ε • P) *ᵥ u) = ε • (genInv M u *ᵥ (P *ᵥ u)) := by
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
  rw [← hsmul_u, h2, h1, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, smul_smul, sq]

/-- **Exact linear-response derivative of the stationary distribution**: the perturbed stationary
curve `ε ↦ perturbedStationary M P u ε` is differentiable at `ε = 0` with derivative
`genInv M u *ᵥ (P *ᵥ u)`. -/
theorem hasDerivAt_perturbedStationary_at_zero {M P : Matrix ι ι ℝ} {u : ι → ℝ}
    (hMT : Mᵀ.IsUnichain) (hM_col : ∀ j : ι, ∑ i : ι, M i j = 1) (hMu : M *ᵥ u = u)
    (hu_sum : ∑ i : ι, u i = 1) (hP_col : ∀ j : ι, ∑ i : ι, P i j = 0) :
    HasDerivAt (perturbedStationary M P u) (genInv M u *ᵥ (P *ᵥ u)) 0 := by
  let B : ℝ → Matrix ι ι ℝ := fun ε => 1 - (M + ε • P) + Matrix.of fun i (_ : ι) => u i
  have hB_cont : Continuous B :=
    (continuous_const.sub (continuous_const.add (continuous_id.smul continuous_const))).add
      continuous_const
  have hB0_unit : IsUnit (B 0) := by
    simpa [B] using (isUnit_one_sub_add_constCol hMT hMu hu_sum).1
  have hdet0 : (B 0).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hB0_unit)
  have hdet_cont : Continuous (fun ε : ℝ => (B ε).det) := hB_cont.matrix_det
  have hev_ne : ∀ᶠ ε in 𝓝 (0 : ℝ), (B ε).det ≠ 0 :=
    hdet_cont.continuousAt.eventually_ne hdet0
  have hadj_cont : Continuous (fun ε : ℝ => (B ε).adjugate) := hB_cont.matrix_adjugate
  have hinv_eq : ∀ᶠ ε in 𝓝 (0 : ℝ), (B ε)⁻¹ = ((B ε).det)⁻¹ • (B ε).adjugate :=
    hev_ne.mono fun ε _ => by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hBinv_cont : ContinuousAt (fun ε : ℝ => (B ε)⁻¹) 0 := by
    have hc : ContinuousAt (fun ε : ℝ => ((B ε).det)⁻¹ • (B ε).adjugate) 0 :=
      (hdet_cont.continuousAt.inv₀ hdet0).smul hadj_cont.continuousAt
    exact hc.congr_of_eventuallyEq hinv_eq
  have hv_cont : ContinuousAt (perturbedStationary M P u) 0 := by
    refine continuousAt_pi.mpr fun i => ?_
    have hfun : (fun ε : ℝ => perturbedStationary M P u ε i) =
        fun ε => ∑ j : ι, (B ε)⁻¹ i j * u j := rfl
    rw [hfun]
    exact tendsto_finsetSum Finset.univ fun j _ =>
      ((((continuous_apply j).comp (continuous_apply i)).continuousAt.comp hBinv_cont).tendsto.mul
        tendsto_const_nhds)
  have hv0 : perturbedStationary M P u 0 = u := perturbedStationary_zero hMT hMu hu_sum
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_eq : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      slope (perturbedStationary M P u) 0 ε =
        genInv M u *ᵥ (P *ᵥ perturbedStationary M P u ε) := by
    filter_upwards [nhdsWithin_le_nhds hev_ne, self_mem_nhdsWithin] with ε hne hε0
    have hUnit : IsUnit (B ε) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
    have h1 := (perturbedStationary_sub_eq hMT hM_col hMu hu_sum hP_col hUnit).1
    rw [slope_def_module, hv0, sub_zero, h1, inv_smul_smul₀ hε0]
  have hlin_cont : Continuous (fun w : ι → ℝ => genInv M u *ᵥ (P *ᵥ w)) :=
    continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul (continuous_finsetSum Finset.univ fun k _ =>
        continuous_const.mul (continuous_apply k))
  have hlim : Tendsto (fun ε : ℝ => genInv M u *ᵥ (P *ᵥ perturbedStationary M P u ε))
      (𝓝[≠] 0) (𝓝 (genInv M u *ᵥ (P *ᵥ u))) := by
    have hlim0 := (hlin_cont.continuousAt.tendsto.comp hv_cont.tendsto).mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    rwa [Function.comp_def, hv0] at hlim0
  exact hlim.congr' (hslope_eq.mono fun ε h => h.symm)

/-- **Exact finite-time linear response derivative**: `ε ↦ ((M + ε • P) ^ (t + 1)) *ᵥ u` is
differentiable at `ε = 0` with derivative `(∑ s ∈ Finset.range (t + 1), M ^ s) *ᵥ (P *ᵥ u)`. -/
theorem hasDerivAt_pow_succ_mulVec_at_zero (M P : Matrix ι ι ℝ) {u : ι → ℝ} (hMu : M *ᵥ u = u)
    (t : ℕ) :
    HasDerivAt (fun ε : ℝ => ((M + ε • P) ^ (t + 1)) *ᵥ u)
      ((∑ s ∈ Finset.range (t + 1), M ^ s) *ᵥ (P *ᵥ u)) 0 := by
  have hMp_u : ∀ m : ℕ, M ^ m *ᵥ u = u := fun m => by
    induction m with
    | zero => simp
    | succ k ihk => rw [pow_succ', ← Matrix.mulVec_mulVec, ihk, hMu]
  have hpow : ∀ n : ℕ, HasDerivAt (fun ε : ℝ => ((M + ε • P) ^ n) *ᵥ u)
      ((∑ s ∈ Finset.range n, M ^ s) *ᵥ (P *ᵥ u)) 0 := fun n => by
    induction n with
    | zero =>
      simp only [pow_zero, Matrix.one_mulVec, Finset.range_zero, Finset.sum_empty,
        Matrix.mulVec_mulVec, zero_mul, Matrix.zero_mulVec]
      exact hasDerivAt_const 0 u
    | succ n ih =>
      have hstep : (fun ε : ℝ => ((M + ε • P) ^ (n + 1)) *ᵥ u) =
          fun ε => (M + ε • P) *ᵥ (((M + ε • P) ^ n) *ᵥ u) := funext fun ε => by
        rw [pow_succ', ← Matrix.mulVec_mulVec]
      rw [hstep]
      refine hasDerivAt_pi.mpr fun i => ?_
      have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
        (((hasDerivAt_id (0 : ℝ)).mul_const (P i j)).const_add (M i j)).mul
          ((hasDerivAt_pi.mp ih) j)
      have hP_mul : (∑ j : ι, P i j * u j) = (P *ᵥ u) i := rfl
      have hM_mul : (∑ j : ι, M i j * ((∑ s ∈ Finset.range n, M ^ s) *ᵥ (P *ᵥ u)) j) =
          ((M * ∑ s ∈ Finset.range n, M ^ s) *ᵥ (P *ᵥ u)) i := by
        rw [← Matrix.mulVec_mulVec]; rfl
      have heq_val :
          (∑ j : ι, ((1 * P i j) * (((M + (0 : ℝ) • P) ^ n) *ᵥ u) j +
            (M i j + 0 * P i j) * ((∑ s ∈ Finset.range n, M ^ s) *ᵥ (P *ᵥ u)) j)) =
          ((∑ s ∈ Finset.range (n + 1), M ^ s) *ᵥ (P *ᵥ u)) i := by
        simp only [one_mul, zero_smul, add_zero, hMp_u n, zero_mul, Finset.sum_add_distrib]
        rw [hP_mul, hM_mul]
        calc (P *ᵥ u) i + ((M * ∑ s ∈ Finset.range n, M ^ s) *ᵥ (P *ᵥ u)) i
            = ((1 : Matrix ι ι ℝ) *ᵥ (P *ᵥ u) +
                (M * ∑ s ∈ Finset.range n, M ^ s) *ᵥ (P *ᵥ u)) i := by simp
          _ = ((1 + M * ∑ s ∈ Finset.range n, M ^ s) *ᵥ (P *ᵥ u)) i := by
              rw [← Matrix.add_mulVec]
          _ = ((∑ s ∈ Finset.range (n + 1), M ^ s) *ᵥ (P *ᵥ u)) i := by
              rw [Finset.sum_range_succ', pow_zero, Matrix.mul_sum]
              simp_rw [← pow_succ', add_comm]
      have hfun_eq : (fun ε : ℝ => ((M + ε • P) *ᵥ (((M + ε • P) ^ n) *ᵥ u)) i) =
          fun ε => ∑ j : ι, (M i j + ε * P i j) * (((M + ε • P) ^ n) *ᵥ u) j :=
        funext fun ε => by simp [Matrix.mulVec, dotProduct]
      rw [hfun_eq, ← heq_val]; exact hsum_d
  exact hpow (t + 1)

/-- **Exact finite-time observable linear response derivative** along `((M + ε • P) ^ (t + 1)) *ᵥ u`
at `ε = 0`. -/
theorem hasDerivAt_dotProduct_pow_succ_mulVec_at_zero (M P : Matrix ι ι ℝ) {u : ι → ℝ}
    (hMu : M *ᵥ u = u) (hP : ∀ j : ι, ∑ i : ι, P i j = 0) (ψ : ι → ℝ) (t : ℕ) :
    HasDerivAt (fun ε : ℝ => ψ ⬝ᵥ (((M + ε • P) ^ (t + 1)) *ᵥ u))
      (ψ ⬝ᵥ (deflatedPowSum M u t *ᵥ (P *ᵥ u))) 0 := by
  rw [deflatedPowSum_mulVec_of_colSum_eq_zero M P u t hP]
  have hpi := hasDerivAt_pow_succ_mulVec_at_zero M P hMu t
  simpa only [dotProduct] using HasDerivAt.fun_sum (u := Finset.univ)
    fun i (_ : i ∈ Finset.univ) => ((hasDerivAt_pi.mp hpi) i).const_mul (ψ i)

/-- **Exact asymptotic observable linear response derivative**: the expected value of an
observable `ψ` under the perturbed stationary curve `ε ↦ perturbedStationary M P u ε` is
differentiable at `ε = 0` with derivative `ψ ⬝ᵥ (genInv M u *ᵥ (P *ᵥ u))`. -/
theorem hasDerivAt_dotProduct_perturbedStationary_at_zero {M P : Matrix ι ι ℝ} {u : ι → ℝ}
    (hMT : Mᵀ.IsUnichain) (hM_col : ∀ j : ι, ∑ i : ι, M i j = 1) (hMu : M *ᵥ u = u)
    (hu_sum : ∑ i : ι, u i = 1) (hP_col : ∀ j : ι, ∑ i : ι, P i j = 0) (ψ : ι → ℝ) :
    HasDerivAt (fun ε : ℝ => ψ ⬝ᵥ perturbedStationary M P u ε)
      (ψ ⬝ᵥ (genInv M u *ᵥ (P *ᵥ u))) 0 := by
  have hpi := hasDerivAt_perturbedStationary_at_zero hMT hM_col hMu hu_sum hP_col
  simpa only [dotProduct] using HasDerivAt.fun_sum (u := Finset.univ)
    fun i (_ : i ∈ Finset.univ) => ((hasDerivAt_pi.mp hpi) i).const_mul (ψ i)

/-- **Matrix convergence of `deflatedPowSum`** to the deflated generalized inverse
`genInv M u - u 1ᵀ`. -/
theorem tendsto_deflatedPowSum_of_isAperiodic_on_closedClass {M : Matrix ι ι ℝ} {u : ι → ℝ}
    (hMT : Mᵀ.IsUnichain) (hMu : M *ᵥ u = u) (hu_sum : ∑ i : ι, u i = 1)
    (hAp : ∀ x ∈ hMT.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (Mᵀ ^ k) x x) :
    Tendsto (fun t : ℕ => deflatedPowSum M u t) atTop
      (𝓝 (genInv M u - Matrix.of fun i (_ : ι) => u i)) := by
  have hu_eq : u = hMT.stationary := stationary_eq_of_isUnichain_transpose hMT hMu hu_sum
  have hdevT := (isUnit_one_sub_add_constCol hMT hMu hu_sum).2.2
  have hlimT := (hMT.tendsto_sum_pow_sub_stationaryMatrix_of_isAperiodic_on_closedClass hAp).comp
    (tendsto_add_atTop_nat 1)
  have htr_lim : Tendsto
      (fun t : ℕ => (∑ s ∈ Finset.range (t + 1), (Mᵀ ^ s - hMT.stationaryMatrix))ᵀ)
      atTop (𝓝 hMT.deviationMatrixᵀ) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlimT) j)) i
  have hfun : (fun t : ℕ => (∑ s ∈ Finset.range (t + 1), (Mᵀ ^ s - hMT.stationaryMatrix))ᵀ) =
      fun t => deflatedPowSum M u t := by
    ext t i j
    simp_rw [Matrix.transpose_apply, Matrix.sum_apply, Matrix.sub_apply, ← Matrix.transpose_pow,
      Matrix.transpose_apply, hMT.stationaryMatrix_def, Matrix.of_apply, hu_eq,
      deflatedPowSum_apply]
  have hgoal_lim : hMT.deviationMatrixᵀ = genInv M u - Matrix.of fun i (_ : ι) => u i := by
    rw [← hdevT, Matrix.transpose_transpose]
  rwa [hfun, hgoal_lim] at htr_lim

/-- **Asymptotic linear response convergence** `deflatedPowSum M u t *ᵥ (P *ᵥ u) → G P u`. -/
theorem tendsto_deflatedPowSum_mulVec_of_isAperiodic_on_closedClass {M P : Matrix ι ι ℝ} {u : ι → ℝ}
    (hMT : Mᵀ.IsUnichain) (hMu : M *ᵥ u = u) (hu_sum : ∑ i : ι, u i = 1)
    (hAp : ∀ x ∈ hMT.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (Mᵀ ^ k) x x)
    (hP : ∀ j : ι, ∑ i : ι, P i j = 0) :
    Tendsto (fun t : ℕ => deflatedPowSum M u t *ᵥ (P *ᵥ u)) atTop
      (𝓝 (genInv M u *ᵥ (P *ᵥ u))) := by
  have hcont : Continuous (fun A : Matrix ι ι ℝ => A *ᵥ (P *ᵥ u)) :=
    continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j : Continuous fun v : ι → ℝ => v j).comp
        (continuous_apply i : Continuous fun A : Matrix ι ι ℝ => A i)).mul continuous_const
  have hlim := hcont.continuousAt.tendsto.comp
    (tendsto_deflatedPowSum_of_isAperiodic_on_closedClass hMT hMu hu_sum hAp)
  rwa [genInv_sub_constCol_mulVec_of_colSum_eq_zero M P u hP] at hlim

/-- **Asymptotic observable linear response convergence** `ψ ⬝ᵥ (G(t) P u) → ψ ⬝ᵥ (G P u)`. -/
theorem tendsto_dotProduct_deflatedPowSum_mulVec_of_isAperiodic_on_closedClass
    {M P : Matrix ι ι ℝ} {u : ι → ℝ}
    (hMT : Mᵀ.IsUnichain) (hMu : M *ᵥ u = u) (hu_sum : ∑ i : ι, u i = 1)
    (hAp : ∀ x ∈ hMT.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (Mᵀ ^ k) x x)
    (hP : ∀ j : ι, ∑ i : ι, P i j = 0) (ψ : ι → ℝ) :
    Tendsto (fun t : ℕ => ψ ⬝ᵥ (deflatedPowSum M u t *ᵥ (P *ᵥ u))) atTop
      (𝓝 (ψ ⬝ᵥ (genInv M u *ᵥ (P *ᵥ u)))) :=
  tendsto_finsetSum Finset.univ fun i _ => (tendsto_const_nhds (x := ψ i)).mul
    ((tendsto_pi_nhds.mp (tendsto_deflatedPowSum_mulVec_of_isAperiodic_on_closedClass
      hMT hMu hu_sum hAp hP)) i)

/-- Under `ergCoeff M < 1`, `deflatedPowSum M u t → genInv M u - Matrix.of fun i _ => u i`. -/
theorem tendsto_deflatedPowSum_of_ergCoeff_lt_one [Nonempty ι] {M : Matrix ι ι ℝ} {u : ι → ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) (hτ : ergCoeff M < 1)
    (hMu : M *ᵥ u = u) (hu_sum : ∑ i : ι, u i = 1) :
    Tendsto (fun t : ℕ => deflatedPowSum M u t) atTop
      (𝓝 (genInv M u - Matrix.of fun i (_ : ι) => u i)) := by
  obtain ⟨-, -, ⟨hMT, hAp, -⟩⟩ := existsUnique_stationary_of_ergCoeff_lt_one hM hτ
  exact tendsto_deflatedPowSum_of_isAperiodic_on_closedClass hMT hMu hu_sum hAp

/-- Under `ergCoeff M < 1`, `deflatedPowSum M u t *ᵥ (P *ᵥ u) → genInv M u *ᵥ (P *ᵥ u)`. -/
theorem tendsto_deflatedPowSum_mulVec_of_ergCoeff_lt_one [Nonempty ι] {M P : Matrix ι ι ℝ}
    {u : ι → ℝ} (hM : M ∈ Matrix.colStochastic ℝ ι) (hτ : ergCoeff M < 1)
    (hMu : M *ᵥ u = u) (hu_sum : ∑ i : ι, u i = 1) (hP : ∀ j : ι, ∑ i : ι, P i j = 0) :
    Tendsto (fun t : ℕ => deflatedPowSum M u t *ᵥ (P *ᵥ u)) atTop
      (𝓝 (genInv M u *ᵥ (P *ᵥ u))) := by
  obtain ⟨-, -, ⟨hMT, hAp, -⟩⟩ := existsUnique_stationary_of_ergCoeff_lt_one hM hτ
  exact tendsto_deflatedPowSum_mulVec_of_isAperiodic_on_closedClass hMT hMu hu_sum hAp hP

/-- Under `ergCoeff M < 1`, observable linear response converges to
`ψ ⬝ᵥ (genInv M u *ᵥ (P *ᵥ u))`. -/
theorem tendsto_dotProduct_deflatedPowSum_mulVec_of_ergCoeff_lt_one [Nonempty ι]
    {M P : Matrix ι ι ℝ} {u : ι → ℝ} (hM : M ∈ Matrix.colStochastic ℝ ι) (hτ : ergCoeff M < 1)
    (hMu : M *ᵥ u = u) (hu_sum : ∑ i : ι, u i = 1) (hP : ∀ j : ι, ∑ i : ι, P i j = 0)
    (ψ : ι → ℝ) :
    Tendsto (fun t : ℕ => ψ ⬝ᵥ (deflatedPowSum M u t *ᵥ (P *ᵥ u))) atTop
      (𝓝 (ψ ⬝ᵥ (genInv M u *ᵥ (P *ᵥ u)))) := by
  obtain ⟨-, -, ⟨hMT, hAp, -⟩⟩ := existsUnique_stationary_of_ergCoeff_lt_one hM hτ
  exact tendsto_dotProduct_deflatedPowSum_mulVec_of_isAperiodic_on_closedClass
    hMT hMu hu_sum hAp hP ψ

end LinearResponse

/-! ### 2. Joint-satisfiability witnesses on `Fin 2` -/

section Witnesses

private lemma finTwo_ergCoeff_eq {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ (Fin 2)) :
    ergCoeff M = (1 / 2 : ℝ) * ∑ i : Fin 2, |M i 0 - M i 1| := by
  rw [ergCoeff_eq_ergOpCoeff_of_colSum_eq_one (Matrix.sum_col_of_mem_colStochastic hM),
    ergOpCoeff_def]
  congr 1
  refine le_antisymm (Finset.sup'_le _ _ fun ⟨j, k⟩ _ => ?_)
    (Finset.le_sup' (f := fun jk : Fin 2 × Fin 2 => ∑ i : Fin 2, |M i jk.1 - M i jk.2|)
      (Finset.mem_univ (0, 1)))
  fin_cases j <;> fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, sub_self, abs_zero, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · exact le_rfl
  · simp [abs_sub_comm]
  · simp only [Fin.mk_one, Fin.isValue, sub_self, abs_zero, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma finTwo_colStochastic {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hnn : ∀ i j : Fin 2, 0 ≤ M i j) (hc0 : M 0 0 + M 1 0 = 1) (hc1 : M 0 1 + M 1 1 = 1) :
    M ∈ Matrix.colStochastic ℝ (Fin 2) :=
  Matrix.mem_colStochastic_iff_sum.mpr ⟨hnn, fun j => by
    fin_cases j <;> simp [Fin.sum_univ_two, hc0, hc1]⟩

private lemma finTwo_isProbDist {u : Fin 2 → ℝ}
    (h0 : 0 ≤ u 0) (h1 : 0 ≤ u 1) (hsum : u 0 + u 1 = 1) : IsProbDist u :=
  isProbDist_iff.mpr ⟨fun i => by fin_cases i <;> [exact h0; exact h1], by
    simpa [Fin.sum_univ_two] using hsum⟩

private lemma finTwo_l1OpNorm {P : Matrix (Fin 2) (Fin 2) ℝ} :
    Matrix.l1OpNorm P = max (|P 0 0| + |P 1 0|) (|P 0 1| + |P 1 1|) := by
  rw [Matrix.l1OpNorm_eq_sup'_colSum]
  refine le_antisymm (Finset.sup'_le _ _ fun j _ => by fin_cases j <;> simp [Fin.sum_univ_two])
    (max_le (le_trans (by simp [Fin.sum_univ_two])
      (Finset.le_sup' (f := fun j : Fin 2 => ∑ i : Fin 2, |P i j|) (Finset.mem_univ 0)))
      (le_trans (by simp [Fin.sum_univ_two])
        (Finset.le_sup' (f := fun j : Fin 2 => ∑ i : Fin 2, |P i j|) (Finset.mem_univ 1))))

/-- **Joint-satisfiability witness on `Fin 2`**: the reversible primitive chain
`M = ![![3/4, 1/2], ![1/4, 1/2]]` with `u = ![2/3, 1/3]` and `P = ![![-1/8, 1/8], ![1/8, -1/8]]`
simultaneously satisfies detailed balance, Dobrushin mixing, and asymptotic linear response
`genInv M u *ᵥ (P *ᵥ u) = ![-1/18, 1/18]`. -/
theorem finTwoRevMixingWitness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 4 : ℝ), 1 / 2], ![1 / 4, 1 / 2]]
    let u : Fin 2 → ℝ := ![(2 / 3 : ℝ), 1 / 3]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 / 8 : ℝ), 1 / 8], ![1 / 8, -1 / 8]]
    M ∈ Matrix.colStochastic ℝ (Fin 2) ∧ M + P ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      IsProbDist u ∧ M *ᵥ u = u ∧ (∀ i, 0 < u i) ∧
      (∀ i j, u j * M i j = u i * M j i) ∧
      ergCoeff M = 1 / 4 ∧ Matrix.l1OpNorm P = 1 / 4 ∧ Matrix.l1OpNorm P < 1 - ergCoeff M ∧
      genInv M u *ᵥ (P *ᵥ u) = ![(-1 / 18 : ℝ), 1 / 18] ∧
      Tendsto (fun t : ℕ => deflatedPowSum M u t *ᵥ (P *ᵥ u)) atTop
        (𝓝 ![(-1 / 18 : ℝ), 1 / 18]) := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 4 : ℝ), 1 / 2], ![1 / 4, 1 / 2]]
  set u : Fin 2 → ℝ := ![(2 / 3 : ℝ), 1 / 3]
  set P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 / 8 : ℝ), 1 / 8], ![1 / 8, -1 / 8]]
  have hM_col : M ∈ Matrix.colStochastic ℝ (Fin 2) := finTwo_colStochastic
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [M]) (by norm_num [M]) (by norm_num [M])
  have hMP_col : M + P ∈ Matrix.colStochastic ℝ (Fin 2) := finTwo_colStochastic
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [M, P])
    (by norm_num [M, P]) (by norm_num [M, P])
  have hu_prob : IsProbDist u := finTwo_isProbDist (by norm_num [u]) (by norm_num [u])
    (by norm_num [u])
  have hMu : M *ᵥ u = u := by
    ext i; fin_cases i <;> norm_num [M, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have herg : ergCoeff M = 1 / 4 := by
    rw [finTwo_ergCoeff_eq hM_col]; norm_num [M, Fin.sum_univ_two]
  have hl1P : Matrix.l1OpNorm P = 1 / 4 := by rw [finTwo_l1OpNorm]; norm_num [P]
  have hgen : genInv M u *ᵥ (P *ᵥ u) = ![(-1 / 18 : ℝ), 1 / 18] := by
    have hMT : Mᵀ.IsUnichain :=
      (existsUnique_stationary_of_ergCoeff_lt_one hM_col (by linarith [herg])).2.2.choose
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_add_constCol hMT hMu hu_prob.sum_eq_one).1
    have hsol : (1 - M + Matrix.of fun i (_ : Fin 2) => u i) *ᵥ ![(-1 / 18 : ℝ), 1 / 18] =
        P *ᵥ u := by
      ext i; fin_cases i <;> norm_num [M, u, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hmul := congrArg (genInv M u *ᵥ ·) hsol
    rw [genInv_def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul
    exact hmul.symm
  have hlim : Tendsto (fun t : ℕ => deflatedPowSum M u t *ᵥ (P *ᵥ u)) atTop
      (𝓝 ![(-1 / 18 : ℝ), 1 / 18]) := by
    rw [← hgen]
    exact tendsto_deflatedPowSum_mulVec_of_ergCoeff_lt_one hM_col (by linarith [herg])
      hMu hu_prob.sum_eq_one (sum_col_eq_zero_of_mem_colStochastic_add hM_col hMP_col)
  exact ⟨hM_col, hMP_col, hu_prob, hMu, fun i => by fin_cases i <;> norm_num [u],
    fun i j => by fin_cases i <;> fin_cases j <;> norm_num [M, u], herg, hl1P, by linarith,
    hgen, hlim⟩

/-- Witness showing a primitive two-state Markov matrix with strictly positive unique stationary
distribution `![1/3, 2/3]` can still satisfy `M 1 0 = 1`. -/
theorem finTwoColOneWitness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1 / 2], ![1, 1 / 2]]
    let u : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]
    M ∈ Matrix.colStochastic ℝ (Fin 2) ∧ M.IsPrimitive ∧
      (∃! v : Fin 2 → ℝ, IsProbDist v ∧ M *ᵥ v = v) ∧
      IsProbDist u ∧ M *ᵥ u = u ∧ (∀ i, 0 < u i) ∧ M 1 0 = 1 := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1 / 2], ![1, 1 / 2]]
  set u : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]
  have hM_col : M ∈ Matrix.colStochastic ℝ (Fin 2) := finTwo_colStochastic
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [M]) (by norm_num [M]) (by norm_num [M])
  have hu_prob : IsProbDist u := finTwo_isProbDist (by norm_num [u]) (by norm_num [u])
    (by norm_num [u])
  have hMu : M *ᵥ u = u := by
    ext i; fin_cases i <;> norm_num [M, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have huniq : ∃! v : Fin 2 → ℝ, IsProbDist v ∧ M *ᵥ v = v := by
    refine ⟨u, ⟨hu_prob, hMu⟩, fun v ⟨hv_prob, hv_fix⟩ => ?_⟩
    have hv0 : v 0 = (1 / 2 : ℝ) * v 1 := by
      simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hv_fix 0).symm
    have hsum := hv_prob.sum_eq_one; rw [Fin.sum_univ_two] at hsum
    ext i; fin_cases i <;> simp [u] <;> linarith
  exact ⟨hM_col, ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [M], 2, by norm_num,
    fun i j => by fin_cases i <;> fin_cases j <;> norm_num [pow_two, Matrix.mul_apply,
      Fin.sum_univ_two, M]⟩, huniq, hu_prob, hMu,
    fun i => by fin_cases i <;> norm_num [u], by simp [M]⟩

/-- Witness on a symmetric two-state chain where a non-unit eigenvalue `1/4` achieves equality
`‖(1 / 4 : ℂ)‖ = ergCoeff M`. -/
theorem finTwoErgCoeffEqNormWitness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 4 : ℝ), 1 / 2], ![1 / 4, 1 / 2]]
    M ∈ Matrix.colStochastic ℝ (Fin 2) ∧ (1 / 4 : ℂ) ∈ spectrum ℂ (M.map Complex.ofReal) ∧
      (1 / 4 : ℂ) ≠ 1 ∧ ‖(1 / 4 : ℂ)‖ = ergCoeff M := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 4 : ℝ), 1 / 2], ![1 / 4, 1 / 2]]
  have hspec : (1 / 4 : ℂ) ∈ spectrum ℂ (M.map Complex.ofReal) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def]
    have hmat : ((M.map Complex.ofReal).charmatrix.map (Polynomial.evalRingHom (1 / 4 : ℂ))) =
        Matrix.scalar (Fin 2) (1 / 4 : ℂ) - M.map Complex.ofReal := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
      hmat, Matrix.det_fin_two]
    norm_num [M, Matrix.scalar_apply]
  exact ⟨finTwoRevMixingWitness.1, hspec, by norm_num, by
    rw [finTwoRevMixingWitness.2.2.2.2.2.2.1]; norm_num⟩

/-- **Concrete `Fin 2` witness for general-time quadratic remainder and asymptotic observable
linear response**: instantiates `l1VecNorm_pow_sub_sum_le` (for all `t : ℕ`, including `t = 0`)
and `hasDerivAt_dotProduct_perturbedStationary_at_zero` on the reversible primitive chain from
`finTwoRevMixingWitness` with observable `ψ = ![1, 0]`. -/
theorem finTwoObservableLinearResponseWitness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 4 : ℝ), 1 / 2], ![1 / 4, 1 / 2]]
    let u : Fin 2 → ℝ := ![(2 / 3 : ℝ), 1 / 3]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 / 8 : ℝ), 1 / 8], ![1 / 8, -1 / 8]]
    let ψ : Fin 2 → ℝ := ![(1 : ℝ), 0]
    (∀ t : ℕ,
      Matrix.l1VecNorm (((M + P) ^ t) *ᵥ u - u -
          ∑ k ∈ Finset.Ico 1 (t + 1), (M ^ (t - k)) *ᵥ (P *ᵥ (M ^ (k - 1) *ᵥ u))) ≤
        ((t * (t - 1) : ℕ) : ℝ) / 2 * (1 / 4 : ℝ) ^ 2) ∧
      HasDerivAt (fun ε : ℝ => ψ ⬝ᵥ perturbedStationary M P u ε) (-1 / 18) 0 := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 4 : ℝ), 1 / 2], ![1 / 4, 1 / 2]]
  set u : Fin 2 → ℝ := ![(2 / 3 : ℝ), 1 / 3]
  set P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 / 8 : ℝ), 1 / 8], ![1 / 8, -1 / 8]]
  set ψ : Fin 2 → ℝ := ![(1 : ℝ), 0]
  obtain ⟨hM_col, hMP_col, hu_prob, hMu, -, -, herg, hl1P, -, hgen, -⟩ :=
    finTwoRevMixingWitness
  have hMT : Mᵀ.IsUnichain :=
    (existsUnique_stationary_of_ergCoeff_lt_one hM_col (by linarith [herg])).2.2.choose
  have hbound : ∀ t : ℕ,
      Matrix.l1VecNorm (((M + P) ^ t) *ᵥ u - u -
          ∑ k ∈ Finset.Ico 1 (t + 1), (M ^ (t - k)) *ᵥ (P *ᵥ (M ^ (k - 1) *ᵥ u))) ≤
        ((t * (t - 1) : ℕ) : ℝ) / 2 * (1 / 4 : ℝ) ^ 2 := fun t =>
    (l1VecNorm_pow_sub_sum_le hM_col hMP_col hu_prob hMu t).trans_eq (by rw [hl1P])
  have hderiv : HasDerivAt (fun ε : ℝ => ψ ⬝ᵥ perturbedStationary M P u ε) (-1 / 18) 0 := by
    have hd := hasDerivAt_dotProduct_perturbedStationary_at_zero hMT
      (Matrix.sum_col_of_mem_colStochastic hM_col) hMu hu_prob.sum_eq_one
      (sum_col_eq_zero_of_mem_colStochastic_add hM_col hMP_col) ψ
    have hval : ψ ⬝ᵥ (genInv M u *ᵥ (P *ᵥ u)) = -1 / 18 := by
      rw [hgen]; simp [ψ, dotProduct, Fin.sum_univ_two]
    rwa [hval] at hd
  exact ⟨hbound, hderiv⟩

end Witnesses

end Papers.arxiv_2507_14040
