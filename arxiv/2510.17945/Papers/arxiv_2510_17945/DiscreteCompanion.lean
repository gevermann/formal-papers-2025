module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Andric, "An Exact Quantile-Energy
   Equality for Terminal Halfspaces in Linear-Gaussian Control with a Discrete-Time Companion,
   KL/Schrodinger Links, and High-Precision Validation", arXiv:2510.17945 (v1),
   https://arxiv.org/abs/2510.17945v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17945.ContinuousControl
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Discrete-Time Quantile-Energy Companion and Stochastic Recursion

This module formalizes Section 4 (discrete-time companion and Theorem 2) and Appendix B (discrete
Cauchy-Schwarz derivation and extraneous-$M^{-1}$ erratum counterexample) of `arXiv:2510.17945v1`
under standard Lean axioms:
1. Discrete Gramians (`discreteTerminalCovariance`, `discreteControllabilityGramian`,
   `discretePseudoControllabilityGramian`), quadratic energy (`discreteControlEnergy`), terminal
   law and halfspace probability (`discreteTerminalStateLaw`, `discreteTerminalHalfspaceProb`),
   and matched-filter controls (`discreteMatchedFilterControl`,
   `discretePseudoMatchedFilterControl`).
2. Explicit discrete-time stochastic recursion $X_{k+1} = A_d X_k + B_d U_k + \xi_k$
   (`discreteStateRecursion`), closed-form unrolling (`discreteStateRecursion_eq`), and exact
   pushforward Gaussian law (`map_discreteStateRecursion_eq_discreteTerminalStateLaw`).
3. Appendix B discrete Cauchy-Schwarz inequality, Section 4 discrete quantile-energy equality
   (`isLeast_discreteControlEnergy_terminalHalfspace`,
   `sInf_discreteControlEnergy_terminalHalfspace_eq`) and singular-$M$ Remark 1 counterpart
   (`isLeast_discreteControlEnergy_terminalHalfspace_singular`,
   `sInf_discreteControlEnergy_terminalHalfspace_singular_eq`), together with the Appendix B
   directional-shift identity (`discreteDirectionalMeanShift_eq_sum_inner_M`) and erratum
   counterexample (`appendixB_discreteShift_formula_ne_true_shift`).

## Main declarations

* `Papers.arxiv_2510_17945.discreteTerminalCovariance`,
  `Papers.arxiv_2510_17945.discreteControllabilityGramian`,
  `Papers.arxiv_2510_17945.discretePseudoControllabilityGramian`,
  `Papers.arxiv_2510_17945.discreteControlEnergy`,
  `Papers.arxiv_2510_17945.discreteTerminalStateLaw`,
  `Papers.arxiv_2510_17945.discreteTerminalHalfspaceProb`,
  `Papers.arxiv_2510_17945.discreteMatchedFilterControl`,
  `Papers.arxiv_2510_17945.discretePseudoMatchedFilterControl`
* `Papers.arxiv_2510_17945.discreteStateRecursion`,
  `Papers.arxiv_2510_17945.discreteStateRecursion_eq`,
  `Papers.arxiv_2510_17945.map_discreteStateRecursion_eq_discreteTerminalStateLaw`
* `Papers.arxiv_2510_17945.isLeast_discreteControlEnergy_terminalHalfspace`,
  `Papers.arxiv_2510_17945.sInf_discreteControlEnergy_terminalHalfspace_eq`,
  `Papers.arxiv_2510_17945.isLeast_discreteControlEnergy_terminalHalfspace_singular`,
  `Papers.arxiv_2510_17945.sInf_discreteControlEnergy_terminalHalfspace_singular_eq`
* `Papers.arxiv_2510_17945.discreteDirectionalMeanShift_eq_sum_inner_M`,
  `Papers.arxiv_2510_17945.appendixB_discreteShift_formula_ne_true_shift`

## Source correspondence

* Section 4 (`\eqref{eq:Vd}`, `\eqref{eq:Wd}`): `discreteStateRecursion`,
  `discreteStateRecursion_eq`, `map_discreteStateRecursion_eq_discreteTerminalStateLaw`,
  `discreteTerminalCovariance`, `discreteControllabilityGramian`,
  `discretePseudoControllabilityGramian`, `discreteControlEnergy`, `discreteTerminalHalfspaceProb`,
  `discreteMatchedFilterControl`, `isLeast_discreteControlEnergy_terminalHalfspace`,
  `isLeast_discreteControlEnergy_terminalHalfspace_singular`.
* Appendix B (Discrete Cauchy-Schwarz derivation):
  `sq_discreteDirectionalMeanShift_le_discretePseudoControllabilityGramian`,
  `discreteDirectionalMeanShift_eq_sum_inner_M`,
  `appendixB_discreteShift_formula_ne_true_shift`.

## Formalization Notes

* In Appendix B (`arXiv:2510.17945v1`, `main.tex:253`), the directional mean shift is written as
  $\delta = \sum_k U_k^\top M^{-1} B_d^\top (A_d^{N-1-k})^\top w$ with an extraneous $M^{-1}$
  factor; the true identity is
  $\delta = \sum_k \langle U_k, M (M^{-1} B_d^\top (A_d^{N-1-k})^\top w) \rangle$
  (`discreteDirectionalMeanShift_eq_sum_inner_M`). The discrepancy is witnessed by
  `appendixB_discreteShift_formula_ne_true_shift`. See `README.md#formalization-notes`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real Matrix TauCeti.Real
open scoped Topology NNReal ENNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2510_17945

/-! ## Section 1: Discrete-Time Gramians, Terminal Law, and Stochastic Recursion -/

section DiscreteCompanion
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [Fintype m] [DecidableEq m] in
/-- The discrete-time terminal noise covariance matrix
  $V_N = \sum_{k=0}^{N-1} A_d^{N-1-k} \Sigma_d (A_d^{N-1-k})^\top$. -/
def discreteTerminalCovariance (Ad Sd : Matrix n n ℝ) (N : ℕ) : Matrix n n ℝ :=
  ∑ k ∈ Finset.range N, Ad ^ (N - 1 - k) * Sd * (Ad ^ (N - 1 - k))ᵀ

omit [Fintype m] [DecidableEq m] in
/-- Unfolding lemma for `discreteTerminalCovariance`. -/
theorem discreteTerminalCovariance_def (Ad Sd : Matrix n n ℝ) (N : ℕ) :
    discreteTerminalCovariance Ad Sd N =
      ∑ k ∈ Finset.range N, Ad ^ (N - 1 - k) * Sd * (Ad ^ (N - 1 - k))ᵀ := by rfl

/-- The discrete-time $M$-weighted controllability Gramian
  $W_N^M = \sum_{k=0}^{N-1} A_d^{N-1-k} B_d M^{-1} B_d^\top (A_d^{N-1-k})^\top$. -/
def discreteControllabilityGramian (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (M : Matrix m m ℝ) (N : ℕ) : Matrix n n ℝ :=
  ∑ k ∈ Finset.range N, Ad ^ (N - 1 - k) * Bd * M⁻¹ * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ

/-- Unfolding lemma for `discreteControllabilityGramian`. -/
theorem discreteControllabilityGramian_def (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (M : Matrix m m ℝ) (N : ℕ) :
    discreteControllabilityGramian Ad Bd M N =
      ∑ k ∈ Finset.range N, Ad ^ (N - 1 - k) * Bd * M⁻¹ * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ := by rfl

/-- The discrete-time Moore-Penrose $M^+$-weighted controllability Gramian
  $W_N^{M^+} = \sum_{k=0}^{N-1} A_d^{N-1-k} B_d M^+ B_d^\top (A_d^{N-1-k})^\top$. -/
def discretePseudoControllabilityGramian (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (M : Matrix m m ℝ) (N : ℕ) : Matrix n n ℝ :=
  ∑ k ∈ Finset.range N,
    Ad ^ (N - 1 - k) * Bd * moorePenrosePseudoInv M * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ

/-- Unfolding lemma for `discretePseudoControllabilityGramian`. -/
theorem discretePseudoControllabilityGramian_def (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (M : Matrix m m ℝ) (N : ℕ) :
    discretePseudoControllabilityGramian Ad Bd M N =
      ∑ k ∈ Finset.range N,
        Ad ^ (N - 1 - k) * Bd * moorePenrosePseudoInv M * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ := by rfl

/-- When $M$ is nonsingular, $W_N^{M^+} = W_N^M$. -/
theorem discretePseudoControllabilityGramian_eq_discreteControllabilityGramian
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) {M : Matrix m m ℝ} (hM : IsUnit M.det) (N : ℕ) :
    discretePseudoControllabilityGramian Ad Bd M N = discreteControllabilityGramian Ad Bd M N := by
  rw [discretePseudoControllabilityGramian_def, discreteControllabilityGramian_def,
    moorePenrosePseudoInv_eq_inv hM]

omit [Fintype n] [DecidableEq n] in
/-- The discrete-time quadratic control energy
  $E_d(U) = \frac{1}{2} \sum_{k=0}^{N-1} \langle U_k, M U_k \rangle$. -/
def discreteControlEnergy (M : Matrix m m ℝ) (N : ℕ) (U : ℕ → EuclideanSpace ℝ m) : ℝ :=
  (1 / 2) * ∑ k ∈ Finset.range N, ⟪U k, M.toEuclideanLin (U k)⟫

omit [Fintype n] [DecidableEq n] in
/-- Unfolding lemma for `discreteControlEnergy`. -/
theorem discreteControlEnergy_def (M : Matrix m m ℝ) (N : ℕ) (U : ℕ → EuclideanSpace ℝ m) :
    discreteControlEnergy M N U =
      (1 / 2) * ∑ k ∈ Finset.range N, ⟪U k, M.toEuclideanLin (U k)⟫ := by rfl

omit [Fintype n] [DecidableEq n] in
/-- At zero control $U \equiv 0$, the discrete control energy vanishes. -/
@[simp, grind =] theorem discreteControlEnergy_zero (M : Matrix m m ℝ) (N : ℕ) :
    discreteControlEnergy M N 0 = 0 := by simp [discreteControlEnergy_def]

/-- The discrete-time control-induced terminal mean shift
  $\sum_{k=0}^{N-1} A_d^{N-1-k} B_d U_k \in \mathbb{R}^n$. -/
def discreteTerminalMeanShift (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (N : ℕ)
    (U : ℕ → EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  ∑ k ∈ Finset.range N, (Ad ^ (N - 1 - k) * Bd).toEuclideanLin (U k)

/-- Unfolding lemma for `discreteTerminalMeanShift`. -/
theorem discreteTerminalMeanShift_def (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (N : ℕ)
    (U : ℕ → EuclideanSpace ℝ m) :
    discreteTerminalMeanShift Ad Bd N U =
      ∑ k ∈ Finset.range N, (Ad ^ (N - 1 - k) * Bd).toEuclideanLin (U k) := by rfl

/-- At zero control $U \equiv 0$, the discrete terminal mean shift vanishes. -/
@[simp, grind =] theorem discreteTerminalMeanShift_zero
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (N : ℕ) :
    discreteTerminalMeanShift Ad Bd N 0 = 0 := by simp [discreteTerminalMeanShift_def]

/-- The discrete-time scalar directional mean shift
  $\delta_d(U) = \langle w, \sum_{k=0}^{N-1} A_d^{N-1-k} B_d U_k \rangle$. -/
def discreteDirectionalMeanShift (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (N : ℕ)
    (w : EuclideanSpace ℝ n) (U : ℕ → EuclideanSpace ℝ m) : ℝ :=
  ⟪w, discreteTerminalMeanShift Ad Bd N U⟫

/-- Unfolding lemma for `discreteDirectionalMeanShift`. -/
theorem discreteDirectionalMeanShift_def (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (N : ℕ)
    (w : EuclideanSpace ℝ n) (U : ℕ → EuclideanSpace ℝ m) :
    discreteDirectionalMeanShift Ad Bd N w U = ⟪w, discreteTerminalMeanShift Ad Bd N U⟫ := by rfl

/-- At zero control $U \equiv 0$, the discrete directional mean shift vanishes. -/
@[simp, grind =] theorem discreteDirectionalMeanShift_zero
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (N : ℕ) (w : EuclideanSpace ℝ n) :
    discreteDirectionalMeanShift Ad Bd N w 0 = 0 := by simp [discreteDirectionalMeanShift_def]

/-- The discrete-time terminal state Gaussian law
  $\mathcal{N}(A_d^N x_0 + \sum_{k=0}^{N-1} A_d^{N-1-k} B_d U_k, V_N)$. -/
def discreteTerminalStateLaw (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (Sd : Matrix n n ℝ)
    (x₀ : EuclideanSpace ℝ n) (N : ℕ) (U : ℕ → EuclideanSpace ℝ m) :
    Measure (EuclideanSpace ℝ n) :=
  ProbabilityTheory.multivariateGaussian
    ((Ad ^ N).toEuclideanLin x₀ + discreteTerminalMeanShift Ad Bd N U)
    (discreteTerminalCovariance Ad Sd N)

/-- Unfolding lemma for `discreteTerminalStateLaw`. -/
theorem discreteTerminalStateLaw_def (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (Sd : Matrix n n ℝ)
    (x₀ : EuclideanSpace ℝ n) (N : ℕ) (U : ℕ → EuclideanSpace ℝ m) :
    discreteTerminalStateLaw Ad Bd Sd x₀ N U =
      ProbabilityTheory.multivariateGaussian
        ((Ad ^ N).toEuclideanLin x₀ + discreteTerminalMeanShift Ad Bd N U)
        (discreteTerminalCovariance Ad Sd N) := by rfl

/-- The discrete-time terminal halfspace probability
  $\mathbb{P}_U(\langle w, X_N \rangle \ge a)$. -/
def discreteTerminalHalfspaceProb (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (Sd : Matrix n n ℝ)
    (x₀ : EuclideanSpace ℝ n) (N : ℕ) (w : EuclideanSpace ℝ n) (a : ℝ)
    (U : ℕ → EuclideanSpace ℝ m) : ℝ :=
  (discreteTerminalStateLaw Ad Bd Sd x₀ N U).real (terminalHalfspace w a)

/-- Unfolding lemma for `discreteTerminalHalfspaceProb`. -/
theorem discreteTerminalHalfspaceProb_def (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (Sd : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n) (N : ℕ) (w : EuclideanSpace ℝ n) (a : ℝ)
    (U : ℕ → EuclideanSpace ℝ m) :
    discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a U =
      (discreteTerminalStateLaw Ad Bd Sd x₀ N U).real (terminalHalfspace w a) := by rfl

/-- The discrete-time matched-filter control sequence
  $U_k^* = \beta M^{-1} B_d^\top (A_d^{N-1-k})^\top w$. -/
def discreteMatchedFilterControl (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (M : Matrix m m ℝ)
    (VN : Matrix n n ℝ) (N : ℕ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ) (k : ℕ) :
    EuclideanSpace ℝ m :=
  matchedFilterBeta VN (discreteControllabilityGramian Ad Bd M N) w p₀ p₁ •
    (M⁻¹ * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ).toEuclideanLin w

/-- Unfolding lemma for `discreteMatchedFilterControl`. -/
theorem discreteMatchedFilterControl_def (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (M : Matrix m m ℝ) (VN : Matrix n n ℝ) (N : ℕ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ) (k : ℕ) :
    discreteMatchedFilterControl Ad Bd M VN N w p₀ p₁ k =
      matchedFilterBeta VN (discreteControllabilityGramian Ad Bd M N) w p₀ p₁ •
        (M⁻¹ * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ).toEuclideanLin w := by rfl

/-- The discrete-time Moore-Penrose matched-filter control sequence
  $U_k^+ = \beta M^+ B_d^\top (A_d^{N-1-k})^\top w$. -/
def discretePseudoMatchedFilterControl (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (M : Matrix m m ℝ)
    (VN : Matrix n n ℝ) (N : ℕ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ) (k : ℕ) : EuclideanSpace ℝ m :=
  matchedFilterBeta VN (discretePseudoControllabilityGramian Ad Bd M N) w p₀ p₁ •
    (moorePenrosePseudoInv M * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ).toEuclideanLin w

/-- Unfolding lemma for `discretePseudoMatchedFilterControl`. -/
theorem discretePseudoMatchedFilterControl_def (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (M : Matrix m m ℝ) (VN : Matrix n n ℝ) (N : ℕ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ) (k : ℕ) :
    discretePseudoMatchedFilterControl Ad Bd M VN N w p₀ p₁ k =
      matchedFilterBeta VN (discretePseudoControllabilityGramian Ad Bd M N) w p₀ p₁ •
        (moorePenrosePseudoInv M * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ).toEuclideanLin w := by rfl

/-- When $M$ is nonsingular, `discretePseudoMatchedFilterControl` coincides with
  `discreteMatchedFilterControl`. -/
theorem discretePseudoMatchedFilterControl_eq_discreteMatchedFilterControl
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) {M : Matrix m m ℝ} (hM : IsUnit M.det)
    (VN : Matrix n n ℝ) (N : ℕ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ) :
    discretePseudoMatchedFilterControl Ad Bd M VN N w p₀ p₁ =
      discreteMatchedFilterControl Ad Bd M VN N w p₀ p₁ := by
  ext k i
  rw [discretePseudoMatchedFilterControl_def, discreteMatchedFilterControl_def,
    discretePseudoControllabilityGramian_eq_discreteControllabilityGramian Ad Bd hM N,
    moorePenrosePseudoInv_eq_inv hM]

/-! ### Symmetry, Positive-Definiteness, and Quantile Shift of Discrete Gramians -/

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
private theorem isSymm_finset_sum {ι : Type*} (s : Finset ι) (F : ι → Matrix n n ℝ)
    (hF : ∀ k ∈ s, (F k).IsSymm) : (∑ k ∈ s, F k).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.isSymm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
private theorem posSemidef_finset_sum {ι : Type*} (s : Finset ι) (F : ι → Matrix n n ℝ)
    (hF : ∀ k ∈ s, (F k).PosSemidef) : (∑ k ∈ s, F k).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))

omit [Fintype m] [DecidableEq m] in
private theorem inner_toEuclideanLin_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    ⟪x, (∑ k ∈ s, F k).toEuclideanLin y⟫ = ∑ k ∈ s, ⟪x, (F k).toEuclideanLin y⟫ := by
  rw [map_sum, LinearMap.sum_apply, inner_sum]

omit [Fintype m] [DecidableEq m] in
/-- If $\Sigma_d$ is symmetric, then $V_N$ is symmetric. -/
theorem isSymm_discreteTerminalCovariance (Ad : Matrix n n ℝ) {Sd : Matrix n n ℝ}
    (hS : Sd.IsSymm) (N : ℕ) : (discreteTerminalCovariance Ad Sd N).IsSymm := by
  rw [discreteTerminalCovariance_def]
  refine isSymm_finset_sum _ _ fun k _ ↦ ?_
  change (Ad ^ (N - 1 - k) * Sd * (Ad ^ (N - 1 - k))ᵀ)ᵀ =
    Ad ^ (N - 1 - k) * Sd * (Ad ^ (N - 1 - k))ᵀ
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq, Matrix.mul_assoc]

omit [Fintype m] [DecidableEq m] in
/-- If $\Sigma_d$ is positive-semidefinite, then $V_N$ is positive-semidefinite. -/
theorem posSemidef_discreteTerminalCovariance (Ad : Matrix n n ℝ) {Sd : Matrix n n ℝ}
    (hS : Sd.PosSemidef) (N : ℕ) : (discreteTerminalCovariance Ad Sd N).PosSemidef := by
  rw [discreteTerminalCovariance_def]
  refine posSemidef_finset_sum _ _ fun k _ ↦ ?_
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same (Ad ^ (N - 1 - k))

omit [Fintype m] [DecidableEq m] in
/-- If $\Sigma_d \succ 0$ and $N > 0$, then $V_N$ is positive-definite. -/
theorem posDef_discreteTerminalCovariance (Ad : Matrix n n ℝ) {Sd : Matrix n n ℝ}
    (hS : Sd.PosDef) {N : ℕ} (hN : 0 < N) : (discreteTerminalCovariance Ad Sd N).PosDef := by
  have hpsd := posSemidef_discreteTerminalCovariance Ad hS.posSemidef N
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  let F : ℕ → Matrix n n ℝ := fun k ↦ Ad ^ (N - 1 - k) * Sd * (Ad ^ (N - 1 - k))ᵀ
  have hF_psd (k : ℕ) : (F k).PosSemidef := by
    simpa [F, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.posSemidef.mul_mul_conjTranspose_same (Ad ^ (N - 1 - k))
  have hmem : N - 1 ∈ Finset.range N := Finset.mem_range.mpr (Nat.sub_lt hN Nat.one_pos)
  have hsplit : discreteTerminalCovariance Ad Sd N =
      F (N - 1) + ∑ k ∈ (Finset.range N).erase (N - 1), F k := by
    rw [discreteTerminalCovariance_def, Finset.add_sum_erase _ _ hmem]
  have hrest_psd := posSemidef_finset_sum ((Finset.range N).erase (N - 1)) F fun k _ ↦ hF_psd k
  have hFN1 : F (N - 1) = Sd := by
    dsimp only [F]
    rw [Nat.sub_self, pow_zero, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  rw [hsplit, hFN1, Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_pos_of_nonneg (hS.dotProduct_mulVec_pos hx)
    (hrest_psd.dotProduct_mulVec_nonneg x)

/-- If $M$ is symmetric, then $W_N^M$ is symmetric. -/
theorem isSymm_discreteControllabilityGramian (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    {M : Matrix m m ℝ} (hM : M.IsSymm) (N : ℕ) :
    (discreteControllabilityGramian Ad Bd M N).IsSymm := by
  rw [discreteControllabilityGramian_def]
  refine isSymm_finset_sum _ _ fun k _ ↦ ?_
  change (Ad ^ (N - 1 - k) * Bd * M⁻¹ * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ)ᵀ =
    Ad ^ (N - 1 - k) * Bd * M⁻¹ * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hM.eq]
  simp only [Matrix.mul_assoc]

/-- If $M$ is positive-semidefinite, then $W_N^M$ is positive-semidefinite. -/
theorem posSemidef_discreteControllabilityGramian (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    {M : Matrix m m ℝ} (hM : M.PosSemidef) (N : ℕ) :
    (discreteControllabilityGramian Ad Bd M N).PosSemidef := by
  rw [discreteControllabilityGramian_def]
  refine posSemidef_finset_sum _ _ fun k _ ↦ ?_
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    hM.inv.mul_mul_conjTranspose_same (Ad ^ (N - 1 - k) * Bd)

/-- If $M$ is symmetric, then $W_N^{M^+}$ is symmetric. -/
theorem isSymm_discretePseudoControllabilityGramian (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    {M : Matrix m m ℝ} (hM : M.IsSymm) (N : ℕ) :
    (discretePseudoControllabilityGramian Ad Bd M N).IsSymm := by
  rw [discretePseudoControllabilityGramian_def]
  refine isSymm_finset_sum _ _ fun k _ ↦ ?_
  have hMp := isSymm_moorePenrosePseudoInv hM
  change (Ad ^ (N - 1 - k) * Bd * moorePenrosePseudoInv M * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ)ᵀ =
    Ad ^ (N - 1 - k) * Bd * moorePenrosePseudoInv M * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hMp.eq, Matrix.mul_assoc]

/-- If $M$ is positive-semidefinite, then $W_N^{M^+}$ is positive-semidefinite. -/
theorem posSemidef_discretePseudoControllabilityGramian (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    {M : Matrix m m ℝ} (hM : M.PosSemidef) (N : ℕ) :
    (discretePseudoControllabilityGramian Ad Bd M N).PosSemidef := by
  rw [discretePseudoControllabilityGramian_def]
  refine posSemidef_finset_sum _ _ fun k _ ↦ ?_
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    (posSemidef_moorePenrosePseudoInv hM).mul_mul_conjTranspose_same (Ad ^ (N - 1 - k) * Bd)

/-- Closed-form expression for the discrete-time terminal halfspace probability in terms of
  $1 - \Phi(\cdot)$. -/
theorem discreteTerminalHalfspaceProb_eq_one_sub_stdNormalCdf
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (Sd : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n)
    (N : ℕ) (w : EuclideanSpace ℝ n) (a : ℝ) (U : ℕ → EuclideanSpace ℝ m)
    (hV : (discreteTerminalCovariance Ad Sd N).PosSemidef)
    (hwV : 0 < ⟪w, (discreteTerminalCovariance Ad Sd N).toEuclideanLin w⟫) :
    discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a U = 1 - stdNormalCdf
        ((a - (⟪w, (Ad ^ N).toEuclideanLin x₀⟫ + discreteDirectionalMeanShift Ad Bd N w U)) /
          √⟪w, (discreteTerminalCovariance Ad Sd N).toEuclideanLin w⟫) := by
  let m_U := (Ad ^ N).toEuclideanLin x₀ + discreteTerminalMeanShift Ad Bd N U
  let VN := discreteTerminalCovariance Ad Sd N
  let v : ℝ≥0 := (⟪w, VN.toEuclideanLin w⟫).toNNReal
  have hv : v ≠ 0 := by simp only [v, ne_eq, Real.toNNReal_eq_zero, not_le]; exact hwV
  have hv_coe : (v : ℝ) = ⟪w, VN.toEuclideanLin w⟫ := Real.coe_toNNReal _ hwV.le
  have hpre : terminalHalfspace w a = (fun x : EuclideanSpace ℝ n ↦ ⟪w, x⟫) ⁻¹' Ici a := by
    rw [terminalHalfspace_def]; rfl
  have hmap : ((multivariateGaussian m_U VN).map (fun x ↦ ⟪w, x⟫)).real (Ici a) =
      discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a U := by
    rw [discreteTerminalHalfspaceProb_def, discreteTerminalStateLaw_def, hpre,
      MeasureTheory.map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rw [← hmap, TauCeti.Probability.map_inner_multivariateGaussian m_U w hV]
  have : NullSingletonClass (gaussianReal ⟪w, m_U⟫ v) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (μ := ⟪w, m_U⟫) hv
  rw [measureReal_congr Ioi_ae_eq_Ici.symm, Measure.measureReal_Ioi_eq_one_sub_cdf,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ hv, hv_coe, ← stdNormalCdf_def]
  simp [m_U, VN, inner_add_right, discreteDirectionalMeanShift_def]

/-- Closed-form expression for the discrete-time terminal halfspace probability in terms of
  $\Phi(\cdot)$. -/
theorem discreteTerminalHalfspaceProb_eq_stdNormalCdf
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (Sd : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n)
    (N : ℕ) (w : EuclideanSpace ℝ n) (a : ℝ) (U : ℕ → EuclideanSpace ℝ m)
    (hV : (discreteTerminalCovariance Ad Sd N).PosSemidef)
    (hwV : 0 < ⟪w, (discreteTerminalCovariance Ad Sd N).toEuclideanLin w⟫) :
    discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a U = stdNormalCdf
        ((⟪w, (Ad ^ N).toEuclideanLin x₀⟫ + discreteDirectionalMeanShift Ad Bd N w U - a) /
          √⟪w, (discreteTerminalCovariance Ad Sd N).toEuclideanLin w⟫) := by
  rw [discreteTerminalHalfspaceProb_eq_one_sub_stdNormalCdf Ad Bd Sd x₀ N w a U hV hwV,
    ← stdNormalCdf_neg]
  congr 1; ring

/-- When $w^\top V_N w > 0$, the discrete-time terminal halfspace probability lies in $(0, 1)$. -/
theorem discreteTerminalHalfspaceProb_mem_Ioo
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (Sd : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n)
    (N : ℕ) (w : EuclideanSpace ℝ n) (a : ℝ) (U : ℕ → EuclideanSpace ℝ m)
    (hV : (discreteTerminalCovariance Ad Sd N).PosSemidef)
    (hwV : 0 < ⟪w, (discreteTerminalCovariance Ad Sd N).toEuclideanLin w⟫) :
    discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a U ∈ Ioo 0 1 := by
  rw [discreteTerminalHalfspaceProb_eq_stdNormalCdf Ad Bd Sd x₀ N w a U hV hwV]
  exact stdNormalCdf_mem_Ioo _

/-- The standard normal quantile of the discrete-time terminal halfspace probability. -/
theorem stdNormalQuantile_discreteTerminalHalfspaceProb
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (Sd : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n)
    (N : ℕ) (w : EuclideanSpace ℝ n) (a : ℝ) (U : ℕ → EuclideanSpace ℝ m)
    (hV : (discreteTerminalCovariance Ad Sd N).PosSemidef)
    (hwV : 0 < ⟪w, (discreteTerminalCovariance Ad Sd N).toEuclideanLin w⟫) :
    stdNormalQuantile (discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a U) =
      (⟪w, (Ad ^ N).toEuclideanLin x₀⟫ + discreteDirectionalMeanShift Ad Bd N w U - a) /
        √⟪w, (discreteTerminalCovariance Ad Sd N).toEuclideanLin w⟫ := by
  rw [discreteTerminalHalfspaceProb_eq_stdNormalCdf Ad Bd Sd x₀ N w a U hV hwV,
    stdNormalQuantile_stdNormalCdf]

/-- Equivalence between achieving target probability $p_1 \in (0, 1)$ in discrete time and
  producing directional mean shift
  $\delta_d(U) = (\Phi^{-1}(p_1) - \Phi^{-1}(p_0)) \sqrt{w^\top V_N w}$. -/
theorem discreteTerminalHalfspaceProb_eq_iff_discreteDirectionalMeanShift_eq
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (Sd : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n)
    (N : ℕ) (w : EuclideanSpace ℝ n) (a : ℝ) (U : ℕ → EuclideanSpace ℝ m) {p₁ : ℝ}
    (hV : (discreteTerminalCovariance Ad Sd N).PosSemidef)
    (hwV : 0 < ⟪w, (discreteTerminalCovariance Ad Sd N).toEuclideanLin w⟫) (hp₁ : p₁ ∈ Ioo 0 1) :
    discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a U = p₁ ↔
      discreteDirectionalMeanShift Ad Bd N w U = (stdNormalQuantile p₁ -
          stdNormalQuantile (discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a 0)) *
        √⟪w, (discreteTerminalCovariance Ad Sd N).toEuclideanLin w⟫ := by
  have hsqrt : (√⟪w, (discreteTerminalCovariance Ad Sd N).toEuclideanLin w⟫ : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr hwV).ne'
  have h0 := stdNormalQuantile_discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a 0 hV hwV
  rw [discreteDirectionalMeanShift_zero, add_zero] at h0
  rw [discreteTerminalHalfspaceProb_eq_stdNormalCdf Ad Bd Sd x₀ N w a U hV hwV, h0]
  constructor
  · intro h
    have hq := congrArg stdNormalQuantile h
    rw [stdNormalQuantile_stdNormalCdf] at hq
    rw [← hq]; field_simp [hsqrt]; ring
  · intro h
    rw [← stdNormalCdf_stdNormalQuantile hp₁]; congr 1
    rw [h]; field_simp [hsqrt]; ring

/-! ### Explicit Discrete-Time Stochastic Recursion and Pushforward Law -/

/-- Discrete-time linear-Gaussian state recursion $X_{k+1} = A_d X_k + B_d U_k + \xi_k$
  starting from $X_0 = x_0$. -/
def discreteStateRecursion (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (x₀ : EuclideanSpace ℝ n) (U : ℕ → EuclideanSpace ℝ m) (ξ : ℕ → EuclideanSpace ℝ n) :
    ℕ → EuclideanSpace ℝ n
  | 0 => x₀
  | k + 1 =>
    Ad.toEuclideanLin (discreteStateRecursion Ad Bd x₀ U ξ k) +
      Bd.toEuclideanLin (U k) + ξ k

/-- Initial value of `discreteStateRecursion`. -/
@[simp, grind =] theorem discreteStateRecursion_zero (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (x₀ : EuclideanSpace ℝ n) (U : ℕ → EuclideanSpace ℝ m) (ξ : ℕ → EuclideanSpace ℝ n) :
    discreteStateRecursion Ad Bd x₀ U ξ 0 = x₀ := by rfl

/-- One-step recursion equation for `discreteStateRecursion`. -/
@[simp, grind =] theorem discreteStateRecursion_succ (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (x₀ : EuclideanSpace ℝ n) (U : ℕ → EuclideanSpace ℝ m) (ξ : ℕ → EuclideanSpace ℝ n) (k : ℕ) :
    discreteStateRecursion Ad Bd x₀ U ξ (k + 1) =
      Ad.toEuclideanLin (discreteStateRecursion Ad Bd x₀ U ξ k) +
        Bd.toEuclideanLin (U k) + ξ k := by rfl

/-- Exact closed-form unrolling of the discrete-time state recursion
  $X_N = A_d^N x_0 + \sum_{k=0}^{N-1} A_d^{N-1-k} B_d U_k + \sum_{k=0}^{N-1} A_d^{N-1-k} \xi_k$. -/
theorem discreteStateRecursion_eq (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (x₀ : EuclideanSpace ℝ n) (U : ℕ → EuclideanSpace ℝ m) (ξ : ℕ → EuclideanSpace ℝ n) (N : ℕ) :
    discreteStateRecursion Ad Bd x₀ U ξ N =
      (Ad ^ N).toEuclideanLin x₀ +
        (∑ k : Fin N, (Ad ^ (N - 1 - k.1) * Bd).toEuclideanLin (U k.1)) +
        ∑ k : Fin N, (Ad ^ (N - 1 - k.1)).toEuclideanLin (ξ k.1) := by
  induction N with
  | zero =>
    simp [discreteStateRecursion_zero]
  | succ N ih =>
    rw [discreteStateRecursion_succ, ih, map_add, map_add, map_sum, map_sum,
      ← LinearMap.comp_apply, ← toEuclideanLin_mul, ← pow_succ']
    have hU : (∑ k : Fin (N + 1), (Ad ^ (N + 1 - 1 - k.1) * Bd).toEuclideanLin (U k.1)) =
        (∑ k : Fin N, Ad.toEuclideanLin ((Ad ^ (N - 1 - k.1) * Bd).toEuclideanLin (U k.1))) +
          Bd.toEuclideanLin (U N) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsub : N + 1 - 1 - k.1 = (N - 1 - k.1) + 1 := by omega
        rw [Fin.val_castSucc, hsub, pow_succ', Matrix.mul_assoc,
          ← LinearMap.comp_apply, ← toEuclideanLin_mul]
      · simp
    have hξ : (∑ k : Fin (N + 1), (Ad ^ (N + 1 - 1 - k.1)).toEuclideanLin (ξ k.1)) =
        (∑ k : Fin N, Ad.toEuclideanLin ((Ad ^ (N - 1 - k.1)).toEuclideanLin (ξ k.1))) +
          ξ N := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsub : N + 1 - 1 - k.1 = (N - 1 - k.1) + 1 := by omega
        rw [Fin.val_castSucc, hsub, pow_succ', ← LinearMap.comp_apply, ← toEuclideanLin_mul]
      · simp
    rw [hU, hξ]
    abel

/-- `Finset.range` form of `discreteStateRecursion_eq` matching `discreteTerminalMeanShift`. -/
theorem discreteStateRecursion_eq_range (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (x₀ : EuclideanSpace ℝ n) (U : ℕ → EuclideanSpace ℝ m) (ξ : ℕ → EuclideanSpace ℝ n) (N : ℕ) :
    discreteStateRecursion Ad Bd x₀ U ξ N =
      (Ad ^ N).toEuclideanLin x₀ + discreteTerminalMeanShift Ad Bd N U +
        ∑ k ∈ Finset.range N, (Ad ^ (N - 1 - k)).toEuclideanLin (ξ k) := by
  rw [discreteStateRecursion_eq, discreteTerminalMeanShift_def,
    Fin.sum_univ_eq_sum_range (fun k ↦ (Ad ^ (N - 1 - k) * Bd).toEuclideanLin (U k)) N,
    Fin.sum_univ_eq_sum_range (fun k ↦ (Ad ^ (N - 1 - k)).toEuclideanLin (ξ k)) N]

/-- Pushforward law of the discrete-time linear-Gaussian recursion under independent
  $\mathcal{N}(0, \Sigma_d)$ noise vectors equals `discreteTerminalStateLaw`. -/
theorem map_discreteStateRecursion_eq_discreteTerminalStateLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) {Sd : Matrix n n ℝ} (hSd : Sd.PosSemidef)
    (x₀ : EuclideanSpace ℝ n) (N : ℕ) (U : ℕ → EuclideanSpace ℝ m)
    (ξ : Fin N → Ω → EuclideanSpace ℝ n) (hξ_meas : ∀ k, AEMeasurable (ξ k) P)
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ k, P.map (ξ k) = multivariateGaussian 0 Sd) :
    P.map (fun ω ↦ discreteStateRecursion Ad Bd x₀ U
        (fun k ↦ if h : k < N then ξ ⟨k, h⟩ ω else 0) N) =
      discreteTerminalStateLaw Ad Bd Sd x₀ N U := by
  let μ_det : EuclideanSpace ℝ n :=
    (Ad ^ N).toEuclideanLin x₀ + discreteTerminalMeanShift Ad Bd N U
  let L : Fin N → EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Ad ^ (N - 1 - k.1))
  let Y : Fin N → Ω → EuclideanSpace ℝ n := fun k ω ↦ L k (ξ k ω)
  have hrec : (fun ω ↦ discreteStateRecursion Ad Bd x₀ U
      (fun k ↦ if h : k < N then ξ ⟨k, h⟩ ω else 0) N) =
      (fun x ↦ μ_det + x) ∘ (fun ω ↦ ∑ k : Fin N, Y k ω) := by
    ext ω i
    simp only [Function.comp_apply, discreteStateRecursion_eq, discreteTerminalMeanShift_def,
      Fin.sum_univ_eq_sum_range (fun k ↦ (Ad ^ (N - 1 - k) * Bd).toEuclideanLin (U k)) N,
      μ_det, Y, L]
    have hsum : (∑ k : Fin N, (Ad ^ (N - 1 - k.1)).toEuclideanLin
          (if h : k.1 < N then ξ ⟨k.1, h⟩ ω else 0)) =
        ∑ k : Fin N, (Matrix.toEuclideanCLM (𝕜 := ℝ) (Ad ^ (N - 1 - k.1))) (ξ k ω) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [k.2, ↓reduceDIte]; rfl
    rw [hsum]
  have hY_meas : ∀ k, AEMeasurable (Y k) P := fun k ↦ (L k).continuous.measurable.comp_aemeasurable
    (hξ_meas k)
  have hY_sum_meas : AEMeasurable (fun ω ↦ ∑ k : Fin N, Y k ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ hY_meas k
  have hY_indep : iIndepFun Y P :=
    hξ_indep.comp (fun k ↦ L k) (fun k ↦ (L k).continuous.measurable)
  rw [hrec, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY_sum_meas,
    discreteTerminalStateLaw_def]
  have hVN_psd : (discreteTerminalCovariance Ad Sd N).PosSemidef :=
    posSemidef_discreteTerminalCovariance Ad hSd N
  apply Measure.ext_of_charFun; ext t
  rw [charFun_map_const_add, hY_indep.charFun_map_fun_sum_eq_prod hY_meas, Finset.prod_apply,
    charFun_multivariateGaussian hVN_psd]
  have hterm : ∀ k : Fin N, charFun (P.map (Y k)) t =
      Complex.exp (-(1 / 2 : ℂ) *
        (t.ofLp ⬝ᵥ ((Ad ^ (N - 1 - k.1) * Sd * (Ad ^ (N - 1 - k.1))ᵀ) *ᵥ t.ofLp) : ℝ)) := by
    intro k
    have hmap_k : P.map (Y k) = (multivariateGaussian 0 Sd).map (L k) := by
      rw [← hξ_law k,
        AEMeasurable.map_map_of_aemeasurable (L k).continuous.measurable.aemeasurable (hξ_meas k)]
      rfl
    rw [hmap_k]
    have hadj : ((Ad ^ (N - 1 - k.1))ᵀ).toEuclideanLin =
        (Ad ^ (N - 1 - k.1)).toEuclideanLin.adjoint := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hcf : charFun ((multivariateGaussian 0 Sd).map (L k)) t =
        charFun (multivariateGaussian 0 Sd) (((Ad ^ (N - 1 - k.1))ᵀ).toEuclideanLin t) := by
      rw [charFun_apply, charFun_apply, integral_map (L k).continuous.measurable.aemeasurable
        (by fun_prop)]
      congr with x
      change Complex.exp (⟪(Ad ^ (N - 1 - k.1)).toEuclideanLin x, t⟫ * Complex.I) = _
      rw [hadj, LinearMap.adjoint_inner_right]
    rw [hcf, charFun_multivariateGaussian hSd, inner_zero_right]
    have hquad : (((Ad ^ (N - 1 - k.1))ᵀ).toEuclideanLin t).ofLp ⬝ᵥ
          (Sd *ᵥ (((Ad ^ (N - 1 - k.1))ᵀ).toEuclideanLin t).ofLp) =
        t.ofLp ⬝ᵥ ((Ad ^ (N - 1 - k.1) * Sd * (Ad ^ (N - 1 - k.1))ᵀ) *ᵥ t.ofLp) := by
      change ((Ad ^ (N - 1 - k.1))ᵀ *ᵥ t.ofLp) ⬝ᵥ (Sd *ᵥ ((Ad ^ (N - 1 - k.1))ᵀ *ᵥ t.ofLp)) = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec t.ofLp (Ad ^ (N - 1 - k.1)), ← Matrix.mulVec_transpose]
    rw [hquad]; simp only [Complex.ofReal_zero, zero_mul, zero_sub]; congr 1; ring
  simp_rw [hterm]
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have hsum_quad : (∑ k : Fin N,
        (t.ofLp ⬝ᵥ ((Ad ^ (N - 1 - k.1) * Sd * (Ad ^ (N - 1 - k.1))ᵀ) *ᵥ t.ofLp) : ℝ)) =
      t.ofLp ⬝ᵥ ((discreteTerminalCovariance Ad Sd N) *ᵥ t.ofLp) := by
    rw [discreteTerminalCovariance_def,
      Fin.sum_univ_eq_sum_range (fun k ↦ t.ofLp ⬝ᵥ ((Ad ^ (N - 1 - k) * Sd *
        (Ad ^ (N - 1 - k))ᵀ) *ᵥ t.ofLp)) N,
      Matrix.sum_mulVec, dotProduct_sum]
  have hsum_c : (∑ k : Fin N, -(1 / 2 : ℂ) *
        ((t.ofLp ⬝ᵥ ((Ad ^ (N - 1 - k.1) * Sd * (Ad ^ (N - 1 - k.1))ᵀ) *ᵥ t.ofLp) : ℝ) : ℂ)) =
      -(1 / 2 : ℂ) *
        ((t.ofLp ⬝ᵥ ((discreteTerminalCovariance Ad Sd N) *ᵥ t.ofLp) : ℝ) : ℂ) := by
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, hsum_quad]
  rw [hsum_c, real_inner_comm μ_det t]
  ring

/-- The halfspace event probability of the explicit discrete-time recursion equals
  `discreteTerminalHalfspaceProb`. -/
theorem discreteTerminalHalfspaceProb_eq_map_discreteStateRecursion
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) {Sd : Matrix n n ℝ} (hSd : Sd.PosSemidef)
    (x₀ : EuclideanSpace ℝ n) (N : ℕ) (w : EuclideanSpace ℝ n) (a : ℝ)
    (U : ℕ → EuclideanSpace ℝ m)
    (ξ : Fin N → Ω → EuclideanSpace ℝ n) (hξ_meas : ∀ k, AEMeasurable (ξ k) P)
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ k, P.map (ξ k) = multivariateGaussian 0 Sd) :
    (P.map (fun ω ↦ discreteStateRecursion Ad Bd x₀ U
        (fun k ↦ if h : k < N then ξ ⟨k, h⟩ ω else 0) N)).real (terminalHalfspace w a) =
      discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a U := by
  rw [discreteTerminalHalfspaceProb_def,
    map_discreteStateRecursion_eq_discreteTerminalStateLaw Ad Bd hSd x₀ N U ξ
      hξ_meas hξ_indep hξ_law]

/-! ## Section 2: Appendix B Cauchy-Schwarz, Theorem 2, and Appendix B Erratum -/

omit [Fintype n] [DecidableEq n] in
private theorem two_mul_inner_le_of_posSemidef_discrete
    {M : Matrix m m ℝ} (hM : M.PosSemidef) (x y : EuclideanSpace ℝ m) (t : ℝ) :
    2 * t * ⟪y, M.toEuclideanLin x⟫ ≤
      ⟪x, M.toEuclideanLin x⟫ + t ^ 2 * ⟪y, M.toEuclideanLin y⟫ := by
  have hsymm : M.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  have hnonneg : 0 ≤ ⟪x - t • y, M.toEuclideanLin (x - t • y)⟫ := by
    have hinner : ⟪x - t • y, M.toEuclideanLin (x - t • y)⟫ =
        star (x - t • y).ofLp ⬝ᵥ (M *ᵥ (x - t • y).ofLp) :=
      Matrix.inner_toEuclideanCLM M (x - t • y) (x - t • y)
    rw [hinner]; exact hM.dotProduct_mulVec_nonneg (x - t • y).ofLp
  have hexp : ⟪x - t • y, M.toEuclideanLin (x - t • y)⟫ =
      ⟪x, M.toEuclideanLin x⟫ - 2 * t * ⟪y, M.toEuclideanLin x⟫ +
        t ^ 2 * ⟪y, M.toEuclideanLin y⟫ := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, conj_trivial]
    have hxy : ⟪x, M.toEuclideanLin y⟫ = ⟪y, M.toEuclideanLin x⟫ := by
      rw [← hsymm x y, real_inner_comm]
    rw [hxy]; ring
  linarith

private theorem inner_discreteMatchedFilterKernel_mul_eq
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) {M : Matrix m m ℝ}
    (hMsymm : M.IsSymm) (hBM : Bd * moorePenrosePseudoInv M * M = Bd)
    (N k : ℕ) (w : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ m) :
    ⟪(moorePenrosePseudoInv M * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ).toEuclideanLin w,
      M.toEuclideanLin v⟫ = ⟪w, (Ad ^ (N - 1 - k) * Bd).toEuclideanLin v⟫ := by
  have hMp := isSymm_moorePenrosePseudoInv hMsymm
  have htrans : (Ad ^ (N - 1 - k) * Bd * moorePenrosePseudoInv M)ᵀ =
      moorePenrosePseudoInv M * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ := by
    simp only [Matrix.transpose_mul, hMp.eq, Matrix.mul_assoc]
  have hadj : (moorePenrosePseudoInv M * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ).toEuclideanLin =
      (Ad ^ (N - 1 - k) * Bd * moorePenrosePseudoInv M).toEuclideanLin.adjoint := by
    rw [← htrans, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hadj, LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, ← toEuclideanLin_mul,
    show Ad ^ (N - 1 - k) * Bd * moorePenrosePseudoInv M * M = Ad ^ (N - 1 - k) * Bd by
      rw [Matrix.mul_assoc (Ad ^ (N - 1 - k)), Matrix.mul_assoc (Ad ^ (N - 1 - k)), hBM]]

private theorem inner_discreteMatchedFilterKernel_self_eq
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) {M : Matrix m m ℝ}
    (hMsymm : M.IsSymm) (N k : ℕ) (w : EuclideanSpace ℝ n) :
    ⟪(moorePenrosePseudoInv M * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ).toEuclideanLin w, M.toEuclideanLin
        ((moorePenrosePseudoInv M * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ).toEuclideanLin w)⟫ =
      ⟪w, (Ad ^ (N - 1 - k) * Bd * moorePenrosePseudoInv M * Bdᵀ *
        (Ad ^ (N - 1 - k))ᵀ).toEuclideanLin w⟫ := by
  have hMp := isSymm_moorePenrosePseudoInv hMsymm
  have htrans : (Ad ^ (N - 1 - k) * Bd * moorePenrosePseudoInv M)ᵀ =
      moorePenrosePseudoInv M * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ := by
    simp only [Matrix.transpose_mul, hMp.eq, Matrix.mul_assoc]
  have hadj : (moorePenrosePseudoInv M * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ).toEuclideanLin =
      (Ad ^ (N - 1 - k) * Bd * moorePenrosePseudoInv M).toEuclideanLin.adjoint := by
    rw [← htrans, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  nth_rw 1 [hadj]
  rw [LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← toEuclideanLin_mul, ← toEuclideanLin_mul]
  congr 3
  calc Ad ^ (N - 1 - k) * Bd * moorePenrosePseudoInv M * M *
          (moorePenrosePseudoInv M * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ) =
        Ad ^ (N - 1 - k) * Bd * (moorePenrosePseudoInv M * M * moorePenrosePseudoInv M) *
          Bdᵀ * (Ad ^ (N - 1 - k))ᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [moorePenrosePseudoInv_mul_moorePenrosePseudoInv]

/-- **Discrete-time Cauchy-Schwarz inequality in the $M$-metric** (general singular-$M$ form):
  $\delta_d(U)^2 \le 2 E_d(U) \, \langle w, W_N^{M^+} w \rangle$. -/
theorem sq_discreteDirectionalMeanShift_le_discretePseudoControllabilityGramian
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) {M : Matrix m m ℝ}
    (hM : M.PosSemidef) (hBM : Bd * moorePenrosePseudoInv M * M = Bd)
    (N : ℕ) (w : EuclideanSpace ℝ n) (U : ℕ → EuclideanSpace ℝ m) :
    (discreteDirectionalMeanShift Ad Bd N w U) ^ 2 ≤ 2 * discreteControlEnergy M N U *
        ⟪w, (discretePseudoControllabilityGramian Ad Bd M N).toEuclideanLin w⟫ := by
  have hMsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  let K : ℕ → EuclideanSpace ℝ m :=
    fun k ↦ (moorePenrosePseudoInv M * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ).toEuclideanLin w
  have hdelta_eq : discreteDirectionalMeanShift Ad Bd N w U =
      ∑ k ∈ Finset.range N, ⟪K k, M.toEuclideanLin (U k)⟫ := by
    rw [discreteDirectionalMeanShift_def, discreteTerminalMeanShift_def, inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      (inner_discreteMatchedFilterKernel_mul_eq Ad Bd hMsymm hBM N k w (U k)).symm
  have hKK_eq : ⟪w, (discretePseudoControllabilityGramian Ad Bd M N).toEuclideanLin w⟫ =
      ∑ k ∈ Finset.range N, ⟪K k, M.toEuclideanLin (K k)⟫ := by
    rw [discretePseudoControllabilityGramian_def, inner_toEuclideanLin_finset_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      (inner_discreteMatchedFilterKernel_self_eq Ad Bd hMsymm N k w).symm
  let δ := discreteDirectionalMeanShift Ad Bd N w U
  let E2 := 2 * discreteControlEnergy M N U
  let W := ⟪w, (discretePseudoControllabilityGramian Ad Bd M N).toEuclideanLin w⟫
  have hE2 : E2 = ∑ k ∈ Finset.range N, ⟪U k, M.toEuclideanLin (U k)⟫ := by
    simp [E2, discreteControlEnergy_def]
  have hquad : ∀ t : ℝ, 2 * t * δ ≤ E2 + t ^ 2 * W := fun t ↦ by
    dsimp only [δ, W]
    rw [hdelta_eq, hE2, hKK_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ two_mul_inner_le_of_posSemidef_discrete hM (U k) (K k) t
  have hW_nonneg : 0 ≤ W := by
    dsimp only [W]; rw [hKK_eq]; refine Finset.sum_nonneg fun k _ ↦ ?_
    have hinner : ⟪K k, M.toEuclideanLin (K k)⟫ =
        star (K k).ofLp ⬝ᵥ (M *ᵥ (K k).ofLp) := Matrix.inner_toEuclideanCLM M (K k) (K k)
    rw [hinner]; exact hM.dotProduct_mulVec_nonneg (K k).ofLp
  rcases eq_or_lt_of_le hW_nonneg with hW0 | hWpos
  · have hδ0 : δ = 0 := by
      by_contra hδ
      have h := hquad ((E2 + 1) / (2 * δ)); rw [← hW0, mul_zero, add_zero] at h
      have hcancel : 2 * ((E2 + 1) / (2 * δ)) * δ = E2 + 1 := by field_simp [hδ]
      linarith
    simp [δ, W, hδ0, ← hW0]
  · have h := hquad (δ / W)
    have h1 : 2 * (δ / W) * δ = 2 * (δ ^ 2 / W) := by ring
    have h2 : (δ / W) ^ 2 * W = δ ^ 2 / W := by field_simp [hWpos.ne']
    exact (div_le_iff₀ hWpos).mp (by linarith)

/-- **Discrete-time Cauchy-Schwarz inequality in the $M$-metric** (nonsingular $M \succ 0$ form):
  $\delta_d(U)^2 \le 2 E_d(U) \, \langle w, W_N^M w \rangle$. -/
theorem sq_discreteDirectionalMeanShift_le_discreteControllabilityGramian
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) {M : Matrix m m ℝ}
    (hM : M.PosDef) (N : ℕ) (w : EuclideanSpace ℝ n) (U : ℕ → EuclideanSpace ℝ m) :
    (discreteDirectionalMeanShift Ad Bd N w U) ^ 2 ≤ 2 * discreteControlEnergy M N U *
        ⟪w, (discreteControllabilityGramian Ad Bd M N).toEuclideanLin w⟫ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hBM : Bd * moorePenrosePseudoInv M * M = Bd := by
    rw [moorePenrosePseudoInv_eq_inv hdet, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  rw [← discretePseudoControllabilityGramian_eq_discreteControllabilityGramian Ad Bd hdet N]
  exact sq_discreteDirectionalMeanShift_le_discretePseudoControllabilityGramian
    Ad Bd hM.posSemidef hBM N w U

/-- The directional mean shift produced by the discrete Moore-Penrose matched-filter control. -/
theorem discreteDirectionalMeanShift_discretePseudoMatchedFilterControl
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (M : Matrix m m ℝ)
    (VN : Matrix n n ℝ) (N : ℕ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ)
    (hwW : 0 < ⟪w, (discretePseudoControllabilityGramian Ad Bd M N).toEuclideanLin w⟫) :
    discreteDirectionalMeanShift Ad Bd N w
      (discretePseudoMatchedFilterControl Ad Bd M VN N w p₀ p₁) =
      (stdNormalQuantile p₁ - stdNormalQuantile p₀) * √⟪w, VN.toEuclideanLin w⟫ := by
  let U := discretePseudoMatchedFilterControl Ad Bd M VN N w p₀ p₁
  let β := matchedFilterBeta VN (discretePseudoControllabilityGramian Ad Bd M N) w p₀ p₁
  change discreteDirectionalMeanShift Ad Bd N w U = _
  rw [discreteDirectionalMeanShift_def, discreteTerminalMeanShift_def, inner_sum]
  have hpoint : ∀ k, ⟪w, (Ad ^ (N - 1 - k) * Bd).toEuclideanLin (U k)⟫ =
      β * ⟪w, (Ad ^ (N - 1 - k) * Bd * moorePenrosePseudoInv M * Bdᵀ *
        (Ad ^ (N - 1 - k))ᵀ).toEuclideanLin w⟫ := fun k ↦ by
    simp only [U, discretePseudoMatchedFilterControl_def, map_smul, inner_smul_right,
      ← LinearMap.comp_apply, ← toEuclideanLin_mul]
    congr 2; simp only [Matrix.mul_assoc]
  simp_rw [hpoint, ← Finset.mul_sum, ← inner_toEuclideanLin_finset_sum,
    ← discretePseudoControllabilityGramian_def]
  simp only [β, matchedFilterBeta_def]; exact div_mul_cancel₀ _ hwW.ne'

/-- The discrete Moore-Penrose matched-filter control achieves target probability $p_1$. -/
theorem discreteTerminalHalfspaceProb_discretePseudoMatchedFilterControl
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (Sd : Matrix n n ℝ) (M : Matrix m m ℝ)
    (x₀ : EuclideanSpace ℝ n) (N : ℕ) (w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ}
    (hV : (discreteTerminalCovariance Ad Sd N).PosSemidef)
    (hwV : 0 < ⟪w, (discreteTerminalCovariance Ad Sd N).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (discretePseudoControllabilityGramian Ad Bd M N).toEuclideanLin w⟫)
    (hp₁ : p₁ ∈ Ioo 0 1) :
    discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a
      (discretePseudoMatchedFilterControl Ad Bd M (discreteTerminalCovariance Ad Sd N) N w
        (discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a 0) p₁) = p₁ := by
  rw [discreteTerminalHalfspaceProb_eq_iff_discreteDirectionalMeanShift_eq
    Ad Bd Sd x₀ N w a _ hV hwV hp₁]
  exact discreteDirectionalMeanShift_discretePseudoMatchedFilterControl Ad Bd M
    (discreteTerminalCovariance Ad Sd N) N w
    (discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a 0) p₁ hwW

/-- The discrete control energy of the Moore-Penrose matched-filter control equals $E_{\min}$. -/
theorem discreteControlEnergy_discretePseudoMatchedFilterControl
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) {M : Matrix m m ℝ}
    (hMsymm : M.IsSymm) (VN : Matrix n n ℝ) (N : ℕ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ)
    (hwV : 0 < ⟪w, VN.toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (discretePseudoControllabilityGramian Ad Bd M N).toEuclideanLin w⟫) :
    discreteControlEnergy M N (discretePseudoMatchedFilterControl Ad Bd M VN N w p₀ p₁) =
      minControlEnergyFormula (discretePseudoControllabilityGramian Ad Bd M N) VN w p₀ p₁ := by
  let WN := discretePseudoControllabilityGramian Ad Bd M N
  let β := matchedFilterBeta VN WN w p₀ p₁
  have hpoint : ∀ k, ⟪discretePseudoMatchedFilterControl Ad Bd M VN N w p₀ p₁ k,
        M.toEuclideanLin (discretePseudoMatchedFilterControl Ad Bd M VN N w p₀ p₁ k)⟫ =
      β ^ 2 * ⟪w, (Ad ^ (N - 1 - k) * Bd * moorePenrosePseudoInv M * Bdᵀ *
        (Ad ^ (N - 1 - k))ᵀ).toEuclideanLin w⟫ := fun k ↦ by
    simp only [discretePseudoMatchedFilterControl_def, map_smul, inner_smul_left,
      inner_smul_right, conj_trivial, inner_discreteMatchedFilterKernel_self_eq Ad Bd hMsymm N k w]
    ring
  rw [discreteControlEnergy_def]
  simp_rw [hpoint, ← Finset.mul_sum, ← inner_toEuclideanLin_finset_sum]
  change (1 / 2) * (β ^ 2 * ⟪w, WN.toEuclideanLin w⟫) = minControlEnergyFormula WN VN w p₀ p₁
  simp only [β, matchedFilterBeta_def, minControlEnergyFormula_def, reachabilitySNR_def]
  have hsqrt : (√⟪w, VN.toEuclideanLin w⟫) ^ 2 = ⟪w, VN.toEuclideanLin w⟫ := Real.sq_sqrt hwV.le
  have hW_ne : ⟪w, WN.toEuclideanLin w⟫ ≠ 0 := hwW.ne'
  have hV_ne : ⟪w, VN.toEuclideanLin w⟫ ≠ 0 := hwV.ne'
  rw [div_pow, mul_pow, hsqrt]; field_simp [hW_ne, hV_ne]

/-- **Lower bound of the discrete-time quantile-energy equality (singular-$M$ form)**. -/
theorem minControlEnergyFormula_le_discreteControlEnergy_singular
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (Sd : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosSemidef) (hBM : Bd * moorePenrosePseudoInv M * M = Bd)
    (x₀ : EuclideanSpace ℝ n) (N : ℕ) (w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hV : (discreteTerminalCovariance Ad Sd N).PosSemidef)
    (hwV : 0 < ⟪w, (discreteTerminalCovariance Ad Sd N).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (discretePseudoControllabilityGramian Ad Bd M N).toEuclideanLin w⟫)
    {U : ℕ → EuclideanSpace ℝ m} (hprob : discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a U = p₁) :
    minControlEnergyFormula (discretePseudoControllabilityGramian Ad Bd M N)
      (discreteTerminalCovariance Ad Sd N) w
      (discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a 0) p₁ ≤ discreteControlEnergy M N U := by
  have hshift := (discreteTerminalHalfspaceProb_eq_iff_discreteDirectionalMeanShift_eq
    Ad Bd Sd x₀ N w a U hV hwV hp₁).mp hprob
  have hcs := sq_discreteDirectionalMeanShift_le_discretePseudoControllabilityGramian
    Ad Bd hM hBM N w U
  rw [hshift, mul_pow, Real.sq_sqrt hwV.le] at hcs
  rw [minControlEnergyFormula_def, reachabilitySNR_def]
  rw [div_le_iff₀ (mul_pos two_pos (div_pos hwW hwV)), ← mul_div_assoc, ← mul_div_assoc,
    le_div_iff₀ hwV]
  linarith

/-- **Lower bound of the discrete-time quantile-energy equality (nonsingular-$M$ form)**. -/
theorem minControlEnergyFormula_le_discreteControlEnergy
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (Sd : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosDef) (x₀ : EuclideanSpace ℝ n) (N : ℕ) (w : EuclideanSpace ℝ n) (a : ℝ)
    {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hV : (discreteTerminalCovariance Ad Sd N).PosSemidef)
    (hwV : 0 < ⟪w, (discreteTerminalCovariance Ad Sd N).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (discreteControllabilityGramian Ad Bd M N).toEuclideanLin w⟫)
    {U : ℕ → EuclideanSpace ℝ m} (hprob : discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a U = p₁) :
    minControlEnergyFormula (discreteControllabilityGramian Ad Bd M N)
      (discreteTerminalCovariance Ad Sd N) w
      (discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a 0) p₁ ≤ discreteControlEnergy M N U := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hBM : Bd * moorePenrosePseudoInv M * M = Bd := by
    rw [moorePenrosePseudoInv_eq_inv hdet, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  rw [← discretePseudoControllabilityGramian_eq_discreteControllabilityGramian
    Ad Bd hdet N] at hwW ⊢
  exact minControlEnergyFormula_le_discreteControlEnergy_singular
    Ad Bd Sd hM.posSemidef hBM x₀ N w a hp₁ hV hwV hwW hprob

/-- The nonsingular discrete matched-filter control $U^*$ achieves target probability $p_1$. -/
theorem discreteTerminalHalfspaceProb_discreteMatchedFilterControl
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (Sd : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : IsUnit M.det) (x₀ : EuclideanSpace ℝ n) (N : ℕ) (w : EuclideanSpace ℝ n) (a : ℝ)
    {p₁ : ℝ} (hV : (discreteTerminalCovariance Ad Sd N).PosSemidef)
    (hwV : 0 < ⟪w, (discreteTerminalCovariance Ad Sd N).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (discreteControllabilityGramian Ad Bd M N).toEuclideanLin w⟫)
    (hp₁ : p₁ ∈ Ioo 0 1) :
    discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a
      (discreteMatchedFilterControl Ad Bd M (discreteTerminalCovariance Ad Sd N) N w
        (discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a 0) p₁) = p₁ := by
  rw [← discretePseudoMatchedFilterControl_eq_discreteMatchedFilterControl Ad Bd hM]
  rw [← discretePseudoControllabilityGramian_eq_discreteControllabilityGramian Ad Bd hM N] at hwW
  exact discreteTerminalHalfspaceProb_discretePseudoMatchedFilterControl
    Ad Bd Sd M x₀ N w a hV hwV hwW hp₁

/-- The discrete control energy of the nonsingular matched-filter control $U^*$ equals
  $E_{\min}$. -/
theorem discreteControlEnergy_discreteMatchedFilterControl
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) {M : Matrix m m ℝ}
    (hM : IsUnit M.det) (hMsymm : M.IsSymm) (VN : Matrix n n ℝ) (N : ℕ)
    (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ) (hwV : 0 < ⟪w, VN.toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (discreteControllabilityGramian Ad Bd M N).toEuclideanLin w⟫) :
    discreteControlEnergy M N (discreteMatchedFilterControl Ad Bd M VN N w p₀ p₁) =
      minControlEnergyFormula (discreteControllabilityGramian Ad Bd M N) VN w p₀ p₁ := by
  rw [← discretePseudoMatchedFilterControl_eq_discreteMatchedFilterControl Ad Bd hM,
    ← discretePseudoControllabilityGramian_eq_discreteControllabilityGramian Ad Bd hM N]
  rw [← discretePseudoControllabilityGramian_eq_discreteControllabilityGramian Ad Bd hM N] at hwW
  exact discreteControlEnergy_discretePseudoMatchedFilterControl Ad Bd hMsymm VN N w p₀ p₁ hwV hwW

/-- **Exact discrete-time quantile-energy minimum for terminal halfspaces (singular-$M$ form)**. -/
theorem isLeast_discreteControlEnergy_terminalHalfspace_singular
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (Sd : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosSemidef) (hBM : Bd * moorePenrosePseudoInv M * M = Bd)
    (x₀ : EuclideanSpace ℝ n) (N : ℕ) (w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hV : (discreteTerminalCovariance Ad Sd N).PosSemidef)
    (hwV : 0 < ⟪w, (discreteTerminalCovariance Ad Sd N).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (discretePseudoControllabilityGramian Ad Bd M N).toEuclideanLin w⟫) :
    IsLeast
      (discreteControlEnergy M N ''
        {U : ℕ → EuclideanSpace ℝ m | discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a U = p₁})
      (minControlEnergyFormula (discretePseudoControllabilityGramian Ad Bd M N)
        (discreteTerminalCovariance Ad Sd N) w
        (discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a 0) p₁) := by
  let p₀ := discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a 0
  let U_star := discretePseudoMatchedFilterControl Ad Bd M
    (discreteTerminalCovariance Ad Sd N) N w p₀ p₁
  refine ⟨⟨U_star, discreteTerminalHalfspaceProb_discretePseudoMatchedFilterControl
      Ad Bd Sd M x₀ N w a hV hwV hwW hp₁,
    discreteControlEnergy_discretePseudoMatchedFilterControl Ad Bd
      (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian)
      (discreteTerminalCovariance Ad Sd N) N w p₀ p₁ hwV hwW⟩, ?_⟩
  rintro _ ⟨U, hprob, rfl⟩
  exact minControlEnergyFormula_le_discreteControlEnergy_singular
    Ad Bd Sd hM hBM x₀ N w a hp₁ hV hwV hwW hprob

/-- **Infimum form of the discrete-time quantile-energy equality (singular-$M$ form)**. -/
theorem sInf_discreteControlEnergy_terminalHalfspace_singular_eq
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (Sd : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosSemidef) (hBM : Bd * moorePenrosePseudoInv M * M = Bd)
    (x₀ : EuclideanSpace ℝ n) (N : ℕ) (w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hV : (discreteTerminalCovariance Ad Sd N).PosSemidef)
    (hwV : 0 < ⟪w, (discreteTerminalCovariance Ad Sd N).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (discretePseudoControllabilityGramian Ad Bd M N).toEuclideanLin w⟫) :
    sInf (discreteControlEnergy M N ''
        {U : ℕ → EuclideanSpace ℝ m | discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a U = p₁}) =
      minControlEnergyFormula (discretePseudoControllabilityGramian Ad Bd M N)
        (discreteTerminalCovariance Ad Sd N) w
        (discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a 0) p₁ :=
  (isLeast_discreteControlEnergy_terminalHalfspace_singular
    Ad Bd Sd hM hBM x₀ N w a hp₁ hV hwV hwW).csInf_eq

/-- **Exact discrete-time quantile-energy minimum for terminal halfspaces (nonsingular-$M$
  form)**. -/
theorem isLeast_discreteControlEnergy_terminalHalfspace
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (Sd : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosDef) (x₀ : EuclideanSpace ℝ n) (N : ℕ) (w : EuclideanSpace ℝ n) (a : ℝ)
    {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hV : (discreteTerminalCovariance Ad Sd N).PosSemidef)
    (hwV : 0 < ⟪w, (discreteTerminalCovariance Ad Sd N).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (discreteControllabilityGramian Ad Bd M N).toEuclideanLin w⟫) :
    IsLeast
      (discreteControlEnergy M N ''
        {U : ℕ → EuclideanSpace ℝ m | discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a U = p₁})
      (minControlEnergyFormula (discreteControllabilityGramian Ad Bd M N)
        (discreteTerminalCovariance Ad Sd N) w
        (discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a 0) p₁) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hBM : Bd * moorePenrosePseudoInv M * M = Bd := by
    rw [moorePenrosePseudoInv_eq_inv hdet, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  rw [← discretePseudoControllabilityGramian_eq_discreteControllabilityGramian
    Ad Bd hdet N] at hwW ⊢
  exact isLeast_discreteControlEnergy_terminalHalfspace_singular
    Ad Bd Sd hM.posSemidef hBM x₀ N w a hp₁ hV hwV hwW

/-- **Infimum form of the discrete-time quantile-energy equality (nonsingular-$M$ form)**. -/
theorem sInf_discreteControlEnergy_terminalHalfspace_eq
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) (Sd : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosDef) (x₀ : EuclideanSpace ℝ n) (N : ℕ) (w : EuclideanSpace ℝ n) (a : ℝ)
    {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hV : (discreteTerminalCovariance Ad Sd N).PosSemidef)
    (hwV : 0 < ⟪w, (discreteTerminalCovariance Ad Sd N).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (discreteControllabilityGramian Ad Bd M N).toEuclideanLin w⟫) :
    sInf (discreteControlEnergy M N ''
        {U : ℕ → EuclideanSpace ℝ m | discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a U = p₁}) =
      minControlEnergyFormula (discreteControllabilityGramian Ad Bd M N)
        (discreteTerminalCovariance Ad Sd N) w
        (discreteTerminalHalfspaceProb Ad Bd Sd x₀ N w a 0) p₁ :=
  (isLeast_discreteControlEnergy_terminalHalfspace Ad Bd Sd hM x₀ N w a hp₁ hV hwV hwW).csInf_eq

/-- True $M$-weighted inner-product identity for the discrete directional mean shift:
  $\sum_{k=0}^{N-1} \langle U_k, M (M^{-1} B_d^\top (A_d^{N-1-k})^\top w) \rangle = \delta_d(U)$. -/
theorem discreteDirectionalMeanShift_eq_sum_inner_M
    (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) {M : Matrix m m ℝ} (hM : IsUnit M.det)
    (N : ℕ) (w : EuclideanSpace ℝ n) (U : ℕ → EuclideanSpace ℝ m) :
    (∑ k ∈ Finset.range N, ⟪U k,
        M.toEuclideanLin ((M⁻¹ * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ).toEuclideanLin w)⟫) =
      discreteDirectionalMeanShift Ad Bd N w U := by
  rw [discreteDirectionalMeanShift_def, discreteTerminalMeanShift_def, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : M * (M⁻¹ * Bdᵀ * (Ad ^ (N - 1 - k))ᵀ) = (Ad ^ (N - 1 - k) * Bd)ᵀ := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hM, Matrix.one_mul]
  have hadj : ((Ad ^ (N - 1 - k) * Bd)ᵀ).toEuclideanLin =
      (Ad ^ (N - 1 - k) * Bd).toEuclideanLin.adjoint := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, hmul, hadj,
    LinearMap.adjoint_inner_right, real_inner_comm]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- Erratum counterexample to the Appendix B directional-shift formula
  $\sum_k U_k^\top M^{-1} B_d^\top (A_d^{N-1-k})^\top w$ (`arXiv:2510.17945v1`, `main.tex:253`):
  on $\mathbb{R}^1$ with $A_d = 1$, $B_d = 1$, $\Sigma_d = \frac{1}{2} I_1$,
  $M = B_d^\top \Sigma_d^{-1} B_d = 2 I_1$, $w = [1]$, $U_0 = [1]$, and $N = 1$, the printed
  expression evaluates to $1 / 2$ whereas the true directional mean shift is $1$. -/
theorem appendixB_discreteShift_formula_ne_true_shift :
    let Ad : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Bd : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Sd : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let M : Matrix (Fin 1) (Fin 1) ℝ := effortMatrix Bd Sd
    let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let U : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    Sd.PosDef ∧ M.PosDef ∧ M = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (∑ k ∈ Finset.range 1,
        ⟪U k, (M⁻¹ * Bdᵀ * (Ad ^ (1 - 1 - k))ᵀ).toEuclideanLin w⟫) = 1 / 2 ∧
      discreteDirectionalMeanShift Ad Bd 1 w U = 1 ∧
      (∑ k ∈ Finset.range 1,
        ⟪U k, (M⁻¹ * Bdᵀ * (Ad ^ (1 - 1 - k))ᵀ).toEuclideanLin w⟫) ≠
        discreteDirectionalMeanShift Ad Bd 1 w U := by
  intro Ad Bd Sd M w U
  have hSd_pos : Sd.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hSd_inv : Sd⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j
    simp [Sd]
  have hM_eq : M = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [M]; rw [effortMatrix_def, hSd_inv]; simp [Bd]
  have hM_pos : M.PosDef := by
    rw [hM_eq]; exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hM_inv : M⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [hM_eq]; ext i j; fin_cases i; fin_cases j
    simp
  have hprinted : (∑ k ∈ Finset.range 1,
      ⟪U k, (M⁻¹ * Bdᵀ * (Ad ^ (1 - 1 - k))ᵀ).toEuclideanLin w⟫) = 1 / 2 := by
    simp [Ad, Bd, hM_inv, U, w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have htrue : discreteDirectionalMeanShift Ad Bd 1 w U = 1 := by
    rw [discreteDirectionalMeanShift_def, discreteTerminalMeanShift_def,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [Ad, Bd, U, w, dotProduct]
  refine ⟨hSd_pos, hM_pos, hM_eq, hprinted, htrue, ?_⟩
  rw [hprinted, htrue]; norm_num

end DiscreteCompanion

end Papers.arxiv_2510_17945
