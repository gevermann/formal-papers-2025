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

public import Papers.arxiv_2510_17945.DiscreteCompanion

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Zero-Order-Hold Discretization and Van Loan Block Matrix Exponentials

This module formalizes the zero-order-hold (ZOH) discretization and Van Loan block matrix
exponential identities of `arXiv:2510.17945v1` (Section 4, Section 6(i), and Appendix C) under
standard Lean axioms:
1. Exact ZOH discrete system matrices (`zohA`, `zohB`, `zohSigma`), piecewise-constant ZOH
   continuous-time control (`piecewiseConstControl`), and exact continuous-to-discrete consistency
   for terminal covariance (`discreteTerminalCovariance_zoh_eq_ltiTerminalCovariance`), terminal
   mean shift (`discreteTerminalMeanShift_zoh_eq_terminalMeanShift`), terminal Gaussian state law
   (`discreteTerminalStateLaw_zoh_eq_terminalStateLaw`), and terminal halfspace probability
   (`discreteTerminalHalfspaceProb_zoh_eq_terminalHalfspaceProb`).
2. Nonsingular closed-form identities for $B_d(\Delta t)$ (`mul_zohB_eq_sub_one_mul`,
   `zohB_eq_inv_mul_sub_one_mul`) and the Van Loan $(A_d, B_d)$ block matrix exponential
   (`vanLoanBlock`, `exp_vanLoanBlock_eq`).
3. The Van Loan (1978) block matrix exponential for continuous-time Gramians
   (`vanLoanCovBlockMatrix`, `exp_vanLoanCovBlockMatrix_eq`, `vanLoanCovBlock_gramian_eq`) and its
   specializations to the terminal covariance (`vanLoanCovBlock_gramian_eq_ltiTerminalCovariance`,
   `vanLoanCovBlock_gramian_eq_zohSigma`), the $M$-weighted controllability Gramian
   (`vanLoanCovBlock_gramian_eq_ltiControllabilityGramian`), and the Moore-Penrose $M^+$-weighted
   controllability Gramian (`vanLoanCovBlock_gramian_eq_ltiPseudoControllabilityGramian`).

## Main declarations

* `Papers.arxiv_2510_17945.zohA`, `Papers.arxiv_2510_17945.zohB`,
  `Papers.arxiv_2510_17945.zohSigma`, `Papers.arxiv_2510_17945.piecewiseConstControl`
* `Papers.arxiv_2510_17945.discreteTerminalCovariance_zoh_eq_ltiTerminalCovariance`,
  `Papers.arxiv_2510_17945.discreteTerminalMeanShift_zoh_eq_terminalMeanShift`,
  `Papers.arxiv_2510_17945.discreteTerminalStateLaw_zoh_eq_terminalStateLaw`,
  `Papers.arxiv_2510_17945.discreteTerminalHalfspaceProb_zoh_eq_terminalHalfspaceProb`
* `Papers.arxiv_2510_17945.vanLoanBlock`, `Papers.arxiv_2510_17945.mul_zohB_eq_sub_one_mul`,
  `Papers.arxiv_2510_17945.zohB_eq_inv_mul_sub_one_mul`,
  `Papers.arxiv_2510_17945.exp_vanLoanBlock_eq`
* `Papers.arxiv_2510_17945.vanLoanCovBlockMatrix`,
  `Papers.arxiv_2510_17945.exp_vanLoanCovBlockMatrix_eq`,
  `Papers.arxiv_2510_17945.vanLoanCovBlock_gramian_eq`,
  `Papers.arxiv_2510_17945.vanLoanCovBlock_gramian_eq_ltiTerminalCovariance`,
  `Papers.arxiv_2510_17945.vanLoanCovBlock_gramian_eq_ltiControllabilityGramian`,
  `Papers.arxiv_2510_17945.vanLoanCovBlock_gramian_eq_ltiPseudoControllabilityGramian`

## Source correspondence

* Section 4 (ZOH discretization and Van Loan $(A_d, B_d)$ block exponential): `zohA`, `zohB`,
  `zohSigma`, `piecewiseConstControl`, `discreteTerminalCovariance_zoh_eq_ltiTerminalCovariance`,
  `discreteTerminalMeanShift_zoh_eq_terminalMeanShift`,
  `discreteTerminalStateLaw_zoh_eq_terminalStateLaw`,
  `discreteTerminalHalfspaceProb_zoh_eq_terminalHalfspaceProb`, `mul_zohB_eq_sub_one_mul`,
  `zohB_eq_inv_mul_sub_one_mul`, `vanLoanBlock`, `exp_vanLoanBlock_eq`.
* Section 6(i) & Appendix C (Van Loan block exponentials for $V_T$, $W_c^M$, and $\Sigma_d$):
  `vanLoanCovBlockMatrix`, `exp_vanLoanCovBlockMatrix_eq`, `vanLoanCovBlock_gramian_eq`,
  `vanLoanCovBlock_gramian_eq_ltiTerminalCovariance`, `vanLoanCovBlock_gramian_eq_zohSigma`,
  `vanLoanCovBlock_gramian_eq_ltiControllabilityGramian`,
  `vanLoanCovBlock_gramian_eq_ltiPseudoControllabilityGramian`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real Matrix TauCeti.Real
open scoped Topology NNReal ENNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2510_17945

/-! ## Section 1: Zero-Order-Hold Discretization and Continuous-to-Discrete Consistency -/

section ZOHDiscretization
variable {n m : Type*}

/-- The exact zero-order-hold discrete state matrix $A_d(\Delta t) = \Psi(\Delta t, 0) =
  e^{\Delta t A}$. -/
def zohA [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (Δt : ℝ) : Matrix n n ℝ :=
  ltiTransition A Δt 0

/-- Unfolding lemma for `zohA`. -/
theorem zohA_def [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (Δt : ℝ) :
    zohA A Δt = ltiTransition A Δt 0 := by rfl

/-- Explicit matrix-exponential formula for `zohA`. -/
theorem zohA_eq_exp [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (Δt : ℝ) :
    zohA A Δt = NormedSpace.exp (Δt • A) := by
  rw [zohA_def, ltiTransition_def, sub_zero]

/-- At step size $\Delta t = 0$, $A_d(0) = I$. -/
@[simp, grind =] theorem zohA_zero [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    zohA A 0 = 1 := by
  rw [zohA_def, ltiTransition_self]

/-- The $N$-th power of the ZOH state matrix matches the continuous transition over
  $[0, N\Delta t]$: $A_d(\Delta t)^N = \Psi(N \Delta t, 0)$. -/
theorem zohA_pow [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (Δt : ℝ) (N : ℕ) :
    (zohA A Δt) ^ N = ltiTransition A ((N : ℝ) * Δt) 0 := by
  rw [zohA_eq_exp, ltiTransition_def, sub_zero, mul_smul,
    Nat.cast_smul_eq_nsmul ℝ N (Δt • A), Matrix.exp_nsmul]

/-- The exact zero-order-hold discrete per-step noise covariance matrix
  $\Sigma_d(\Delta t) = V_{\Delta t} = \int_0^{\Delta t} e^{A \tau} \Sigma e^{A^\top \tau}
  \, d\tau$. -/
def zohSigma [Fintype n] [DecidableEq n] (A S : Matrix n n ℝ) (Δt : ℝ) : Matrix n n ℝ :=
  ltiTerminalCovariance A S Δt

/-- Unfolding lemma for `zohSigma`. -/
theorem zohSigma_def [Fintype n] [DecidableEq n] (A S : Matrix n n ℝ) (Δt : ℝ) :
    zohSigma A S Δt = ltiTerminalCovariance A S Δt := by rfl

/-- Equivalent $\tau$-integral representation of `zohSigma` under $\tau = \Delta t - s$. -/
theorem zohSigma_eq_matrixIntervalIntegral [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℝ) (Δt : ℝ) :
    zohSigma A S Δt =
      matrixIntervalIntegral
        (fun τ ↦ NormedSpace.exp (τ • A) * S * (NormedSpace.exp (τ • A))ᵀ) 0 Δt := by
  ext i j
  rw [zohSigma_def, ltiTerminalCovariance_def, terminalCovariance_def,
    matrixIntervalIntegral_apply, matrixIntervalIntegral_apply]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun τ ↦ (NormedSpace.exp (τ • A) * S * (NormedSpace.exp (τ • A))ᵀ) i j) Δt (a := (0 : ℝ))
    (b := Δt)
  simpa only [ltiTransition_def, sub_self, sub_zero] using hsub

/-- The exact zero-order-hold discrete input matrix
  $B_d(\Delta t) = \int_0^{\Delta t} \Psi(\Delta t, s) B \, ds$. -/
def zohB [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Δt : ℝ) : Matrix n m ℝ :=
  Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..Δt, (ltiTransition A Δt s * B) i j

/-- Unfolding lemma for `zohB`. -/
theorem zohB_def [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Δt : ℝ) :
    zohB A B Δt = Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..Δt, (ltiTransition A Δt s * B) i j := by rfl

/-- Entrywise evaluation of `zohB`. -/
@[simp, grind =] theorem zohB_apply [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Δt : ℝ) (i : n) (j : m) :
    zohB A B Δt i j = ∫ s in (0 : ℝ)..Δt, (ltiTransition A Δt s * B) i j := by rfl

/-- Equivalent $\tau$-integral representation of `zohB` under $\tau = \Delta t - s$. -/
theorem zohB_eq_integral_exp [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Δt : ℝ) :
    zohB A B Δt = Matrix.of fun i j ↦ ∫ τ in (0 : ℝ)..Δt, (NormedSpace.exp (τ • A) * B) i j := by
  ext i j
  rw [zohB_apply, Matrix.of_apply]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun τ ↦ (NormedSpace.exp (τ • A) * B) i j) Δt (a := (0 : ℝ)) (b := Δt)
  simpa only [ltiTransition_def, sub_self, sub_zero] using hsub

/-- At step size $\Delta t = 0$, $B_d(0) = 0$. -/
@[simp, grind =] theorem zohB_zero [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) : zohB A B 0 = 0 := by
  ext i j; simp [zohB_apply]

/-- Zero-order-hold piecewise-constant continuous-time control taking value $U_k$ on
  $[k \Delta t, (k + 1) \Delta t)$ for $0 \le k < N$ and $0$ elsewhere. -/
def piecewiseConstControl (Δt : ℝ) (N : ℕ) (U : ℕ → EuclideanSpace ℝ m) (s : ℝ) :
    EuclideanSpace ℝ m :=
  if 0 < Δt ∧ 0 ≤ s ∧ s < (N : ℝ) * Δt then U ⌊s / Δt⌋₊ else 0

/-- Unfolding lemma for `piecewiseConstControl`. -/
theorem piecewiseConstControl_def (Δt : ℝ) (N : ℕ) (U : ℕ → EuclideanSpace ℝ m) (s : ℝ) :
    piecewiseConstControl Δt N U s =
      if 0 < Δt ∧ 0 ≤ s ∧ s < (N : ℝ) * Δt then U ⌊s / Δt⌋₊ else 0 := by rfl

/-- On each sampling subinterval $[k \Delta t, (k + 1) \Delta t)$ with $k < N$ and $\Delta t > 0$,
  `piecewiseConstControl` equals $U_k$. -/
theorem piecewiseConstControl_eq_of_mem_Ico {Δt : ℝ} (hΔt : 0 < Δt) {N k : ℕ} (hk : k < N)
    (U : ℕ → EuclideanSpace ℝ m) {s : ℝ}
    (hs : s ∈ Set.Ico ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt)) :
    piecewiseConstControl Δt N U s = U k := by
  have hs0 : 0 ≤ s := le_trans (mul_nonneg (Nat.cast_nonneg k) hΔt.le) hs.1
  have hkN : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  have hsN : s < (N : ℝ) * Δt :=
    lt_of_lt_of_le hs.2 (mul_le_mul_of_nonneg_right hkN hΔt.le)
  have hfloor : ⌊s / Δt⌋₊ = k := by
    rw [Nat.floor_eq_iff (div_nonneg hs0 hΔt.le)]
    refine ⟨(le_div_iff₀ hΔt).mpr hs.1, (div_lt_iff₀ hΔt).mpr ?_⟩
    simpa only [Nat.cast_add, Nat.cast_one] using hs.2
  rw [piecewiseConstControl_def, ite_eq_left_iff.mpr (fun h ↦ (h ⟨hΔt, hs0, hsN⟩).elim), hfloor]

/-- Semigroup shift identity for the LTI transition matrix across uniform sampling steps:
  $\Psi(N \Delta t, k \Delta t + \tau) = A_d(\Delta t)^{N - 1 - k} \Psi(\Delta t, \tau)$
  for $k < N$. -/
theorem ltiTransition_add_shift [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {N k : ℕ} (hk : k < N) (Δt τ : ℝ) :
    ltiTransition A ((N : ℝ) * Δt) ((k : ℝ) * Δt + τ) =
      (zohA A Δt) ^ (N - 1 - k) * ltiTransition A Δt τ := by
  have hnat : (N - 1 - k) + k + 1 = N := by omega
  have htime : (N : ℝ) * Δt - ((k : ℝ) * Δt + τ) =
      ((N - 1 - k : ℕ) : ℝ) * Δt + (Δt - τ) := by
    have hcast : ((N - 1 - k : ℕ) : ℝ) + (k : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hnat
    linarith [congrArg (· * Δt) hcast]
  have hcomm : Commute (((N - 1 - k : ℕ) : ℝ) • (Δt • A)) ((Δt - τ) • A) :=
    ((Commute.refl A).smul_left Δt).smul_left _ |>.smul_right (Δt - τ)
  rw [ltiTransition_def, ltiTransition_def, zohA_eq_exp, htime, add_smul, mul_smul,
    Matrix.exp_add_of_commute _ _ hcomm, Nat.cast_smul_eq_nsmul ℝ (N - 1 - k) (Δt • A),
    Matrix.exp_nsmul]

private theorem intervalIntegral_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) using 1
      ext t; simp [Finset.sum_apply]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hs,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private theorem matrixIntervalIntegral_mul_left_right [Fintype n]
    (P Q : Matrix n n ℝ) {F : ℝ → Matrix n n ℝ} {a b : ℝ}
    (hF : ∀ i j, IntervalIntegrable (fun s ↦ F s i j) volume a b) :
    matrixIntervalIntegral (fun s ↦ P * F s * Q) a b = P * matrixIntervalIntegral F a b * Q := by
  ext i j
  rw [matrixIntervalIntegral_apply]
  have hexp : ∀ M : Matrix n n ℝ,
      (P * M * Q) i j = ∑ p : n, ∑ q : n, P i p * (M p q * Q q j) := fun M ↦ by
    simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  simp_rw [hexp, matrixIntervalIntegral_apply]
  have hinner : ∀ p : n, (∫ s in a..b, ∑ q : n, P i p * (F s p q * Q q j)) =
      ∑ q : n, P i p * ((∫ s in a..b, F s p q) * Q q j) := fun p ↦ by
    rw [intervalIntegral_finset_sum_local Finset.univ
      fun q _ ↦ ((hF p q).mul_const (Q q j)).const_mul (P i p)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have hint : ∀ p : n, IntervalIntegrable
      (fun s ↦ ∑ q : n, P i p * (F s p q * Q q j)) volume a b := fun p ↦ by
    convert IntervalIntegrable.sum Finset.univ
      fun q _ ↦ ((hF p q).mul_const (Q q j)).const_mul (P i p) using 1
    ext s; simp [Finset.sum_apply]
  rw [intervalIntegral_finset_sum_local Finset.univ fun p _ ↦ hint p]
  exact Finset.sum_congr rfl fun p _ ↦ hinner p

/-- **Exact zero-order-hold continuous-to-discrete covariance consistency**:
  for every $N \in \mathbb{N}$ and $\Delta t \in \mathbb{R}$,
  $V_N(A_d(\Delta t), \Sigma_d(\Delta t)) = V_{N \Delta t}(A, \Sigma)$. -/
theorem discreteTerminalCovariance_zoh_eq_ltiTerminalCovariance [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℝ) (Δt : ℝ) (N : ℕ) :
    discreteTerminalCovariance (zohA A Δt) (zohSigma A S Δt) N =
      ltiTerminalCovariance A S ((N : ℝ) * Δt) := by
  have hcont_full : Continuous
      (fun s ↦ ltiTransition A ((N : ℝ) * Δt) s * S * (ltiTransition A ((N : ℝ) * Δt) s)ᵀ) := by
    have := continuous_ltiTransition A ((N : ℝ) * Δt); fun_prop
  have hcont_step : Continuous
      (fun τ ↦ ltiTransition A Δt τ * S * (ltiTransition A Δt τ)ᵀ) := by
    have := continuous_ltiTransition A Δt; fun_prop
  ext i j
  rw [discreteTerminalCovariance_def, Matrix.sum_apply, ltiTerminalCovariance_def,
    terminalCovariance_def, matrixIntervalIntegral_apply]
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ ↦ (k : ℝ) * Δt) (n := N)
    (f := fun s ↦ (ltiTransition A ((N : ℝ) * Δt) s * S *
      (ltiTransition A ((N : ℝ) * Δt) s)ᵀ) i j)
    (fun k _ ↦ intervalIntegrable_matrix_entries_of_continuous hcont_full _ _ i j)
  simp only [Nat.cast_zero, zero_mul] at hadj
  rw [← hadj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  have hshift := intervalIntegral.integral_comp_add_left
    (f := fun s ↦ (ltiTransition A ((N : ℝ) * Δt) s * S *
      (ltiTransition A ((N : ℝ) * Δt) s)ᵀ) i j)
    ((k : ℝ) * Δt) (a := (0 : ℝ)) (b := Δt)
  have hlim : (k : ℝ) * Δt + Δt = ((k + 1 : ℕ) : ℝ) * Δt := by push_cast; ring
  rw [add_zero, hlim] at hshift
  rw [← hshift]
  have hpt : ∀ τ : ℝ,
      ltiTransition A ((N : ℝ) * Δt) ((k : ℝ) * Δt + τ) * S *
        (ltiTransition A ((N : ℝ) * Δt) ((k : ℝ) * Δt + τ))ᵀ =
      (zohA A Δt) ^ (N - 1 - k) * (ltiTransition A Δt τ * S * (ltiTransition A Δt τ)ᵀ) *
        ((zohA A Δt) ^ (N - 1 - k))ᵀ := fun τ ↦ by
    rw [ltiTransition_add_shift A hkN Δt τ, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hmat := matrixIntervalIntegral_mul_left_right
    ((zohA A Δt) ^ (N - 1 - k)) ((zohA A Δt) ^ (N - 1 - k))ᵀ
    (intervalIntegrable_matrix_entries_of_continuous hcont_step 0 Δt)
  have hentry := congrFun (congrFun hmat i) j
  rw [matrixIntervalIntegral_apply] at hentry
  rw [zohSigma_def, ltiTerminalCovariance_def, terminalCovariance_def, ← hentry]
  exact intervalIntegral.integral_congr fun τ _ ↦ by rw [hpt τ]

private theorem continuous_toEuclideanLin_apply_const_local [Finite n] [Fintype m] [DecidableEq m]
    {F : ℝ → Matrix n m ℝ} (hF : Continuous F) (v : EuclideanSpace ℝ m) :
    Continuous (fun s ↦ (F s).toEuclideanLin v) := by
  have := Fintype.ofFinite n
  rw [← (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).comp_continuous_iff]
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun s ↦ ∑ j : m, F s i j * v.ofLp j)
  exact continuous_finsetSum Finset.univ fun j _ ↦
    (((continuous_apply j).comp ((continuous_apply i).comp hF)).mul continuous_const)

/-- **Exact zero-order-hold continuous-to-discrete mean-shift consistency**:
  for $\Delta t > 0$, the discrete terminal mean shift under control sequence $U$ coincides with
  the continuous-time LTI terminal mean shift under the piecewise-constant ZOH control. -/
theorem discreteTerminalMeanShift_zoh_eq_terminalMeanShift
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Δt : ℝ} (hΔt : 0 < Δt) (N : ℕ)
    (U : ℕ → EuclideanSpace ℝ m) :
    discreteTerminalMeanShift (zohA A Δt) (zohB A B Δt) N U =
      terminalMeanShift (ltiTransition A) B ((N : ℝ) * Δt) (piecewiseConstControl Δt N U) := by
  let f : ℝ → EuclideanSpace ℝ n := fun s ↦
    (ltiTransition A ((N : ℝ) * Δt) s * B).toEuclideanLin (piecewiseConstControl Δt N U s)
  let g : ℕ → ℝ → EuclideanSpace ℝ n := fun k s ↦
    (ltiTransition A ((N : ℝ) * Δt) s * B).toEuclideanLin (U k)
  have hstep_eq : ∀ k < N, ∀ s ∈ Ioo ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt), f s = g k s :=
    fun k hk s hs ↦ by
      dsimp only [f, g]
      rw [piecewiseConstControl_eq_of_mem_Ico hΔt hk U ⟨hs.1.le, hs.2⟩]
  have hstep_cont : ∀ k : ℕ, Continuous (g k) := fun k ↦ by
    have hψ : Continuous (fun s ↦ ltiTransition A ((N : ℝ) * Δt) s * B) := by
      have := continuous_ltiTransition A ((N : ℝ) * Δt); fun_prop
    exact continuous_toEuclideanLin_apply_const_local hψ (U k)
  have hle : ∀ k : ℕ, (k : ℝ) * Δt ≤ ((k + 1 : ℕ) : ℝ) * Δt := fun k ↦ by
    have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    exact mul_le_mul_of_nonneg_right this hΔt.le
  have hne : ∀ k : ℕ, ∀ᵐ s : ℝ ∂volume, s ≠ ((k + 1 : ℕ) : ℝ) * Δt := fun k ↦
    ae_iff.mpr (by simp)
  have hstep_int : ∀ k < N,
      IntervalIntegrable f volume ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt) := by
    intro k hk
    refine ((hstep_cont k).intervalIntegrable _ _).congr_ae ?_
    rw [uIoc_of_le (hle k), Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    exact (hne k).mono fun s hs hmem ↦ (hstep_eq k hk s ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩).symm
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ ↦ (k : ℝ) * Δt) (n := N) (f := f) hstep_int
  simp only [Nat.cast_zero, zero_mul] at hadj
  rw [discreteTerminalMeanShift_def, terminalMeanShift_def]
  change ∑ k ∈ Finset.range N, ((zohA A Δt) ^ (N - 1 - k) * zohB A B Δt).toEuclideanLin (U k) =
    ∫ s in (0 : ℝ)..((N : ℝ) * Δt), f s
  rw [← hadj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  have hcongr : (∫ s in ((k : ℝ) * Δt)..(((k + 1 : ℕ) : ℝ) * Δt), f s) =
      ∫ s in ((k : ℝ) * Δt)..(((k + 1 : ℕ) : ℝ) * Δt), g k s := by
    refine intervalIntegral.integral_congr_ae ?_
    exact (hne k).mono fun s hs hmem ↦ by
      rw [uIoc_of_le (hle k)] at hmem
      exact hstep_eq k hkN s ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩
  rw [hcongr]
  have hshift := intervalIntegral.integral_comp_add_left (f := g k) ((k : ℝ) * Δt)
    (a := (0 : ℝ)) (b := Δt)
  have hlim : (k : ℝ) * Δt + Δt = ((k + 1 : ℕ) : ℝ) * Δt := by push_cast; ring
  rw [add_zero, hlim] at hshift
  rw [← hshift]
  have hcont_step_mat : Continuous (fun τ : ℝ ↦ ltiTransition A Δt τ * B) := by
    have := continuous_ltiTransition A Δt; fun_prop
  have hcont_step_vec : Continuous (fun τ : ℝ ↦ (ltiTransition A Δt τ * B).toEuclideanLin (U k)) :=
    continuous_toEuclideanLin_apply_const_local hcont_step_mat (U k)
  let L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) ((zohA A Δt) ^ (N - 1 - k))
  have hpt : (fun τ : ℝ ↦ g k ((k : ℝ) * Δt + τ)) =
      fun τ ↦ L ((ltiTransition A Δt τ * B).toEuclideanLin (U k)) := by
    funext τ
    dsimp only [g, L]
    rw [ltiTransition_add_shift A hkN Δt τ, Matrix.mul_assoc, toEuclideanLin_mul,
      LinearMap.comp_apply]
    rfl
  rw [hpt, L.intervalIntegral_comp_comm (hcont_step_vec.intervalIntegrable 0 Δt)]
  rw [toEuclideanLin_mul, LinearMap.comp_apply]
  change L ((zohB A B Δt).toEuclideanLin (U k)) =
    L (∫ τ in (0 : ℝ)..Δt, (ltiTransition A Δt τ * B).toEuclideanLin (U k))
  congr 1
  ext i
  have hproj := (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ).intervalIntegral_comp_comm
    (hcont_step_vec.intervalIntegrable (μ := volume) 0 Δt)
  change ((zohB A B Δt).toEuclideanLin (U k)).ofLp i =
    (EuclideanSpace.proj i) (∫ τ in (0 : ℝ)..Δt, (ltiTransition A Δt τ * B).toEuclideanLin (U k))
  rw [← hproj]
  have hentry_int : ∀ j : m,
      IntervalIntegrable (fun τ : ℝ ↦ (ltiTransition A Δt τ * B) i j * (U k).ofLp j)
        volume 0 Δt := fun j ↦
    (((continuous_apply j).comp ((continuous_apply i).comp hcont_step_mat)).mul
      continuous_const).intervalIntegrable 0 Δt
  have hfun_eq : (fun τ : ℝ ↦ (EuclideanSpace.proj i)
        ((ltiTransition A Δt τ * B).toEuclideanLin (U k))) =
      fun τ ↦ ∑ j : m, (ltiTransition A Δt τ * B) i j * (U k).ofLp j := by
    funext τ; rfl
  rw [hfun_eq, intervalIntegral_finset_sum_local Finset.univ fun j _ ↦ hentry_int j]
  change ∑ j : m, zohB A B Δt i j * (U k).ofLp j = _
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zohB_apply, intervalIntegral.integral_mul_const]

/-- **Exact zero-order-hold continuous-to-discrete terminal state law consistency**:
  for $\Delta t > 0$, the discrete-time Gaussian terminal state law under ZOH matrices
  $(A_d(\Delta t), B_d(\Delta t), \Sigma_d(\Delta t))$ coincides identically with the
  continuous-time LTI terminal state law under the piecewise-constant ZOH control. -/
theorem discreteTerminalStateLaw_zoh_eq_terminalStateLaw
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n)
    {Δt : ℝ} (hΔt : 0 < Δt) (N : ℕ) (U : ℕ → EuclideanSpace ℝ m) :
    discreteTerminalStateLaw (zohA A Δt) (zohB A B Δt) (zohSigma A S Δt) x₀ N U =
      terminalStateLaw (ltiTransition A) B S ((N : ℝ) * Δt) x₀ (piecewiseConstControl Δt N U) := by
  rw [discreteTerminalStateLaw_def, terminalStateLaw_def, zohA_pow,
    discreteTerminalMeanShift_zoh_eq_terminalMeanShift A B hΔt N U,
    discreteTerminalCovariance_zoh_eq_ltiTerminalCovariance A S Δt N, ltiTerminalCovariance_def]

/-- **Exact zero-order-hold continuous-to-discrete terminal halfspace probability consistency**:
  for $\Delta t > 0$, the discrete-time and continuous-time terminal halfspace probabilities
  coincide identically under piecewise-constant ZOH controls. -/
theorem discreteTerminalHalfspaceProb_zoh_eq_terminalHalfspaceProb
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n)
    {Δt : ℝ} (hΔt : 0 < Δt) (N : ℕ) (w : EuclideanSpace ℝ n) (a : ℝ)
    (U : ℕ → EuclideanSpace ℝ m) :
    discreteTerminalHalfspaceProb (zohA A Δt) (zohB A B Δt) (zohSigma A S Δt) x₀ N w a U =
      terminalHalfspaceProb (ltiTransition A) B S ((N : ℝ) * Δt) x₀ w a
        (piecewiseConstControl Δt N U) := by
  rw [discreteTerminalHalfspaceProb_def, terminalHalfspaceProb_def,
    discreteTerminalStateLaw_zoh_eq_terminalStateLaw A B S x₀ hΔt N U]

end ZOHDiscretization

/-! ## Section 2: Matrix-Exponential ODE Helpers and Van Loan Block Identities -/

section VanLoanBlocks
variable {n m : Type*}

open scoped Matrix.Norms.Operator in
private theorem hasDerivAt_exp_smul_entry {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (t : ℝ) (i j : α) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • M)) i j)
      ((NormedSpace.exp (t • M) * M) i j) t := by
  let eval : Matrix α α ℝ →L[ℝ] ℝ :=
    ({ toFun := fun X ↦ X i j
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : Matrix α α ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
  exact eval.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const M t)

open scoped Matrix.Norms.Operator in
private theorem hasDerivAt_exp_smul_entry' {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (t : ℝ) (i j : α) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • M)) i j)
      ((M * NormedSpace.exp (t • M)) i j) t := by
  let eval : Matrix α α ℝ →L[ℝ] ℝ :=
    ({ toFun := fun X ↦ X i j
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : Matrix α α ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
  exact eval.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' M t)

open scoped Matrix.Norms.Operator in
private theorem continuous_exp_smul {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • M)) :=
  NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private theorem eq_exp_smul_of_hasDerivAt_right {α : Type*} [Fintype α] [DecidableEq α]
    (V : Matrix α α ℝ) (G : ℝ → Matrix α α ℝ) (hG0 : G 0 = 1)
    (hGd : ∀ t i j, HasDerivAt (fun s ↦ G s i j) ((G t * V) i j) t) (T : ℝ) :
    G T = NormedSpace.exp (T • V) := by
  let E : ℝ → Matrix α α ℝ := fun t ↦ NormedSpace.exp (t • (-V))
  have hGE_deriv : ∀ t i j, HasDerivAt (fun s ↦ (G s * E s) i j) 0 t := by
    intro t i j
    have hsum : HasDerivAt (fun s ↦ ∑ k : α, G s i k * E s k j)
        (∑ k : α, ((G t * V) i k * E t k j + G t i k * ((-V) * E t) k j)) t :=
      HasDerivAt.fun_sum fun k _ ↦ (hGd t i k).mul (hasDerivAt_exp_smul_entry' (-V) t k j)
    have hzero : (∑ k : α, ((G t * V) i k * E t k j + G t i k * ((-V) * E t) k j)) = 0 := by
      rw [Finset.sum_add_distrib]
      change ((G t * V) * E t + G t * ((-V) * E t)) i j = 0
      rw [neg_mul, mul_neg, ← Matrix.mul_assoc, add_neg_cancel, Matrix.zero_apply]
    have hfun : (fun s ↦ (G s * E s) i j) = fun s ↦ ∑ k : α, G s i k * E s k j :=
      funext fun s ↦ Matrix.mul_apply
    rw [hfun, ← hzero]
    exact hsum
  have hGE_one : G T * E T = 1 := by
    ext i j
    have hconst := is_const_of_deriv_eq_zero
      (fun t ↦ (hGE_deriv t i j).differentiableAt)
      (fun t ↦ (hGE_deriv t i j).deriv) T 0
    rw [hconst, hG0]
    simp [E]
  have hE_inv : E T * NormedSpace.exp (T • V) = 1 := by
    dsimp only [E]
    have hcomm : Commute (T • (-V)) (T • V) := by simp [smul_neg]
    rw [← Matrix.exp_add_of_commute _ _ hcomm, smul_neg, neg_add_cancel, NormedSpace.exp_zero]
  calc G T = G T * 1 := (Matrix.mul_one _).symm
    _ = G T * (E T * NormedSpace.exp (T • V)) := by rw [hE_inv]
    _ = (G T * E T) * NormedSpace.exp (T • V) := (Matrix.mul_assoc _ _ _).symm
    _ = NormedSpace.exp (T • V) := by rw [hGE_one, Matrix.one_mul]

private theorem eq_exp_smul_of_hasDerivAt_left {α : Type*} [Fintype α] [DecidableEq α]
    (V : Matrix α α ℝ) (G : ℝ → Matrix α α ℝ) (hG0 : G 0 = 1)
    (hGd : ∀ t i j, HasDerivAt (fun s ↦ G s i j) ((V * G t) i j) t) (T : ℝ) :
    G T = NormedSpace.exp (T • V) := by
  let E : ℝ → Matrix α α ℝ := fun t ↦ NormedSpace.exp (t • (-V))
  have hEG_deriv : ∀ t i j, HasDerivAt (fun s ↦ (E s * G s) i j) 0 t := by
    intro t i j
    have hsum : HasDerivAt (fun s ↦ ∑ k : α, E s i k * G s k j)
        (∑ k : α, ((E t * (-V)) i k * G t k j + E t i k * (V * G t) k j)) t :=
      HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_exp_smul_entry (-V) t i k).mul (hGd t k j)
    have hzero : (∑ k : α, ((E t * (-V)) i k * G t k j + E t i k * (V * G t) k j)) = 0 := by
      rw [Finset.sum_add_distrib]
      change ((E t * (-V)) * G t + E t * (V * G t)) i j = 0
      rw [mul_neg, neg_mul, Matrix.mul_assoc, neg_add_cancel, Matrix.zero_apply]
    have hfun : (fun s ↦ (E s * G s) i j) = fun s ↦ ∑ k : α, E s i k * G s k j :=
      funext fun s ↦ Matrix.mul_apply
    rw [hfun, ← hzero]
    exact hsum
  have hEG_one : E T * G T = 1 := by
    ext i j
    have hconst := is_const_of_deriv_eq_zero
      (fun t ↦ (hEG_deriv t i j).differentiableAt)
      (fun t ↦ (hEG_deriv t i j).deriv) T 0
    rw [hconst, hG0]
    simp [E]
  have hE_inv : NormedSpace.exp (T • V) * E T = 1 := by
    dsimp only [E]
    have hcomm : Commute (T • V) (T • (-V)) := by simp [smul_neg]
    rw [← Matrix.exp_add_of_commute _ _ hcomm, smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  calc G T = 1 * G T := (Matrix.one_mul _).symm
    _ = (NormedSpace.exp (T • V) * E T) * G T := by rw [hE_inv]
    _ = NormedSpace.exp (T • V) * (E T * G T) := Matrix.mul_assoc _ _ _
    _ = NormedSpace.exp (T • V) := by rw [hEG_one, Matrix.mul_one]

/-- Exact identity $A B_d(\Delta t) = (A_d(\Delta t) - I) B$ for the zero-order-hold input
  matrix. -/
theorem mul_zohB_eq_sub_one_mul [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Δt : ℝ) :
    A * zohB A B Δt = (zohA A Δt - 1) * B := by
  have hcont_exp : Continuous (fun τ : ℝ ↦ NormedSpace.exp (τ • A)) := continuous_exp_smul A
  have hcont_B : Continuous (fun τ : ℝ ↦ NormedSpace.exp (τ • A) * B) := by fun_prop
  have hcont_AB : Continuous (fun τ : ℝ ↦ A * NormedSpace.exp (τ • A) * B) := by fun_prop
  ext i j
  rw [zohB_eq_integral_exp, Matrix.mul_apply]
  simp_rw [Matrix.of_apply]
  have hint : ∀ k : n,
      IntervalIntegrable (fun τ : ℝ ↦ A i k * (NormedSpace.exp (τ • A) * B) k j) volume 0 Δt :=
    fun k ↦ (continuous_const.mul
      ((continuous_apply j).comp ((continuous_apply k).comp hcont_B))).intervalIntegrable 0 Δt
  have hleft : (∑ k : n, A i k * ∫ τ in (0 : ℝ)..Δt, (NormedSpace.exp (τ • A) * B) k j) =
      ∫ τ in (0 : ℝ)..Δt, (A * NormedSpace.exp (τ • A) * B) i j := by
    have hterm : ∀ k : n,
        A i k * (∫ τ in (0 : ℝ)..Δt, (NormedSpace.exp (τ • A) * B) k j) =
          ∫ τ in (0 : ℝ)..Δt, A i k * (NormedSpace.exp (τ • A) * B) k j := fun k ↦
      (intervalIntegral.integral_const_mul (A i k) _).symm
    simp_rw [hterm]
    rw [← intervalIntegral_finset_sum_local Finset.univ fun k _ ↦ hint k]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    change (A * (NormedSpace.exp (τ • A) * B)) i j = (A * NormedSpace.exp (τ • A) * B) i j
    rw [Matrix.mul_assoc]
  rw [hleft]
  have hderiv : ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A) * B) i j)
      ((A * NormedSpace.exp (τ • A) * B) i j) τ := fun τ ↦ by
    have hsum : HasDerivAt (fun s : ℝ ↦ ∑ k : n, (NormedSpace.exp (s • A)) i k * B k j)
        (∑ k : n, (A * NormedSpace.exp (τ • A)) i k * B k j) τ :=
      HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_exp_smul_entry' A τ i k).mul_const (B k j)
    have hfun : (fun s : ℝ ↦ (NormedSpace.exp (s • A) * B) i j) =
        fun s ↦ ∑ k : n, (NormedSpace.exp (s • A)) i k * B k j :=
      funext fun s ↦ Matrix.mul_apply
    have hval : (∑ k : n, (A * NormedSpace.exp (τ • A)) i k * B k j) =
        (A * NormedSpace.exp (τ • A) * B) i j := Matrix.mul_apply.symm
    rw [hfun, ← hval]
    exact hsum
  have hint_AB : IntervalIntegrable (fun τ : ℝ ↦ (A * NormedSpace.exp (τ • A) * B) i j)
      volume 0 Δt :=
    ((continuous_apply j).comp ((continuous_apply i).comp hcont_AB)).intervalIntegrable 0 Δt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ) hint_AB]
  rw [zohA_eq_exp, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.sub_mul,
    Matrix.one_mul, Matrix.sub_apply]

/-- Closed-form expression $B_d(\Delta t) = A^{-1} (A_d(\Delta t) - I) B$ when $A$ is
  nonsingular. -/
theorem zohB_eq_inv_mul_sub_one_mul [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A.det) (B : Matrix n m ℝ) (Δt : ℝ) :
    zohB A B Δt = A⁻¹ * (zohA A Δt - 1) * B := by
  calc zohB A B Δt = A⁻¹ * (A * zohB A B Δt) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]
    _ = A⁻¹ * (zohA A Δt - 1) * B := by rw [mul_zohB_eq_sub_one_mul, Matrix.mul_assoc]

/-- The Van Loan $(A_d, B_d)$ block matrix $\begin{bmatrix} A & B \\ 0 & 0 \end{bmatrix}$ on
  $n \oplus m$. -/
def vanLoanBlock (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks A B 0 0

/-- Unfolding lemma for `vanLoanBlock`. -/
theorem vanLoanBlock_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    vanLoanBlock A B = Matrix.fromBlocks A B 0 0 := by rfl

/-- **Van Loan $(A_d, B_d)$ block matrix exponential identity**:
  $$\exp\!\left(\Delta t \begin{bmatrix} A & B \\ 0 & 0 \end{bmatrix}\right)
    = \begin{bmatrix} A_d(\Delta t) & B_d(\Delta t) \\ 0 & I_m \end{bmatrix}.$$ -/
theorem exp_vanLoanBlock_eq [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Δt : ℝ) :
    NormedSpace.exp (Δt • vanLoanBlock A B) =
      Matrix.fromBlocks (zohA A Δt) (zohB A B Δt) 0 1 := by
  let V : Matrix (n ⊕ m) (n ⊕ m) ℝ := vanLoanBlock A B
  let G : ℝ → Matrix (n ⊕ m) (n ⊕ m) ℝ :=
    fun t ↦ Matrix.fromBlocks (zohA A t) (zohB A B t) 0 1
  have hcont_exp : Continuous (fun τ : ℝ ↦ NormedSpace.exp (τ • A)) := continuous_exp_smul A
  have hcont_B : Continuous (fun τ : ℝ ↦ NormedSpace.exp (τ • A) * B) := by fun_prop
  symm
  refine eq_exp_smul_of_hasDerivAt_right V G ?_ ?_ Δt
  · dsimp only [G]; rw [zohA_zero, zohB_zero, Matrix.fromBlocks_one]
  · intro t p q
    have hGV : G t * V = Matrix.fromBlocks (zohA A t * A) (zohA A t * B) 0 0 := by
      dsimp only [G, V]
      rw [vanLoanBlock_def, Matrix.fromBlocks_multiply]
      simp
    rw [hGV]
    cases p with
    | inl i =>
      cases q with
      | inl j =>
        simpa only [G, zohA_eq_exp, Matrix.fromBlocks_apply₁₁] using
          hasDerivAt_exp_smul_entry A t i j
      | inr j =>
        have hfun : (fun s : ℝ ↦ G s (Sum.inl i) (Sum.inr j)) =
            fun s ↦ ∫ τ in (0 : ℝ)..s, (NormedSpace.exp (τ • A) * B) i j := by
          funext s
          simp only [G, Matrix.fromBlocks_apply₁₂, zohB_eq_integral_exp, Matrix.of_apply]
        rw [hfun, Matrix.fromBlocks_apply₁₂, zohA_eq_exp]
        have hcont_ij : Continuous (fun τ : ℝ ↦ (NormedSpace.exp (τ • A) * B) i j) :=
          (continuous_apply j).comp ((continuous_apply i).comp hcont_B)
        exact intervalIntegral.integral_hasDerivAt_right (hcont_ij.intervalIntegrable 0 t)
          (hcont_ij.stronglyMeasurableAtFilter volume (𝓝 t)) hcont_ij.continuousAt
    | inr i =>
      cases q with
      | inl j =>
        simpa only [G, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] using
          hasDerivAt_const t (0 : ℝ)
      | inr j =>
        simpa only [G, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply] using
          hasDerivAt_const t ((1 : Matrix m m ℝ) i j)

/-! ## Section 3: Van Loan (1978) Covariance and Controllability Gramian Block Exponentials -/

/-- The Van Loan (1978) Gramian block matrix
  $$F(A, Q) = \begin{bmatrix} -A & Q \\ 0 & A^\top \end{bmatrix}$$
  on $n \oplus n$ whose exponential yields both $e^{T A}$ and the continuous-time Gramian
  $\int_0^T \Psi(T, s) Q \Psi(T, s)^\top \, ds$ in a single matrix exponential. -/
def vanLoanCovBlockMatrix (A Q : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (-A) Q 0 Aᵀ

/-- Unfolding lemma for `vanLoanCovBlockMatrix`. -/
theorem vanLoanCovBlockMatrix_def (A Q : Matrix n n ℝ) :
    vanLoanCovBlockMatrix A Q = Matrix.fromBlocks (-A) Q 0 Aᵀ := by rfl

/-- Change-of-variables equivalence $\int_0^T \Psi(T, s) Q \Psi(T, s)^\top \, ds =
  \int_0^T e^{\tau A} Q (e^{\tau A})^\top \, d\tau$. -/
private theorem matrixIntervalIntegral_ltiGramian_eq_exp [Fintype n] [DecidableEq n]
    (A Q : Matrix n n ℝ) (T : ℝ) :
    matrixIntervalIntegral (fun s ↦ ltiTransition A T s * Q * (ltiTransition A T s)ᵀ) 0 T =
      matrixIntervalIntegral
        (fun τ ↦ NormedSpace.exp (τ • A) * Q * (NormedSpace.exp (τ • A))ᵀ) 0 T := by
  ext i j
  rw [matrixIntervalIntegral_apply, matrixIntervalIntegral_apply]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun τ ↦ (NormedSpace.exp (τ • A) * Q * (NormedSpace.exp (τ • A))ᵀ) i j) T (a := (0 : ℝ))
    (b := T)
  simpa only [ltiTransition_def, sub_self, sub_zero] using hsub

/-- **Van Loan (1978) Gramian block matrix exponential identity** (Section 6(i) and Appendix C):
  $$\exp\!\left(T \begin{bmatrix} -A & Q \\ 0 & A^\top \end{bmatrix}\right)
    = \begin{bmatrix} e^{-T A} & e^{-T A} \int_0^T \Psi(T, s) Q \Psi(T, s)^\top \, ds \\
        0 & e^{T A^\top} \end{bmatrix}.$$ -/
theorem exp_vanLoanCovBlockMatrix_eq [Fintype n] [DecidableEq n]
    (A Q : Matrix n n ℝ) (T : ℝ) :
    NormedSpace.exp (T • vanLoanCovBlockMatrix A Q) =
      Matrix.fromBlocks (NormedSpace.exp (-(T • A)))
        (NormedSpace.exp (-(T • A)) *
          matrixIntervalIntegral (fun s ↦ ltiTransition A T s * Q * (ltiTransition A T s)ᵀ) 0 T)
        0 (NormedSpace.exp (T • Aᵀ)) := by
  let V : Matrix (n ⊕ n) (n ⊕ n) ℝ := vanLoanCovBlockMatrix A Q
  let J : ℝ → Matrix n n ℝ := fun t ↦
    matrixIntervalIntegral
      (fun τ ↦ NormedSpace.exp (τ • A) * Q * (NormedSpace.exp (τ • A))ᵀ) 0 t
  let G : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun t ↦
    Matrix.fromBlocks (NormedSpace.exp (t • (-A)))
      (NormedSpace.exp (t • (-A)) * J t) 0 (NormedSpace.exp (t • Aᵀ))
  have hcont_exp : Continuous (fun τ : ℝ ↦ NormedSpace.exp (τ • A)) := continuous_exp_smul A
  have hcont_int : Continuous
      (fun τ : ℝ ↦ NormedSpace.exp (τ • A) * Q * (NormedSpace.exp (τ • A))ᵀ) := by fun_prop
  have hG_eq : G T = NormedSpace.exp (T • V) := by
    refine eq_exp_smul_of_hasDerivAt_left V G ?_ ?_ T
    · have hJ0 : J 0 = 0 := by ext i j; simp [J, matrixIntervalIntegral_apply]
      dsimp only [G]
      rw [zero_smul, zero_smul, NormedSpace.exp_zero, hJ0, Matrix.mul_zero, Matrix.fromBlocks_one]
    · intro t p q
      have hVG : V * G t =
          Matrix.fromBlocks ((-A) * NormedSpace.exp (t • (-A)))
            ((-A) * (NormedSpace.exp (t • (-A)) * J t) + Q * NormedSpace.exp (t • Aᵀ))
            0 (Aᵀ * NormedSpace.exp (t • Aᵀ)) := by
        dsimp only [V, G]
        rw [vanLoanCovBlockMatrix_def, Matrix.fromBlocks_multiply]
        simp
      rw [hVG]
      cases p with
      | inl i =>
        cases q with
        | inl j =>
          simpa only [G, Matrix.fromBlocks_apply₁₁] using
            hasDerivAt_exp_smul_entry' (-A) t i j
        | inr j =>
          have hfun : (fun s : ℝ ↦ G s (Sum.inl i) (Sum.inr j)) =
              fun s ↦ ∑ k : n, (NormedSpace.exp (s • (-A))) i k * J s k j := by
            funext s; simp only [G, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply]
          have hJ_deriv : ∀ k : n, HasDerivAt (fun s : ℝ ↦ J s k j)
              ((NormedSpace.exp (t • A) * Q * (NormedSpace.exp (t • A))ᵀ) k j) t := fun k ↦ by
            have hcont_kj : Continuous
                (fun τ : ℝ ↦ (NormedSpace.exp (τ • A) * Q * (NormedSpace.exp (τ • A))ᵀ) k j) :=
              (continuous_apply j).comp ((continuous_apply k).comp hcont_int)
            simpa only [J, matrixIntervalIntegral_apply] using
              intervalIntegral.integral_hasDerivAt_right (hcont_kj.intervalIntegrable 0 t)
                (hcont_kj.stronglyMeasurableAtFilter volume (𝓝 t)) hcont_kj.continuousAt
          have hsum : HasDerivAt (fun s : ℝ ↦ ∑ k : n, (NormedSpace.exp (s • (-A))) i k * J s k j)
              (∑ k : n, (((-A) * NormedSpace.exp (t • (-A))) i k * J t k j +
                (NormedSpace.exp (t • (-A))) i k *
                  (NormedSpace.exp (t • A) * Q * (NormedSpace.exp (t • A))ᵀ) k j)) t :=
            HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_exp_smul_entry' (-A) t i k).mul (hJ_deriv k)
          have hcancel : NormedSpace.exp (t • (-A)) * NormedSpace.exp (t • A) = 1 := by
            have hcomm : Commute (t • (-A)) (t • A) := by simp [smul_neg]
            rw [← Matrix.exp_add_of_commute _ _ hcomm, smul_neg, neg_add_cancel,
              NormedSpace.exp_zero]
          have hexpT : (NormedSpace.exp (t • A))ᵀ = NormedSpace.exp (t • Aᵀ) := by
            rw [← Matrix.exp_transpose, Matrix.transpose_smul]
          have hval : (∑ k : n, (((-A) * NormedSpace.exp (t • (-A))) i k * J t k j +
              (NormedSpace.exp (t • (-A))) i k *
                (NormedSpace.exp (t • A) * Q * (NormedSpace.exp (t • A))ᵀ) k j)) =
              ((-A) * (NormedSpace.exp (t • (-A)) * J t) + Q * NormedSpace.exp (t • Aᵀ)) i j := by
            rw [Finset.sum_add_distrib]
            change (((-A) * NormedSpace.exp (t • (-A))) * J t +
              NormedSpace.exp (t • (-A)) *
                (NormedSpace.exp (t • A) * Q * (NormedSpace.exp (t • A))ᵀ)) i j = _
            rw [Matrix.mul_assoc (-A), ← Matrix.mul_assoc (NormedSpace.exp (t • (-A))),
              ← Matrix.mul_assoc (NormedSpace.exp (t • (-A))), hcancel, Matrix.one_mul, hexpT]
          rw [hfun, Matrix.fromBlocks_apply₁₂, ← hval]
          exact hsum
      | inr i =>
        cases q with
        | inl j =>
          simpa only [G, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] using
            hasDerivAt_const t (0 : ℝ)
        | inr j =>
          simpa only [G, Matrix.fromBlocks_apply₂₂] using
            hasDerivAt_exp_smul_entry' Aᵀ t i j
  rw [← hG_eq]
  dsimp only [G, J]
  rw [smul_neg, matrixIntervalIntegral_ltiGramian_eq_exp]

/-- Extraction of $e^{T A}$ from the bottom-right block of the Van Loan Gramian block
  exponential: $(\exp(T F(A, Q))_{22})^\top = e^{T A} = A_d(T)$. -/
theorem vanLoanCovBlock_toBlocks₂₂_transpose_eq [Fintype n] [DecidableEq n]
    (A Q : Matrix n n ℝ) (T : ℝ) :
    (NormedSpace.exp (T • vanLoanCovBlockMatrix A Q)).toBlocks₂₂ᵀ = zohA A T := by
  rw [exp_vanLoanCovBlockMatrix_eq, Matrix.toBlocks_fromBlocks₂₂, ← Matrix.exp_transpose,
    Matrix.transpose_smul, Matrix.transpose_transpose, zohA_eq_exp]

/-- **Van Loan (1978) Gramian extraction formula**: multiplying the transposed bottom-right block
  by the top-right block of $\exp(T F(A, Q))$ recovers $\int_0^T \Psi(T, s) Q \Psi(T, s)^\top
  \, ds$. -/
theorem vanLoanCovBlock_gramian_eq [Fintype n] [DecidableEq n]
    (A Q : Matrix n n ℝ) (T : ℝ) :
    (NormedSpace.exp (T • vanLoanCovBlockMatrix A Q)).toBlocks₂₂ᵀ *
        (NormedSpace.exp (T • vanLoanCovBlockMatrix A Q)).toBlocks₁₂ =
      matrixIntervalIntegral (fun s ↦ ltiTransition A T s * Q * (ltiTransition A T s)ᵀ) 0 T := by
  rw [vanLoanCovBlock_toBlocks₂₂_transpose_eq, zohA_eq_exp, exp_vanLoanCovBlockMatrix_eq,
    Matrix.toBlocks_fromBlocks₁₂, ← Matrix.mul_assoc]
  have hcomm : Commute (T • A) (-(T • A)) := by simp
  rw [← Matrix.exp_add_of_commute _ _ hcomm, add_neg_cancel, NormedSpace.exp_zero, Matrix.one_mul]

/-- Van Loan block-exponential recovery of the LTI terminal covariance matrix $V_T$
  (Section 6(i)). -/
theorem vanLoanCovBlock_gramian_eq_ltiTerminalCovariance [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℝ) (T : ℝ) :
    (NormedSpace.exp (T • vanLoanCovBlockMatrix A S)).toBlocks₂₂ᵀ *
        (NormedSpace.exp (T • vanLoanCovBlockMatrix A S)).toBlocks₁₂ =
      ltiTerminalCovariance A S T := by
  rw [vanLoanCovBlock_gramian_eq, ltiTerminalCovariance_def, terminalCovariance_def]

/-- Van Loan block-exponential recovery of the ZOH per-step noise covariance $\Sigma_d(\Delta t)$
  (Appendix C). -/
theorem vanLoanCovBlock_gramian_eq_zohSigma [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℝ) (Δt : ℝ) :
    (NormedSpace.exp (Δt • vanLoanCovBlockMatrix A S)).toBlocks₂₂ᵀ *
        (NormedSpace.exp (Δt • vanLoanCovBlockMatrix A S)).toBlocks₁₂ =
      zohSigma A S Δt := by
  rw [zohSigma_def, vanLoanCovBlock_gramian_eq_ltiTerminalCovariance]

/-- Van Loan block-exponential recovery of the $M$-weighted LTI controllability Gramian $W_c^M$
  (Section 6(i)). -/
theorem vanLoanCovBlock_gramian_eq_ltiControllabilityGramian
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ) (T : ℝ) :
    (NormedSpace.exp (T • vanLoanCovBlockMatrix A (B * M⁻¹ * Bᵀ))).toBlocks₂₂ᵀ *
        (NormedSpace.exp (T • vanLoanCovBlockMatrix A (B * M⁻¹ * Bᵀ))).toBlocks₁₂ =
      ltiControllabilityGramian A B M T := by
  rw [vanLoanCovBlock_gramian_eq, ltiControllabilityGramian_def, controllabilityGramian_def]
  simp only [Matrix.mul_assoc]

/-- Van Loan block-exponential recovery of the Moore-Penrose $M^+$-weighted LTI controllability
  Gramian $W_c^{M^+}$ (Section 6(i) and Remark 1). -/
theorem vanLoanCovBlock_gramian_eq_ltiPseudoControllabilityGramian
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ) (T : ℝ) :
    (NormedSpace.exp (T • vanLoanCovBlockMatrix A (B * moorePenrosePseudoInv M * Bᵀ))).toBlocks₂₂ᵀ *
        (NormedSpace.exp
          (T • vanLoanCovBlockMatrix A (B * moorePenrosePseudoInv M * Bᵀ))).toBlocks₁₂ =
      ltiPseudoControllabilityGramian A B M T := by
  rw [vanLoanCovBlock_gramian_eq, ltiPseudoControllabilityGramian_def,
    pseudoControllabilityGramian_def]
  simp only [Matrix.mul_assoc]

end VanLoanBlocks

end Papers.arxiv_2510_17945
