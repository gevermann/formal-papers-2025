module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nurgül Gökgöz, "Generalized Chebyshev
   Acceleration", arXiv:2504.18465, https://arxiv.org/abs/2504.18465v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

/-!
# Section 1: Semi-Iterative Methods (`arXiv:2504.18465v1`)

This module formalizes Section 1 (*Semi-Iterative Methods*) of Nurgül Gökgöz,
*Generalized Chebyshev Acceleration* (`arXiv:2504.18465v1`, `chebyacc.tex:76–128`):

* The additive Jacobi decomposition $A = L + D + U$ where $L$ (`strictLowerPart`,
  `strictLowerPart_def`, `strictLowerPart_apply`) and $U$ (`strictUpperPart`,
  `strictUpperPart_def`, `strictUpperPart_apply`) are the strictly lower and strictly upper
  triangular parts of $A$ (`eq_strictLowerPart_add_diagPart_add_strictUpperPart`,
  `strictLowerPart_add_strictUpperPart`), and $D = \mathrm{diagPart}(A)$ is the diagonal matrix,
  together with the Jacobi iteration matrix $M = -D^{-1}(L + U) = A.\mathrm{jacobiMatrix}$
  (`jacobiMatrix_eq_neg_inv_diagPart_mul_add`), right-hand vector $\mathbf{g} = D^{-1}\mathbf{b}$
  (`jacobiRhs`, `jacobiRhs_def`), and splitting step (`jacobi_splittingStep_eq`,
  `chebyacc.tex:79`).
* Equation `(1.1)` (`\label{iteration}`, `chebyacc.tex:80–82`): the stationary iterative process
  $\mathbf{x}^{(m)} = M\mathbf{x}^{(m-1)} + \mathbf{g}$ (`stationaryIter`,
  `stationaryIter_zero`, `stationaryIter_succ`, `stationaryIter_eq_iterate_splittingStep`,
  `stationaryIter_eq_of_fixedPoint`) for $m \ge 1$.
* Equation `(1.2)` (`\label{relation}`, `chebyacc.tex:83–86`): the fixed-point equivalence
  $A\mathbf{x} = \mathbf{b} \iff \mathbf{x} = M\mathbf{x} + \mathbf{g}$ (`jacobi_fixedPoint_iff`)
  under invertible diagonal $D$.
* Equation `(1.3)` (`\label{error}`, `chebyacc.tex:87–90`): the error vector
  $\epsilon^{(m)} := \mathbf{x} - \mathbf{x}^{(m)}$ (`stationaryError`, `stationaryError_def`,
  `stationaryError_zero`) and its recurrences $\epsilon^{(m)} = M\epsilon^{(m-1)} =
  M^m\epsilon^{(0)}$ (`stationaryError_succ`, `stationaryError_eq_pow_mulVec`,
  `pow_mulVec_eigenvector`).
* Equation `(1.4)` (`\label{eigenvector}`, `chebyacc.tex:91–98`): eigenvector expansion
  $\epsilon^{(0)} = \sum_j \alpha_j \mathbf{v}_j \implies \epsilon^{(m)} = M^m\epsilon^{(0)} =
  \sum_j \alpha_j \lambda_j^m \mathbf{v}_j$ (`stationaryError_eq_sum_eigenvectors`), and the
  equivalence between error convergence $\epsilon^{(m)} \to 0$, spectral radius $\rho(M) < 1$
  (`forall_tendsto_stationaryError_zero_iff_spectralRadius_lt_one`), and $|\lambda_j| < 1$ for all
  $j$ (`forall_tendsto_pow_mulVec_zero_iff_forall_norm_lt_one`).
* Equations `(1.5)`–`(1.6)` (`\label{y}`, `chebyacc.tex:100–107`): the
  semi-iterative sequence $\mathbf{y}^{(m)} := \sum_{j=0}^m \nu_j(m)\mathbf{x}^{(j)}$
  (`semiIterativeSeq`, `semiIterativeSeq_def`) and the consistency condition
  $\sum_{j=0}^m \nu_j(m) = 1$ preserving the fixed point $\mathbf{x}^{(0)} = \mathbf{x}$
  (`semiIterativeSeq_of_fixedPoint`, `semiIterativeSeq_eq_of_fixedPoint`,
  `semiIterativeSeq_fixedPoint_iff_sum_eq_one`).
* Equation `(1.7)` (`\label{eta}`, `chebyacc.tex:108–128`): the semi-iterative error vector
  $\eta^{(m)} := \mathbf{x} - \mathbf{y}^{(m)}$ (`semiIterativeError`, `semiIterativeError_def`),
  the error identities $\eta^{(m)} = \sum_{j=0}^m \nu_j(m)(\mathbf{x} - \mathbf{x}^{(j)}) =
  \sum_{j=0}^m \nu_j(m) M^j\epsilon^{(0)}$ (`semiIterativeError_eq_sum_stationaryError`,
  `semiIterativeError_eq_sum_pow_mulVec`), the polynomial $p_m(\lambda) :=
  \sum_{j=0}^m \nu_j(m)\lambda^j$ (`semiIterativePoly`, `semiIterativePoly_def`,
  `eval_semiIterativePoly`, `eval_one_semiIterativePoly`, `aeval_semiIterativePoly`), the spectral
  expansion $\eta^{(m)} = \sum_j \alpha_j p_m(\lambda_j)\mathbf{v}_j = p_m(M)\epsilon^{(0)}$
  (`semiIterativeError_eq_aeval_mulVec`, `aeval_mulVec_eigenvector`,
  `semiIterativeError_eq_sum_eigenvectors`), and the operator-norm error bound
  $\|\eta^{(m)}\| = \|p_m(M)\epsilon^{(0)}\| \le \|p_m(M)\| \cdot \|\epsilon^{(0)}\|$
  (`norm_semiIterativeError_le`).
-/

public section

namespace Papers.arxiv_2504_18465

open Matrix Polynomial Filter Topology

/-! ### Jacobi decomposition $A = L + D + U$ and iteration data (`chebyacc.tex:79`) -/

section JacobiDecomposition

variable {I R K : Type*} [LinearOrder I]

/-- The strictly lower triangular part $L$ of a square matrix $A$, with entries $A_{ij}$ for
$j < i$ and $0$ otherwise (`chebyacc.tex:79`). Related to `Matrix.strictLowerNegPart` by
$L = -(-L)$. -/
def strictLowerPart [AddGroup R] (A : Matrix I I R) : Matrix I I R :=
  -A.strictLowerNegPart

/-- Definitional expansion of `strictLowerPart`. -/
theorem strictLowerPart_def [AddGroup R] (A : Matrix I I R) :
    strictLowerPart A = -A.strictLowerNegPart := by
  rfl

/-- Entrywise formula for `strictLowerPart`. -/
@[simp]
theorem strictLowerPart_apply [AddGroup R] (A : Matrix I I R) (i j : I) :
    strictLowerPart A i j = if j < i then A i j else 0 := by
  change -(A.strictLowerNegPart i j) = _
  rw [strictLowerNegPart_apply]
  split_ifs <;> simp

/-- The strictly upper triangular part $U$ of a square matrix $A$, with entries $A_{ij}$ for
$i < j$ and $0$ otherwise (`chebyacc.tex:79`). Related to `Matrix.strictUpperNegPart` by
$U = -(-U)$. -/
def strictUpperPart [AddGroup R] (A : Matrix I I R) : Matrix I I R :=
  -A.strictUpperNegPart

/-- Definitional expansion of `strictUpperPart`. -/
theorem strictUpperPart_def [AddGroup R] (A : Matrix I I R) :
    strictUpperPart A = -A.strictUpperNegPart := by
  rfl

/-- Entrywise formula for `strictUpperPart`. -/
@[simp]
theorem strictUpperPart_apply [AddGroup R] (A : Matrix I I R) (i j : I) :
    strictUpperPart A i j = if i < j then A i j else 0 := by
  change -(A.strictUpperNegPart i j) = _
  rw [strictUpperNegPart_apply]
  split_ifs <;> simp

/-- Additive Jacobi decomposition $A = L + D + U$ into strictly lower triangular part $L$,
diagonal part $D$, and strictly upper triangular part $U$ (`chebyacc.tex:79`). -/
theorem eq_strictLowerPart_add_diagPart_add_strictUpperPart [AddCommGroup R]
    (A : Matrix I I R) :
    A = strictLowerPart A + A.diagPart + strictUpperPart A := by
  rw [strictLowerPart_def, strictUpperPart_def]
  calc
    A = A.diagPart - A.strictLowerNegPart - A.strictUpperNegPart :=
      A.eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart
    _ = -A.strictLowerNegPart + A.diagPart + -A.strictUpperNegPart := by abel

/-- Sum of the strictly lower and strictly upper triangular parts equals $A - D$
(`chebyacc.tex:79`). -/
theorem strictLowerPart_add_strictUpperPart [AddCommGroup R] (A : Matrix I I R) :
    strictLowerPart A + strictUpperPart A = A - A.diagPart := by
  rw [strictLowerPart_def, strictUpperPart_def, ← neg_add, ← A.diagPart_sub_self_eq_add, neg_sub]

/-- The canonical Jacobi iteration matrix `A.jacobiMatrix` coincides with
$M = -D^{-1}(L + U)$ (`chebyacc.tex:79`). -/
theorem jacobiMatrix_eq_neg_inv_diagPart_mul_add [Fintype I] [CommRing R] (A : Matrix I I R) :
    A.jacobiMatrix = -A.diagPart⁻¹ * (strictLowerPart A + strictUpperPart A) := by
  rw [jacobiMatrix_def, strictLowerPart_add_strictUpperPart, neg_mul, ← mul_neg, neg_sub]

/-- The Jacobi right-hand vector $\mathbf{g} = D^{-1}\mathbf{b}$ (`chebyacc.tex:79`). -/
noncomputable def jacobiRhs [Fintype I] [CommRing R] (A : Matrix I I R) (b : I → R) : I → R :=
  A.diagPart⁻¹ *ᵥ b

/-- Definitional expansion of `jacobiRhs`. -/
theorem jacobiRhs_def [Fintype I] [CommRing R] (A : Matrix I I R) (b : I → R) :
    jacobiRhs A b = A.diagPart⁻¹ *ᵥ b := by
  rfl

/-- One step of the canonical Jacobi splitting `Matrix.splittingStep A.diagPart (A.diagPart - A)`
is $M\mathbf{x} + \mathbf{g}$ (`chebyacc.tex:79–81`). -/
theorem jacobi_splittingStep_eq [Fintype I] [CommRing R] (A : Matrix I I R) (b x : I → R) :
    splittingStep A.diagPart (A.diagPart - A) b x = A.jacobiMatrix *ᵥ x + jacobiRhs A b := by
  rw [splittingStep_eq_splittingIterMatrix_mulVec_add, splittingIterMatrix_def,
    jacobiMatrix_def, jacobiRhs_def]

/-- Equation `(1.2)` (`\label{relation}`, `chebyacc.tex:83–86`): for a matrix $A$ with nonzero
diagonal entries, $\mathbf{x}$ solves $A\mathbf{x} = \mathbf{b}$ if and only if
$\mathbf{x} = M\mathbf{x} + \mathbf{g}$ where $M = A.\mathrm{jacobiMatrix}$ and
$\mathbf{g} = \mathrm{jacobiRhs}(A, \mathbf{b})$. -/
theorem jacobi_fixedPoint_iff [Fintype I] [Field K] {A : Matrix I I K}
    (hdiag : ∀ i : I, A i i ≠ 0) (b x : I → K) :
    A.jacobiMatrix *ᵥ x + jacobiRhs A b = x ↔ A *ᵥ x = b := by
  rw [← jacobi_splittingStep_eq]
  exact splittingStep_fixed_iff (isMatrixSplitting_jacobi hdiag) b x

end JacobiDecomposition

/-! ### Stationary iterative method and error recurrence (Eqs. `(1.1)`–`(1.4)`) -/

section StationaryIteration

variable {I R : Type*} [Fintype I] [CommRing R]

/-- Equation `(1.1)` (`\label{iteration}`, `chebyacc.tex:80–82`): the stationary iterative
sequence $\mathbf{x}^{(m)}$ generated from initial guess $\mathbf{x}^{(0)} = \mathbf{x}_0$ by
$\mathbf{x}^{(m)} = M\mathbf{x}^{(m-1)} + \mathbf{g}$ for $m \ge 1$. -/
def stationaryIter (M : Matrix I I R) (g x₀ : I → R) : ℕ → I → R
  | 0 => x₀
  | m + 1 => M *ᵥ stationaryIter M g x₀ m + g

/-- At step $0$, `stationaryIter` returns the initial guess $\mathbf{x}_0$. -/
@[simp]
theorem stationaryIter_zero (M : Matrix I I R) (g x₀ : I → R) :
    stationaryIter M g x₀ 0 = x₀ := by
  rfl

/-- At step $m + 1$, `stationaryIter` applies the affine map $\mathbf{v} \mapsto M\mathbf{v} +
\mathbf{g}$ (Equation `(1.1)`, `chebyacc.tex:80–82`). -/
@[simp]
theorem stationaryIter_succ (M : Matrix I I R) (g x₀ : I → R) (m : ℕ) :
    stationaryIter M g x₀ (m + 1) = M *ᵥ stationaryIter M g x₀ m + g := by
  rfl

/-- For the Jacobi splitting $M = A.\mathrm{jacobiMatrix}$ and $\mathbf{g} = D^{-1}\mathbf{b}$,
`stationaryIter` coincides with functional iteration of `Matrix.splittingStep`. -/
theorem stationaryIter_eq_iterate_splittingStep [DecidableEq I] (A : Matrix I I R)
    (b x₀ : I → R) (m : ℕ) :
    stationaryIter A.jacobiMatrix (A.diagPart⁻¹ *ᵥ b) x₀ m =
      (splittingStep A.diagPart (A.diagPart - A) b)^[m] x₀ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [stationaryIter_succ, ih, Function.iterate_succ_apply',
      splittingStep_eq_splittingIterMatrix_mulVec_add, splittingIterMatrix_def, jacobiMatrix_def]

/-- If the initial guess is a fixed point $\mathbf{x}^{(0)} = \mathbf{x}$ satisfying
$M\mathbf{x} + \mathbf{g} = \mathbf{x}$ (Eq. `(1.2)`), then every subsequent iterate equals
$\mathbf{x}$ (`chebyacc.tex:104`). -/
theorem stationaryIter_eq_of_fixedPoint {M : Matrix I I R} {g x : I → R}
    (hx : M *ᵥ x + g = x) (m : ℕ) :
    stationaryIter M g x m = x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [stationaryIter_succ, ih, hx]

/-- The error vector $\epsilon^{(m)} := \mathbf{x} - \mathbf{x}^{(m)}$ of the stationary iterative
process (`chebyacc.tex:87`). -/
def stationaryError (x : I → R) (M : Matrix I I R) (g x₀ : I → R) (m : ℕ) : I → R :=
  x - stationaryIter M g x₀ m

/-- Definitional expansion of `stationaryError`. -/
theorem stationaryError_def (x : I → R) (M : Matrix I I R) (g x₀ : I → R) (m : ℕ) :
    stationaryError x M g x₀ m = x - stationaryIter M g x₀ m := by
  rfl

/-- At $m = 0$, the initial error vector is $\epsilon^{(0)} = \mathbf{x} - \mathbf{x}_0$. -/
@[simp]
theorem stationaryError_zero (x : I → R) (M : Matrix I I R) (g x₀ : I → R) :
    stationaryError x M g x₀ 0 = x - x₀ := by
  rfl

/-- Equation `(1.3)` one-step error relation (`\label{error}`, `chebyacc.tex:88–90`): if
$\mathbf{x} = M\mathbf{x} + \mathbf{g}$, then $\epsilon^{(m+1)} = M\epsilon^{(m)}$. -/
theorem stationaryError_succ {M : Matrix I I R} {g x : I → R} (hx : M *ᵥ x + g = x)
    (x₀ : I → R) (m : ℕ) :
    stationaryError x M g x₀ (m + 1) = M *ᵥ stationaryError x M g x₀ m := by
  rw [stationaryError_def, stationaryError_def, stationaryIter_succ, mulVec_sub]
  calc
    x - (M *ᵥ stationaryIter M g x₀ m + g) =
        (M *ᵥ x + g) - (M *ᵥ stationaryIter M g x₀ m + g) := by rw [hx]
    _ = M *ᵥ x - M *ᵥ stationaryIter M g x₀ m := by abel

/-- Equation `(1.3)` closed-form error identity (`\label{error}`, `chebyacc.tex:88–90`): if
$\mathbf{x} = M\mathbf{x} + \mathbf{g}$, then $\epsilon^{(m)} = M^m\epsilon^{(0)}$ for all
$m \ge 0$. -/
theorem stationaryError_eq_pow_mulVec [DecidableEq I] {M : Matrix I I R} {g x : I → R}
    (hx : M *ᵥ x + g = x) (x₀ : I → R) (m : ℕ) :
    stationaryError x M g x₀ m = (M ^ m) *ᵥ stationaryError x M g x₀ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [stationaryError_succ hx, ih, mulVec_mulVec, ← pow_succ']

/-- Action of $M^m$ on an eigenvector $\mathbf{v}$ with $M\mathbf{v} = \lambda\mathbf{v}$:
$M^m\mathbf{v} = \lambda^m\mathbf{v}$. -/
theorem pow_mulVec_eigenvector [DecidableEq I] {M : Matrix I I R} {v : I → R} {μ : R}
    (hv : M *ᵥ v = μ • v) (m : ℕ) :
    (M ^ m) *ᵥ v = (μ ^ m) • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv, smul_smul, pow_succ]

/-- Equation `(1.4)` (`\label{eigenvector}`, `chebyacc.tex:92–95`): if the initial error
$\epsilon^{(0)}$ expands in eigenvectors $\mathbf{v}_j$ ($M\mathbf{v}_j = \lambda_j\mathbf{v}_j$)
as $\epsilon^{(0)} = \sum_{j \in s} \alpha_j \mathbf{v}_j$, then
$\epsilon^{(m)} = M^m\epsilon^{(0)} = \sum_{j \in s} (\alpha_j \lambda_j^m)\mathbf{v}_j$. -/
theorem stationaryError_eq_sum_eigenvectors {J : Type*} {M : Matrix I I R} {g x x₀ : I → R}
    (hx : M *ᵥ x + g = x) (s : Finset J) (α μ : J → R) (v : J → I → R)
    (hv : ∀ j ∈ s, M *ᵥ v j = μ j • v j)
    (he₀ : stationaryError x M g x₀ 0 = ∑ j ∈ s, α j • v j) (m : ℕ) :
    stationaryError x M g x₀ m = ∑ j ∈ s, (α j * μ j ^ m) • v j := by
  classical
  rw [stationaryError_eq_pow_mulVec hx, he₀, mulVec_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mulVec_smul, pow_mulVec_eigenvector (hv j hj), smul_smul]

end StationaryIteration

/-! ### Spectral convergence characterizations (`chebyacc.tex:91–98`) -/

section SpectralConvergence

variable {I : Type*} [Fintype I]

/-- Stationary error convergence criterion (`chebyacc.tex:91`): for a solution
$\mathbf{x} = M\mathbf{x} + \mathbf{g}$, the error vector $\epsilon^{(m)}$ converges to $0$ for
every initial guess $\mathbf{x}_0$ if and only if the spectral radius $\rho(M) < 1$. -/
theorem forall_tendsto_stationaryError_zero_iff_spectralRadius_lt_one
    {M : Matrix I I ℂ} {g x : I → ℂ} (hx : M *ᵥ x + g = x) :
    (∀ x₀ : I → ℂ, Tendsto (fun m : ℕ ↦ stationaryError x M g x₀ m) atTop (nhds 0)) ↔
      spectralRadius ℂ M < 1 := by
  classical
  rw [← forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one]
  constructor
  · intro h v
    have hv := h (x - v)
    have heq : (fun m : ℕ ↦ stationaryError x M g (x - v) m) =
        fun m : ℕ ↦ (M ^ m) *ᵥ v := by
      ext m
      rw [stationaryError_eq_pow_mulVec hx, stationaryError_zero, sub_sub_cancel]
    rwa [heq] at hv
  · intro h x₀
    have hx₀ := h (x - x₀)
    have heq : (fun m : ℕ ↦ stationaryError x M g x₀ m) =
        fun m : ℕ ↦ (M ^ m) *ᵥ (x - x₀) := by
      ext m
      rw [stationaryError_eq_pow_mulVec hx, stationaryError_zero]
    rwa [heq]

/-- Eigenbasis convergence equivalence (`chebyacc.tex:96`): when $\{\mathbf{v}_j\}_{j \in I}$ is a
basis of eigenvectors of $M$ with eigenvalues $\lambda_j$, $M^m\epsilon^{(0)} \to 0$ as
$m \to \infty$ for every initial error $\epsilon^{(0)}$ if and only if $\|\lambda_j\| < 1$ for all
$j \in I$. -/
theorem forall_tendsto_pow_mulVec_zero_iff_forall_norm_lt_one [DecidableEq I]
    {M : Matrix I I ℂ} (v : Module.Basis I ℂ (I → ℂ)) (μ : I → ℂ)
    (hv : ∀ j : I, M *ᵥ v j = μ j • v j) :
    (∀ e₀ : I → ℂ, Tendsto (fun m : ℕ ↦ (M ^ m) *ᵥ e₀) atTop (nhds 0)) ↔
      ∀ j : I, ‖μ j‖ < 1 := by
  constructor
  · intro h j
    have hj := h (v j)
    simp_rw [pow_mulVec_eigenvector (hv j)] at hj
    have hcoord : Continuous fun w : I → ℂ ↦ v.equivFun w j :=
      (continuous_apply j).comp (LinearMap.continuous_of_finiteDimensional v.equivFun.toLinearMap)
    have hlim :
        Tendsto (fun m : ℕ ↦ v.equivFun ((μ j ^ m) • v j) j) atTop (nhds (v.equivFun 0 j)) :=
      (hcoord.tendsto 0).comp hj
    simp only [map_smul, Module.Basis.equivFun_self, Pi.smul_apply, smul_eq_mul, ite_true, mul_one,
      map_zero, Pi.zero_apply] at hlim
    exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hlim
  · intro hμ e₀
    have hcoord :
        Tendsto (fun m : ℕ ↦ fun j : I ↦ v.equivFun e₀ j * μ j ^ m) atTop (nhds 0) := by
      rw [tendsto_pi_nhds]
      intro j
      have hpow : Tendsto (fun m : ℕ ↦ μ j ^ m) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr (hμ j)
      simpa using hpow.const_mul (v.equivFun e₀ j)
    have hcont : Continuous v.equivFun.symm.toLinearMap :=
      LinearMap.continuous_of_finiteDimensional v.equivFun.symm.toLinearMap
    have hsum :
        Tendsto (fun m : ℕ ↦ v.equivFun.symm (fun j : I ↦ v.equivFun e₀ j * μ j ^ m))
          atTop (nhds 0) := by
      have h0 : v.equivFun.symm 0 = 0 := map_zero _
      rw [← h0]
      exact (hcont.tendsto 0).comp hcoord
    refine hsum.congr fun m ↦ ?_
    rw [Module.Basis.equivFun_symm_apply]
    calc
      ∑ j : I, (v.equivFun e₀ j * μ j ^ m) • v j =
          ∑ j : I, (M ^ m) *ᵥ (v.equivFun e₀ j • v j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mulVec_smul, pow_mulVec_eigenvector (hv j), smul_smul]
      _ = (M ^ m) *ᵥ ∑ j : I, v.equivFun e₀ j • v j := (mulVec_sum _ _ _).symm
      _ = (M ^ m) *ᵥ e₀ := by rw [v.sum_equivFun e₀]

end SpectralConvergence

/-! ### Semi-iterative methods, polynomial error representation, and norm bound
(Eqs. `(1.5)`–`(1.7)`, `chebyacc.tex:100–128`) -/

section SemiIterative

variable {I R : Type*} [Fintype I] [CommRing R]

/-- Equation `(1.5)` (`\label{y}`, `chebyacc.tex:101–103`): the semi-iterative sequence
$\mathbf{y}^{(m)} := \sum_{j=0}^m \nu_j(m)\mathbf{x}^{(j)}$ with respect to the stationary
iteration $\mathbf{x}^{(j)}$. Here `ν m j` denotes $\nu_j(m)$. -/
def semiIterativeSeq (ν : ℕ → ℕ → R) (M : Matrix I I R) (g x₀ : I → R) (m : ℕ) : I → R :=
  ∑ j ∈ Finset.range (m + 1), ν m j • stationaryIter M g x₀ j

/-- Definitional expansion of `semiIterativeSeq`. -/
theorem semiIterativeSeq_def (ν : ℕ → ℕ → R) (M : Matrix I I R) (g x₀ : I → R) (m : ℕ) :
    semiIterativeSeq ν M g x₀ m =
      ∑ j ∈ Finset.range (m + 1), ν m j • stationaryIter M g x₀ j := by
  rfl

/-- If the initial guess is the fixed point $\mathbf{x}^{(0)} = \mathbf{x}$ with
$M\mathbf{x} + \mathbf{g} = \mathbf{x}$, then
$\mathbf{y}^{(m)} = (\sum_{j=0}^m \nu_j(m))\mathbf{x}$ (`chebyacc.tex:104–106`). -/
theorem semiIterativeSeq_of_fixedPoint {M : Matrix I I R} {g x : I → R}
    (hx : M *ᵥ x + g = x) (ν : ℕ → ℕ → R) (m : ℕ) :
    semiIterativeSeq ν M g x m = (∑ j ∈ Finset.range (m + 1), ν m j) • x := by
  rw [semiIterativeSeq_def, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [stationaryIter_eq_of_fixedPoint hx]

/-- Equation `(1.6)` sufficiency (`\label{restrict}`, `chebyacc.tex:104–107`): if
$\sum_{j=0}^m \nu_j(m) = 1$ and $\mathbf{x}^{(0)} = \mathbf{x}$ satisfies
$M\mathbf{x} + \mathbf{g} = \mathbf{x}$, then $\mathbf{y}^{(m)} = \mathbf{x}$. -/
theorem semiIterativeSeq_eq_of_fixedPoint {M : Matrix I I R} {g x : I → R}
    (hx : M *ᵥ x + g = x) {ν : ℕ → ℕ → R} {m : ℕ}
    (hν : ∑ j ∈ Finset.range (m + 1), ν m j = 1) :
    semiIterativeSeq ν M g x m = x := by
  rw [semiIterativeSeq_of_fixedPoint hx, hν, one_smul]

/-- Equation `(1.6)` necessity and equivalence (`\label{restrict}`, `chebyacc.tex:104–107`): over a
field $K$, if $\mathbf{x} \ne 0$ satisfies $M\mathbf{x} + \mathbf{g} = \mathbf{x}$, then
$\mathbf{y}^{(m)} = \mathbf{x}$ holds for the initial guess $\mathbf{x}^{(0)} = \mathbf{x}$ if and
only if $\sum_{j=0}^m \nu_j(m) = 1$. -/
theorem semiIterativeSeq_fixedPoint_iff_sum_eq_one {K : Type*} [Field K]
    {M : Matrix I I K} {g x : I → K} (hx : M *ᵥ x + g = x) (hx_ne : x ≠ 0)
    (ν : ℕ → ℕ → K) (m : ℕ) :
    semiIterativeSeq ν M g x m = x ↔ ∑ j ∈ Finset.range (m + 1), ν m j = 1 := by
  rw [semiIterativeSeq_of_fixedPoint hx]
  constructor
  · intro h
    obtain ⟨i, hi⟩ : ∃ i : I, x i ≠ 0 := Function.ne_iff.mp hx_ne
    have hi_eq := congr_fun h i
    simp only [Pi.smul_apply, smul_eq_mul] at hi_eq
    exact mul_right_cancel₀ hi (hi_eq.trans (one_mul (x i)).symm)
  · intro h
    rw [h, one_smul]

/-- The error vector $\eta^{(m)} := \mathbf{x} - \mathbf{y}^{(m)}$ in the semi-iterative method
(`chebyacc.tex:108`). -/
def semiIterativeError (x : I → R) (ν : ℕ → ℕ → R) (M : Matrix I I R) (g x₀ : I → R)
    (m : ℕ) : I → R :=
  x - semiIterativeSeq ν M g x₀ m

/-- Definitional expansion of `semiIterativeError`. -/
theorem semiIterativeError_def (x : I → R) (ν : ℕ → ℕ → R) (M : Matrix I I R) (g x₀ : I → R)
    (m : ℕ) :
    semiIterativeError x ν M g x₀ m = x - semiIterativeSeq ν M g x₀ m := by
  rfl

/-- First identity for $\eta^{(m)}$ (`chebyacc.tex:109–111`): under the consistency restriction
$\sum_{j=0}^m \nu_j(m) = 1$ (Eq. `(1.6)`),
$\eta^{(m)} = \mathbf{x} - \sum_{j=0}^m \nu_j(m)\mathbf{x}^{(j)} =
\sum_{j=0}^m \nu_j(m)(\mathbf{x} - \mathbf{x}^{(j)}) = \sum_{j=0}^m \nu_j(m)\epsilon^{(j)}$. -/
theorem semiIterativeError_eq_sum_stationaryError (x : I → R) {ν : ℕ → ℕ → R}
    (M : Matrix I I R) (g x₀ : I → R) {m : ℕ}
    (hν : ∑ j ∈ Finset.range (m + 1), ν m j = 1) :
    semiIterativeError x ν M g x₀ m =
      ∑ j ∈ Finset.range (m + 1), ν m j • stationaryError x M g x₀ j := by
  rw [semiIterativeError_def, semiIterativeSeq_def]
  conv_lhs => rw [← one_smul R x, ← hν, Finset.sum_smul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_sub, stationaryError_def]

/-- Second identity for $\eta^{(m)}$ (`chebyacc.tex:112–115`): when
$M\mathbf{x} + \mathbf{g} = \mathbf{x}$ and $\sum_{j=0}^m \nu_j(m) = 1$,
$\eta^{(m)} = \sum_{j=0}^m \nu_j(m) M^j\epsilon^{(0)}$. -/
theorem semiIterativeError_eq_sum_pow_mulVec [DecidableEq I] {M : Matrix I I R} {g x : I → R}
    (hx : M *ᵥ x + g = x) {ν : ℕ → ℕ → R} (x₀ : I → R) {m : ℕ}
    (hν : ∑ j ∈ Finset.range (m + 1), ν m j = 1) :
    semiIterativeError x ν M g x₀ m =
      ∑ j ∈ Finset.range (m + 1), ν m j • ((M ^ j) *ᵥ stationaryError x M g x₀ 0) := by
  rw [semiIterativeError_eq_sum_stationaryError x M g x₀ hν]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [stationaryError_eq_pow_mulVec hx]

/-- The semi-iterative polynomial $p_m(\lambda) := \sum_{j=0}^m \nu_j(m)\lambda^j$
(`chebyacc.tex:117–119`). -/
noncomputable def semiIterativePoly (ν : ℕ → ℕ → R) (m : ℕ) : Polynomial R :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.C (ν m j) * Polynomial.X ^ j

/-- Definitional expansion of `semiIterativePoly`. -/
theorem semiIterativePoly_def (ν : ℕ → ℕ → R) (m : ℕ) :
    semiIterativePoly ν m =
      ∑ j ∈ Finset.range (m + 1), Polynomial.C (ν m j) * Polynomial.X ^ j := by
  rfl

/-- Evaluation of `semiIterativePoly` at a scalar $\lambda \in R$. -/
@[simp]
theorem eval_semiIterativePoly (ν : ℕ → ℕ → R) (m : ℕ) (μ : R) :
    (semiIterativePoly ν m).eval μ = ∑ j ∈ Finset.range (m + 1), ν m j * μ ^ j := by
  rw [semiIterativePoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- At $\lambda = 1$, $p_m(1) = \sum_{j=0}^m \nu_j(m)$, so the consistency restriction `(1.6)` is
equivalent to $p_m(1) = 1$ (`chebyacc.tex:106, 118, 137`). -/
theorem eval_one_semiIterativePoly (ν : ℕ → ℕ → R) (m : ℕ) :
    (semiIterativePoly ν m).eval 1 = ∑ j ∈ Finset.range (m + 1), ν m j := by
  simp

/-- Matrix polynomial evaluation of `semiIterativePoly` at $M$. -/
theorem aeval_semiIterativePoly [DecidableEq I] (ν : ℕ → ℕ → R) (m : ℕ) (M : Matrix I I R) :
    Polynomial.aeval M (semiIterativePoly ν m) =
      ∑ j ∈ Finset.range (m + 1), ν m j • M ^ j := by
  rw [semiIterativePoly_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- Equation `(1.7)` matrix-polynomial form (`\label{eta}`, `chebyacc.tex:121–123`): under
$M\mathbf{x} + \mathbf{g} = \mathbf{x}$ and $\sum_{j=0}^m \nu_j(m) = 1$,
$\eta^{(m)} = p_m(M)\epsilon^{(0)}$. -/
theorem semiIterativeError_eq_aeval_mulVec [DecidableEq I] {M : Matrix I I R} {g x : I → R}
    (hx : M *ᵥ x + g = x) {ν : ℕ → ℕ → R} (x₀ : I → R) {m : ℕ}
    (hν : ∑ j ∈ Finset.range (m + 1), ν m j = 1) :
    semiIterativeError x ν M g x₀ m =
      (Polynomial.aeval M (semiIterativePoly ν m)) *ᵥ stationaryError x M g x₀ 0 := by
  rw [semiIterativeError_eq_sum_pow_mulVec hx x₀ hν, aeval_semiIterativePoly, sum_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mulVec]

/-- Action of any polynomial $p(M)$ on an eigenvector $\mathbf{v}$ with
$M\mathbf{v} = \lambda\mathbf{v}$ is multiplication by $p(\lambda)$. -/
theorem aeval_mulVec_eigenvector [DecidableEq I] {M : Matrix I I R} {v : I → R} {μ : R}
    (hv : M *ᵥ v = μ • v) (p : Polynomial R) :
    (Polynomial.aeval M p) *ᵥ v = (p.eval μ) • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mulVec, pow_mulVec_eigenvector hv, smul_smul]

/-- Equation `(1.7)` full eigenvector and matrix-polynomial identity (`\label{eta}`,
`chebyacc.tex:121–123`): if $\epsilon^{(0)} = \sum_{j \in s} \alpha_j \mathbf{v}_j$ where
$M\mathbf{v}_j = \lambda_j \mathbf{v}_j$, and $\sum_{j=0}^m \nu_j(m) = 1$, then
$\eta^{(m)} = \sum_{j \in s} \alpha_j p_m(\lambda_j)\mathbf{v}_j = p_m(M)\epsilon^{(0)}$. -/
theorem semiIterativeError_eq_sum_eigenvectors [DecidableEq I] {J : Type*} {M : Matrix I I R}
    {g x x₀ : I → R} (hx : M *ᵥ x + g = x) {ν : ℕ → ℕ → R} {m : ℕ}
    (hν : ∑ j ∈ Finset.range (m + 1), ν m j = 1) (s : Finset J) (α μ : J → R) (v : J → I → R)
    (hv : ∀ j ∈ s, M *ᵥ v j = μ j • v j)
    (he₀ : stationaryError x M g x₀ 0 = ∑ j ∈ s, α j • v j) :
    semiIterativeError x ν M g x₀ m =
      ∑ j ∈ s, (α j * (semiIterativePoly ν m).eval (μ j)) • v j ∧
    semiIterativeError x ν M g x₀ m =
      (Polynomial.aeval M (semiIterativePoly ν m)) *ᵥ stationaryError x M g x₀ 0 := by
  have hpoly := semiIterativeError_eq_aeval_mulVec hx x₀ hν
  refine ⟨?_, hpoly⟩
  rw [hpoly, he₀, mulVec_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mulVec_smul, aeval_mulVec_eigenvector (hv j hj), smul_smul]

end SemiIterative

/-! ### Operator-norm error bound (`chebyacc.tex:124–128`) -/

section NormBound

open scoped Matrix.Norms.Operator

variable {I K : Type*} [Fintype I] [DecidableEq I] [NormedField K]

/-- Operator-norm error bound (`chebyacc.tex:125–127`): under $M\mathbf{x} + \mathbf{g} =
\mathbf{x}$ and $\sum_{j=0}^m \nu_j(m) = 1$,
$\|\eta^{(m)}\| = \|p_m(M)\epsilon^{(0)}\| \le \|p_m(M)\| \cdot \|\epsilon^{(0)}\|$. -/
theorem norm_semiIterativeError_le {M : Matrix I I K} {g x : I → K}
    (hx : M *ᵥ x + g = x) {ν : ℕ → ℕ → K} (x₀ : I → K) {m : ℕ}
    (hν : ∑ j ∈ Finset.range (m + 1), ν m j = 1) :
    ‖semiIterativeError x ν M g x₀ m‖ =
      ‖(Polynomial.aeval M (semiIterativePoly ν m)) *ᵥ stationaryError x M g x₀ 0‖ ∧
    ‖semiIterativeError x ν M g x₀ m‖ ≤
      ‖Polynomial.aeval M (semiIterativePoly ν m)‖ * ‖stationaryError x M g x₀ 0‖ := by
  have heq := semiIterativeError_eq_aeval_mulVec hx x₀ hν
  refine ⟨congr_arg norm heq, ?_⟩
  rw [heq]
  exact linfty_opNorm_mulVec (Polynomial.aeval M (semiIterativePoly ν m))
    (stationaryError x M g x₀ 0)

end NormBound

end Papers.arxiv_2504_18465
