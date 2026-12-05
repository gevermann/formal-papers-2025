module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Fastest mixing
   reversible Markov chain on friendship graph: Trade-off between transition probabilities among
   friends and convergence rate", arXiv:2501.02117 (v1), https://arxiv.org/abs/2501.02117, DOI:
   https://doi.org/10.1016/j.sysconle.2019.07.001. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02117.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Spectral Theory of Reversible Markov Chains, SLEM, and Mixing Rate

This module formalizes Section 2.2 (Eq. (2), mixing rate, mixing time) and Section 2.3 (Eqs. (8)-
(10), deflated symmetrized transition matrix, SDP and Rayleigh characterizations of SLEM) of
Saber Jafarizadeh, *"Fastest mixing reversible Markov chain on friendship graph: Trade-off between
transition probabilities among friends and convergence rate"* (arXiv:2501.02117v1) in Lean under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_02117.allOnesMatrix`, `projJ`, `symmTransition`,
  `deflatedSymmTransition`, `deflatedSymmTransition_eq_conj`: the symmetrized transition matrix
  $D^{1/2} P D^{-1/2} = I - D^{-1/2} L(q) D^{-1/2}$ and its deflated form subtracting the rank-one
  stationary projector $\widetilde{J} = (\sum_k \pi_k)^{-1} D^{1/2} J D^{1/2}$.
* `Papers.arxiv_2501_02117.symmTransition_eigenvalues₀_zero`,
  `slem_eq_max_eigenvalues₀_nonstationary`, `slem_eq_max_second_neg_last`: exact correspondence
  between the eigenvalues of $D^{1/2} P D^{-1/2}$ ($\lambda_1 \ge \lambda_2 \ge \dots \ge
  \lambda_N$ with $\lambda_1 = 1$) and those of the deflated matrix, yielding Eq. (2).
* `Papers.arxiv_2501_02117.slem`, `slem_eq_max_sup_neg_inf`, `slem_le_iff_posSemidef` (Eq. (8)),
  `slem_le_iff_rayleigh`, `le_slem_of_test_vector_lower`, `le_slem_of_test_vector_upper`,
  `mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero`: SLEM definition, SDP formulation, Rayleigh
  quotient equivalence, test-vector lower bounds, and PSD zero-quadratic-form kernel lemma.
* `Papers.arxiv_2501_02117.mixingRate`, `mixingTime`, `mixingRate_strictAntiOn`,
  `mixingTime_strictMonoOn`: asymptotic mixing rate $\log(1/\mu)$ and mixing time
  $1/\log(1/\mu)$.
* `Papers.arxiv_2501_02117.fmrmcWeightObj`, `IsParetoOptimal`, `IsMinimumPoint`,
  `image_paretoOptimal_eq_singleton_of_isMinimumPoint`: Problem (3)-(4) multi-objective wrapper
  around `IsParetoOptimalOn` and `IsMinimumPointOn`.

## Source correspondence

* Section 2.2 (`\subsection{Reversible Markov Chain on Friendship Graph}`, Eq. (2)-(4) and mixing
  rate/time): `slem`, `symmTransition_eigenvalues₀_zero`,
  `slem_eq_max_eigenvalues₀_nonstationary`, `slem_eq_max_second_neg_last`,
  `slem_eq_max_sup_neg_inf`, `mixingRate`, `mixingTime`, `mixingRate_strictAntiOn`,
  `mixingTime_strictMonoOn`, `fmrmcWeightObj`, `IsParetoOptimal`, `IsMinimumPoint`.
* Section 2.3 (`\subsection{FMRMC in terms of Symmetric Laplacian}`, Eqs. (8)-(9)):
  `allOnesMatrix`, `projJ`, `symmTransition`, `deflatedSymmTransition`,
  `deflatedSymmTransition_eq_conj`, `slem_le_iff_posSemidef`, `slem_le_iff_rayleigh`,
  `le_slem_of_test_vector_lower`, `le_slem_of_test_vector_upper`,
  `mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero`.

## Formalization Notes

None.
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace Papers.arxiv_2501_02117

section SpectralTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The all-ones matrix $J = \mathbf{1}\mathbf{1}^T$. -/
def allOnesMatrix : Matrix V V ℝ := Matrix.of fun _ _ ↦ 1

omit [Fintype V] [DecidableEq V] in
/-- Definitional formula for `allOnesMatrix`. -/
theorem allOnesMatrix_def : (allOnesMatrix : Matrix V V ℝ) = Matrix.of fun _ _ ↦ 1 := by rfl

omit [Fintype V] [DecidableEq V] in
@[simp, grind =]
theorem allOnesMatrix_apply (i j : V) : (allOnesMatrix : Matrix V V ℝ) i j = 1 := by rfl

/-- The rank-one orthogonal projection matrix $\widetilde{J} = \frac{D^{1/2} J D^{1/2}}{\sum_k
\pi_k}$ onto the stationary direction $D^{1/2} \mathbf{1}$. -/
noncomputable def projJ (π : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ Real.sqrt (π i) * Real.sqrt (π j) / ∑ k : V, π k

omit [DecidableEq V] in
/-- Definitional formula for `projJ`. -/
theorem projJ_def (π : V → ℝ) :
    projJ π = Matrix.of fun i j ↦ Real.sqrt (π i) * Real.sqrt (π j) / ∑ k : V, π k := by rfl

omit [DecidableEq V] in
@[simp, grind =] theorem projJ_apply (π : V → ℝ) (i j : V) :
    projJ π i j = Real.sqrt (π i) * Real.sqrt (π j) / ∑ k : V, π k := by rfl

/-- `projJ π` equals $(\sum_k \pi_k)^{-1} D^{1/2} J D^{1/2}$. -/
theorem projJ_eq_smul_diagSqrtPi_mul_allOnesMatrix (π : V → ℝ) :
    projJ π = (∑ k : V, π k)⁻¹ • (diagSqrtPi π * allOnesMatrix * diagSqrtPi π) := by
  rw [diagSqrtPi_def]
  ext i j
  simp [projJ_apply, allOnesMatrix_apply, div_eq_inv_mul, mul_assoc]

omit [DecidableEq V] in
/-- `projJ π` is symmetric. -/
theorem isSymm_projJ (π : V → ℝ) : (projJ π).IsSymm := by ext i j; simp [mul_comm]

omit [DecidableEq V] in
/-- `projJ π` is Hermitian. -/
theorem isHermitian_projJ (π : V → ℝ) : (projJ π).IsHermitian := by simpa using isSymm_projJ π

/-- The symmetrized transition matrix $D^{1/2} P D^{-1/2} = I - D^{-1/2} L(q) D^{-1/2}$, which is
similar to $P = I - D^{-1} L(q)$ and symmetric when $q$ is symmetric. -/
noncomputable def symmTransition (π : V → ℝ) (q : Matrix V V ℝ) : Matrix V V ℝ :=
  1 - diagInvSqrtPi π * symmLaplacian q * diagInvSqrtPi π

/-- Definitional formula for `symmTransition`. -/
theorem symmTransition_def (π : V → ℝ) (q : Matrix V V ℝ) :
    symmTransition π q = 1 - diagInvSqrtPi π * symmLaplacian q * diagInvSqrtPi π := by rfl

/-- Similarity identity $D^{1/2} P D^{-1/2} = I - D^{-1/2} L(q) D^{-1/2}$. -/
theorem symmTransition_eq_conj {π : V → ℝ} (hπ : IsPositiveDist π) (q : Matrix V V ℝ) :
    diagSqrtPi π * transitionMatrix π q * diagInvSqrtPi π = symmTransition π q := by
  rw [transitionMatrix_def, symmTransition_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    diagSqrtPi_mul_diagInvSqrtPi hπ]
  congr 1
  rw [← diagInvSqrtPi_mul_diagInvSqrtPi hπ]
  simp only [← Matrix.mul_assoc, diagSqrtPi_mul_diagInvSqrtPi hπ, Matrix.one_mul]

/-- When $q$ is symmetric, `symmTransition π q` is symmetric. -/
theorem isSymm_symmTransition (π : V → ℝ) {q : Matrix V V ℝ} (hq : q.IsSymm) :
    (symmTransition π q).IsSymm := by
  rw [symmTransition_def]
  refine IsSymm.sub isSymm_one ?_
  rw [IsSymm, transpose_mul, transpose_mul, (isSymm_diagInvSqrtPi π).eq,
    (symmLaplacian_isSymm hq).eq, Matrix.mul_assoc]

/-- When $q$ is symmetric, `symmTransition π q` is Hermitian. -/
theorem isHermitian_symmTransition (π : V → ℝ) {q : Matrix V V ℝ} (hq : q.IsSymm) :
    (symmTransition π q).IsHermitian := by
  simpa using isSymm_symmTransition π hq

/-- The deflated symmetrized transition matrix $I - D^{-1/2} L(q) D^{-1/2} - \widetilde{J}$,
which is similar to $P - \frac{J D}{\sum_k \pi_k}$ and shares its non-stationary spectrum. -/
noncomputable def deflatedSymmTransition (π : V → ℝ) (q : Matrix V V ℝ) : Matrix V V ℝ :=
  1 - diagInvSqrtPi π * symmLaplacian q * diagInvSqrtPi π - projJ π

/-- Definitional formula for `deflatedSymmTransition`. -/
theorem deflatedSymmTransition_def (π : V → ℝ) (q : Matrix V V ℝ) :
    deflatedSymmTransition π q =
      1 - diagInvSqrtPi π * symmLaplacian q * diagInvSqrtPi π - projJ π := by rfl

/-- `deflatedSymmTransition π q` equals `symmTransition π q - projJ π`. -/
theorem deflatedSymmTransition_eq_symmTransition_sub_projJ (π : V → ℝ) (q : Matrix V V ℝ) :
    deflatedSymmTransition π q = symmTransition π q - projJ π := by rfl

/-- When $q$ is symmetric, `deflatedSymmTransition π q` is symmetric. -/
theorem isSymm_deflatedSymmTransition (π : V → ℝ) {q : Matrix V V ℝ} (hq : q.IsSymm) :
    (deflatedSymmTransition π q).IsSymm :=
  (isSymm_symmTransition π hq).sub (isSymm_projJ π)

/-- When $q$ is symmetric, `deflatedSymmTransition π q` is Hermitian. -/
theorem isHermitian_deflatedSymmTransition (π : V → ℝ) {q : Matrix V V ℝ} (hq : q.IsSymm) :
    (deflatedSymmTransition π q).IsHermitian := by
  simpa using isSymm_deflatedSymmTransition π hq

/-- Similarity identity between the deflated transition matrix $P - \frac{J D}{\sum_k \pi_k}$ and
the deflated symmetrized transition matrix $I - D^{-1/2} L(q) D^{-1/2} - \widetilde{J}$. -/
theorem deflatedSymmTransition_eq_conj {π : V → ℝ} (hπ : IsPositiveDist π) (q : Matrix V V ℝ) :
    diagSqrtPi π * (transitionMatrix π q - (∑ k : V, π k)⁻¹ • (allOnesMatrix * diagPi π)) *
        diagInvSqrtPi π = deflatedSymmTransition π q := by
  rw [deflatedSymmTransition_eq_symmTransition_sub_projJ, Matrix.mul_sub, Matrix.sub_mul,
    symmTransition_eq_conj hπ q]
  congr 1
  rw [projJ_eq_smul_diagSqrtPi_mul_allOnesMatrix, ← diagSqrtPi_mul_diagSqrtPi hπ]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    diagSqrtPi_mul_diagInvSqrtPi hπ, Matrix.mul_one]

omit [DecidableEq V] in
private theorem dotProduct_projJ_mulVec (π : V → ℝ) (u : V → ℝ) :
    dotProduct u (projJ π *ᵥ u) =
      (∑ i : V, Real.sqrt (π i) * u i) ^ 2 / ∑ k : V, π k := by
  simp only [dotProduct, mulVec, projJ_apply, sq]
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem dotProduct_deflatedSymmTransition_mulVec (π : V → ℝ) (q : Matrix V V ℝ)
    (u : V → ℝ) : dotProduct u (deflatedSymmTransition π q *ᵥ u) = dotProduct u u -
        dotProduct (diagInvSqrtPi π *ᵥ u) (symmLaplacian q *ᵥ (diagInvSqrtPi π *ᵥ u)) -
        dotProduct u (projJ π *ᵥ u) := by
  rw [deflatedSymmTransition_def]
  simp only [sub_mulVec, one_mulVec, dotProduct_sub]
  congr 2
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  congr 1; ext i
  rw [vecMul, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [diagInvSqrtPi_def]; simp only [Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp [mul_comm]
  · simp [h, Ne.symm h]

private theorem diagInvSqrtPi_mulVec_sqrt {π : V → ℝ} (hπ : IsPositiveDist π) :
    diagInvSqrtPi π *ᵥ (fun v ↦ Real.sqrt (π v)) = fun _ ↦ 1 := by
  ext v
  rw [diagInvSqrtPi_def, mulVec_diagonal]
  exact inv_mul_cancel₀ (hπ.sqrt_ne_zero v)

omit [DecidableEq V] in
private theorem projJ_mulVec_sqrt [Nonempty V] {π : V → ℝ} (hπ : IsPositiveDist π) :
    projJ π *ᵥ (fun v ↦ Real.sqrt (π v)) = fun v ↦ Real.sqrt (π v) := by
  ext v
  simp only [mulVec, dotProduct, projJ_apply]
  have hsum : (∑ x : V, Real.sqrt (π v) * Real.sqrt (π x) / (∑ k : V, π k) * Real.sqrt (π x)) =
      Real.sqrt (π v) * ((∑ x : V, π x) / ∑ k : V, π k) := by
    calc
      ∑ x : V, Real.sqrt (π v) * Real.sqrt (π x) / (∑ k : V, π k) * Real.sqrt (π x) =
          ∑ x : V, (Real.sqrt (π v) / ∑ k : V, π k) * π x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        calc
          Real.sqrt (π v) * Real.sqrt (π x) / (∑ k : V, π k) * Real.sqrt (π x) =
              (Real.sqrt (π v) / ∑ k : V, π k) * (Real.sqrt (π x) * Real.sqrt (π x)) := by ring
          _ = (Real.sqrt (π v) / ∑ k : V, π k) * π x := by
            rw [Real.mul_self_sqrt (hπ.nonneg x)]
      _ = (Real.sqrt (π v) / ∑ k : V, π k) * ∑ x : V, π x := (Finset.mul_sum _ _ _).symm
      _ = Real.sqrt (π v) * ((∑ x : V, π x) / ∑ k : V, π k) := by ring
  rw [hsum, div_self hπ.sum_pos.ne', mul_one]

private theorem symmTransition_mulVec_sqrt {π : V → ℝ} (hπ : IsPositiveDist π)
    (q : Matrix V V ℝ) :
    symmTransition π q *ᵥ (fun v ↦ Real.sqrt (π v)) = fun v ↦ Real.sqrt (π v) := by
  rw [symmTransition_def, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    diagInvSqrtPi_mulVec_sqrt hπ, symmLaplacian_mulVec_one, mulVec_zero, sub_zero]

private theorem deflatedSymmTransition_mulVec_sqrt [Nonempty V] {π : V → ℝ}
    (hπ : IsPositiveDist π) (q : Matrix V V ℝ) :
    deflatedSymmTransition π q *ᵥ (fun v ↦ Real.sqrt (π v)) = 0 := by
  rw [deflatedSymmTransition_eq_symmTransition_sub_projJ, sub_mulVec,
    symmTransition_mulVec_sqrt hπ q, projJ_mulVec_sqrt hπ, sub_self]

private theorem projJ_mul_symmTransition {π : V → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix V V ℝ} (hq : q.IsSymm) :
    projJ π * symmTransition π q = projJ π := by
  by_cases hV : Nonempty V
  · ext i j
    have hsym := symmTransition_mulVec_sqrt hπ q
    have hmul : (symmTransition π q *ᵥ (fun v ↦ Real.sqrt (π v))) =
        fun v ↦ Real.sqrt (π v) := hsym
    have hrow : ∀ k : V, ∑ x : V, Real.sqrt (π x) * symmTransition π q x k =
        Real.sqrt (π k) := fun k ↦ by
      have hk := congrFun hmul k
      simp only [mulVec, dotProduct] at hk
      rw [← hk]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_comm (symmTransition π q k x), (isSymm_symmTransition π hq).apply k x]
    simp only [Matrix.mul_apply, projJ_apply]
    calc
      ∑ x : V, Real.sqrt (π i) * Real.sqrt (π x) / (∑ k : V, π k) * symmTransition π q x j =
          (Real.sqrt (π i) / ∑ k : V, π k) *
            ∑ x : V, Real.sqrt (π x) * symmTransition π q x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (Real.sqrt (π i) / ∑ k : V, π k) * Real.sqrt (π j) := by rw [hrow j]
      _ = Real.sqrt (π i) * Real.sqrt (π j) / ∑ k : V, π k := by ring
  · have : IsEmpty V := not_nonempty_iff.mp hV
    exact Subsingleton.elim _ _

omit [DecidableEq V] in
private theorem projJ_mul_projJ [Nonempty V] {π : V → ℝ} (hπ : IsPositiveDist π) :
    projJ π * projJ π = projJ π := by
  ext i j
  simp only [Matrix.mul_apply, projJ_apply]
  have hS : ∑ k : V, π k ≠ 0 := hπ.sum_pos.ne'
  calc
    ∑ x : V, (Real.sqrt (π i) * Real.sqrt (π x) / ∑ k : V, π k) *
        (Real.sqrt (π x) * Real.sqrt (π j) / ∑ k : V, π k) =
        (Real.sqrt (π i) * Real.sqrt (π j) / (∑ k : V, π k) ^ 2) *
          ∑ x : V, Real.sqrt (π x) * Real.sqrt (π x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    _ = (Real.sqrt (π i) * Real.sqrt (π j) / (∑ k : V, π k) ^ 2) * ∑ x : V, π x := by
      congr 1; exact Finset.sum_congr rfl fun x _ ↦ Real.mul_self_sqrt (hπ.nonneg x)
    _ = Real.sqrt (π i) * Real.sqrt (π j) / ∑ k : V, π k := by
      rw [sq]; field_simp [hS]

private theorem charpoly_symmTransition_add_rankOne [Nonempty V] {π : V → ℝ}
    (hπ : IsPositiveDist π) (q : Matrix V V ℝ) :
    (symmTransition π q).charpoly * Polynomial.X =
      (deflatedSymmTransition π q).charpoly * (Polynomial.X - Polynomial.C 1) := by
  let S := ∑ k : V, π k
  have hS_pos : 0 < S := hπ.sum_pos
  have hS_ne : S ≠ 0 := hS_pos.ne'
  let v₀ : EuclideanSpace ℝ V := WithLp.toLp 2 (fun i ↦ Real.sqrt (π i) / Real.sqrt S)
  have hv₀_apply : ∀ i : V, v₀ i = Real.sqrt (π i) / Real.sqrt S := fun _ ↦ rfl
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : V, ‖v₀ i‖ ^ 2 = 1 := by
      simp only [hv₀_apply, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hS_pos.le]
      rw [← Finset.sum_div]
      have hnum : ∑ i : V, (Real.sqrt (π i)) ^ 2 = S :=
        Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hπ.nonneg i)
      rw [hnum, div_self hS_ne]
    rw [hsq, Real.sqrt_one]
  let K : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ {v₀}
  have hv₀_orth_proj : ∀ u : EuclideanSpace ℝ V, u ∈ Kᗮ → projJ π *ᵥ u.ofLp = 0 := by
    intro u hu
    have hdot : ∑ i : V, Real.sqrt (π i) * u i = 0 := by
      have h0 : inner ℝ v₀ u = 0 := hu v₀ (Submodule.subset_span (Set.mem_singleton v₀))
      rw [PiLp.inner_apply] at h0
      have h0' : (∑ i : V, Real.sqrt (π i) * u i) / Real.sqrt S = 0 := by
        rw [Finset.sum_div, ← h0]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, hv₀_apply]
        ring
      exact (div_eq_zero_iff.mp h0').resolve_right (Real.sqrt_ne_zero'.mpr hS_pos)
    ext i
    simp only [mulVec, dotProduct, projJ_apply, Pi.zero_apply]
    calc
      ∑ j : V, Real.sqrt (π i) * Real.sqrt (π j) / S * u j =
          (Real.sqrt (π i) / S) * ∑ j : V, Real.sqrt (π j) * u j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hdot, mul_zero]
  have hMv₀ : deflatedSymmTransition π q *ᵥ v₀.ofLp = 0 := by
    have h1 := deflatedSymmTransition_mulVec_sqrt hπ q
    have hscale : v₀.ofLp = (Real.sqrt S)⁻¹ • fun i ↦ Real.sqrt (π i) := by
      ext i; simp [hv₀_apply, div_eq_inv_mul]
    rw [hscale, mulVec_smul, h1, smul_zero]
  have hPv₀ : symmTransition π q *ᵥ v₀.ofLp = v₀.ofLp := by
    have h1 := symmTransition_mulVec_sqrt hπ q
    have hscale : v₀.ofLp = (Real.sqrt S)⁻¹ • fun i ↦ Real.sqrt (π i) := by
      ext i; simp [hv₀_apply, div_eq_inv_mul]
    rw [hscale, mulVec_smul, h1]
  let n : ℕ := Fintype.card V
  let idx₀ : Fin n := ⟨0, Fintype.card_pos⟩
  have hv₀_ext : ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V),
      b idx₀ = v₀ ∧ ∀ i : Fin n, i ≠ idx₀ → b i ∈ Kᗮ := by
    let v : Fin n → EuclideanSpace ℝ V := fun i ↦ if i = idx₀ then v₀ else 0
    let s : Set (Fin n) := {idx₀}
    have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      rcases Set.mem_singleton_iff.mp hi with rfl
      rcases Set.mem_singleton_iff.mp hj with rfl
      simp [v, hv₀_norm]
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (ι := Fin n) (by simp [n]) hv_orth
    have hb0 : b idx₀ = v₀ := by simpa [v] using hb idx₀ (Set.mem_singleton idx₀)
    refine ⟨b, hb0, fun i hi x hx ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [inner_smul_left, conj_trivial, ← hb0, b.orthonormal.2 hi.symm, mul_zero]
  obtain ⟨b, hb0, hbperp⟩ := hv₀_ext
  let Pmat : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis (symmTransition π q).toEuclideanLin
  let Mmat : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis (deflatedSymmTransition π q).toEuclideanLin
  have hP_char : Pmat.charpoly = (symmTransition π q).charpoly := by
    dsimp [Pmat]
    rw [LinearMap.charpoly_toMatrix, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.charpoly_toLin]
  have hM_char : Mmat.charpoly = (deflatedSymmTransition π q).charpoly := by
    dsimp [Mmat]
    rw [LinearMap.charpoly_toMatrix, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.charpoly_toLin]
  have htoMatrix_inner : ∀ (A : Matrix V V ℝ) (i j : Fin n),
      LinearMap.toMatrix b.toBasis b.toBasis A.toEuclideanLin i j =
        inner ℝ (b i) (A.toEuclideanLin (b j)) := fun A i j ↦ by
    rw [LinearMap.toMatrix_apply, b.coe_toBasis]
    change (b.repr (A.toEuclideanLin (b j))) i = _
    exact b.repr_apply_apply _ i
  have hP_col0 : ∀ i : Fin n, Pmat i idx₀ = if i = idx₀ then 1 else 0 := fun i ↦ by
    dsimp [Pmat]
    rw [htoMatrix_inner]
    have hPb0 : (symmTransition π q).toEuclideanLin (b idx₀) = b idx₀ := by
      ext v
      have := congr_fun hPv₀ v
      simpa [hb0] using this
    rw [hPb0]
    exact (orthonormal_iff_ite.mp b.orthonormal) i idx₀
  have hM_col0 : ∀ i : Fin n, Mmat i idx₀ = 0 := fun i ↦ by
    dsimp [Mmat]
    rw [htoMatrix_inner]
    have hMb0 : (deflatedSymmTransition π q).toEuclideanLin (b idx₀) = 0 := by
      ext v
      have := congr_fun hMv₀ v
      simpa [hb0] using this
    rw [hMb0, inner_zero_right]
  have hPM_ne : ∀ i j : Fin n, j ≠ idx₀ → Mmat i j = Pmat i j := fun i j hj ↦ by
    dsimp [Mmat, Pmat]
    rw [htoMatrix_inner, htoMatrix_inner]
    have hsub : (deflatedSymmTransition π q).toEuclideanLin (b j) =
        (symmTransition π q).toEuclideanLin (b j) := by
      ext v
      have hproj := congr_fun (hv₀_orth_proj (b j) (hbperp j hj)) v
      have hdef : deflatedSymmTransition π q *ᵥ (b j).ofLp =
          symmTransition π q *ᵥ (b j).ofLp - projJ π *ᵥ (b j).ofLp := by
        rw [deflatedSymmTransition_eq_symmTransition_sub_projJ, sub_mulVec]
      have hv := congr_fun hdef v
      simpa [hproj, sub_zero] using hv
    rw [hsub]
  let blk : Fin n → Fin 2 := fun i ↦ if i = idx₀ then 0 else 1
  have hP_tri : Pmat.BlockTriangular blk := fun i j hij ↦ by
    have hj0 : j = idx₀ := by
      by_contra h
      have h1 : blk j = 1 := by simp [blk, h]
      omega
    have hi0 : i ≠ idx₀ := by
      intro h
      have h0 : blk i = 0 := by simp [blk, h]
      omega
    subst hj0
    rw [hP_col0 i]
    simp [hi0]
  have hM_tri : Mmat.BlockTriangular blk := fun i j hij ↦ by
    have hj0 : j = idx₀ := by
      by_contra h
      have h1 : blk j = 1 := by simp [blk, h]
      omega
    subst hj0
    exact hM_col0 i
  rw [← hP_char, ← hM_char, hP_tri.charpoly, hM_tri.charpoly]
  have hblk0_sub : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ),
      A idx₀ idx₀ = a → (A.toSquareBlock blk 0).charpoly = Polynomial.X - Polynomial.C a := by
    intro A a ha
    let e0 : {i : Fin n // blk i = 0} ≃ Fin 1 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ ⟨idx₀, by simp [blk]⟩
        left_inv := fun ⟨i, hi⟩ ↦ by
          apply Subtype.ext
          by_cases hne : i = idx₀
          · exact hne.symm
          · simp [blk, hne] at hi
        right_inv := fun j ↦ Fin.ext (by omega) }
    rw [Matrix.charpoly, ← Matrix.det_reindex_self e0, Matrix.det_fin_one, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.charmatrix_apply_eq]
    change Polynomial.X - Polynomial.C (A idx₀ idx₀) = Polynomial.X - Polynomial.C a
    rw [ha]
  have hP0 : (Pmat.toSquareBlock blk 0).charpoly = Polynomial.X - Polynomial.C 1 :=
    hblk0_sub Pmat 1 (by rw [hP_col0 idx₀]; simp)
  have hM0 : (Mmat.toSquareBlock blk 0).charpoly = Polynomial.X := by
    simpa using hblk0_sub Mmat 0 (hM_col0 idx₀)
  by_cases hn : n = 1
  · have him : Finset.univ.image blk = {0} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        have hi : i = idx₀ := Fin.ext (by omega)
        simp [blk, hi]
      · rintro rfl; exact ⟨idx₀, by simp [blk]⟩
    rw [him, Finset.prod_singleton, Finset.prod_singleton, hP0, hM0]
    ring
  · have hn2 : 1 < n := lt_of_le_of_ne Fintype.card_pos (Ne.symm hn)
    let idx₁ : Fin n := ⟨1, hn2⟩
    have hidx₁ : idx₁ ≠ idx₀ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [idx₁, idx₀] at this; omega
    have him : Finset.univ.image blk = {0, 1} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; by_cases hi : i = idx₀ <;> simp [blk, hi]
      · rintro (rfl | rfl)
        · exact ⟨idx₀, by simp [blk]⟩
        · exact ⟨idx₁, by simp [blk, hidx₁]⟩
    have h1_eq : Pmat.toSquareBlock blk 1 = Mmat.toSquareBlock blk 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      have hj0 : j ≠ idx₀ := fun h ↦ by
        simp [blk, h] at hj
      exact (hPM_ne i j hj0).symm
    rw [him, Finset.prod_pair (by decide), Finset.prod_pair (by decide), hP0, hM0, h1_eq]
    ring

/-- The Second Largest Eigenvalue Modulus (SLEM) $\mu(P)$ of the reversible Markov chain
associated with $(\pi, q)$, defined as the spectral radius of the deflated symmetrized
transition matrix $I - D^{-1/2} L(q) D^{-1/2} - \widetilde{J}$ when $q$ is symmetric. -/
noncomputable def slem [Nonempty V] (π : V → ℝ) (q : Matrix V V ℝ) : ℝ :=
  if hq : q.IsSymm then
    Finset.univ.sup' Finset.univ_nonempty fun i ↦
      |(isHermitian_deflatedSymmTransition π hq).eigenvalues i| else 0

/-- Formula for `slem π q` when $q$ is symmetric. -/
theorem slem_of_isSymm [Nonempty V] (π : V → ℝ) {q : Matrix V V ℝ} (hq : q.IsSymm) :
    slem π q = Finset.univ.sup' Finset.univ_nonempty fun i ↦
      |(isHermitian_deflatedSymmTransition π hq).eigenvalues i| := by simp [slem, hq]

/-- The SLEM is always nonnegative. -/
theorem slem_nonneg [Nonempty V] (π : V → ℝ) (q : Matrix V V ℝ) : 0 ≤ slem π q := by
  dsimp [slem]; split_ifs with hq
  · obtain ⟨i₀⟩ := ‹Nonempty V›
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i ↦ |(isHermitian_deflatedSymmTransition π hq).eigenvalues i|)
        (Finset.mem_univ i₀))
  · exact le_rfl

/-- Every eigenvalue of `deflatedSymmTransition π q` has absolute value at most `slem π q`. -/
theorem abs_eigenvalues_le_slem [Nonempty V] (π : V → ℝ) {q : Matrix V V ℝ} (hq : q.IsSymm)
    (i : V) : |(isHermitian_deflatedSymmTransition π hq).eigenvalues i| ≤ slem π q := by
  rw [slem_of_isSymm π hq]
  exact Finset.le_sup' (fun j ↦ |(isHermitian_deflatedSymmTransition π hq).eigenvalues j|)
    (Finset.mem_univ i)

/-- Every sorted eigenvalue `eigenvalues₀` of `deflatedSymmTransition π q` has absolute value at
most `slem π q`. -/
theorem abs_eigenvalues₀_le_slem [Nonempty V] (π : V → ℝ) {q : Matrix V V ℝ} (hq : q.IsSymm)
    (i : Fin (Fintype.card V)) :
    |(isHermitian_deflatedSymmTransition π hq).eigenvalues₀ i| ≤ slem π q := by
  let hM := isHermitian_deflatedSymmTransition π hq
  have hroots : Multiset.map hM.eigenvalues₀ Finset.univ.val =
      Multiset.map hM.eigenvalues Finset.univ.val := by
    have h1 := hM.roots_charpoly_eq_eigenvalues₀
    have h2 := hM.roots_charpoly_eq_eigenvalues
    simpa using h1.symm.trans h2
  have hmem : hM.eigenvalues₀ i ∈ Multiset.map hM.eigenvalues Finset.univ.val := by
    rw [← hroots]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem
  rw [← hj]
  exact abs_eigenvalues_le_slem π hq j

/-- Characterization of `slem π q ≤ s` via eigenvalues. -/
theorem slem_le_iff_abs_eigenvalues_le [Nonempty V] (π : V → ℝ) {q : Matrix V V ℝ}
    (hq : q.IsSymm) (s : ℝ) :
    slem π q ≤ s ↔ ∀ i : V, |(isHermitian_deflatedSymmTransition π hq).eigenvalues i| ≤ s := by
  rw [slem_of_isSymm π hq, Finset.sup'_le_iff]; simp

/-- Extremal eigenvalue characterization of SLEM: $\mu(P) = \max(\max_i \lambda_i, -\min_i
\lambda_i)$ for the eigenvalues $\lambda_i$ of `deflatedSymmTransition π q`. -/
theorem slem_eq_max_sup_neg_inf [Nonempty V] (π : V → ℝ) {q : Matrix V V ℝ} (hq : q.IsSymm) :
    slem π q = max (Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ (isHermitian_deflatedSymmTransition π hq).eigenvalues i))
        (- Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ (isHermitian_deflatedSymmTransition π hq).eigenvalues i)) := by
  let eig := (isHermitian_deflatedSymmTransition π hq).eigenvalues
  rw [slem_of_isSymm π hq]; apply le_antisymm
  · rw [Finset.sup'_le_iff]; intro i _; rw [abs_le]
    refine ⟨?_, le_trans (Finset.le_sup' eig (Finset.mem_univ i)) (le_max_left _ _)⟩
    rw [neg_le]
    exact le_trans (neg_le_neg (Finset.inf'_le eig (Finset.mem_univ i))) (le_max_right _ _)
  · rw [max_le_iff]
    refine ⟨Finset.sup'_le _ _ fun i _ ↦ le_trans (le_abs_self (eig i))
      (Finset.le_sup' (fun j ↦ |eig j|) (Finset.mem_univ i)), ?_⟩
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty eig
    rw [hjeq, neg_le]
    exact neg_le_of_abs_le (Finset.le_sup' (fun k ↦ |eig k|) hj)

omit [Fintype V] in
private theorem isHermitian_smul_one_sub {A : Matrix V V ℝ} (hA : A.IsHermitian) (s : ℝ) :
    (s • (1 : Matrix V V ℝ) - A).IsHermitian := by
  rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, star_trivial, conjTranspose_one, hA.eq]

omit [Fintype V] in
private theorem isHermitian_smul_one_add {A : Matrix V V ℝ} (hA : A.IsHermitian) (s : ℝ) :
    (s • (1 : Matrix V V ℝ) + A).IsHermitian := by
  rw [IsHermitian, conjTranspose_add, conjTranspose_smul, star_trivial, conjTranspose_one, hA.eq]

private theorem posSemidef_smul_one_sub_iff_eigenvalues_le {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (s : ℝ) :
    (s • (1 : Matrix V V ℝ) - A).PosSemidef ↔ ∀ i : V, hA.eigenvalues i ≤ s := by
  have hspec : s • (1 : Matrix V V ℝ) - A =
      Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
        (diagonal fun i ↦ s - hA.eigenvalues i) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_one (Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary),
      ← map_smul, ← map_sub]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hspec, Unitary.conjStarAlgAut_apply,
    Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff]
  exact forall_congr' fun i ↦ sub_nonneg

private theorem posSemidef_smul_one_add_iff_neg_le_eigenvalues {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (s : ℝ) :
    (s • (1 : Matrix V V ℝ) + A).PosSemidef ↔ ∀ i : V, -s ≤ hA.eigenvalues i := by
  have hspec : s • (1 : Matrix V V ℝ) + A =
      Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
        (diagonal fun i ↦ s + hA.eigenvalues i) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_one (Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary),
      ← map_smul, ← map_add]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hspec, Unitary.conjStarAlgAut_apply,
    Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff]
  exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- SDP matrix-inequality characterization of SLEM (Eq. (8)): for symmetric $q$,
$\mu(P) \le s$ iff both $(s - 1) I + D^{-1/2} L(q) D^{-1/2} + \widetilde{J} \succeq 0$ and
$(s + 1) I - D^{-1/2} L(q) D^{-1/2} - \widetilde{J} \succeq 0$. -/
theorem slem_le_iff_posSemidef [Nonempty V] (π : V → ℝ) {q : Matrix V V ℝ} (hq : q.IsSymm) (s : ℝ) :
    slem π q ≤ s ↔ ((s - 1) • (1 : Matrix V V ℝ) +
          diagInvSqrtPi π * symmLaplacian q * diagInvSqrtPi π + projJ π).PosSemidef ∧
        ((s + 1) • (1 : Matrix V V ℝ) -
          diagInvSqrtPi π * symmLaplacian q * diagInvSqrtPi π - projJ π).PosSemidef := by
  let hM := isHermitian_deflatedSymmTransition π hq
  have hsub : (s - 1) • (1 : Matrix V V ℝ) +
      diagInvSqrtPi π * symmLaplacian q * diagInvSqrtPi π + projJ π =
      s • (1 : Matrix V V ℝ) - deflatedSymmTransition π q := by
    rw [deflatedSymmTransition_def, sub_smul, one_smul]; abel
  have hadd : (s + 1) • (1 : Matrix V V ℝ) -
      diagInvSqrtPi π * symmLaplacian q * diagInvSqrtPi π - projJ π =
      s • (1 : Matrix V V ℝ) + deflatedSymmTransition π q := by
    rw [deflatedSymmTransition_def, add_smul, one_smul]; abel
  rw [hsub, hadd, posSemidef_smul_one_sub_iff_eigenvalues_le hM s,
    posSemidef_smul_one_add_iff_neg_le_eigenvalues hM s,
    slem_le_iff_abs_eigenvalues_le π hq s, ← forall_and]
  exact forall_congr' fun i ↦ by rw [abs_le, and_comm]

/-- Rayleigh quotient characterization of SLEM: for positive $\pi$, symmetric $q$, and $s \ge 0$,
$\mu(P) \le s$ iff $(1 - s) \sum_v \pi_v x_v^2 \le x^T L(q) x \le (1 + s) \sum_v \pi_v x_v^2$
for all $x$ with $\sum_v \pi_v x_v = 0$. -/
theorem slem_le_iff_rayleigh [Nonempty V] {π : V → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix V V ℝ} (hq : q.IsSymm) {s : ℝ} (hs : 0 ≤ s) : slem π q ≤ s ↔
      ∀ x : V → ℝ, (∑ v : V, π v * x v = 0) →
        (1 - s) * (∑ v : V, π v * x v ^ 2) ≤ dotProduct x (symmLaplacian q *ᵥ x) ∧
          dotProduct x (symmLaplacian q *ᵥ x) ≤ (1 + s) * (∑ v : V, π v * x v ^ 2) := by
  let hM := isHermitian_deflatedSymmTransition π hq
  have hsdp : slem π q ≤ s ↔
      (s • (1 : Matrix V V ℝ) - deflatedSymmTransition π q).PosSemidef ∧
        (s • (1 : Matrix V V ℝ) + deflatedSymmTransition π q).PosSemidef := by
    rw [posSemidef_smul_one_sub_iff_eigenvalues_le hM s,
      posSemidef_smul_one_add_iff_neg_le_eigenvalues hM s,
      slem_le_iff_abs_eigenvalues_le π hq s, ← forall_and]
    exact forall_congr' fun i ↦ by rw [abs_le, and_comm]
  rw [hsdp, posSemidef_iff_dotProduct_mulVec, posSemidef_iff_dotProduct_mulVec]
  have hH1 : (s • (1 : Matrix V V ℝ) - deflatedSymmTransition π q).IsHermitian :=
    isHermitian_smul_one_sub hM s
  have hH2 : (s • (1 : Matrix V V ℝ) + deflatedSymmTransition π q).IsHermitian :=
    isHermitian_smul_one_add hM s
  simp only [hH1, hH2, true_and, star_trivial]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    let u : V → ℝ := fun v ↦ Real.sqrt (π v) * x v
    have hu_inv : diagInvSqrtPi π *ᵥ u = x := by
      ext v; dsimp [u]; rw [diagInvSqrtPi_def, mulVec_diagonal]
      exact inv_mul_cancel_left₀ (hπ.sqrt_ne_zero v) (x v)
    have hu_norm : dotProduct u u = ∑ v : V, π v * x v ^ 2 := by
      simp only [dotProduct, u]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      calc (Real.sqrt (π v) * x v) * (Real.sqrt (π v) * x v) =
            (Real.sqrt (π v) * Real.sqrt (π v)) * x v ^ 2 := by ring
        _ = π v * x v ^ 2 := by rw [Real.mul_self_sqrt (hπ.nonneg v)]
    have hu_orth : ∑ v : V, Real.sqrt (π v) * u v = 0 := by
      have : (∑ v : V, Real.sqrt (π v) * u v) = ∑ v : V, π v * x v :=
        Finset.sum_congr rfl fun v _ ↦ by
          dsimp [u]; rw [← mul_assoc, Real.mul_self_sqrt (hπ.nonneg v)]
      rw [this, hx]
    have hu_proj : dotProduct u (projJ π *ᵥ u) = 0 := by
      rw [dotProduct_projJ_mulVec, hu_orth, sq, mul_zero, zero_div]
    have hu_M : dotProduct u (deflatedSymmTransition π q *ᵥ u) =
        (∑ v : V, π v * x v ^ 2) - dotProduct x (symmLaplacian q *ᵥ x) := by
      rw [dotProduct_deflatedSymmTransition_mulVec, hu_inv, hu_norm, hu_proj, sub_zero]
    have h1u := h1 u; have h2u := h2 u
    simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hu_M, hu_norm] at h1u h2u
    constructor <;> linarith
  · intro hray
    suffices hboth : ∀ u : V → ℝ,
        0 ≤ u ⬝ᵥ (s • (1 : Matrix V V ℝ) - deflatedSymmTransition π q) *ᵥ u ∧
          0 ≤ u ⬝ᵥ (s • (1 : Matrix V V ℝ) + deflatedSymmTransition π q) *ᵥ u from
      ⟨fun u ↦ (hboth u).1, fun u ↦ (hboth u).2⟩
    intro u
    let S : ℝ := ∑ k : V, π k
    have hS_pos : 0 < S := hπ.sum_pos
    have hS_ne : S ≠ 0 := hS_pos.ne'
    let c : ℝ := (∑ k : V, Real.sqrt (π k) * u k) / S
    let y : V → ℝ := diagInvSqrtPi π *ᵥ u
    let x : V → ℝ := fun v ↦ y v - c
    have hy_apply : ∀ v : V, y v = (Real.sqrt (π v))⁻¹ * u v := fun v ↦ by
      dsimp [y]; rw [diagInvSqrtPi_def, mulVec_diagonal]
    have hpi_y : ∀ v : V, π v * y v = Real.sqrt (π v) * u v := fun v ↦ by
      calc
        π v * y v = (Real.sqrt (π v) * Real.sqrt (π v)) * ((Real.sqrt (π v))⁻¹ * u v) := by
          rw [Real.mul_self_sqrt (hπ.nonneg v), hy_apply]
        _ = (Real.sqrt (π v) * (Real.sqrt (π v))⁻¹) * (Real.sqrt (π v) * u v) := by ring
        _ = Real.sqrt (π v) * u v := by rw [mul_inv_cancel₀ (hπ.sqrt_ne_zero v), one_mul]
    have hx_orth : ∑ v : V, π v * x v = 0 := by
      have : (∑ v : V, π v * x v) = (∑ v : V, Real.sqrt (π v) * u v) - c * S := by
        simp only [x, mul_sub, Finset.sum_sub_distrib, hpi_y]
        congr 1; rw [← Finset.sum_mul, mul_comm]
      rw [this]; dsimp [c]; rw [div_mul_cancel₀ _ hS_ne, sub_self]
    have hx_quad : dotProduct x (symmLaplacian q *ᵥ x) =
        dotProduct y (symmLaplacian q *ᵥ y) := by
      rw [dotProduct_symmLaplacian_mulVec hq x, dotProduct_symmLaplacian_mulVec hq y]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp [x]; ring
    have hcS : ∑ v : V, Real.sqrt (π v) * u v = c * S := by
      dsimp [c]; exact (div_mul_cancel₀ _ hS_ne).symm
    have hx_norm : (∑ v : V, π v * x v ^ 2) + c ^ 2 * S = dotProduct u u := by
      have hterm : ∀ v : V,
          π v * x v ^ 2 = u v * u v - 2 * c * (Real.sqrt (π v) * u v) + c ^ 2 * π v := by
        intro v
        have hsqrt : Real.sqrt (π v) * y v = u v := by
          rw [hy_apply, mul_inv_cancel_left₀ (hπ.sqrt_ne_zero v)]
        calc
          π v * x v ^ 2 = (Real.sqrt (π v) * Real.sqrt (π v)) * (y v - c) ^ 2 := by
            rw [Real.mul_self_sqrt (hπ.nonneg v)]
          _ = (Real.sqrt (π v) * y v - c * Real.sqrt (π v)) ^ 2 := by ring
          _ = (u v - c * Real.sqrt (π v)) ^ 2 := by rw [hsqrt]
          _ = u v * u v - 2 * c * (Real.sqrt (π v) * u v) +
              (Real.sqrt (π v) * Real.sqrt (π v)) * c ^ 2 := by ring
          _ = u v * u v - 2 * c * (Real.sqrt (π v) * u v) + c ^ 2 * π v := by
            rw [Real.mul_self_sqrt (hπ.nonneg v), mul_comm (π v)]
      have hsum : (∑ v : V, π v * x v ^ 2) =
          dotProduct u u - 2 * c * (∑ v : V, Real.sqrt (π v) * u v) + c ^ 2 * S := by
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
      rw [hsum, hcS]; ring
    have hproj_eq : dotProduct u (projJ π *ᵥ u) = c ^ 2 * S := by
      rw [dotProduct_projJ_mulVec]
      change (∑ v : V, Real.sqrt (π v) * u v) ^ 2 / S = c ^ 2 * S
      rw [hcS, mul_pow, sq S, ← mul_assoc, mul_div_cancel_right₀ _ hS_ne]
    have hu_M : dotProduct u (deflatedSymmTransition π q *ᵥ u) =
        (∑ v : V, π v * x v ^ 2) - dotProduct x (symmLaplacian q *ᵥ x) := by
      rw [dotProduct_deflatedSymmTransition_mulVec, ← hx_quad, hproj_eq, ← hx_norm]; ring
    have hc2S_nonneg : 0 ≤ c ^ 2 * S := mul_nonneg (sq_nonneg c) hS_pos.le
    have hnorm_le : ∑ v : V, π v * x v ^ 2 ≤ dotProduct u u := by linarith
    obtain ⟨hL, hU⟩ := hray x hx_orth
    simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hu_M]
    have hs_le : s * (∑ v : V, π v * x v ^ 2) ≤ s * dotProduct u u :=
      mul_le_mul_of_nonneg_left hnorm_le hs
    constructor <;> linarith

/-- Test-vector lower bound on SLEM (upper eigenvalue tail). -/
theorem le_slem_of_test_vector_lower [Nonempty V] {π : V → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix V V ℝ} (hq : q.IsSymm) {B : ℝ} (x : V → ℝ)
    (horth : ∑ v : V, π v * x v = 0) (hpos : 0 < ∑ v : V, π v * x v ^ 2)
    (hquad : dotProduct x (symmLaplacian q *ᵥ x) ≤ (1 - B) * (∑ v : V, π v * x v ^ 2)) :
    B ≤ slem π q := by
  have hray := ((slem_le_iff_rayleigh hπ hq (slem_nonneg π q)).mp le_rfl x horth).1
  have h1 : 1 - slem π q ≤ 1 - B := le_of_mul_le_mul_right (le_trans hray hquad) hpos
  linarith

/-- Test-vector lower bound on SLEM (lower eigenvalue tail). -/
theorem le_slem_of_test_vector_upper [Nonempty V] {π : V → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix V V ℝ} (hq : q.IsSymm) {B : ℝ} (x : V → ℝ)
    (horth : ∑ v : V, π v * x v = 0) (hpos : 0 < ∑ v : V, π v * x v ^ 2)
    (hquad : (1 + B) * (∑ v : V, π v * x v ^ 2) ≤ dotProduct x (symmLaplacian q *ᵥ x)) :
    B ≤ slem π q := by
  have hray := ((slem_le_iff_rayleigh hπ hq (slem_nonneg π q)).mp le_rfl x horth).2
  have h1 : 1 + B ≤ 1 + slem π q := le_of_mul_le_mul_right (le_trans hquad hray) hpos
  linarith

omit [DecidableEq V] in
/-- Kernel consequence for positive semidefinite real matrices: if $A \succeq 0$ and $u^T A u =
0$, then $A u = 0$. -/
theorem mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero {A : Matrix V V ℝ} (hA : A.PosSemidef)
    {u : V → ℝ} (hu : dotProduct u (A *ᵥ u) = 0) : A *ᵥ u = 0 :=
  (hA.dotProduct_mulVec_zero_iff).mp hu

/-- Every eigenvalue of `symmTransition π q` is at most $1$ when $\pi > 0$, $q$ is symmetric, and
$q \ge 0$. -/
theorem symmTransition_eigenvalues_le_one {π : V → ℝ} (_hπ : IsPositiveDist π)
    {q : Matrix V V ℝ} (hq : q.IsSymm) (hq_nonneg : ∀ i j : V, 0 ≤ q i j) (i : V) :
    (isHermitian_symmTransition π hq).eigenvalues i ≤ 1 := by
  have hpsd : ((1 : ℝ) • (1 : Matrix V V ℝ) - symmTransition π q).PosSemidef := by
    have heq : (1 : ℝ) • (1 : Matrix V V ℝ) - symmTransition π q =
        (diagInvSqrtPi π)ᴴ * symmLaplacian q * diagInvSqrtPi π := by
      rw [one_smul, symmTransition_def, sub_sub_cancel,
        Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_diagInvSqrtPi π).eq]
    rw [heq]
    exact (symmLaplacian_posSemidef hq hq_nonneg).conjTranspose_mul_mul_same _
  exact (posSemidef_smul_one_sub_iff_eigenvalues_le (isHermitian_symmTransition π hq) 1).mp hpsd i

/-- Upper quadratic-form bound $x^T L(q) x \le 2 \sum_v \pi_v x_v^2$ when $q$ is symmetric,
$q \ge 0$, and $\sum_{k \ne v} q_{v,k} \le \pi_v$. -/
theorem dotProduct_symmLaplacian_mulVec_le_two_mul {π : V → ℝ}
    {q : Matrix V V ℝ} (hq : q.IsSymm) (hq_nonneg : ∀ i j : V, 0 ≤ q i j)
    (hq_sum : ∀ i : V, (∑ k with k ≠ i, q i k) ≤ π i) (x : V → ℝ) :
    dotProduct x (symmLaplacian q *ᵥ x) ≤ 2 * ∑ v : V, π v * x v ^ 2 := by
  rw [dotProduct_symmLaplacian_mulVec hq x]
  have h1 : ∑ i : V, ∑ j : V, q i j * (x i - x j) ^ 2 =
      ∑ i : V, ∑ j with j ≠ i, q i j * (x i - x j) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]
  have h2 : ∑ i : V, ∑ j with j ≠ i, q i j * (x i - x j) ^ 2 ≤
      ∑ i : V, ∑ j with j ≠ i, 2 * q i j * (x i ^ 2 + x j ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hsq : (x i - x j) ^ 2 ≤ 2 * (x i ^ 2 + x j ^ 2) := by nlinarith [sq_nonneg (x i + x j)]
    calc q i j * (x i - x j) ^ 2 ≤ q i j * (2 * (x i ^ 2 + x j ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (hq_nonneg i j)
      _ = 2 * q i j * (x i ^ 2 + x j ^ 2) := by ring
  have h3 : (∑ i : V, ∑ j with j ≠ i, 2 * q i j * (x i ^ 2 + x j ^ 2)) =
      4 * ∑ i : V, (∑ j with j ≠ i, q i j) * x i ^ 2 := by
    have hsplit : (∑ i : V, ∑ j with j ≠ i, 2 * q i j * (x i ^ 2 + x j ^ 2)) =
        (∑ i : V, ∑ j with j ≠ i, 2 * q i j * x i ^ 2) +
          (∑ i : V, ∑ j with j ≠ i, 2 * q i j * x j ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hL : (∑ i : V, ∑ j with j ≠ i, 2 * q i j * x i ^ 2) =
        2 * ∑ i : V, (∑ j with j ≠ i, q i j) * x i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hR : (∑ i : V, ∑ j with j ≠ i, 2 * q i j * x j ^ 2) =
        2 * ∑ i : V, (∑ j with j ≠ i, q i j) * x i ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h1 h2 h2
      · rw [hq.apply i j]; ring
      · exact absurd (Ne.symm h1) h2
      · exact absurd (Ne.symm h2) h1
      · ring
    rw [hsplit, hL, hR]; ring
  have h4 : ∑ i : V, (∑ j with j ≠ i, q i j) * x i ^ 2 ≤ ∑ i : V, π i * x i ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hq_sum i) (sq_nonneg _)
  linarith

/-- Every eigenvalue of `symmTransition π q` is at least $-1$ when $\pi > 0$, $q$ is symmetric,
$q \ge 0$, and $\sum_{k \ne i} q_{i,k} \le \pi_i$. -/
theorem neg_one_le_symmTransition_eigenvalues {π : V → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix V V ℝ} (hq : q.IsSymm) (hq_nonneg : ∀ i j : V, 0 ≤ q i j)
    (hq_sum : ∀ i : V, (∑ k with k ≠ i, q i k) ≤ π i) (i : V) :
    -1 ≤ (isHermitian_symmTransition π hq).eigenvalues i := by
  have hpsd : ((1 : ℝ) • (1 : Matrix V V ℝ) + symmTransition π q).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_smul_one_add (isHermitian_symmTransition π hq) 1) fun x ↦ ?_
    let u : V → ℝ := diagInvSqrtPi π *ᵥ x
    have hu_sq : ∀ v : V, π v * u v ^ 2 = x v ^ 2 := fun v ↦ by
      have huv : u v = (Real.sqrt (π v))⁻¹ * x v := by
        dsimp [u]; rw [diagInvSqrtPi_def, mulVec_diagonal]
      rw [huv, mul_pow, inv_pow, Real.sq_sqrt (hπ.nonneg v), ← mul_assoc,
        mul_inv_cancel₀ (hπ.ne_zero v), one_mul]
    have hdot_u : dotProduct u (symmLaplacian q *ᵥ u) =
        dotProduct x ((diagInvSqrtPi π * symmLaplacian q * diagInvSqrtPi π) *ᵥ x) := by
      dsimp [u]
      conv_rhs =>
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          ← mulVec_transpose, (isSymm_diagInvSqrtPi π).eq]
    have hquad : dotProduct x ((diagInvSqrtPi π * symmLaplacian q * diagInvSqrtPi π) *ᵥ x) ≤
        2 * dotProduct x x := by
      rw [← hdot_u]
      calc dotProduct u (symmLaplacian q *ᵥ u) ≤ 2 * ∑ v : V, π v * u v ^ 2 :=
            dotProduct_symmLaplacian_mulVec_le_two_mul hq hq_nonneg hq_sum u
        _ = 2 * dotProduct x x := by
            congr 1; simp only [dotProduct]
            exact Finset.sum_congr rfl fun v _ ↦ by simpa [sq] using hu_sq v
    have hadd : (1 : ℝ) • (1 : Matrix V V ℝ) + symmTransition π q =
        (2 : ℝ) • (1 : Matrix V V ℝ) - diagInvSqrtPi π * symmLaplacian q * diagInvSqrtPi π := by
      rw [symmTransition_def, one_smul, two_smul]; abel
    rw [hadd, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    change 0 ≤ 2 * dotProduct x x -
      dotProduct x ((diagInvSqrtPi π * symmLaplacian q * diagInvSqrtPi π) *ᵥ x)
    linarith
  exact (posSemidef_smul_one_add_iff_neg_le_eigenvalues
    (isHermitian_symmTransition π hq) 1).mp hpsd i

/-- For any nonnegative symmetric weight matrix $q$ with $\sum_{k \ne i} q_{i,k} \le \pi_i$,
$\mu(P) \le 1$. -/
theorem slem_le_one_of_feasible [Nonempty V] {π : V → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix V V ℝ} (hq : q.IsSymm) (hq_nonneg : ∀ i j : V, 0 ≤ q i j)
    (hq_sum : ∀ i : V, (∑ k with k ≠ i, q i k) ≤ π i) : slem π q ≤ 1 := by
  rw [slem_le_iff_rayleigh hπ hq zero_le_one]
  intro x _
  refine ⟨?_, ?_⟩
  · rw [sub_self, zero_mul]
    have hpsd := (symmLaplacian_posSemidef hq hq_nonneg).dotProduct_mulVec_nonneg x
    simpa [star_trivial] using hpsd
  · norm_num; exact dotProduct_symmLaplacian_mulVec_le_two_mul hq hq_nonneg hq_sum x

/-- The stationary eigenvalue $1$ is the largest eigenvalue of `symmTransition π q`:
$\lambda_1(P) = 1$ (`eigenvalues₀ 0 = 1`). -/
theorem symmTransition_eigenvalues₀_zero [Nonempty V] {π : V → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix V V ℝ} (hq : q.IsSymm) (hq_nonneg : ∀ i j : V, 0 ≤ q i j) :
    (isHermitian_symmTransition π hq).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 := by
  let hP := isHermitian_symmTransition π hq
  have hle : ∀ j : Fin (Fintype.card V), hP.eigenvalues₀ j ≤ 1 := fun j ↦ by
    have hroots : Multiset.map hP.eigenvalues₀ Finset.univ.val =
        Multiset.map hP.eigenvalues Finset.univ.val := by
      simpa using hP.roots_charpoly_eq_eigenvalues₀.symm.trans hP.roots_charpoly_eq_eigenvalues
    have hmem : hP.eigenvalues₀ j ∈ Multiset.map hP.eigenvalues Finset.univ.val := by
      rw [← hroots]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ j)
    obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hmem
    rw [← hk]; exact symmTransition_eigenvalues_le_one hπ hq hq_nonneg k
  have hroot1 : (1 : ℝ) ∈ (symmTransition π q).charpoly.roots := by
    have hdet : (Matrix.scalar V (1 : ℝ) - symmTransition π q).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun v ↦ Real.sqrt (π v), ?_, ?_⟩
      · intro hzero
        obtain ⟨v₀⟩ := ‹Nonempty V›
        exact hπ.sqrt_ne_zero v₀ (congr_fun hzero v₀)
      · rw [Matrix.scalar_apply, sub_mulVec, Matrix.diagonal_one, one_mulVec,
          symmTransition_mulVec_sqrt hπ q, sub_self]
    have heval : (symmTransition π q).charpoly.eval 1 = 0 := by
      rw [Matrix.eval_charpoly]; exact hdet
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr heval
  have hmem0 : (1 : ℝ) ∈ Multiset.map hP.eigenvalues₀ Finset.univ.val := by
    simpa [hP.roots_charpoly_eq_eigenvalues₀] using hroot1
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem0
  exact le_antisymm (hle ⟨0, Fintype.card_pos⟩) (hj ▸ hP.eigenvalues₀_antitone (Fin.zero_le j))

/-- Spectral identity (Eq. (2)): for `1 < Fintype.card V`, $\mu(P) = \max_{i=2,\dots,N}
|\lambda_i(P)|$. -/
theorem slem_eq_max_eigenvalues₀_nonstationary [Nonempty V] {π : V → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix V V ℝ} (hq : q.IsSymm) (hq_nonneg : ∀ i j : V, 0 ≤ q i j)
    (hcard : 1 < Fintype.card V) : slem π q = Finset.univ.sup'
      ⟨⟨0, Nat.sub_pos_of_lt hcard⟩, Finset.mem_univ _⟩ fun k : Fin (Fintype.card V - 1) ↦
        |(isHermitian_symmTransition π hq).eigenvalues₀ ⟨k.val + 1, by omega⟩| := by
  let hP := isHermitian_symmTransition π hq
  let hM := isHermitian_deflatedSymmTransition π hq
  have hchar := charpoly_symmTransition_add_rankOne hπ q
  have hroots_eq : (symmTransition π q).charpoly.roots + {0} =
      (deflatedSymmTransition π q).charpoly.roots + {1} := by
    have hPne : (symmTransition π q).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    have hMne : (deflatedSymmTransition π q).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    have hXne : (Polynomial.X : Polynomial ℝ) ≠ 0 := Polynomial.X_ne_zero
    have h1ne : (Polynomial.X - Polynomial.C (1 : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    have := congrArg Polynomial.roots hchar
    rwa [Polynomial.roots_mul (mul_ne_zero hPne hXne),
      Polynomial.roots_mul (mul_ne_zero hMne h1ne), Polynomial.roots_X,
      Polynomial.roots_X_sub_C] at this
  have hroot0 : (0 : ℝ) ∈ (deflatedSymmTransition π q).charpoly.roots := by
    have hdet : (Matrix.scalar V (0 : ℝ) - deflatedSymmTransition π q).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun v ↦ Real.sqrt (π v), ?_, ?_⟩
      · intro hzero; obtain ⟨v₀⟩ := ‹Nonempty V›
        exact hπ.sqrt_ne_zero v₀ (congr_fun hzero v₀)
      · rw [Matrix.scalar_apply, Matrix.diagonal_zero, zero_sub, neg_mulVec,
          deflatedSymmTransition_mulVec_sqrt hπ q, neg_zero]
    have heval : (deflatedSymmTransition π q).charpoly.eval 0 = 0 := by
      rw [Matrix.eval_charpoly]; exact hdet
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr heval
  have hroot1 : (1 : ℝ) ∈ (symmTransition π q).charpoly.roots := by
    have hev : (1 : ℝ) ∈ Multiset.map hP.eigenvalues₀ Finset.univ.val := by
      rw [← symmTransition_eigenvalues₀_zero hπ hq hq_nonneg]
      exact Multiset.mem_map_of_mem _
        (Finset.mem_univ (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)))
    simpa [hP.roots_charpoly_eq_eigenvalues₀] using hev
  have herase : ((symmTransition π q).charpoly.roots).erase 1 =
      ((deflatedSymmTransition π q).charpoly.roots).erase 0 := by
    have h1 := congrArg (fun m : Multiset ℝ ↦ (m.erase 0).erase 1) hroots_eq
    have hL : ((symmTransition π q).charpoly.roots + {0}).erase 0 =
        (symmTransition π q).charpoly.roots := by
      rw [Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self _)]; simp
    have hR : (((deflatedSymmTransition π q).charpoly.roots + {1}).erase 0).erase 1 =
        ((deflatedSymmTransition π q).charpoly.roots).erase 0 := by
      rw [Multiset.erase_add_left_pos _ hroot0,
        Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self _)]; simp
    rw [hL, hR] at h1
    exact h1
  let e : Fin (Fintype.card V) ≃ Fin ((Fintype.card V - 1) + 1) :=
    finCongr (by omega)
  have hP_erase : ((symmTransition π q).charpoly.roots).erase 1 =
      Finset.univ.val.map fun k : Fin (Fintype.card V - 1) ↦
        hP.eigenvalues₀ ⟨k.val + 1, by omega⟩ := by
    have huniv : Finset.univ.val =
        Multiset.map e.symm (Finset.univ : Finset (Fin ((Fintype.card V - 1) + 1))).val :=
      (Finset.map_univ_equiv e.symm).symm ▸ rfl
    have hmap : (symmTransition π q).charpoly.roots =
        Multiset.map (fun j : Fin ((Fintype.card V - 1) + 1) ↦ hP.eigenvalues₀ (e.symm j))
          Finset.univ.val := by
      have hm := hP.roots_charpoly_eq_eigenvalues₀
      simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hm
      rw [hm, huniv, Multiset.map_map]; rfl
    rw [hmap, Fin.univ_succ, Finset.cons_val, Multiset.map_cons]
    have h0 : hP.eigenvalues₀ (e.symm 0) = 1 := by
      simpa [e] using symmTransition_eigenvalues₀_zero hπ hq hq_nonneg
    rw [h0, Multiset.erase_cons_head, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun k _ ↦ by dsimp [e]; rfl
  have hne : (Finset.univ : Finset (Fin (Fintype.card V - 1))).Nonempty :=
    ⟨⟨0, Nat.sub_pos_of_lt hcard⟩, Finset.mem_univ _⟩
  have hnonneg : 0 ≤ Finset.univ.sup' hne
      fun k : Fin (Fintype.card V - 1) ↦ |hP.eigenvalues₀ ⟨k.val + 1, by omega⟩| :=
    le_trans (abs_nonneg _)
      (Finset.le_sup' (fun k : Fin (Fintype.card V - 1) ↦ |hP.eigenvalues₀ ⟨k.val + 1, by omega⟩|)
        (Finset.mem_univ ⟨0, Nat.sub_pos_of_lt hcard⟩))
  apply le_antisymm
  · rw [slem_le_iff_abs_eigenvalues_le π hq]
    intro i
    have hi : hM.eigenvalues i ∈ (deflatedSymmTransition π q).charpoly.roots := by
      have hm := hM.roots_charpoly_eq_eigenvalues
      simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hm
      rw [hm]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    by_cases hiz : hM.eigenvalues i = 0
    · rw [hiz, abs_zero]; exact hnonneg
    · have him : hM.eigenvalues i ∈ ((deflatedSymmTransition π q).charpoly.roots).erase 0 :=
        (Multiset.mem_erase_of_ne hiz).mpr hi
      rw [← herase, hP_erase] at him
      obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp him
      rw [← hk]
      exact Finset.le_sup'
        (fun j : Fin (Fintype.card V - 1) ↦ |hP.eigenvalues₀ ⟨j.val + 1, by omega⟩|)
        (Finset.mem_univ k)
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have hk : hP.eigenvalues₀ ⟨k.val + 1, by omega⟩ ∈
        ((symmTransition π q).charpoly.roots).erase 1 := by
      rw [hP_erase]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ k)
    rw [herase] at hk
    have hm : hP.eigenvalues₀ ⟨k.val + 1, by omega⟩ ∈
        (deflatedSymmTransition π q).charpoly.roots := Multiset.mem_of_mem_erase hk
    have hm2 : hP.eigenvalues₀ ⟨k.val + 1, by omega⟩ ∈
        Multiset.map hM.eigenvalues Finset.univ.val := by
      have hmr := hM.roots_charpoly_eq_eigenvalues
      simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hmr
      rwa [← hmr]
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm2
    rw [← hj]
    exact abs_eigenvalues_le_slem π hq j

/-- Eq. (2) second form: for `1 < Fintype.card V`, $\mu(P) = \max\{\lambda_2(P), -\lambda_N(P)\}$.
-/
theorem slem_eq_max_second_neg_last [Nonempty V] {π : V → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix V V ℝ} (hq : q.IsSymm) (hq_nonneg : ∀ i j : V, 0 ≤ q i j)
    (hcard : 1 < Fintype.card V) : slem π q = max
      ((isHermitian_symmTransition π hq).eigenvalues₀ ⟨1, hcard⟩)
      (- (isHermitian_symmTransition π hq).eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩) := by
  let hP := isHermitian_symmTransition π hq
  rw [slem_eq_max_eigenvalues₀_nonstationary hπ hq hq_nonneg hcard]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have hhi : hP.eigenvalues₀ ⟨k.val + 1, by omega⟩ ≤ hP.eigenvalues₀ ⟨1, hcard⟩ :=
      hP.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
    have hlo : hP.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩ ≤
        hP.eigenvalues₀ ⟨k.val + 1, by omega⟩ :=
      hP.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
    rw [abs_le]
    have hrm : -(hP.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩) ≤
        max (hP.eigenvalues₀ ⟨1, hcard⟩) (-hP.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩) :=
      le_max_right _ _
    exact ⟨by linarith, le_trans hhi (le_max_left _ _)⟩
  · rw [max_le_iff]
    refine ⟨le_trans (le_abs_self _) (Finset.le_sup'
      (fun k : Fin (Fintype.card V - 1) ↦ |hP.eigenvalues₀ ⟨k.val + 1, by omega⟩|)
      (Finset.mem_univ ⟨0, Nat.sub_pos_of_lt hcard⟩)), ?_⟩
    have hlast : (⟨(⟨Fintype.card V - 2, by omega⟩ : Fin (Fintype.card V - 1)).val + 1,
        by omega⟩ : Fin (Fintype.card V)) = ⟨Fintype.card V - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [← hlast]
    exact le_trans (neg_le_abs _) (Finset.le_sup'
      (fun k : Fin (Fintype.card V - 1) ↦ |hP.eigenvalues₀ ⟨k.val + 1, by omega⟩|)
      (Finset.mem_univ ⟨Fintype.card V - 2, by omega⟩))

end SpectralTheory

/-! ### Mixing Rate and Mixing Time -/

/-- The asymptotic mixing rate $\log(1 / \mu)$ associated with SLEM $\mu$. -/
noncomputable def mixingRate (μ : ℝ) : ℝ := Real.log (1 / μ)

/-- The asymptotic mixing time $\tau = 1 / \log(1 / \mu)$ associated with SLEM $\mu$. -/
noncomputable def mixingTime (μ : ℝ) : ℝ := 1 / Real.log (1 / μ)

/-- Definitional formula for `mixingRate`. -/
theorem mixingRate_def (μ : ℝ) : mixingRate μ = Real.log (1 / μ) := by rfl

/-- Definitional formula for `mixingTime`. -/
theorem mixingTime_def (μ : ℝ) : mixingTime μ = 1 / Real.log (1 / μ) := by rfl

/-- For $0 < \mu < 1$, the mixing rate $\log(1 / \mu)$ is strictly positive. -/
theorem mixingRate_pos {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) : 0 < mixingRate μ :=
  Real.log_pos (one_lt_div hμ0 |>.mpr hμ1)

/-- For $0 < \mu < 1$, the mixing time $\tau = 1 / \log(1 / \mu)$ is strictly positive. -/
theorem mixingTime_pos {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) : 0 < mixingTime μ :=
  one_div_pos.mpr (mixingRate_pos hμ0 hμ1)

/-- Smaller SLEM $\mu \in (0, 1)$ yields a strictly larger mixing rate. -/
theorem mixingRate_strictAntiOn : StrictAntiOn mixingRate (Set.Ioo 0 1) := fun _ ha _ hb hab ↦
  Real.log_lt_log (one_div_pos.mpr hb.1) (one_div_lt_one_div_of_lt ha.1 hab)

/-- Smaller SLEM $\mu \in (0, 1)$ yields a strictly smaller mixing time. -/
theorem mixingTime_strictMonoOn : StrictMonoOn mixingTime (Set.Ioo 0 1) := fun _ ha _ hb hab ↦
  one_div_lt_one_div_of_lt (mixingRate_pos hb.1 hb.2) (mixingRate_strictAntiOn ha hb hab)

/-! ### FMRMC Objective Vector and Pareto Optimality on $\mathcal{F}_m$ -/

/-- The multi-objective FMRMC objective map $f_0(q) = (\mu(P), P_{1,2}, \dots, P_{2m-1, 2m}) \in
\mathbb{R}^{m+1}$ represented via `fmrmcObjVec`, where $P_{2i-1, 2i} = q_{2i-1, 2i} / \pi_{2i-1}$.
-/
noncomputable def fmrmcWeightObj {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : Fin (m + 1) → ℝ :=
  fmrmcObjVec (slem π q) fun i ↦ q (bladeLeft i) (bladeRight i) / π (bladeLeft i)

/-- Definitional formula for `fmrmcWeightObj`. -/
theorem fmrmcWeightObj_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) :
    fmrmcWeightObj π q =
      fmrmcObjVec (slem π q) fun i ↦ q (bladeLeft i) (bladeRight i) / π (bladeLeft i) := by rfl

@[simp, grind =]
theorem fmrmcWeightObj_zero {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) :
    fmrmcWeightObj π q 0 = slem π q := by rfl

@[simp, grind =]
theorem fmrmcWeightObj_succ {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) (i : Fin m) :
    fmrmcWeightObj π q i.succ = q (bladeLeft i) (bladeRight i) / π (bladeLeft i) := by rfl

/-- Pareto optimality over the feasible friendship weight set in Problem (3)/(10). -/
def IsParetoOptimal {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : Prop :=
  IsParetoOptimalOn {q' | IsFeasibleFriendshipWeights π q'} (fmrmcWeightObj π) q

/-- Minimum element over the feasible friendship weight set in Problem (3)/(10). -/
def IsMinimumPoint {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : Prop :=
  IsMinimumPointOn {q' | IsFeasibleFriendshipWeights π q'} (fmrmcWeightObj π) q

/-- Unfolding lemma for `IsParetoOptimal`. -/
theorem isParetoOptimal_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : IsParetoOptimal π q ↔
      IsFeasibleFriendshipWeights π q ∧ ∀ q', IsFeasibleFriendshipWeights π q' →
        fmrmcWeightObj π q' ≤ fmrmcWeightObj π q →
          fmrmcWeightObj π q' = fmrmcWeightObj π q := by
  rw [IsParetoOptimal, isParetoOptimalOn_iff]; rfl

/-- Unfolding lemma for `IsMinimumPoint`. -/
theorem isMinimumPoint_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : IsMinimumPoint π q ↔
      IsFeasibleFriendshipWeights π q ∧ ∀ q', IsFeasibleFriendshipWeights π q' →
        fmrmcWeightObj π q ≤ fmrmcWeightObj π q' := by
  rw [IsMinimumPoint, isMinimumPointOn_def]; rfl

/-- Every minimum point of FMRMC is Pareto optimal. -/
theorem isParetoOptimal_of_isMinimumPoint {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq : IsMinimumPoint π q) :
    IsParetoOptimal π q := isParetoOptimalOn_of_isMinimumPointOn hq

/-- If `q₀` is a minimum point of FMRMC, its Pareto frontier in objective space is a singleton. -/
theorem image_paretoOptimal_eq_singleton_of_isMinimumPoint {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    {q₀ : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hq₀ : IsMinimumPoint π q₀) :
    fmrmcWeightObj π '' {q | IsParetoOptimal π q} = {fmrmcWeightObj π q₀} :=
  image_paretoOptimalOn_eq_singleton_of_isMinimumPointOn hq₀

/-! ### Equivalence with Transition-Matrix FMRMC Formulation (Problems (3)-(4)) -/

/-- Edge-weight matrix $q(P)$ recovered from a transition matrix $P$ by $q_{i,j} = \pi_i P_{i,j}$
for $i \ne j$ and $0$ on the diagonal (Eq. (5)). -/
def weightsOfTransition {V : Type*} [DecidableEq V] (π : V → ℝ) (P : Matrix V V ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else π i * P i j

/-- Definitional formula for `weightsOfTransition`. -/
theorem weightsOfTransition_def {V : Type*} [DecidableEq V] (π : V → ℝ) (P : Matrix V V ℝ) :
    weightsOfTransition π P = Matrix.of fun i j ↦ if i = j then 0 else π i * P i j := by rfl

@[simp, grind =]
theorem weightsOfTransition_apply_self {V : Type*} [DecidableEq V] (π : V → ℝ)
    (P : Matrix V V ℝ) (i : V) : weightsOfTransition π P i i = 0 := by
  simp [weightsOfTransition]

@[simp, grind =]
theorem weightsOfTransition_apply_of_ne {V : Type*} [DecidableEq V] (π : V → ℝ)
    (P : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    weightsOfTransition π P i j = π i * P i j := by
  simp [weightsOfTransition, hij]

/-- Recovery identity: `weightsOfTransition π (transitionMatrix π q) = q` for any feasible
weight matrix `q` and positive `π`. -/
theorem weightsOfTransition_transitionMatrix {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq : IsFeasibleFriendshipWeights π q) :
    weightsOfTransition π (transitionMatrix π q) = q := by
  ext i j
  by_cases hij : i = j
  · subst hij; rw [weightsOfTransition_apply_self, hq.diag_zero i]
  · rw [weightsOfTransition_apply_of_ne π _ hij, pi_mul_transitionMatrix_apply_of_ne hπ q hij]

/-- Inverse recovery identity: any feasible transition matrix $P$ equals
`transitionMatrix π (weightsOfTransition π P)` and induces feasible weights. -/
theorem eq_transitionMatrix_weightsOfTransition {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {P : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hP : IsFeasibleTransitionMatrix π P) :
    IsFeasibleFriendshipWeights π (weightsOfTransition π P) ∧
      P = transitionMatrix π (weightsOfTransition π P) := by
  have hq_nonneg : ∀ i j, 0 ≤ weightsOfTransition π P i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rw [weightsOfTransition_apply_self]
    · rw [weightsOfTransition_apply_of_ne π P hij]
      exact mul_nonneg (hπ.nonneg i) (Matrix.nonneg_of_mem_rowStochastic hP.rowStochastic)
  have hq_symm : (weightsOfTransition π P).IsSymm := by
    ext i j
    have hDB := (satisfiesDetailedBalance_def π P).mp
      ((satisfiesDetailedBalance_iff_diagPi_mul_eq π P).mpr hP.detailedBalance) i j
    by_cases hij : i = j
    · subst hij; simp
    · simp only [transpose_apply, weightsOfTransition_apply_of_ne π P hij,
        weightsOfTransition_apply_of_ne π P (Ne.symm hij)]
      exact hDB.symm
  have hq_zero : ∀ i j, ¬ (friendshipGraph m).Adj i j → weightsOfTransition π P i j = 0 :=
    fun i j hnadj ↦ by
      by_cases hij : i = j
      · subst hij; rw [weightsOfTransition_apply_self]
      · rw [weightsOfTransition_apply_of_ne π P hij, hP.zero_of_not_adj i j hij hnadj, mul_zero]
  have hq_sum : ∀ i, (∑ k with k ≠ i, weightsOfTransition π P i k) ≤ π i := fun i ↦ by
    have hrow := Matrix.sum_row_of_mem_rowStochastic hP.rowStochastic i
    have hpii : 0 ≤ P i i := Matrix.nonneg_of_mem_rowStochastic hP.rowStochastic
    have hsub : ∑ k with k ≠ i, P i k ≤ 1 := by
      have hsplit : P i i + ∑ k with k ≠ i, P i k = ∑ j, P i j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1; exact Finset.sum_congr (by ext k; simp [and_comm]) fun _ _ ↦ rfl
      linarith
    calc ∑ k with k ≠ i, weightsOfTransition π P i k = ∑ k with k ≠ i, π i * P i k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact weightsOfTransition_apply_of_ne π P (Ne.symm hk)
      _ = π i * ∑ k with k ≠ i, P i k := (Finset.mul_sum _ _ _).symm
      _ ≤ π i * 1 := mul_le_mul_of_nonneg_left hsub (hπ.nonneg i)
      _ = π i := mul_one _
  refine ⟨⟨hq_symm, hq_nonneg, hq_zero, hq_sum⟩, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [transitionMatrix_apply_self]
    have hqsum : ∑ k with k ≠ i, weightsOfTransition π P i k = π i * ∑ k with k ≠ i, P i k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact weightsOfTransition_apply_of_ne π P (Ne.symm hk)
    have hrow : P i i + ∑ k with k ≠ i, P i k = 1 := by
      rw [← Matrix.sum_row_of_mem_rowStochastic hP.rowStochastic i,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1; exact Finset.sum_congr (by ext k; simp [and_comm]) fun _ _ ↦ rfl
    rw [hqsum, mul_div_cancel_left₀ _ (hπ.ne_zero i)]
    linarith
  · rw [transitionMatrix_apply_of_ne π _ hij, weightsOfTransition_apply_of_ne π P hij,
      mul_div_cancel_left₀ _ (hπ.ne_zero i)]

/-- SLEM $\mu(P)$ of a reversible transition matrix $P$, defined via its symmetric weight matrix
$q(P)$ so it coincides with the spectral radius of $D^{1/2}(P - \mathbf{1}\pi^T / \sum_k \pi_k)
D^{-1/2}$. -/
noncomputable def slemTransition {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (π : V → ℝ) (P : Matrix V V ℝ) : ℝ :=
  slem π (weightsOfTransition π P)

/-- Definitional formula for `slemTransition`. -/
theorem slemTransition_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (π : V → ℝ) (P : Matrix V V ℝ) : slemTransition π P = slem π (weightsOfTransition π P) := by
  rfl

/-- Multi-objective FMRMC objective vector $f_0(P) = (\mu(P), P_{1,2}, \dots, P_{2m-1, 2m})$ on
transition matrices in Problem (3). -/
noncomputable def fmrmcTransitionObj {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (P : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : Fin (m + 1) → ℝ :=
  fmrmcObjVec (slemTransition π P) fun i ↦ P (bladeLeft i) (bladeRight i)

/-- Definitional formula for `fmrmcTransitionObj`. -/
theorem fmrmcTransitionObj_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (P : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : fmrmcTransitionObj π P =
      fmrmcObjVec (slemTransition π P) fun i ↦ P (bladeLeft i) (bladeRight i) := by rfl

/-- On `transitionMatrix π q` for feasible `q`, `fmrmcTransitionObj` agrees with
`fmrmcWeightObj`. -/
theorem fmrmcTransitionObj_transitionMatrix {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq : IsFeasibleFriendshipWeights π q) :
    fmrmcTransitionObj π (transitionMatrix π q) = fmrmcWeightObj π q := by
  rw [fmrmcTransitionObj_def, slemTransition_def, weightsOfTransition_transitionMatrix hπ hq,
    fmrmcWeightObj_def]
  congr 1; ext i; exact transitionMatrix_apply_of_ne π q (bladeLeft_ne_bladeRight i)

/-- Pareto optimality over feasible transition matrices in Problem (3). -/
def IsParetoOptimalTransition {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (P : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : Prop :=
  IsParetoOptimalOn {P' | IsFeasibleTransitionMatrix π P'} (fmrmcTransitionObj π) P

/-- Minimum point over feasible transition matrices in Problem (3). -/
def IsMinimumTransition {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (P : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : Prop :=
  IsMinimumPointOn {P' | IsFeasibleTransitionMatrix π P'} (fmrmcTransitionObj π) P

/-- Unfolding lemma for `IsParetoOptimalTransition`. -/
theorem isParetoOptimalTransition_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (P : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : IsParetoOptimalTransition π P ↔
      IsFeasibleTransitionMatrix π P ∧ ∀ P', IsFeasibleTransitionMatrix π P' →
        fmrmcTransitionObj π P' ≤ fmrmcTransitionObj π P →
          fmrmcTransitionObj π P' = fmrmcTransitionObj π P := by
  rw [IsParetoOptimalTransition, isParetoOptimalOn_iff]; rfl

/-- Unfolding lemma for `IsMinimumTransition`. -/
theorem isMinimumTransition_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (P : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : IsMinimumTransition π P ↔
      IsFeasibleTransitionMatrix π P ∧ ∀ P', IsFeasibleTransitionMatrix π P' →
        fmrmcTransitionObj π P ≤ fmrmcTransitionObj π P' := by
  rw [IsMinimumTransition, isMinimumPointOn_def]; rfl

/-- Exact equivalence between Pareto optimality in Problem (3) (`transitionMatrix π q`) and Problem
(10) (`q`). -/
theorem isParetoOptimalTransition_transitionMatrix_iff {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq : IsFeasibleFriendshipWeights π q) :
    IsParetoOptimalTransition π (transitionMatrix π q) ↔ IsParetoOptimal π q := by
  rw [isParetoOptimalTransition_def, isParetoOptimal_def, fmrmcTransitionObj_transitionMatrix hπ hq]
  simp only [hq.transitionMatrix_feasible hπ, hq, true_and]
  constructor
  · intro h q' hq' hle
    have hle' : fmrmcTransitionObj π (transitionMatrix π q') ≤ fmrmcWeightObj π q := by
      rwa [fmrmcTransitionObj_transitionMatrix hπ hq']
    have heq := h (transitionMatrix π q') (hq'.transitionMatrix_feasible hπ) hle'
    rwa [fmrmcTransitionObj_transitionMatrix hπ hq'] at heq
  · intro h P' hP' hle
    obtain ⟨hq', hP'_eq⟩ := eq_transitionMatrix_weightsOfTransition hπ hP'
    rw [hP'_eq] at hle ⊢
    rw [fmrmcTransitionObj_transitionMatrix hπ hq'] at hle ⊢
    exact h (weightsOfTransition π P') hq' hle

/-- Exact equivalence between minimum elements in Problem (3) (`transitionMatrix π q`) and Problem
(10) (`q`). -/
theorem isMinimumTransition_transitionMatrix_iff {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq : IsFeasibleFriendshipWeights π q) :
    IsMinimumTransition π (transitionMatrix π q) ↔ IsMinimumPoint π q := by
  rw [isMinimumTransition_def, isMinimumPoint_def, fmrmcTransitionObj_transitionMatrix hπ hq]
  simp only [hq.transitionMatrix_feasible hπ, hq, true_and]
  constructor
  · intro h q' hq'
    simpa [fmrmcTransitionObj_transitionMatrix hπ hq'] using
      h (transitionMatrix π q') (hq'.transitionMatrix_feasible hπ)
  · intro h P' hP'
    obtain ⟨hq', hP'_eq⟩ := eq_transitionMatrix_weightsOfTransition hπ hP'
    rw [hP'_eq, fmrmcTransitionObj_transitionMatrix hπ hq']
    exact h (weightsOfTransition π P') hq'

/-- Exact equality of Pareto frontiers in objective space between Problem (3) and Problem (10).
-/
theorem image_paretoOptimalTransition_eq_image {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) :
    fmrmcTransitionObj π '' {P | IsParetoOptimalTransition π P} =
      fmrmcWeightObj π '' {q | IsParetoOptimal π q} := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨P, hP, rfl⟩
    have hP_feas : IsFeasibleTransitionMatrix π P := (isParetoOptimalTransition_def π P).mp hP |>.1
    obtain ⟨hq, hP_eq⟩ := eq_transitionMatrix_weightsOfTransition hπ hP_feas
    refine ⟨weightsOfTransition π P, ?_, ?_⟩
    · rw [← isParetoOptimalTransition_transitionMatrix_iff hπ hq, ← hP_eq]; exact hP
    · rw [← fmrmcTransitionObj_transitionMatrix hπ hq, ← hP_eq]
  · rintro ⟨q, hq, rfl⟩
    have hq_feas : IsFeasibleFriendshipWeights π q := (isParetoOptimal_def π q).mp hq |>.1
    exact ⟨transitionMatrix π q, (isParetoOptimalTransition_transitionMatrix_iff hπ hq_feas).mpr hq,
      fmrmcTransitionObj_transitionMatrix hπ hq_feas⟩

end Papers.arxiv_2501_02117
