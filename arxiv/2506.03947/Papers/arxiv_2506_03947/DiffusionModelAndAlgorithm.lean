module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemima M. Tabeart, Selime Gürol, John W.
   Pearson, Anthony T. Weaver, "Block Alpha-Circulant Preconditioners for All-at-Once
   Diffusion-Based Covariance Operators", arXiv:2506.03947, https://arxiv.org/abs/2506.03947.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2506_03947.ChebyshevConvergence
public import Papers.arxiv_2506_03947.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 2D Dirichlet Diffusion Model and Algorithm 1 Resource Allocation

Formalizes Section 5 (Eq. `IminusLap`, the Daley diffusion parameter $\nu$, the $10$-th roots of
unity symmetries, and Section 5.1 Algorithm 1 `alg:AssignIterations`) and Appendix A
(`sec:Append`, eigenspectrum and unit-square asymptotics of the 2D shifted negative Dirichlet
Laplacian $A = I_{n_x^2} - (\nu / h^2) L$) of `arXiv:2506.03947` (`Resubmission.tex`).

## Main declarations

- `Papers.arxiv_2506_03947.diffusionEig2D`, `Papers.arxiv_2506_03947.diffusionEigvec1D`,
  `Papers.arxiv_2506_03947.diffusionEigvec2D`: closed-form eigenvalues and normalized tensor-
  product sine eigenvectors $X_{i,j} = V_i \otimes V_j$ of the 2D Dirichlet diffusion matrix.
- `Papers.arxiv_2506_03947.diffusionMatrix2D_eq_dstKron_mul_diagonal`,
  `Papers.arxiv_2506_03947.diffusionMatrix2D_mulVec_eigvec2D`,
  `Papers.arxiv_2506_03947.dotProduct_diffusionEigvec2D`,
  `Papers.arxiv_2506_03947.diffusionMatrix2D_posDef`: exact 2D DST-I diagonalization,
  orthonormal eigenvector equations, and positive definiteness.
- `Papers.arxiv_2506_03947.diffusionMatrix2D_minEigenvalue`,
  `Papers.arxiv_2506_03947.one_lt_diffusionMatrix2D_minEigenvalue`,
  `Papers.arxiv_2506_03947.diffusionMatrix2D_maxEigenvalue`,
  `Papers.arxiv_2506_03947.diffusionMatrix2D_minEigenvalue_lt_maxEigenvalue`: exact extreme
  eigenvalues $\mu_{\min} = \mu_{1,1} > 1$ and $\mu_{\max} = \mu_{n_x,n_x}$.
- `Papers.arxiv_2506_03947.tendsto_diffusionMinEig_atTop`,
  `Papers.arxiv_2506_03947.tendsto_diffusionMaxEig_gap_atTop`,
  `Papers.arxiv_2506_03947.tendsto_diffusionMaxEig_div_atTop`: unit-square mesh-refinement
  asymptotics as $n_x \to \infty$ with $h = 1 / (n_x + 1)$.
- `Papers.arxiv_2506_03947.daleyNu`, `Papers.arxiv_2506_03947.daleyNu_pos`,
  `Papers.arxiv_2506_03947.scaledRoot_ten_symmetries`: Daley parameter $\nu = D^2 / (2\ell - 4)$
  and $10$-th root-of-unity symmetry identities.
- `Papers.arxiv_2506_03947.alg1RawWeight`, `Papers.arxiv_2506_03947.alg1NormWeight`,
  `Papers.arxiv_2506_03947.alg1Allocation`: Algorithm 1 uneven Chebyshev iteration allocation
  together with normalization, equal asymptotic error tolerance, conjugate symmetry,
  monotonicity in $\Re(\lambda_j)$, extremal blocks, and total budget bounds.

## Source correspondence

- Section 5 (`Resubmission.tex`, lines 673–685, Eq. `IminusLap`), Section 5.1 (`Resubmission.tex`,
  lines 718–733, Algorithm 1 `alg:AssignIterations`), and Appendix A (`Resubmission.tex`,
  lines 1041–1063, `sec:Append`) of `arXiv:2506.03947`.
- All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2506_03947

open Matrix Filter
open scoped Matrix Kronecker Topology

public section

/-! ### Part 1: Appendix A eigenspectrum and asymptotics of the 2D Dirichlet diffusion operator -/

section DiffusionSpectrum

/-- Closed-form eigenvalues of the 2D shifted negative Dirichlet Laplacian:
$\mu_{i,j} = 1 + \frac{4\nu}{h^2}\left(\sin^2\frac{(i+1)\pi}{2(n_x+1)} +
\sin^2\frac{(j+1)\pi}{2(n_x+1)}\right)$ for 0-indexed $i, j \in \{0, \dots, n_x - 1\}$. -/
noncomputable def diffusionEig2D (nx : ℕ) (ν h : ℝ) (ij : Fin nx × Fin nx) : ℝ :=
  1 + (4 * ν / h ^ 2) *
    (Real.sin (((ij.1.1 + 1 : ℝ) * Real.pi) / (2 * ((nx : ℝ) + 1))) ^ 2 +
      Real.sin (((ij.2.1 + 1 : ℝ) * Real.pi) / (2 * ((nx : ℝ) + 1))) ^ 2)

/-- Definitional expansion of `diffusionEig2D`. -/
theorem diffusionEig2D_def (nx : ℕ) (ν h : ℝ) (ij : Fin nx × Fin nx) :
    diffusionEig2D nx ν h ij =
      1 + (4 * ν / h ^ 2) *
        (Real.sin (((ij.1.1 + 1 : ℝ) * Real.pi) / (2 * ((nx : ℝ) + 1))) ^ 2 +
          Real.sin (((ij.2.1 + 1 : ℝ) * Real.pi) / (2 * ((nx : ℝ) + 1))) ^ 2) := by
  rfl

/-- Normalized 1D discrete sine eigenvector $V_j \in \mathbb{R}^{n_x}$ given by the $j$-th column
of the orthonormal DST-I matrix. -/
noncomputable def diffusionEigvec1D (nx : ℕ) (j : Fin nx) : Fin nx → ℝ :=
  fun k ↦ Matrix.dstOneMatrix nx k j

/-- Definitional expansion of `diffusionEigvec1D`. -/
theorem diffusionEigvec1D_def (nx : ℕ) (j : Fin nx) :
    diffusionEigvec1D nx j = fun k ↦ Matrix.dstOneMatrix nx k j := by
  rfl

/-- Entrywise sine formula for the normalized 1D eigenvector $V_j$:
$(V_j)_k = \sqrt{\frac{2}{n_x + 1}} \sin\!\left(\frac{(k+1)(j+1)\pi}{n_x + 1}\right)$. -/
theorem diffusionEigvec1D_apply (nx : ℕ) (j k : Fin nx) :
    diffusionEigvec1D nx j k =
      Real.sqrt (2 / ((nx : ℝ) + 1)) *
        Real.sin (((k.1 + 1 : ℝ) * (j.1 + 1 : ℝ) * Real.pi) / ((nx : ℝ) + 1)) := by
  rw [diffusionEigvec1D_def]
  dsimp only
  rw [Matrix.dstOneMatrix_apply, Matrix.discreteSineMode_apply]
  congr 2
  push_cast
  ring

/-- Normalized 2D tensor-product eigenvector $X_{i,j} = V_i \otimes V_j$ of the 2D shifted
negative Dirichlet Laplacian. -/
noncomputable def diffusionEigvec2D (nx : ℕ) (ij : Fin nx × Fin nx) : Fin nx × Fin nx → ℝ :=
  fun pq ↦ diffusionEigvec1D nx ij.1 pq.1 * diffusionEigvec1D nx ij.2 pq.2

/-- Definitional expansion of `diffusionEigvec2D`. -/
theorem diffusionEigvec2D_def (nx : ℕ) (ij : Fin nx × Fin nx) :
    diffusionEigvec2D nx ij =
      fun pq ↦ diffusionEigvec1D nx ij.1 pq.1 * diffusionEigvec1D nx ij.2 pq.2 := by
  rfl

/-- Entrywise evaluation of `diffusionEigvec2D`. -/
@[simp]
theorem diffusionEigvec2D_apply (nx : ℕ) (ij pq : Fin nx × Fin nx) :
    diffusionEigvec2D nx ij pq =
      diffusionEigvec1D nx ij.1 pq.1 * diffusionEigvec1D nx ij.2 pq.2 := by
  rfl

private lemma dstKron_mul_self (nx : ℕ) :
    (Matrix.dstOneMatrix nx ⊗ₖ Matrix.dstOneMatrix nx) *
      (Matrix.dstOneMatrix nx ⊗ₖ Matrix.dstOneMatrix nx) = 1 := by
  rw [← Matrix.mul_kronecker_mul, Matrix.dstOneMatrix_mul_self, Matrix.one_kronecker_one]

private lemma isSymm_dstKron (nx : ℕ) :
    (Matrix.dstOneMatrix nx ⊗ₖ Matrix.dstOneMatrix nx).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_kronecker, (Matrix.isSymm_dstOneMatrix nx).eq]

private lemma diffusionEigvec2D_eq_dstKron_mulVec_single (nx : ℕ) (ij : Fin nx × Fin nx) :
    diffusionEigvec2D nx ij =
      (Matrix.dstOneMatrix nx ⊗ₖ Matrix.dstOneMatrix nx) *ᵥ Pi.single ij 1 := by
  ext pq
  simp only [diffusionEigvec2D_apply, diffusionEigvec1D_def, Matrix.mulVec_single,
    Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one,
    Matrix.col_apply, Matrix.kroneckerMap_apply]

/-- Exact 2D orthonormal DST-I spectral diagonalization of the 2D shifted negative Dirichlet
Laplacian `diffusionMatrix2D`. -/
theorem diffusionMatrix2D_eq_dstKron_mul_diagonal (nx : ℕ) (ν h : ℝ) :
    diffusionMatrix2D nx ν h =
      (Matrix.dstOneMatrix nx ⊗ₖ Matrix.dstOneMatrix nx) *
        Matrix.diagonal (diffusionEig2D nx ν h) *
        (Matrix.dstOneMatrix nx ⊗ₖ Matrix.dstOneMatrix nx) := by
  set Q := Matrix.dstOneMatrix nx
  set d : Fin nx → ℝ := fun k ↦ (1 / h ^ 2) * Matrix.poissonTridiagEig nx k
  have hQ : Q * Q = 1 := Matrix.dstOneMatrix_mul_self nx
  have hL : Matrix.dirichletLaplacian1D nx h = Q * Matrix.diagonal d * Q :=
    Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal nx h
  have h1 : (1 : Matrix (Fin nx × Fin nx) (Fin nx × Fin nx) ℝ) =
      (Q ⊗ₖ Q) * (1 : Matrix (Fin nx × Fin nx) (Fin nx × Fin nx) ℝ) * (Q ⊗ₖ Q) := by
    rw [Matrix.mul_one, dstKron_mul_self]
  have hL1 : Matrix.dirichletLaplacian1D nx h ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ) =
      (Q ⊗ₖ Q) * (Matrix.diagonal d ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ)) * (Q ⊗ₖ Q) := by
    rw [hL, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hQ]
  have h1L : (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ Matrix.dirichletLaplacian1D nx h =
      (Q ⊗ₖ Q) * ((1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ Matrix.diagonal d) * (Q ⊗ₖ Q) := by
    rw [hL, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hQ]
  have hdiag :
      (1 : Matrix (Fin nx × Fin nx) (Fin nx × Fin nx) ℝ) +
        ν • (Matrix.diagonal d ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ) +
          (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ Matrix.diagonal d) =
      Matrix.diagonal (diffusionEig2D nx ν h) := by
    ext ⟨i, j⟩ ⟨p, q⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases hi : i = p <;> by_cases hj : j = q
    · subst hi; subst hj
      simp only [and_self, ↓reduceIte, mul_one, one_mul, diffusionEig2D_def, d,
        Matrix.poissonTridiagEig_def]
      ring
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  rw [diffusionMatrix2D_def, Matrix.kroneckerSum_def, h1, hL1, h1L, ← hdiag]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Exact eigenvector equation for the 2D shifted negative Dirichlet Laplacian:
$A X_{i,j} = \mu_{i,j} X_{i,j}$. -/
theorem diffusionMatrix2D_mulVec_eigvec2D (nx : ℕ) (ν h : ℝ) (ij : Fin nx × Fin nx) :
    diffusionMatrix2D nx ν h *ᵥ diffusionEigvec2D nx ij =
      diffusionEig2D nx ν h ij • diffusionEigvec2D nx ij := by
  rw [diffusionMatrix2D_eq_dstKron_mul_diagonal, diffusionEigvec2D_eq_dstKron_mulVec_single,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, dstKron_mul_self, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1
  ext kl
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with hkl
  · subst hkl; simp
  · simp

/-- Orthonormality of the 2D tensor-product sine eigenvectors:
$\langle X_{i,j}, X_{k,l} \rangle = \delta_{(i,j),(k,l)}$. -/
theorem dotProduct_diffusionEigvec2D (nx : ℕ) (ij kl : Fin nx × Fin nx) :
    dotProduct (diffusionEigvec2D nx ij) (diffusionEigvec2D nx kl) =
      if ij = kl then 1 else 0 := by
  set Q := Matrix.dstOneMatrix nx
  have hsym : (Q ⊗ₖ Q)ᵀ = Q ⊗ₖ Q := (isSymm_dstKron nx).eq
  have hdot : dotProduct (diffusionEigvec2D nx ij) (diffusionEigvec2D nx kl) =
      ((Q ⊗ₖ Q)ᵀ * (Q ⊗ₖ Q)) ij kl := by
    simp only [dotProduct, Matrix.mul_apply, Matrix.transpose_apply, diffusionEigvec2D_apply,
      diffusionEigvec1D_def, Matrix.kroneckerMap_apply, Q]
  rw [hdot, hsym, dstKron_mul_self, Matrix.one_apply]

private lemma dotProduct_diffusionMatrix2D_mulVec (nx : ℕ) (ν h : ℝ)
    (c : Fin nx × Fin nx → ℝ) :
    dotProduct c (diffusionMatrix2D nx ν h *ᵥ c) =
      ∑ ij : Fin nx × Fin nx,
        diffusionEig2D nx ν h ij *
          (((Matrix.dstOneMatrix nx ⊗ₖ Matrix.dstOneMatrix nx) *ᵥ c) ij) ^ 2 := by
  set K := Matrix.dstOneMatrix nx ⊗ₖ Matrix.dstOneMatrix nx
  have hsym : Kᵀ = K := (isSymm_dstKron nx).eq
  rw [diffusionMatrix2D_eq_dstKron_mul_diagonal, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun ij _ ↦ by ring

private lemma dotProduct_dstKron_mulVec (nx : ℕ) (c : Fin nx × Fin nx → ℝ) :
    ∑ ij : Fin nx × Fin nx,
        (((Matrix.dstOneMatrix nx ⊗ₖ Matrix.dstOneMatrix nx) *ᵥ c) ij) ^ 2 =
      dotProduct c c := by
  set K := Matrix.dstOneMatrix nx ⊗ₖ Matrix.dstOneMatrix nx
  have hsym : Kᵀ = K := (isSymm_dstKron nx).eq
  have hsq : ∑ ij : Fin nx × Fin nx, ((K *ᵥ c) ij) ^ 2 = dotProduct (K *ᵥ c) (K *ᵥ c) := by
    simp only [dotProduct, sq]
  rw [hsq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, Matrix.mulVec_mulVec,
    dstKron_mul_self, Matrix.one_mulVec]

private lemma sin_angle_bounds (nx : ℕ) (k : Fin nx) :
    0 < Real.sin (Real.pi / (2 * ((nx : ℝ) + 1))) ∧
    Real.sin (Real.pi / (2 * ((nx : ℝ) + 1))) ≤
      Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((nx : ℝ) + 1))) ∧
    Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((nx : ℝ) + 1))) ≤
      Real.sin ((nx : ℝ) * Real.pi / (2 * ((nx : ℝ) + 1))) := by
  have hden : (0 : ℝ) < 2 * ((nx : ℝ) + 1) := by positivity
  have hk_ge : (1 : ℝ) ≤ (k.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k.1]
  have hk_le : (k.1 : ℝ) + 1 ≤ (nx : ℝ) := by exact_mod_cast k.2
  have hlo_pos : 0 < Real.pi / (2 * ((nx : ℝ) + 1)) := div_pos Real.pi_pos hden
  have hhi_le : (nx : ℝ) * Real.pi / (2 * ((nx : ℝ) + 1)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hden two_pos]
    nlinarith [Real.pi_pos]
  have h1 : Real.pi / (2 * ((nx : ℝ) + 1)) ≤
      ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((nx : ℝ) + 1)) := by
    rw [div_le_div_iff_of_pos_right hden]
    nlinarith [Real.pi_pos]
  have h2 : ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((nx : ℝ) + 1)) ≤
      (nx : ℝ) * Real.pi / (2 * ((nx : ℝ) + 1)) := by
    rw [div_le_div_iff_of_pos_right hden]
    nlinarith [Real.pi_pos]
  have hlo_lt_pi : Real.pi / (2 * ((nx : ℝ) + 1)) < Real.pi := by
    have : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
    linarith
  have hneg_le : -(Real.pi / 2) ≤ Real.pi / (2 * ((nx : ℝ) + 1)) := by linarith [Real.pi_pos]
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hlo_pos hlo_lt_pi,
    Real.sin_le_sin_of_le_of_le_pi_div_two hneg_le (le_trans h2 hhi_le) h1,
    Real.sin_le_sin_of_le_of_le_pi_div_two (le_trans hneg_le h1) hhi_le h2⟩

private lemma diffusionEig2D_ge_min {nx : ℕ} {ν h : ℝ} (hν : 0 < ν) (hh : h ≠ 0)
    (ij : Fin nx × Fin nx) :
    1 + (8 * ν / h ^ 2) * Real.sin (Real.pi / (2 * ((nx : ℝ) + 1))) ^ 2 ≤
      diffusionEig2D nx ν h ij := by
  obtain ⟨hs0, hs1, -⟩ := sin_angle_bounds nx ij.1
  obtain ⟨-, hs2, -⟩ := sin_angle_bounds nx ij.2
  have hsq1 : Real.sin (Real.pi / (2 * ((nx : ℝ) + 1))) ^ 2 ≤
      Real.sin (((ij.1.1 + 1 : ℝ) * Real.pi) / (2 * ((nx : ℝ) + 1))) ^ 2 := by
    nlinarith
  have hsq2 : Real.sin (Real.pi / (2 * ((nx : ℝ) + 1))) ^ 2 ≤
      Real.sin (((ij.2.1 + 1 : ℝ) * Real.pi) / (2 * ((nx : ℝ) + 1))) ^ 2 := by
    nlinarith
  have hcoef : 0 < 4 * ν / h ^ 2 := div_pos (by linarith) (sq_pos_of_ne_zero hh)
  rw [diffusionEig2D_def]
  have h8 : 8 * ν / h ^ 2 = 2 * (4 * ν / h ^ 2) := by ring
  rw [h8]
  nlinarith

private lemma diffusionEig2D_le_max {nx : ℕ} {ν h : ℝ} (hν : 0 < ν) (hh : h ≠ 0)
    (ij : Fin nx × Fin nx) :
    diffusionEig2D nx ν h ij ≤
      1 + (8 * ν / h ^ 2) * Real.sin ((nx : ℝ) * Real.pi / (2 * ((nx : ℝ) + 1))) ^ 2 := by
  obtain ⟨hs0, hs1l, hs1u⟩ := sin_angle_bounds nx ij.1
  obtain ⟨-, hs2l, hs2u⟩ := sin_angle_bounds nx ij.2
  have hsq1 : Real.sin (((ij.1.1 + 1 : ℝ) * Real.pi) / (2 * ((nx : ℝ) + 1))) ^ 2 ≤
      Real.sin ((nx : ℝ) * Real.pi / (2 * ((nx : ℝ) + 1))) ^ 2 := by
    nlinarith
  have hsq2 : Real.sin (((ij.2.1 + 1 : ℝ) * Real.pi) / (2 * ((nx : ℝ) + 1))) ^ 2 ≤
      Real.sin ((nx : ℝ) * Real.pi / (2 * ((nx : ℝ) + 1))) ^ 2 := by
    nlinarith
  have hcoef : 0 < 4 * ν / h ^ 2 := div_pos (by linarith) (sq_pos_of_ne_zero hh)
  rw [diffusionEig2D_def]
  have h8 : 8 * ν / h ^ 2 = 2 * (4 * ν / h ^ 2) := by ring
  rw [h8]
  nlinarith

/-- Positive definiteness of the 2D shifted negative Dirichlet Laplacian for $\nu > 0$ and
$h \ne 0$. -/
theorem diffusionMatrix2D_posDef (nx : ℕ) {ν h : ℝ} (hν : 0 < ν) (hh : h ≠ 0) :
    (diffusionMatrix2D nx ν h).PosDef := by
  have hsym : (diffusionMatrix2D nx ν h).IsSymm := by
    rw [diffusionMatrix2D_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_smul,
      ((Matrix.isSymm_dirichletLaplacian1D nx h).kroneckerSum
        (Matrix.isSymm_dirichletLaplacian1D nx h)).eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsym) ?_
  intro c hc
  have hcc : 0 < dotProduct c c := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := c)).mpr hc
  have hge : dotProduct c c ≤ dotProduct c (diffusionMatrix2D nx ν h *ᵥ c) := by
    rw [dotProduct_diffusionMatrix2D_mulVec, ← dotProduct_dstKron_mulVec nx c]
    refine Finset.sum_le_sum fun ij _ ↦ ?_
    have h1 : 1 ≤ diffusionEig2D nx ν h ij := by
      have hmin := diffusionEig2D_ge_min hν hh ij
      have hcoef : 0 ≤ 8 * ν / h ^ 2 := div_nonneg (by linarith) (sq_nonneg h)
      nlinarith [sq_nonneg (Real.sin (Real.pi / (2 * ((nx : ℝ) + 1))))]
    nlinarith [sq_nonneg (((Matrix.dstOneMatrix nx ⊗ₖ Matrix.dstOneMatrix nx) *ᵥ c) ij)]
  simpa only [star_trivial] using lt_of_lt_of_le hcc hge

/-- Exact minimum eigenvalue of the 2D Dirichlet diffusion operator:
$\mu_{\min} = \mu_{1,1} = 1 + \frac{8\nu}{h^2}\sin^2\!\left(\frac{\pi}{2(n_x+1)}\right)$. -/
theorem diffusionMatrix2D_minEigenvalue {nx : ℕ} (h_nx : 0 < nx) {ν h : ℝ} (hν : 0 < ν)
    (hh : h ≠ 0) :
    (diffusionMatrix2D_posDef nx hν hh).isHermitian.isSymm.minEigenvalue =
      1 + (8 * ν / h ^ 2) * Real.sin (Real.pi / (2 * ((nx : ℝ) + 1))) ^ 2 := by
  have : Nonempty (Fin nx × Fin nx) := ⟨(⟨0, h_nx⟩, ⟨0, h_nx⟩)⟩
  set μmin := 1 + (8 * ν / h ^ 2) * Real.sin (Real.pi / (2 * ((nx : ℝ) + 1))) ^ 2
  apply le_antisymm
  · set v := diffusionEigvec2D nx (⟨0, h_nx⟩, ⟨0, h_nx⟩)
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := dotProduct_diffusionEigvec2D nx (⟨0, h_nx⟩, ⟨0, h_nx⟩) (⟨0, h_nx⟩, ⟨0, h_nx⟩)
      simp [v, h0] at h1
    have heig : diffusionMatrix2D nx ν h *ᵥ v = μmin • v := by
      have hv := diffusionMatrix2D_mulVec_eigvec2D nx ν h (⟨0, h_nx⟩, ⟨0, h_nx⟩)
      have hμ : diffusionEig2D nx ν h (⟨0, h_nx⟩, ⟨0, h_nx⟩) = μmin := by
        simp only [diffusionEig2D_def, μmin, Nat.cast_zero, zero_add, one_mul]
        ring
      rwa [hμ] at hv
    have hsym := (diffusionMatrix2D_posDef nx hν hh).isHermitian.isSymm
    exact (hsym.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig).1
  · have hsym := (diffusionMatrix2D_posDef nx hν hh).isHermitian.isSymm
    refine hsym.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    rw [dotProduct_diffusionMatrix2D_mulVec, ← dotProduct_dstKron_mulVec nx c, Finset.mul_sum]
    exact Finset.sum_le_sum fun ij _ ↦
      mul_le_mul_of_nonneg_right (diffusionEig2D_ge_min hν hh ij) (sq_nonneg _)

/-- Strict lower bound $\mu_{\min} > 1$ for the 2D Dirichlet diffusion operator when $n_x > 0$,
$\nu > 0$, and $h \ne 0$. -/
theorem one_lt_diffusionMatrix2D_minEigenvalue {nx : ℕ} (h_nx : 0 < nx) {ν h : ℝ} (hν : 0 < ν)
    (hh : h ≠ 0) :
    1 < (diffusionMatrix2D_posDef nx hν hh).isHermitian.isSymm.minEigenvalue := by
  rw [diffusionMatrix2D_minEigenvalue h_nx hν hh]
  have hsin : 0 < Real.sin (Real.pi / (2 * ((nx : ℝ) + 1))) :=
    (sin_angle_bounds nx ⟨0, h_nx⟩).1
  have hcoef : 0 < 8 * ν / h ^ 2 := div_pos (by linarith) (sq_pos_of_ne_zero hh)
  nlinarith [sq_pos_of_pos hsin]

/-- Exact maximum eigenvalue of the 2D Dirichlet diffusion operator:
$\mu_{\max} = \mu_{n_x,n_x} =
1 + \frac{8\nu}{h^2}\sin^2\!\left(\frac{n_x\pi}{2(n_x+1)}\right)$. -/
theorem diffusionMatrix2D_maxEigenvalue {nx : ℕ} (h_nx : 0 < nx) {ν h : ℝ} (hν : 0 < ν)
    (hh : h ≠ 0) :
    (diffusionMatrix2D_posDef nx hν hh).isHermitian.isSymm.maxEigenvalue =
      1 + (8 * ν / h ^ 2) * Real.sin ((nx : ℝ) * Real.pi / (2 * ((nx : ℝ) + 1))) ^ 2 := by
  have : Nonempty (Fin nx × Fin nx) := ⟨(⟨0, h_nx⟩, ⟨0, h_nx⟩)⟩
  set μmax := 1 + (8 * ν / h ^ 2) * Real.sin ((nx : ℝ) * Real.pi / (2 * ((nx : ℝ) + 1))) ^ 2
  apply le_antisymm
  · have hsym := (diffusionMatrix2D_posDef nx hν hh).isHermitian.isSymm
    refine hsym.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    rw [dotProduct_diffusionMatrix2D_mulVec, ← dotProduct_dstKron_mulVec nx c, Finset.mul_sum]
    exact Finset.sum_le_sum fun ij _ ↦
      mul_le_mul_of_nonneg_right (diffusionEig2D_le_max hν hh ij) (sq_nonneg _)
  · set idx : Fin nx := ⟨nx - 1, Nat.sub_lt h_nx Nat.one_pos⟩
    set v := diffusionEigvec2D nx (idx, idx)
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := dotProduct_diffusionEigvec2D nx (idx, idx) (idx, idx)
      simp [v, h0] at h1
    have hidx_cast : ((idx.1 : ℝ) + 1) = (nx : ℝ) := by
      have : idx.1 + 1 = nx := Nat.sub_add_cancel h_nx
      exact_mod_cast this
    have heig : diffusionMatrix2D nx ν h *ᵥ v = μmax • v := by
      have hv := diffusionMatrix2D_mulVec_eigvec2D nx ν h (idx, idx)
      have hμ : diffusionEig2D nx ν h (idx, idx) = μmax := by
        simp only [diffusionEig2D_def, μmax, hidx_cast]
        ring
      rwa [hμ] at hv
    have hsym := (diffusionMatrix2D_posDef nx hν hh).isHermitian.isSymm
    exact (hsym.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig).2

/-- Strict separation $\mu_{\min} < \mu_{\max}$ of the extreme eigenvalues of the 2D Dirichlet
diffusion operator whenever $n_x \ge 2$, $\nu > 0$, and $h \ne 0$. -/
theorem diffusionMatrix2D_minEigenvalue_lt_maxEigenvalue {nx : ℕ} (h_nx : 2 ≤ nx) {ν h : ℝ}
    (hν : 0 < ν) (hh : h ≠ 0) :
    (diffusionMatrix2D_posDef nx hν hh).isHermitian.isSymm.minEigenvalue <
      (diffusionMatrix2D_posDef nx hν hh).isHermitian.isSymm.maxEigenvalue := by
  have hpos : 0 < nx := by omega
  rw [diffusionMatrix2D_minEigenvalue hpos hν hh, diffusionMatrix2D_maxEigenvalue hpos hν hh]
  have hden : (0 : ℝ) < 2 * ((nx : ℝ) + 1) := by positivity
  have hnx_gt : (1 : ℝ) < (nx : ℝ) := by exact_mod_cast (by omega : 1 < nx)
  have hlo_pos : 0 < Real.pi / (2 * ((nx : ℝ) + 1)) := div_pos Real.pi_pos hden
  have hlt_angle : Real.pi / (2 * ((nx : ℝ) + 1)) <
      (nx : ℝ) * Real.pi / (2 * ((nx : ℝ) + 1)) := by
    rw [div_lt_div_iff_of_pos_right hden]
    nlinarith [Real.pi_pos]
  have hhi_le : (nx : ℝ) * Real.pi / (2 * ((nx : ℝ) + 1)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hden two_pos]
    nlinarith [Real.pi_pos]
  have hsin_lt : Real.sin (Real.pi / (2 * ((nx : ℝ) + 1))) <
      Real.sin ((nx : ℝ) * Real.pi / (2 * ((nx : ℝ) + 1))) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hhi_le hlt_angle
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * ((nx : ℝ) + 1))) :=
    (sin_angle_bounds nx ⟨0, hpos⟩).1
  have hsq_lt : Real.sin (Real.pi / (2 * ((nx : ℝ) + 1))) ^ 2 <
      Real.sin ((nx : ℝ) * Real.pi / (2 * ((nx : ℝ) + 1))) ^ 2 := by
    nlinarith
  have hcoef : 0 < 8 * ν / h ^ 2 := div_pos (by linarith) (sq_pos_of_ne_zero hh)
  nlinarith

private lemma tendsto_scaled_sin_sq_atTop (ν : ℝ) :
    Tendsto
      (fun nx : ℕ ↦
        8 * ν * ((nx : ℝ) + 1) ^ 2 * Real.sin (Real.pi / (2 * ((nx : ℝ) + 1))) ^ 2)
      atTop (𝓝 (2 * ν * Real.pi ^ 2)) := by
  let a : ℕ → ℝ := fun nx ↦ Real.pi / (2 * ((nx : ℝ) + 1))
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    have hden : Tendsto (fun nx : ℕ ↦ 2 * ((nx : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop two_pos (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop hden
  have ha_ne : ∀ nx : ℕ, a nx ≠ 0 := fun nx ↦
    div_ne_zero Real.pi_ne_zero (by positivity)
  have ha_within : Tendsto a atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_tendsto
      (Filter.Eventually.of_forall ha_ne)
  have hsin_div : Tendsto (fun nx : ℕ ↦ Real.sin (a nx) / a nx) atTop (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp ha_within
  have hsq : Tendsto (fun nx : ℕ ↦ (2 * ν * Real.pi ^ 2) * (Real.sin (a nx) / a nx) ^ 2)
      atTop (𝓝 (2 * ν * Real.pi ^ 2)) := by
    simpa [one_pow, mul_one] using (hsin_div.pow 2).const_mul (2 * ν * Real.pi ^ 2)
  refine hsq.congr fun nx ↦ ?_
  have hden_ne : (nx : ℝ) + 1 ≠ 0 := by positivity
  simp only [a]
  field_simp [hden_ne, Real.pi_ne_zero]
  ring

/-- Unit-square asymptotic limit for the minimum eigenvalue of $A$ as $n_x \to \infty$ with
$h = 1 / (n_x + 1)$: $\mu_{\min}(n_x) \to 1 + 2 \nu \pi^2$. -/
theorem tendsto_diffusionMinEig_atTop (ν : ℝ) :
    Tendsto
      (fun nx : ℕ ↦
        1 + 8 * ν * ((nx : ℝ) + 1) ^ 2 * Real.sin (Real.pi / (2 * ((nx : ℝ) + 1))) ^ 2)
      atTop (𝓝 (1 + 2 * ν * Real.pi ^ 2)) :=
  (tendsto_scaled_sin_sq_atTop ν).const_add 1

/-- Unit-square asymptotic gap for the maximum eigenvalue of $A$ as $n_x \to \infty$ with
$h = 1 / (n_x + 1)$: $(1 + 8\nu / h^2) - \mu_{\max}(n_x) \to 2 \nu \pi^2$. -/
theorem tendsto_diffusionMaxEig_gap_atTop (ν : ℝ) :
    Tendsto
      (fun nx : ℕ ↦
        (1 + 8 * ν * ((nx : ℝ) + 1) ^ 2) -
          (1 + 8 * ν * ((nx : ℝ) + 1) ^ 2 *
            Real.sin ((nx : ℝ) * Real.pi / (2 * ((nx : ℝ) + 1))) ^ 2))
      atTop (𝓝 (2 * ν * Real.pi ^ 2)) := by
  refine (tendsto_scaled_sin_sq_atTop ν).congr fun nx ↦ ?_
  have hden_ne : (nx : ℝ) + 1 ≠ 0 := by positivity
  have hangle : (nx : ℝ) * Real.pi / (2 * ((nx : ℝ) + 1)) =
      Real.pi / 2 - Real.pi / (2 * ((nx : ℝ) + 1)) := by
    field_simp [hden_ne]
    ring
  rw [hangle, Real.sin_pi_div_two_sub]
  have hpyth := Real.sin_sq_add_cos_sq (Real.pi / (2 * ((nx : ℝ) + 1)))
  linear_combination 8 * ν * ((nx : ℝ) + 1) ^ 2 * hpyth

/-- Unit-square asymptotic equivalence for the maximum eigenvalue of $A$ as $n_x \to \infty$
with $h = 1 / (n_x + 1)$ and $\nu > 0$: $\mu_{\max}(n_x) / (1 + 8\nu / h^2) \to 1$. -/
theorem tendsto_diffusionMaxEig_div_atTop {ν : ℝ} (hν : 0 < ν) :
    Tendsto
      (fun nx : ℕ ↦
        (1 + 8 * ν * ((nx : ℝ) + 1) ^ 2 *
          Real.sin ((nx : ℝ) * Real.pi / (2 * ((nx : ℝ) + 1))) ^ 2) /
        (1 + 8 * ν * ((nx : ℝ) + 1) ^ 2))
      atTop (𝓝 1) := by
  have hden : Tendsto (fun nx : ℕ ↦ 1 + 8 * ν * ((nx : ℝ) + 1) ^ 2) atTop atTop := by
    have hsq : Tendsto (fun nx : ℕ ↦ ((nx : ℝ) + 1) ^ 2) atTop atTop := by
      have h1 : Tendsto (fun nx : ℕ ↦ (nx : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa only [sq] using h1.atTop_mul_atTop₀ h1
    exact tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop (by linarith) hsq)
  have hgap_div :
      Tendsto
        (fun nx : ℕ ↦
          ((1 + 8 * ν * ((nx : ℝ) + 1) ^ 2) -
            (1 + 8 * ν * ((nx : ℝ) + 1) ^ 2 *
              Real.sin ((nx : ℝ) * Real.pi / (2 * ((nx : ℝ) + 1))) ^ 2)) /
          (1 + 8 * ν * ((nx : ℝ) + 1) ^ 2))
        atTop (𝓝 0) :=
    (tendsto_diffusionMaxEig_gap_atTop ν).div_atTop hden
  have hlim :
      Tendsto
        (fun nx : ℕ ↦
          1 - ((1 + 8 * ν * ((nx : ℝ) + 1) ^ 2) -
            (1 + 8 * ν * ((nx : ℝ) + 1) ^ 2 *
              Real.sin ((nx : ℝ) * Real.pi / (2 * ((nx : ℝ) + 1))) ^ 2)) /
          (1 + 8 * ν * ((nx : ℝ) + 1) ^ 2))
        atTop (𝓝 1) := by
    simpa only [sub_zero] using hgap_div.const_sub 1
  refine hlim.congr fun nx ↦ ?_
  have hpos : (0 : ℝ) < 1 + 8 * ν * ((nx : ℝ) + 1) ^ 2 := by positivity
  field_simp [hpos.ne']
  ring

end DiffusionSpectrum

/-! ### Daley diffusion parameter and 10th-root-of-unity symmetries -/

section ExperimentalParameters

/-- Daley diffusion parameter $\nu = D^2 / (2\ell - 4)$ parameterized by the Daley lengthscale
$D$ and the number of diffusion steps $\ell$. -/
noncomputable def daleyNu (D : ℝ) (ℓ : ℕ) : ℝ :=
  D ^ 2 / (2 * (ℓ : ℝ) - 4)

/-- Definitional expansion of `daleyNu`. -/
theorem daleyNu_def (D : ℝ) (ℓ : ℕ) :
    daleyNu D ℓ = D ^ 2 / (2 * (ℓ : ℝ) - 4) := by
  rfl

/-- Positivity of the Daley diffusion parameter for $D \ne 0$ and $\ell > 2$. -/
theorem daleyNu_pos {D : ℝ} (hD : D ≠ 0) {ℓ : ℕ} (hℓ : 2 < ℓ) : 0 < daleyNu D ℓ := by
  rw [daleyNu_def]
  have hℓr : (2 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  exact div_pos (sq_pos_of_ne_zero hD) (by linarith)

private lemma scaledRoot_ten_one_eq_exp (j : Fin 10) :
    scaledRoot 10 1 j = Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / 10) := by
  rw [scaledRoot_def, Real.one_rpow, Complex.ofReal_one, one_mul]
  norm_num

private lemma scaledRoot_ten_add_five {j k : Fin 10} (hjk : k.1 = j.1 + 5) :
    scaledRoot 10 1 k = -scaledRoot 10 1 j := by
  rw [scaledRoot_ten_one_eq_exp, scaledRoot_ten_one_eq_exp, hjk]
  have hexp :
      2 * Real.pi * Complex.I * ((j.1 + 5 : ℕ) : ℂ) / 10 =
        2 * Real.pi * Complex.I * (j.1 : ℂ) / 10 + Real.pi * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-- Exact symmetry identities among the $10$-th roots of unity `scaledRoot 10 1`
(0-indexed `Fin 10`):
$[1, \lambda_1, \lambda_2, -\overline{\lambda}_2, -\overline{\lambda}_1, -1, -\lambda_1,
-\lambda_2, \overline{\lambda}_2, \overline{\lambda}_1]$. -/
theorem scaledRoot_ten_symmetries :
    scaledRoot 10 1 (0 : Fin 10) = 1 ∧
    scaledRoot 10 1 (5 : Fin 10) = -1 ∧
    scaledRoot 10 1 (3 : Fin 10) = -starRingEnd ℂ (scaledRoot 10 1 (2 : Fin 10)) ∧
    scaledRoot 10 1 (4 : Fin 10) = -starRingEnd ℂ (scaledRoot 10 1 (1 : Fin 10)) ∧
    scaledRoot 10 1 (6 : Fin 10) = -scaledRoot 10 1 (1 : Fin 10) ∧
    scaledRoot 10 1 (7 : Fin 10) = -scaledRoot 10 1 (2 : Fin 10) ∧
    scaledRoot 10 1 (8 : Fin 10) = starRingEnd ℂ (scaledRoot 10 1 (2 : Fin 10)) ∧
    scaledRoot 10 1 (9 : Fin 10) = starRingEnd ℂ (scaledRoot 10 1 (1 : Fin 10)) := by
  have h0 : scaledRoot 10 1 (0 : Fin 10) = 1 := by
    simpa [Real.one_rpow] using scaledRoot_zero (by omega : 0 < 10) 1
  have h5 : scaledRoot 10 1 (5 : Fin 10) = -1 := by
    simpa [Real.one_rpow] using scaledRoot_half (by omega : 0 < 10) ⟨5, rfl⟩ 1
  have h8 : scaledRoot 10 1 (8 : Fin 10) = starRingEnd ℂ (scaledRoot 10 1 (2 : Fin 10)) :=
    scaledRoot_conj (ℓ := 10) 1 (j := (8 : Fin 10)) (by decide)
  have h9 : scaledRoot 10 1 (9 : Fin 10) = starRingEnd ℂ (scaledRoot 10 1 (1 : Fin 10)) :=
    scaledRoot_conj (ℓ := 10) 1 (j := (9 : Fin 10)) (by decide)
  have h6 : scaledRoot 10 1 (6 : Fin 10) = -scaledRoot 10 1 (1 : Fin 10) :=
    scaledRoot_ten_add_five (j := (1 : Fin 10)) (k := (6 : Fin 10)) rfl
  have h7 : scaledRoot 10 1 (7 : Fin 10) = -scaledRoot 10 1 (2 : Fin 10) :=
    scaledRoot_ten_add_five (j := (2 : Fin 10)) (k := (7 : Fin 10)) rfl
  have h3 : scaledRoot 10 1 (3 : Fin 10) = -starRingEnd ℂ (scaledRoot 10 1 (2 : Fin 10)) := by
    have h83 : scaledRoot 10 1 (8 : Fin 10) = -scaledRoot 10 1 (3 : Fin 10) :=
      scaledRoot_ten_add_five (j := (3 : Fin 10)) (k := (8 : Fin 10)) rfl
    rw [← h8, h83, neg_neg]
  have h4 : scaledRoot 10 1 (4 : Fin 10) = -starRingEnd ℂ (scaledRoot 10 1 (1 : Fin 10)) := by
    have h94 : scaledRoot 10 1 (9 : Fin 10) = -scaledRoot 10 1 (4 : Fin 10) :=
      scaledRoot_ten_add_five (j := (4 : Fin 10)) (k := (9 : Fin 10)) rfl
    rw [← h9, h94, neg_neg]
  exact ⟨h0, h5, h3, h4, h6, h7, h8, h9⟩

end ExperimentalParameters

/-! ### Part 2: Algorithm 1 uneven Chebyshev iteration allocation -/

section Algorithm1

/-- Unnormalized iteration weight $r(j) = \ln(\sigma_0) / \ln(\sigma_j)$ assigned to sub-problem
$j$ by Algorithm 1 (0-indexed: $j = 0$ corresponds to the real root $\alpha^{1/\ell}$). -/
noncomputable def alg1RawWeight (ℓ : ℕ) (hℓ : 0 < ℓ) (μmin μmax α : ℝ) (j : Fin ℓ) : ℝ :=
  Real.log (chebConvFactor μmin μmax (scaledRoot ℓ α ⟨0, hℓ⟩).re) /
    Real.log (chebConvFactor μmin μmax (scaledRoot ℓ α j).re)

/-- Definitional expansion of `alg1RawWeight`. -/
theorem alg1RawWeight_def (ℓ : ℕ) (hℓ : 0 < ℓ) (μmin μmax α : ℝ) (j : Fin ℓ) :
    alg1RawWeight ℓ hℓ μmin μmax α j =
      Real.log (chebConvFactor μmin μmax (scaledRoot ℓ α ⟨0, hℓ⟩).re) /
        Real.log (chebConvFactor μmin μmax (scaledRoot ℓ α j).re) := by
  rfl

/-- Normalized iteration weight $\tilde{r}(j) = r(j) / \sum_{k} r(k)$ in Algorithm 1. -/
noncomputable def alg1NormWeight (ℓ : ℕ) (hℓ : 0 < ℓ) (μmin μmax α : ℝ) (j : Fin ℓ) : ℝ :=
  alg1RawWeight ℓ hℓ μmin μmax α j / ∑ k : Fin ℓ, alg1RawWeight ℓ hℓ μmin μmax α k

/-- Definitional expansion of `alg1NormWeight`. -/
theorem alg1NormWeight_def (ℓ : ℕ) (hℓ : 0 < ℓ) (μmin μmax α : ℝ) (j : Fin ℓ) :
    alg1NormWeight ℓ hℓ μmin μmax α j =
      alg1RawWeight ℓ hℓ μmin μmax α j / ∑ k : Fin ℓ, alg1RawWeight ℓ hℓ μmin μmax α k := by
  rfl

/-- Integer Chebyshev iteration allocation $\lfloor \tilde{r}(j)\,\ell\,n_x\,\eta \rfloor$ for
sub-problem $j$ in Algorithm 1. -/
noncomputable def alg1Allocation (ℓ : ℕ) (hℓ : 0 < ℓ) (nx : ℕ) (μmin μmax α η : ℝ)
    (j : Fin ℓ) : ℕ :=
  Nat.floor (alg1NormWeight ℓ hℓ μmin μmax α j * (ℓ : ℝ) * (nx : ℝ) * η)

/-- Definitional expansion of `alg1Allocation`. -/
theorem alg1Allocation_def (ℓ : ℕ) (hℓ : 0 < ℓ) (nx : ℕ) (μmin μmax α η : ℝ) (j : Fin ℓ) :
    alg1Allocation ℓ hℓ nx μmin μmax α η j =
      Nat.floor (alg1NormWeight ℓ hℓ μmin μmax α j * (ℓ : ℝ) * (nx : ℝ) * η) := by
  rfl

private lemma rpow_inv_lt_of_lt_pow' {ℓ : ℕ} (hℓ : 0 < ℓ) {α μ : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (h : α < μ ^ ℓ) : α ^ ((ℓ : ℝ)⁻¹) < μ := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have h1 := Real.rpow_lt_rpow hα.le h (inv_pos.mpr hℓpos)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hμ.le, mul_inv_cancel₀ hℓpos.ne',
    Real.rpow_one] at h1

private lemma scaledRoot_re_le_zero {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα0 : 0 < α) (j : Fin ℓ) :
    (scaledRoot ℓ α j).re ≤ (scaledRoot ℓ α ⟨0, hℓ⟩).re := by
  rw [scaledRoot_zero hℓ α, Complex.ofReal_re]
  exact (norm_scaledRoot hα0 j).2

private lemma scaledRoot_re_lt_mu {ℓ : ℕ} (hℓ : 0 < ℓ) {μmin α : ℝ}
    (hμmin : 0 < μmin) (hα0 : 0 < α) (hα_lt : α < μmin ^ ℓ) (j : Fin ℓ) :
    (scaledRoot ℓ α j).re < μmin :=
  lt_of_le_of_lt (norm_scaledRoot hα0 j).2 (rpow_inv_lt_of_lt_pow' hℓ hα0 hμmin hα_lt)

private lemma chebConvFactor_mem_Ioo {μmin μmax r : ℝ} (hμ : μmin < μmax) (hr : r < μmin) :
    0 < chebConvFactor μmin μmax r ∧ chebConvFactor μmin μmax r < 1 := by
  obtain ⟨hpos, hlt, hlt1⟩ := chebConvFactor_strictMono hμ (sub_one_lt r) hr
  exact ⟨lt_trans hpos hlt, hlt1⟩

private lemma log_chebConvFactor_neg {ℓ : ℕ} (hℓ : 0 < ℓ) {μmin μmax α : ℝ}
    (hμmin : 0 < μmin) (hμ : μmin < μmax) (hα0 : 0 < α) (hα_lt : α < μmin ^ ℓ) (j : Fin ℓ) :
    Real.log (chebConvFactor μmin μmax (scaledRoot ℓ α j).re) < 0 := by
  obtain ⟨hpos, hlt1⟩ := chebConvFactor_mem_Ioo hμ (scaledRoot_re_lt_mu hℓ hμmin hα0 hα_lt j)
  exact Real.log_neg hpos hlt1

private lemma chebConvFactor_mono_re {μmin μmax r₁ r₂ : ℝ} (hμ : μmin < μmax)
    (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < μmin) :
    chebConvFactor μmin μmax r₁ ≤ chebConvFactor μmin μmax r₂ := by
  rcases eq_or_lt_of_le hr₁₂ with rfl | hlt
  · exact le_rfl
  · exact (chebConvFactor_strictMono hμ hlt hr₂).2.1.le

/-- The $0$-th block (corresponding to the real positive root $\lambda_0 = \alpha^{1/\ell}$)
receives unit unnormalized weight $r(0) = 1$. -/
theorem alg1RawWeight_zero {ℓ : ℕ} (hℓ : 0 < ℓ) {μmin μmax α : ℝ}
    (hμmin : 0 < μmin) (hμ : μmin < μmax) (hα0 : 0 < α) (hα_lt : α < μmin ^ ℓ) :
    alg1RawWeight ℓ hℓ μmin μmax α ⟨0, hℓ⟩ = 1 := by
  rw [alg1RawWeight_def]
  exact div_self (log_chebConvFactor_neg hℓ hμmin hμ hα0 hα_lt ⟨0, hℓ⟩).ne

/-- Every unnormalized Algorithm 1 weight satisfies $r(j) \in (0, 1]$. -/
theorem alg1RawWeight_mem_Ioc {ℓ : ℕ} (hℓ : 0 < ℓ) {μmin μmax α : ℝ}
    (hμmin : 0 < μmin) (hμ : μmin < μmax) (hα0 : 0 < α) (hα_lt : α < μmin ^ ℓ) (j : Fin ℓ) :
    alg1RawWeight ℓ hℓ μmin μmax α j ∈ Set.Ioc 0 1 := by
  have hlog0 : Real.log (chebConvFactor μmin μmax (scaledRoot ℓ α ⟨0, hℓ⟩).re) < 0 :=
    log_chebConvFactor_neg hℓ hμmin hμ hα0 hα_lt ⟨0, hℓ⟩
  have hlogj : Real.log (chebConvFactor μmin μmax (scaledRoot ℓ α j).re) < 0 :=
    log_chebConvFactor_neg hℓ hμmin hμ hα0 hα_lt j
  have hσj_pos : 0 < chebConvFactor μmin μmax (scaledRoot ℓ α j).re :=
    (chebConvFactor_mem_Ioo hμ (scaledRoot_re_lt_mu hℓ hμmin hα0 hα_lt j)).1
  have hσ_le : chebConvFactor μmin μmax (scaledRoot ℓ α j).re ≤
      chebConvFactor μmin μmax (scaledRoot ℓ α ⟨0, hℓ⟩).re :=
    chebConvFactor_mono_re hμ (scaledRoot_re_le_zero hℓ hα0 j)
      (scaledRoot_re_lt_mu hℓ hμmin hα0 hα_lt ⟨0, hℓ⟩)
  have hlog_le : Real.log (chebConvFactor μmin μmax (scaledRoot ℓ α j).re) ≤
      Real.log (chebConvFactor μmin μmax (scaledRoot ℓ α ⟨0, hℓ⟩).re) :=
    Real.log_le_log hσj_pos hσ_le
  rw [Set.mem_Ioc, alg1RawWeight_def]
  refine ⟨div_pos_of_neg_of_neg hlog0 hlogj, ?_⟩
  rw [← neg_div_neg_eq]
  exact (div_le_one (neg_pos.mpr hlogj)).mpr (neg_le_neg hlog_le)

/-- Equal asymptotic error-tolerance identity across all sub-problems:
$r(j) \ln(\sigma_j) = \ln(\sigma_0)$ for every $j \in \{0, \dots, \ell - 1\}$. -/
theorem alg1RawWeight_mul_log_eq {ℓ : ℕ} (hℓ : 0 < ℓ) {μmin μmax α : ℝ}
    (hμmin : 0 < μmin) (hμ : μmin < μmax) (hα0 : 0 < α) (hα_lt : α < μmin ^ ℓ) (j : Fin ℓ) :
    alg1RawWeight ℓ hℓ μmin μmax α j *
        Real.log (chebConvFactor μmin μmax (scaledRoot ℓ α j).re) =
      Real.log (chebConvFactor μmin μmax (scaledRoot ℓ α ⟨0, hℓ⟩).re) := by
  rw [alg1RawWeight_def]
  exact div_mul_cancel₀ _ (log_chebConvFactor_neg hℓ hμmin hμ hα0 hα_lt j).ne

/-- Exponential form of equal asymptotic error tolerance: $\sigma_j^{r(j)} = \sigma_0$ for every
sub-problem $j$. -/
theorem chebConvFactor_rpow_alg1RawWeight {ℓ : ℕ} (hℓ : 0 < ℓ) {μmin μmax α : ℝ}
    (hμmin : 0 < μmin) (hμ : μmin < μmax) (hα0 : 0 < α) (hα_lt : α < μmin ^ ℓ) (j : Fin ℓ) :
    (chebConvFactor μmin μmax (scaledRoot ℓ α j).re) ^ (alg1RawWeight ℓ hℓ μmin μmax α j) =
      chebConvFactor μmin μmax (scaledRoot ℓ α ⟨0, hℓ⟩).re := by
  have hσj_pos : 0 < chebConvFactor μmin μmax (scaledRoot ℓ α j).re :=
    (chebConvFactor_mem_Ioo hμ (scaledRoot_re_lt_mu hℓ hμmin hα0 hα_lt j)).1
  have hσ0_pos : 0 < chebConvFactor μmin μmax (scaledRoot ℓ α ⟨0, hℓ⟩).re :=
    (chebConvFactor_mem_Ioo hμ (scaledRoot_re_lt_mu hℓ hμmin hα0 hα_lt ⟨0, hℓ⟩)).1
  rw [Real.rpow_def_of_pos hσj_pos, mul_comm,
    alg1RawWeight_mul_log_eq hℓ hμmin hμ hα0 hα_lt j, Real.exp_log hσ0_pos]

/-- Conjugate symmetry of unnormalized Algorithm 1 weights:
$r(\ell - j) = r(j)$ for $0 < j < \ell$. -/
theorem alg1RawWeight_conj {ℓ : ℕ} (hℓ : 0 < ℓ) (μmin μmax α : ℝ) {j : Fin ℓ} (hj : 0 < j.1) :
    alg1RawWeight ℓ hℓ μmin μmax α ⟨ℓ - j.1, Nat.sub_lt hℓ hj⟩ =
      alg1RawWeight ℓ hℓ μmin μmax α j := by
  have hre : (scaledRoot ℓ α ⟨ℓ - j.1, Nat.sub_lt hℓ hj⟩).re = (scaledRoot ℓ α j).re := by
    simpa [Complex.conj_re] using (congr_arg Complex.re (scaledRoot_conj α hj)).symm
  rw [alg1RawWeight_def, alg1RawWeight_def, hre]

/-- Conjugate symmetry of normalized Algorithm 1 weights:
$\tilde{r}(\ell - j) = \tilde{r}(j)$ for $0 < j < \ell$. -/
theorem alg1NormWeight_conj {ℓ : ℕ} (hℓ : 0 < ℓ) (μmin μmax α : ℝ) {j : Fin ℓ} (hj : 0 < j.1) :
    alg1NormWeight ℓ hℓ μmin μmax α ⟨ℓ - j.1, Nat.sub_lt hℓ hj⟩ =
      alg1NormWeight ℓ hℓ μmin μmax α j := by
  rw [alg1NormWeight_def, alg1NormWeight_def, alg1RawWeight_conj hℓ μmin μmax α hj]

/-- Conjugate symmetry of integer Algorithm 1 iteration allocations:
$\mathrm{all}(\ell - j) = \mathrm{all}(j)$ for $0 < j < \ell$. -/
theorem alg1Allocation_conj {ℓ : ℕ} (hℓ : 0 < ℓ) (nx : ℕ) (μmin μmax α η : ℝ) {j : Fin ℓ}
    (hj : 0 < j.1) :
    alg1Allocation ℓ hℓ nx μmin μmax α η ⟨ℓ - j.1, Nat.sub_lt hℓ hj⟩ =
      alg1Allocation ℓ hℓ nx μmin μmax α η j := by
  rw [alg1Allocation_def, alg1Allocation_def, alg1NormWeight_conj hℓ μmin μmax α hj]

/-- Strict monotonicity of unnormalized Algorithm 1 weights in $\Re(\lambda_j)$: blocks with
larger real shift $\Re(\lambda_k)$ converge more slowly and receive strictly larger weight. -/
theorem alg1RawWeight_strictMono_re {ℓ : ℕ} (hℓ : 0 < ℓ) {μmin μmax α : ℝ}
    (hμmin : 0 < μmin) (hμ : μmin < μmax) (hα0 : 0 < α) (hα_lt : α < μmin ^ ℓ)
    {m k : Fin ℓ} (hre : (scaledRoot ℓ α m).re < (scaledRoot ℓ α k).re) :
    alg1RawWeight ℓ hℓ μmin μmax α m < alg1RawWeight ℓ hℓ μmin μmax α k := by
  obtain ⟨hσm_pos, hσ_lt, -⟩ :=
    chebConvFactor_strictMono hμ hre (scaledRoot_re_lt_mu hℓ hμmin hα0 hα_lt k)
  have hlog0 : Real.log (chebConvFactor μmin μmax (scaledRoot ℓ α ⟨0, hℓ⟩).re) < 0 :=
    log_chebConvFactor_neg hℓ hμmin hμ hα0 hα_lt ⟨0, hℓ⟩
  have hlogk : Real.log (chebConvFactor μmin μmax (scaledRoot ℓ α k).re) < 0 :=
    log_chebConvFactor_neg hℓ hμmin hμ hα0 hα_lt k
  have hlog_lt : Real.log (chebConvFactor μmin μmax (scaledRoot ℓ α m).re) <
      Real.log (chebConvFactor μmin μmax (scaledRoot ℓ α k).re) :=
    Real.log_lt_log hσm_pos hσ_lt
  rw [alg1RawWeight_def, alg1RawWeight_def]
  conv_lhs => rw [← neg_div_neg_eq]
  conv_rhs => rw [← neg_div_neg_eq]
  exact div_lt_div_of_pos_left (neg_pos.mpr hlog0) (neg_pos.mpr hlogk) (neg_lt_neg hlog_lt)

private lemma sum_alg1RawWeight_pos {ℓ : ℕ} (hℓ : 0 < ℓ) {μmin μmax α : ℝ}
    (hμmin : 0 < μmin) (hμ : μmin < μmax) (hα0 : 0 < α) (hα_lt : α < μmin ^ ℓ) :
    0 < ∑ k : Fin ℓ, alg1RawWeight ℓ hℓ μmin μmax α k := by
  have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun k _ ↦ (alg1RawWeight_mem_Ioc hℓ hμmin hμ hα0 hα_lt k).1) hne

/-- Strict positivity of every normalized Algorithm 1 weight $\tilde{r}(j) > 0$. -/
theorem alg1NormWeight_pos {ℓ : ℕ} (hℓ : 0 < ℓ) {μmin μmax α : ℝ}
    (hμmin : 0 < μmin) (hμ : μmin < μmax) (hα0 : 0 < α) (hα_lt : α < μmin ^ ℓ) (j : Fin ℓ) :
    0 < alg1NormWeight ℓ hℓ μmin μmax α j := by
  rw [alg1NormWeight_def]
  exact div_pos (alg1RawWeight_mem_Ioc hℓ hμmin hμ hα0 hα_lt j).1
    (sum_alg1RawWeight_pos hℓ hμmin hμ hα0 hα_lt)

/-- The normalized Algorithm 1 weights form a probability distribution:
$\sum_{j=0}^{\ell-1} \tilde{r}(j) = 1$. -/
theorem sum_alg1NormWeight_eq_one {ℓ : ℕ} (hℓ : 0 < ℓ) {μmin μmax α : ℝ}
    (hμmin : 0 < μmin) (hμ : μmin < μmax) (hα0 : 0 < α) (hα_lt : α < μmin ^ ℓ) :
    ∑ j : Fin ℓ, alg1NormWeight ℓ hℓ μmin μmax α j = 1 := by
  simp only [alg1NormWeight_def]
  rw [← Finset.sum_div, div_self (sum_alg1RawWeight_pos hℓ hμmin hμ hα0 hα_lt).ne']

/-- Monotonicity of integer Algorithm 1 allocations with respect to $\Re(\lambda_j)$. -/
theorem alg1Allocation_mono_re {ℓ : ℕ} (hℓ : 0 < ℓ) (nx : ℕ) {μmin μmax α : ℝ}
    (hμmin : 0 < μmin) (hμ : μmin < μmax) (hα0 : 0 < α) (hα_lt : α < μmin ^ ℓ) (η : ℝ)
    {m k : Fin ℓ} (hre : (scaledRoot ℓ α m).re ≤ (scaledRoot ℓ α k).re) :
    alg1Allocation ℓ hℓ nx μmin μmax α η m ≤ alg1Allocation ℓ hℓ nx μmin μmax α η k := by
  rw [alg1Allocation_def, alg1Allocation_def]
  by_cases hη : 0 ≤ η
  · refine Nat.floor_mono ?_
    have hw : alg1NormWeight ℓ hℓ μmin μmax α m ≤ alg1NormWeight ℓ hℓ μmin μmax α k := by
      rcases eq_or_lt_of_le hre with heq | hlt
      · rw [alg1NormWeight_def, alg1NormWeight_def, alg1RawWeight_def, alg1RawWeight_def, heq]
      · rw [alg1NormWeight_def, alg1NormWeight_def]
        exact div_le_div_of_nonneg_right
          (alg1RawWeight_strictMono_re hℓ hμmin hμ hα0 hα_lt hlt).le
          (sum_alg1RawWeight_pos hℓ hμmin hμ hα0 hα_lt).le
    have hfac : 0 ≤ (ℓ : ℝ) * (nx : ℝ) * η := by positivity
    have hmul := mul_le_mul_of_nonneg_right hw hfac
    simpa only [mul_assoc] using hmul
  · have hwm : 0 < alg1NormWeight ℓ hℓ μmin μmax α m :=
      alg1NormWeight_pos hℓ hμmin hμ hα0 hα_lt m
    have hle0 : alg1NormWeight ℓ hℓ μmin μmax α m * (ℓ : ℝ) * (nx : ℝ) * η ≤ 0 := by
      have h1 : 0 ≤ alg1NormWeight ℓ hℓ μmin μmax α m * (ℓ : ℝ) * (nx : ℝ) := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos h1 (le_of_not_ge hη)
    rw [Nat.floor_eq_zero.mpr (lt_of_le_of_lt hle0 zero_lt_one)]
    exact Nat.zero_le _

/-- The $0$-th block ($\lambda_0 = \alpha^{1/\ell}$) receives the maximum integer iteration
allocation across all $\ell$ sub-problems. -/
theorem alg1Allocation_le_zero {ℓ : ℕ} (hℓ : 0 < ℓ) (nx : ℕ) {μmin μmax α : ℝ}
    (hμmin : 0 < μmin) (hμ : μmin < μmax) (hα0 : 0 < α) (hα_lt : α < μmin ^ ℓ) (η : ℝ)
    (j : Fin ℓ) :
    alg1Allocation ℓ hℓ nx μmin μmax α η j ≤
      alg1Allocation ℓ hℓ nx μmin μmax α η ⟨0, hℓ⟩ :=
  alg1Allocation_mono_re hℓ nx hμmin hμ hα0 hα_lt η (scaledRoot_re_le_zero hℓ hα0 j)

/-- For even $\ell$, the $(\ell / 2)$-th block ($\lambda_{\ell / 2} = -\alpha^{1/\ell}$) receives
the minimum integer iteration allocation across all $\ell$ sub-problems. -/
theorem alg1Allocation_half_le {ℓ : ℕ} (hℓ : 0 < ℓ) (heven : Even ℓ) (nx : ℕ)
    {μmin μmax α : ℝ} (hμmin : 0 < μmin) (hμ : μmin < μmax) (hα0 : 0 < α)
    (hα_lt : α < μmin ^ ℓ) (η : ℝ) (j : Fin ℓ) :
    alg1Allocation ℓ hℓ nx μmin μmax α η ⟨ℓ / 2, Nat.div_lt_self hℓ one_lt_two⟩ ≤
      alg1Allocation ℓ hℓ nx μmin μmax α η j := by
  refine alg1Allocation_mono_re hℓ nx hμmin hμ hα0 hα_lt η ?_
  rw [scaledRoot_half hℓ heven α, Complex.neg_re, Complex.ofReal_re]
  have habs := abs_le.mp (Complex.abs_re_le_norm (scaledRoot ℓ α j))
  rw [(norm_scaledRoot hα0 j).1] at habs
  exact habs.1

/-- Total integer iteration budget upper bound: the sum of Algorithm 1 allocations never exceeds
the user budget $\ell n_x \eta$ when $\eta \ge 0$. -/
theorem sum_alg1Allocation_le_budget {ℓ : ℕ} (hℓ : 0 < ℓ) (nx : ℕ) {μmin μmax α η : ℝ}
    (hμmin : 0 < μmin) (hμ : μmin < μmax) (hα0 : 0 < α) (hα_lt : α < μmin ^ ℓ) (hη : 0 ≤ η) :
    (∑ j : Fin ℓ, (alg1Allocation ℓ hℓ nx μmin μmax α η j : ℝ)) ≤
      (ℓ : ℝ) * (nx : ℝ) * η := by
  have hle :
      (∑ j : Fin ℓ, (alg1Allocation ℓ hℓ nx μmin μmax α η j : ℝ)) ≤
        ∑ j : Fin ℓ, alg1NormWeight ℓ hℓ μmin μmax α j * (ℓ : ℝ) * (nx : ℝ) * η := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [alg1Allocation_def]
    have hnn : 0 ≤ alg1NormWeight ℓ hℓ μmin μmax α j * (ℓ : ℝ) * (nx : ℝ) * η := by
      have hw := (alg1NormWeight_pos hℓ hμmin hμ hα0 hα_lt j).le
      positivity
    exact Nat.floor_le hnn
  have hsum :
      (∑ j : Fin ℓ, alg1NormWeight ℓ hℓ μmin μmax α j * (ℓ : ℝ) * (nx : ℝ) * η) =
        (ℓ : ℝ) * (nx : ℝ) * η := by
    have hfact :
        (∑ j : Fin ℓ, alg1NormWeight ℓ hℓ μmin μmax α j * (ℓ : ℝ) * (nx : ℝ) * η) =
          (∑ j : Fin ℓ, alg1NormWeight ℓ hℓ μmin μmax α j) * ((ℓ : ℝ) * (nx : ℝ) * η) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfact, sum_alg1NormWeight_eq_one hℓ hμmin hμ hα0 hα_lt, one_mul]
  exact hsum ▸ hle

/-- Tightness of the Algorithm 1 floor rounding: the total allocated iterations strictly exceed
$\ell n_x \eta - \ell$. -/
theorem budget_sub_ell_lt_sum_alg1Allocation {ℓ : ℕ} (hℓ : 0 < ℓ) (nx : ℕ) {μmin μmax α : ℝ}
    (hμmin : 0 < μmin) (hμ : μmin < μmax) (hα0 : 0 < α) (hα_lt : α < μmin ^ ℓ) (η : ℝ) :
    (ℓ : ℝ) * (nx : ℝ) * η - (ℓ : ℝ) <
      ∑ j : Fin ℓ, (alg1Allocation ℓ hℓ nx μmin μmax α η j : ℝ) := by
  have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  have hlt :
      (∑ j : Fin ℓ, (alg1NormWeight ℓ hℓ μmin μmax α j * (ℓ : ℝ) * (nx : ℝ) * η - 1)) <
        ∑ j : Fin ℓ, (alg1Allocation ℓ hℓ nx μmin μmax α η j : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ by
      rw [alg1Allocation_def]
      exact Nat.sub_one_lt_floor _
  have hlhs :
      (∑ j : Fin ℓ, (alg1NormWeight ℓ hℓ μmin μmax α j * (ℓ : ℝ) * (nx : ℝ) * η - 1)) =
        (ℓ : ℝ) * (nx : ℝ) * η - (ℓ : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have hfact :
        (∑ j : Fin ℓ, alg1NormWeight ℓ hℓ μmin μmax α j * (ℓ : ℝ) * (nx : ℝ) * η) =
          (∑ j : Fin ℓ, alg1NormWeight ℓ hℓ μmin μmax α j) * ((ℓ : ℝ) * (nx : ℝ) * η) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfact, sum_alg1NormWeight_eq_one hℓ hμmin hμ hα0 hα_lt, one_mul]
  exact hlhs ▸ hlt

/-- Connection between Step 3 of Algorithm 1 and the spectral condition number of the real-part
matrix $\Re(B_j) = A - \Re(\lambda_j) I_n$ for any SPD matrix $A$. -/
theorem chebConvFactor_eq_spectralCond_realPart {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef) {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ}
    (hα0 : 0 < α) (hα_lt : α < hA.isHermitian.isSymm.minEigenvalue ^ ℓ) (j : Fin ℓ) :
    ∃ hM : (A - (scaledRoot ℓ α j).re • (1 : Matrix n n ℝ)).PosDef,
      chebConvFactor hA.isHermitian.isSymm.minEigenvalue
        hA.isHermitian.isSymm.maxEigenvalue (scaledRoot ℓ α j).re =
        (Real.sqrt hM.spectralCond - 1) / (Real.sqrt hM.spectralCond + 1) := by
  have hr : (scaledRoot ℓ α j).re < hA.isHermitian.isSymm.minEigenvalue :=
    scaledRoot_re_lt_mu hℓ hA.isSymm_minEigenvalue_pos hα0 hα_lt j
  obtain ⟨hM, -, -, hcond, -⟩ := shiftedBlock_real_posDef hA hr
  exact ⟨hM, by rw [hcond, chebConvFactor_def]⟩

/-- Joint satisfiability of all Algorithm 1 hypotheses on the 2D Dirichlet diffusion operator
`diffusionMatrix2D` for any grid size $n_x \ge 2$, $\nu > 0$, $h \ne 0$, $\ell > 0$, and
$\alpha \le 1$. -/
theorem diffusionMatrix2D_satisfies_alg1_hypotheses {nx ℓ : ℕ} (h_nx : 2 ≤ nx) (hℓ : 0 < ℓ)
    {ν h α : ℝ} (hν : 0 < ν) (hh : h ≠ 0) (hα1 : α ≤ 1) :
    let hA := diffusionMatrix2D_posDef nx hν hh
    0 < hA.isHermitian.isSymm.minEigenvalue ∧
      hA.isHermitian.isSymm.minEigenvalue < hA.isHermitian.isSymm.maxEigenvalue ∧
      α < hA.isHermitian.isSymm.minEigenvalue ^ ℓ := by
  dsimp only
  have hpos : 0 < nx := by omega
  have h1 : 1 < (diffusionMatrix2D_posDef nx hν hh).isHermitian.isSymm.minEigenvalue :=
    one_lt_diffusionMatrix2D_minEigenvalue hpos hν hh
  refine ⟨lt_trans zero_lt_one h1,
    diffusionMatrix2D_minEigenvalue_lt_maxEigenvalue h_nx hν hh, ?_⟩
  exact lt_of_le_of_lt hα1 (one_lt_pow₀ h1 hℓ.ne')

end Algorithm1

end

end Papers.arxiv_2506_03947
