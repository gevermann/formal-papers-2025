module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Azimi-Mousolou, Davoud Mirzaei,
   "Numerical solution of quantum Landau-Lifshitz-Gilbert equation", arXiv:2506.19594 (v1),
   https://arxiv.org/abs/2506.19594v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2506_19594.ExplicitRungeKutta
public import Papers.arxiv_2506_19594.ObservablesAndConcurrence
public import Papers.arxiv_2506_19594.QLLGEquation
public import Papers.arxiv_2506_19594.SpinModel
public import Papers.arxiv_2506_19594.StandardForm

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Structure-Preserving Conservative Runge–Kutta Solvers for q-LLG

This module formalizes Section 5 (together with the structure-preserving Section 6 spin-system
specializations) of Vahid Azimi-Mousolou and Davoud Mirzaei, *"Numerical solution of quantum
Landau–Lifshitz–Gilbert equation"* (`arXiv:2506.19594v1`).

Given an initial Hermitian density matrix $\rho_0 = V_0 \Lambda_0 V_0^*$ with target spectrum
$\Lambda_0 = \mathrm{diag}(\lambda_0)$, we formalize:
1. The isospectral projection $\tilde{z} \mapsto \tilde{V} \Lambda_0 \tilde{V}^*$ onto the unitary
   orbit of $\Lambda_0$ (`isospectralProject`), together with the canonical unitary selector
   `canonicalEigenUnitary` and the increasing-eigenvalue sorted unitary selector
   `ascendingEigenUnitary` (`main_doc.tex:342`).
2. The modified $s$-stage conservative Runge–Kutta scheme (`Eq. (5.1)`): `conservativeRKStage`,
`conservativeRKPreStage`,
   `conservativeRKPreStep`, `conservativeRKStep`, `conservativeRKTrajectory`, and its conservative
   Euler specialization via `forwardEulerTableau`.
3. **Theorem 5.1 (`main_doc.tex:344-346`)**: preservation of Hermiticity, unitary similarity
   $\rho_k = W_k \rho_0 W_k^*$, characteristic polynomial and sorted spectrum
   (`charpoly_conservativeRKTrajectory`, `eigenvalues₀_conservativeRKTrajectory`), positive
   semidefiniteness (`posSemidef_conservativeRKTrajectory`), trace of all matrix powers
   $\mathrm{Tr}(\rho_k^m) = \mathrm{Tr}(\rho_0^m)$ (`trace_pow_conservativeRKTrajectory`), and the
   canonical `Matrix.IsDensityMatrix` property (`isDensityMatrix_conservativeRKTrajectory`).
4. **Section 6 specializations (`main_doc.tex:399-442,496`)**: conservative RK4 structure
   preservation for general $n$-spin Heisenberg–DMI–Zeeman systems (including reduced two-spin
   density matrices `reducedTwoSpinMatrix`), the concrete $n = 2$ benchmark at $h = 0.02$ (directly
   contrasting with `twoSpinBenchmark_h_two_div_hundred_failure`), and the 16-spin periodic
   triangular-lattice torus (`triangularTorus16Hamiltonian`).

## Main declarations

* `Papers.arxiv_2506_19594.isospectralProject`,
  `Papers.arxiv_2506_19594.canonicalEigenUnitary`,
  `Papers.arxiv_2506_19594.ascendingEigenUnitary`: isospectral projection and spectral unitary
  selectors.
* `Papers.arxiv_2506_19594.conservativeRKStage`,
  `Papers.arxiv_2506_19594.conservativeRKStep`,
  `Papers.arxiv_2506_19594.conservativeRKTrajectory`: modified $s$-stage conservative RK
  scheme (`Eq. (5.1)`).
* `Papers.arxiv_2506_19594.exists_unitary_conj_conservativeRKTrajectory`,
  `Papers.arxiv_2506_19594.charpoly_conservativeRKTrajectory`,
  `Papers.arxiv_2506_19594.eigenvalues₀_conservativeRKTrajectory`,
  `Papers.arxiv_2506_19594.posSemidef_conservativeRKTrajectory`,
  `Papers.arxiv_2506_19594.trace_pow_conservativeRKTrajectory`,
  `Papers.arxiv_2506_19594.isDensityMatrix_conservativeRKTrajectory`: Theorem 5.1.
* `Papers.arxiv_2506_19594.conservativeRK4_spinSystem_preserves_structure`,
  `Papers.arxiv_2506_19594.conservativeRK4_twoSpinBenchmark_preserves_structure`,
  `Papers.arxiv_2506_19594.conservativeRK4_triangularTorus16_preserves_structure`: Section 6
  many-body spin specializations.

## Source correspondence

* Section 5, isospectral projection and sorted eigendecomposition (`main_doc.tex:318-323,342`):
  `isospectralProject`, `canonicalEigenUnitary`, `ascendingEigenvalues`, `ascendingEigenUnitary`.
* Section 5, Eq. (5.1) (`\label{rk:sstageform_modified}`, `main_doc.tex:325-340`):
  `conservativeRKStage`, `conservativeRKPreStage`, `conservativeRKPreStep`,
  `conservativeRKStep`, `conservativeRKTrajectory`, `conservativeRKPreStep_forwardEulerTableau`.
* Section 5, Theorem 5.1 (`main_doc.tex:344-346`):
  `exists_unitary_decomp_conservativeRKTrajectory`,
  `exists_unitary_conj_conservativeRKTrajectory`, `charpoly_conservativeRKTrajectory`,
  `eigenvalues₀_conservativeRKTrajectory`, `posSemidef_conservativeRKTrajectory`,
  `trace_pow_conservativeRKTrajectory`, `isDensityMatrix_conservativeRKTrajectory`.
* Section 6 (`main_doc.tex:399-442,496`): `conservativeRK4_spinSystem_preserves_structure`,
  `conservativeRK4_twoSpinBenchmark_preserves_structure`, `triangularTorus16InitialDensity`,
  `conservativeRK4_triangularTorus16_preserves_structure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_19594

open scoped ComplexOrder Matrix

private theorem isHermitian_ofReal_smul {M : Type*} (c : ℝ) {A : Matrix M M ℂ}
    (hA : A.IsHermitian) : ((c : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hA.eq]

private theorem isHermitian_sum {M ι : Type*} (s : Finset ι) (f : ι → Matrix M M ℂ)
    (hf : ∀ a ∈ s, (f a).IsHermitian) : (∑ a ∈ s, f a).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun a ha ↦ (hf a ha).eq

private theorem spectral_decomp_of_isHermitian {N : Type*} [Fintype N] [DecidableEq N]
    {z : Matrix N N ℂ} (hz : z.IsHermitian) :
    z = (hz.eigenvectorUnitary : Matrix N N ℂ) *
      Matrix.diagonal (fun i ↦ (hz.eigenvalues i : ℂ)) *
      (hz.eigenvectorUnitary : Matrix N N ℂ)ᴴ := by
  have h_spec := hz.spectral_theorem
  rwa [Unitary.conjStarAlgAut_apply] at h_spec

/-! ### Section 5: Isospectral Projection and Unitary Eigenvector Selectors -/

section IsospectralProjection

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Isospectral projection $\tilde{z} \mapsto \tilde{V} \Lambda_0 \tilde{V}^*$ onto the manifold
of matrices with spectrum $\Lambda_0 = \mathrm{diag}(\lambda_0)$, using the eigenvector unitary
matrix selector `V_sel`. -/
def isospectralProject (V_sel : Matrix N N ℂ → Matrix N N ℂ) (lam₀ : N → ℝ)
    (z_tilde : Matrix N N ℂ) : Matrix N N ℂ :=
  V_sel z_tilde * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ)) * (V_sel z_tilde)ᴴ

/-- Definitional expansion of `isospectralProject`. -/
theorem isospectralProject_def (V_sel : Matrix N N ℂ → Matrix N N ℂ) (lam₀ : N → ℝ)
    (z_tilde : Matrix N N ℂ) :
    isospectralProject V_sel lam₀ z_tilde =
      V_sel z_tilde * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ)) * (V_sel z_tilde)ᴴ := by
  rfl

/-- Entrywise evaluation of `isospectralProject`. -/
@[simp, grind =]
theorem isospectralProject_apply (V_sel : Matrix N N ℂ → Matrix N N ℂ) (lam₀ : N → ℝ)
    (z_tilde : Matrix N N ℂ) (a b : N) :
    isospectralProject V_sel lam₀ z_tilde a b =
      (V_sel z_tilde * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ)) * (V_sel z_tilde)ᴴ) a b := by
  rfl

/-- Canonical unitary eigenvector matrix selector sending a Hermitian matrix $z \in M_N(\mathbb{C})$
to its spectral unitary `hz.eigenvectorUnitary` and defaulting to the identity matrix $I_N$ off
the Hermitian subspace. -/
noncomputable def canonicalEigenUnitary (z : Matrix N N ℂ) : Matrix N N ℂ :=
  if hz : z.IsHermitian then (hz.eigenvectorUnitary : Matrix N N ℂ) else 1

/-- Definitional expansion of `canonicalEigenUnitary`. -/
theorem canonicalEigenUnitary_def (z : Matrix N N ℂ) :
    canonicalEigenUnitary z =
      if hz : z.IsHermitian then (hz.eigenvectorUnitary : Matrix N N ℂ) else 1 := by
  rfl

/-- For a Hermitian matrix $z$, `canonicalEigenUnitary z` is its canonical eigenvector unitary
matrix `hz.eigenvectorUnitary`. -/
theorem canonicalEigenUnitary_of_isHermitian {z : Matrix N N ℂ} (hz : z.IsHermitian) :
    canonicalEigenUnitary z = (hz.eigenvectorUnitary : Matrix N N ℂ) := by
  simp [canonicalEigenUnitary, hz]

/-- For every matrix $z \in M_N(\mathbb{C})$, `canonicalEigenUnitary z` belongs to the unitary
group $U(N)$. -/
theorem canonicalEigenUnitary_mem_unitaryGroup (z : Matrix N N ℂ) :
    canonicalEigenUnitary z ∈ Matrix.unitaryGroup N ℂ := by
  by_cases hz : z.IsHermitian
  · rw [canonicalEigenUnitary_of_isHermitian hz]
    exact hz.eigenvectorUnitary.prop
  · simp [canonicalEigenUnitary, hz]

/-- Permutation of `N` ordering the Hermitian eigenvalues `hz.eigenvalues` in increasing order
with respect to `Fintype.equivFin N` (and the identity permutation off the Hermitian subspace). -/
noncomputable def ascendingEigenPerm (z : Matrix N N ℂ) : Equiv.Perm N :=
  if hz : z.IsHermitian then
    let e := Fintype.equivFin N
    let τ := Tuple.sort (fun k : Fin (Fintype.card N) ↦ hz.eigenvalues (e.symm k))
    e.trans (τ.trans e.symm)
  else 1

private theorem submatrix_perm_mem_unitaryGroup {U : Matrix N N ℂ}
    (hU : U ∈ Matrix.unitaryGroup N ℂ) (σ : Equiv.Perm N) :
    U.submatrix id σ ∈ Matrix.unitaryGroup N ℂ := by
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
  simpa only [Equiv.sum_comp σ fun k ↦ U a k * star (U b k), Matrix.mul_apply,
    Matrix.conjTranspose_apply] using congrFun (congrFun hU1 a) b

private theorem submatrix_perm_mul_diagonal_mul_conjTranspose {U : Matrix N N ℂ}
    (lam : N → ℝ) (σ : Equiv.Perm N) :
    U.submatrix id σ * Matrix.diagonal (fun j ↦ (lam (σ j) : ℂ)) *
        (U.submatrix id σ)ᴴ =
      U * Matrix.diagonal (fun k ↦ (lam k : ℂ)) * Uᴴ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, id_eq, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact Equiv.sum_comp σ fun k ↦ U a k * (lam k : ℂ) * star (U b k)

/-- Eigenvalues of a Hermitian matrix $z$ sorted in increasing order with respect to
`Fintype.equivFin N` (and $0$ off the Hermitian subspace), formalizing the sorted-spectrum
convention of `main_doc.tex:342`. -/
noncomputable def ascendingEigenvalues (z : Matrix N N ℂ) (j : N) : ℝ :=
  if hz : z.IsHermitian then hz.eigenvalues (ascendingEigenPerm z j) else 0

/-- Unitary eigenvector matrix selector corresponding to `ascendingEigenvalues` (sorted in
increasing eigenvalue order; `main_doc.tex:342`), defaulting to $I_N$ off the Hermitian subspace. -/
noncomputable def ascendingEigenUnitary (z : Matrix N N ℂ) : Matrix N N ℂ :=
  if hz : z.IsHermitian then
    (hz.eigenvectorUnitary : Matrix N N ℂ).submatrix id (ascendingEigenPerm z)
  else 1

/-- Definitional expansion of `ascendingEigenvalues`. -/
theorem ascendingEigenvalues_def (z : Matrix N N ℂ) (j : N) :
    ascendingEigenvalues z j =
      if hz : z.IsHermitian then hz.eigenvalues (ascendingEigenPerm z j) else 0 := by
  rfl

/-- Definitional expansion of `ascendingEigenUnitary`. -/
theorem ascendingEigenUnitary_def (z : Matrix N N ℂ) :
    ascendingEigenUnitary z =
      if hz : z.IsHermitian then
        (hz.eigenvectorUnitary : Matrix N N ℂ).submatrix id (ascendingEigenPerm z)
      else 1 := by
  rfl

/-- For every matrix $z \in M_N(\mathbb{C})$, `ascendingEigenUnitary z` belongs to the unitary
group $U(N)$. -/
theorem ascendingEigenUnitary_mem_unitaryGroup (z : Matrix N N ℂ) :
    ascendingEigenUnitary z ∈ Matrix.unitaryGroup N ℂ := by
  by_cases hz : z.IsHermitian
  · rw [ascendingEigenUnitary_def, dite_eq_left hz]
    exact submatrix_perm_mem_unitaryGroup hz.eigenvectorUnitary.prop (ascendingEigenPerm z)
  · rw [ascendingEigenUnitary_def, dite_eq_right hz]
    exact one_mem (Matrix.unitaryGroup N ℂ)

/-- Along `(Fintype.equivFin N).symm`, the eigenvalues ordered by `ascendingEigenvalues z` are
nondecreasing (increasing order, `main_doc.tex:342`). -/
theorem monotone_ascendingEigenvalues (z : Matrix N N ℂ) :
    Monotone (fun k : Fin (Fintype.card N) ↦
      ascendingEigenvalues z ((Fintype.equivFin N).symm k)) := by
  by_cases hz : z.IsHermitian
  · intro i j hij
    dsimp only
    have hperm (k : Fin (Fintype.card N)) :
        ascendingEigenPerm z ((Fintype.equivFin N).symm k) =
          (Fintype.equivFin N).symm
            (Tuple.sort (fun m : Fin (Fintype.card N) ↦
              hz.eigenvalues ((Fintype.equivFin N).symm m)) k) := by
      simp [ascendingEigenPerm, hz]
    simp_rw [ascendingEigenvalues_def, dite_eq_left hz, hperm]
    exact Tuple.monotone_sort
      (fun k : Fin (Fintype.card N) ↦ hz.eigenvalues ((Fintype.equivFin N).symm k)) hij
  · intro i j _
    simp [ascendingEigenvalues_def, hz]

/-- Every Hermitian matrix $z$ admits the sorted spectral decomposition
$z = V_{\mathrm{asc}} \mathrm{diag}(\lambda_{\mathrm{asc}}) V_{\mathrm{asc}}^*$. -/
theorem spectral_decomp_ascendingEigenUnitary {z : Matrix N N ℂ} (hz : z.IsHermitian) :
    z = ascendingEigenUnitary z *
      Matrix.diagonal (fun j ↦ (ascendingEigenvalues z j : ℂ)) *
      (ascendingEigenUnitary z)ᴴ := by
  rw [ascendingEigenUnitary_def, dite_eq_left hz]
  have hdiag :
      Matrix.diagonal (fun j ↦ (ascendingEigenvalues z j : ℂ)) =
        Matrix.diagonal (fun j ↦ (hz.eigenvalues (ascendingEigenPerm z j) : ℂ)) := by
    congr 1
    ext j
    simp [ascendingEigenvalues_def, hz]
  rw [hdiag, submatrix_perm_mul_diagonal_mul_conjTranspose]
  exact spectral_decomp_of_isHermitian hz

/-- Every isospectrally projected matrix $\tilde{V} \mathrm{diag}(\lambda_0) \tilde{V}^*$ with
real eigenvalues $\lambda_0 : N \to \mathbb{R}$ is Hermitian. -/
theorem isHermitian_isospectralProject (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (z_tilde : Matrix N N ℂ) :
    (isospectralProject V_sel lam₀ z_tilde).IsHermitian :=
  isHermitian_of_unitary_decomp rfl

/-- If all target eigenvalues $\lambda_{0,i}$ are non-negative, then the isospectral projection
$\tilde{V} \mathrm{diag}(\lambda_0) \tilde{V}^*$ is positive semidefinite. -/
theorem posSemidef_isospectralProject (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    {lam₀ : N → ℝ} (hlam₀ : ∀ i : N, 0 ≤ lam₀ i) (z_tilde : Matrix N N ℂ) :
    (isospectralProject V_sel lam₀ z_tilde).PosSemidef := by
  have h_diag : (Matrix.diagonal (fun i ↦ (lam₀ i : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast hlam₀ i
  exact h_diag.mul_mul_conjTranspose_same (V_sel z_tilde)

/-- When $\tilde{V} = V_{\mathrm{sel}}(\tilde{z}) \in U(N)$ is unitary, the trace of the $m$-th
matrix power of `isospectralProject V_sel lam₀ z_tilde` equals $\sum_i \lambda_{0,i}^m$. -/
theorem trace_pow_isospectralProject {V_sel : Matrix N N ℂ → Matrix N N ℂ}
    {z_tilde : Matrix N N ℂ} (hV : V_sel z_tilde ∈ Matrix.unitaryGroup N ℂ)
    (lam₀ : N → ℝ) (m : ℕ) :
    ((isospectralProject V_sel lam₀ z_tilde) ^ m).trace = ∑ i : N, (lam₀ i : ℂ) ^ m :=
  trace_pow_of_unitary_conj_diagonal hV lam₀ m

/-- When $\tilde{V} = V_{\mathrm{sel}}(\tilde{z}) \in U(N)$ is unitary, the trace of
`isospectralProject V_sel lam₀ z_tilde` equals $\sum_i \lambda_{0,i}$. -/
theorem trace_isospectralProject {V_sel : Matrix N N ℂ → Matrix N N ℂ}
    {z_tilde : Matrix N N ℂ} (hV : V_sel z_tilde ∈ Matrix.unitaryGroup N ℂ)
    (lam₀ : N → ℝ) :
    (isospectralProject V_sel lam₀ z_tilde).trace = ∑ i : N, (lam₀ i : ℂ) := by
  simpa only [pow_one] using trace_pow_isospectralProject hV lam₀ 1

end IsospectralProjection

/-! ### Section 5: Structure-Preserving Modified Runge–Kutta Scheme (`Eq. (5.1)`) -/

section StructurePreservingRK

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The projected stage matrices $z_1, \ldots, z_s$ (indexed by $i \in \mathrm{Fin}\,s$) of the
structure-preserving modified $s$-stage Runge–Kutta scheme (`Eq. (5.1)`):
$$z_1 = \rho_k, \qquad
  \tilde{z}_i = \rho_k + h \sum_{j < i} a_{i,j} f(z_j), \qquad
  z_i = \tilde{V}_i \Lambda_0 \tilde{V}_i^* \quad (i \ge 2).$$ -/
def conservativeRKStage {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) (ρ : Matrix N N ℂ) (i : Fin s) : Matrix N N ℂ :=
  if i.val = 0 then ρ
  else
    isospectralProject V_sel lam₀
      (ρ + (h : ℂ) • ∑ j : Fin s,
        if _hji : j < i then
          (T.matrix i j : ℂ) • f (conservativeRKStage T f V_sel lam₀ h ρ j)
        else 0)
termination_by i.val

/-- Recursive unfolding equation for `conservativeRKStage`. -/
theorem conservativeRKStage_def {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) (ρ : Matrix N N ℂ) (i : Fin s) :
    conservativeRKStage T f V_sel lam₀ h ρ i =
      if i.val = 0 then ρ
      else
        isospectralProject V_sel lam₀
          (ρ + (h : ℂ) • ∑ j : Fin s,
            if j < i then
              (T.matrix i j : ℂ) • f (conservativeRKStage T f V_sel lam₀ h ρ j)
            else 0) := by
  rw [conservativeRKStage]
  rfl

/-- The pre-projected intermediate stage matrix
$$\tilde{z}_i = \rho_k + h \sum_{j < i} a_{i,j} f(z_j)$$
of the structure-preserving modified $s$-stage Runge–Kutta scheme. -/
def conservativeRKPreStage {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) (ρ : Matrix N N ℂ) (i : Fin s) : Matrix N N ℂ :=
  ρ + (h : ℂ) • ∑ j : Fin s,
    if j < i then (T.matrix i j : ℂ) • f (conservativeRKStage T f V_sel lam₀ h ρ j) else 0

/-- Definitional expansion of `conservativeRKPreStage`. -/
theorem conservativeRKPreStage_def {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) (ρ : Matrix N N ℂ) (i : Fin s) :
    conservativeRKPreStage T f V_sel lam₀ h ρ i =
      ρ + (h : ℂ) • ∑ j : Fin s,
        if j < i then
          (T.matrix i j : ℂ) • f (conservativeRKStage T f V_sel lam₀ h ρ j)
        else 0 := by
  rfl

/-- Entrywise evaluation of `conservativeRKPreStage`. -/
@[simp, grind =]
theorem conservativeRKPreStage_apply {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) (ρ : Matrix N N ℂ) (i : Fin s) (a b : N) :
    conservativeRKPreStage T f V_sel lam₀ h ρ i a b =
      ρ a b + (h : ℂ) * (∑ j : Fin s,
        if j < i then
          (T.matrix i j : ℂ) • f (conservativeRKStage T f V_sel lam₀ h ρ j)
        else 0) a b := by
  rfl

/-- The first stage $z_1$ (at index $0 \in \mathrm{Fin}\,s$) of the conservative Runge–Kutta
scheme equals the current iterate $\rho_k$. -/
@[simp]
theorem conservativeRKStage_zero {s : ℕ} [NeZero s] (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) (ρ : Matrix N N ℂ) :
    conservativeRKStage T f V_sel lam₀ h ρ 0 = ρ := by
  rw [conservativeRKStage_def]
  simp

/-- For every stage $i$ with $i > 0$, the conservative Runge–Kutta stage $z_i$ is the isospectral
projection of the pre-projected stage $\tilde{z}_i$:
$z_i = \tilde{V}_i \Lambda_0 \tilde{V}_i^*$. -/
theorem conservativeRKStage_of_ne_zero {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) (ρ : Matrix N N ℂ) {i : Fin s} (hi : i.val ≠ 0) :
    conservativeRKStage T f V_sel lam₀ h ρ i =
      isospectralProject V_sel lam₀ (conservativeRKPreStage T f V_sel lam₀ h ρ i) := by
  rw [conservativeRKStage_def, conservativeRKPreStage_def]
  simp [hi]

/-- When the Butcher tableau $T$ is explicit ($a_{i,j} = 0$ for $i \le j$), the strictly
lower-triangular sum in `conservativeRKPreStage` equals the full sum over all stages
$j \in \mathrm{Fin}\,s$. -/
theorem conservativeRKPreStage_eq_sum_of_isExplicit {s : ℕ} {T : ButcherTableau s}
    (hT : T.IsExplicit) (f : Matrix N N ℂ → Matrix N N ℂ)
    (V_sel : Matrix N N ℂ → Matrix N N ℂ) (lam₀ : N → ℝ) (h : ℝ) (ρ : Matrix N N ℂ)
    (i : Fin s) :
    conservativeRKPreStage T f V_sel lam₀ h ρ i =
      ρ + (h : ℂ) • ∑ j : Fin s,
        (T.matrix i j : ℂ) • f (conservativeRKStage T f V_sel lam₀ h ρ j) := by
  rw [conservativeRKPreStage_def]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j < i
  · simp [hji]
  · have hij : i ≤ j := le_of_not_gt hji
    simp [hji, hT i j hij]

/-- The pre-projected next iterate
$$\tilde{\rho}_{k+1} = \rho_k + h \sum_{j=1}^s b_j f(z_j)$$
of the structure-preserving modified $s$-stage Runge–Kutta scheme. -/
def conservativeRKPreStep {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) (ρ : Matrix N N ℂ) : Matrix N N ℂ :=
  ρ + (h : ℂ) • ∑ j : Fin s, (T.weights j : ℂ) • f (conservativeRKStage T f V_sel lam₀ h ρ j)

/-- Definitional expansion of `conservativeRKPreStep`. -/
theorem conservativeRKPreStep_def {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) (ρ : Matrix N N ℂ) :
    conservativeRKPreStep T f V_sel lam₀ h ρ =
      ρ + (h : ℂ) • ∑ j : Fin s,
        (T.weights j : ℂ) • f (conservativeRKStage T f V_sel lam₀ h ρ j) := by
  rfl

/-- Entrywise evaluation of `conservativeRKPreStep`. -/
@[simp, grind =]
theorem conservativeRKPreStep_apply {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) (ρ : Matrix N N ℂ) (a b : N) :
    conservativeRKPreStep T f V_sel lam₀ h ρ a b =
      ρ a b + (h : ℂ) * (∑ j : Fin s,
        (T.weights j : ℂ) • f (conservativeRKStage T f V_sel lam₀ h ρ j)) a b := by
  rfl

/-- One step of the structure-preserving modified $s$-stage Runge–Kutta scheme (`Eq. (5.1)`):
$$\rho_{k+1} = \tilde{V} \Lambda_0 \tilde{V}^* =
  \mathrm{isospectralProject}(V_{\mathrm{sel}}, \lambda_0, \tilde{\rho}_{k+1}).$$ -/
def conservativeRKStep {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) (ρ : Matrix N N ℂ) : Matrix N N ℂ :=
  isospectralProject V_sel lam₀ (conservativeRKPreStep T f V_sel lam₀ h ρ)

/-- Definitional expansion of `conservativeRKStep`. -/
theorem conservativeRKStep_def {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) (ρ : Matrix N N ℂ) :
    conservativeRKStep T f V_sel lam₀ h ρ =
      isospectralProject V_sel lam₀ (conservativeRKPreStep T f V_sel lam₀ h ρ) := by
  rfl

/-- Specialization to `forwardEulerTableau` recovers the conservative Euler method
(`main_doc.tex:416`): pre-step `eulerStep f h ρ`. -/
theorem conservativeRKPreStep_forwardEulerTableau (f : Matrix N N ℂ → Matrix N N ℂ)
    (V_sel : Matrix N N ℂ → Matrix N N ℂ) (lam₀ : N → ℝ) (h : ℝ) (ρ : Matrix N N ℂ) :
    conservativeRKPreStep forwardEulerTableau f V_sel lam₀ h ρ = eulerStep f h ρ := by
  rw [conservativeRKPreStep_def, eulerStep_def, Fin.sum_univ_one,
    forwardEulerTableau_weights_apply, Complex.ofReal_one, one_smul, conservativeRKStage_zero]

/-- Specialization of `conservativeRKStep` to `forwardEulerTableau`: one conservative Euler step
is `isospectralProject V_sel lam₀ (eulerStep f h ρ)`. -/
theorem conservativeRKStep_forwardEulerTableau (f : Matrix N N ℂ → Matrix N N ℂ)
    (V_sel : Matrix N N ℂ → Matrix N N ℂ) (lam₀ : N → ℝ) (h : ℝ) (ρ : Matrix N N ℂ) :
    conservativeRKStep forwardEulerTableau f V_sel lam₀ h ρ =
      isospectralProject V_sel lam₀ (eulerStep f h ρ) := by
  rw [conservativeRKStep_def, conservativeRKPreStep_forwardEulerTableau]

/-- The discrete trajectory $\rho_k$ ($k \in \mathbb{N}$) generated by the structure-preserving
modified $s$-stage Runge–Kutta scheme starting from $\rho_0$. -/
def conservativeRKTrajectory {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) (ρ₀ : Matrix N N ℂ) : ℕ → Matrix N N ℂ
  | 0 => ρ₀
  | k + 1 => conservativeRKStep T f V_sel lam₀ h (conservativeRKTrajectory T f V_sel lam₀ h ρ₀ k)

/-- At step $0$, `conservativeRKTrajectory` equals the initial matrix $\rho_0$. -/
@[simp, grind =]
theorem conservativeRKTrajectory_zero {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) (ρ₀ : Matrix N N ℂ) :
    conservativeRKTrajectory T f V_sel lam₀ h ρ₀ 0 = ρ₀ := by
  rfl

/-- Recurrence relation for `conservativeRKTrajectory` at step $k + 1$. -/
@[simp, grind =]
theorem conservativeRKTrajectory_succ {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) (ρ₀ : Matrix N N ℂ) (k : ℕ) :
    conservativeRKTrajectory T f V_sel lam₀ h ρ₀ (k + 1) =
      conservativeRKStep T f V_sel lam₀ h (conservativeRKTrajectory T f V_sel lam₀ h ρ₀ k) := by
  rfl

/-! ### Section 5: Theorem 5.1 (Structure Preservation for Conservative RK) -/

/-- If the current iterate $\rho$ is Hermitian, then every stage $z_i$ of the conservative
Runge–Kutta scheme is Hermitian. -/
theorem isHermitian_conservativeRKStage {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) {ρ : Matrix N N ℂ} (hρ : ρ.IsHermitian) (i : Fin s) :
    (conservativeRKStage T f V_sel lam₀ h ρ i).IsHermitian := by
  rw [conservativeRKStage_def]
  split_ifs
  · exact hρ
  · exact isHermitian_isospectralProject V_sel lam₀ _

/-- When the Hamiltonian $H$ and current state $\rho$ are Hermitian, every pre-projected stage
$\tilde{z}_i$ of the conservative Runge–Kutta scheme for the q-LLG equation is Hermitian (so its
eigendecomposition $\tilde{V}_i$ is taken on a genuinely Hermitian matrix). -/
theorem isHermitian_conservativeRKPreStage {s : ℕ} (T : ButcherTableau s)
    {H : Matrix N N ℂ} (hH : H.IsHermitian) (hbar κ : ℝ)
    (V_sel : Matrix N N ℂ → Matrix N N ℂ) (lam₀ : N → ℝ) (h : ℝ)
    {ρ : Matrix N N ℂ} (hρ : ρ.IsHermitian) (i : Fin s) :
    (conservativeRKPreStage T (qllgVectorField H hbar κ) V_sel lam₀ h ρ i).IsHermitian := by
  rw [conservativeRKPreStage_def]
  refine hρ.add (isHermitian_ofReal_smul h (isHermitian_sum Finset.univ _ ?_))
  intro j _
  split_ifs
  · exact isHermitian_ofReal_smul (T.matrix i j) (isHermitian_qllgVectorField hH hbar κ _)
  · exact Matrix.isHermitian_zero

/-- When the Hamiltonian $H$ and current state $\rho$ are Hermitian, the pre-projected step
$\tilde{\rho}_{k+1}$ of the conservative Runge–Kutta scheme for the q-LLG equation is
Hermitian. -/
theorem isHermitian_conservativeRKPreStep {s : ℕ} (T : ButcherTableau s)
    {H : Matrix N N ℂ} (hH : H.IsHermitian) (hbar κ : ℝ)
    (V_sel : Matrix N N ℂ → Matrix N N ℂ) (lam₀ : N → ℝ) (h : ℝ)
    {ρ : Matrix N N ℂ} (hρ : ρ.IsHermitian) :
    (conservativeRKPreStep T (qllgVectorField H hbar κ) V_sel lam₀ h ρ).IsHermitian := by
  rw [conservativeRKPreStep_def]
  refine hρ.add (isHermitian_ofReal_smul h (isHermitian_sum Finset.univ _ ?_))
  intro j _
  exact isHermitian_ofReal_smul (T.weights j) (isHermitian_qllgVectorField hH hbar κ _)

/-- Every conservative Runge–Kutta step $\rho_{k+1} = \tilde{V} \Lambda_0 \tilde{V}^*$ produces
a Hermitian matrix. -/
theorem isHermitian_conservativeRKStep {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) (ρ : Matrix N N ℂ) :
    (conservativeRKStep T f V_sel lam₀ h ρ).IsHermitian :=
  isHermitian_isospectralProject V_sel lam₀ _

/-- If the initial matrix $\rho_0$ is Hermitian, then every iterate $\rho_k$ ($k \in \mathbb{N}$)
of the conservative Runge–Kutta trajectory is Hermitian. -/
theorem isHermitian_conservativeRKTrajectory {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.IsHermitian) (k : ℕ) :
    (conservativeRKTrajectory T f V_sel lam₀ h ρ₀ k).IsHermitian := by
  cases k with
  | zero => exact hρ₀
  | succ k =>
    rw [conservativeRKTrajectory_succ]
    exact isHermitian_conservativeRKStep T f V_sel lam₀ h _

/-- **Spectral decomposition invariance of the conservative Runge–Kutta trajectory**: if
$\rho_0 = V_0 \mathrm{diag}(\lambda_0) V_0^*$ with $V_0 \in U(N)$ and $V_{\mathrm{sel}}$ selects
unitary matrices, then at every time step $k \in \mathbb{N}$ there exists a unitary matrix
$U_k \in U(N)$ such that $\rho_k = U_k \mathrm{diag}(\lambda_0) U_k^*$. -/
theorem exists_unitary_decomp_conservativeRKTrajectory {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) {V_sel : Matrix N N ℂ → Matrix N N ℂ}
    (hV_sel : ∀ A, V_sel A ∈ Matrix.unitaryGroup N ℂ)
    {V₀ : Matrix N N ℂ} {lam₀ : N → ℝ} {ρ₀ : Matrix N N ℂ}
    (hV₀ : V₀ ∈ Matrix.unitaryGroup N ℂ)
    (hρ₀ : ρ₀ = V₀ * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ)) * V₀ᴴ)
    (h : ℝ) (k : ℕ) :
    ∃ U ∈ Matrix.unitaryGroup N ℂ,
      conservativeRKTrajectory T f V_sel lam₀ h ρ₀ k =
        U * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ)) * Uᴴ := by
  cases k with
  | zero => exact ⟨V₀, hV₀, hρ₀⟩
  | succ k =>
    rw [conservativeRKTrajectory_succ, conservativeRKStep_def, isospectralProject_def]
    exact ⟨V_sel (conservativeRKPreStep T f V_sel lam₀ h
      (conservativeRKTrajectory T f V_sel lam₀ h ρ₀ k)), hV_sel _, rfl⟩

/-- **Unitary similarity invariance of the conservative Runge–Kutta trajectory**: if
$\rho_0 = V_0 \mathrm{diag}(\lambda_0) V_0^*$ with $V_0 \in U(N)$ and $V_{\mathrm{sel}}$ selects
unitary matrices, then at every time step $k \in \mathbb{N}$ there exists a unitary matrix
$W_k \in U(N)$ such that $\rho_k = W_k \rho_0 W_k^*$. -/
theorem exists_unitary_conj_conservativeRKTrajectory {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) {V_sel : Matrix N N ℂ → Matrix N N ℂ}
    (hV_sel : ∀ A, V_sel A ∈ Matrix.unitaryGroup N ℂ)
    {V₀ : Matrix N N ℂ} {lam₀ : N → ℝ} {ρ₀ : Matrix N N ℂ}
    (hV₀ : V₀ ∈ Matrix.unitaryGroup N ℂ)
    (hρ₀ : ρ₀ = V₀ * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ)) * V₀ᴴ)
    (h : ℝ) (k : ℕ) :
    ∃ W ∈ Matrix.unitaryGroup N ℂ,
      conservativeRKTrajectory T f V_sel lam₀ h ρ₀ k = W * ρ₀ * Wᴴ := by
  obtain ⟨U, hU, hUk⟩ :=
    exists_unitary_decomp_conservativeRKTrajectory T f hV_sel hV₀ hρ₀ h k
  have hV₀_star_mul : V₀ᴴ * V₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hV₀
  have hV₀_inv : V₀ᴴ ∈ Matrix.unitaryGroup N ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact hV₀_star_mul
  have hW : U * V₀ᴴ ∈ Matrix.unitaryGroup N ℂ :=
    Submonoid.mul_mem (Matrix.unitaryGroup N ℂ) hU hV₀_inv
  refine ⟨U * V₀ᴴ, hW, ?_⟩
  rw [hUk, hρ₀]
  calc U * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ)) * Uᴴ
    _ = U * (V₀ᴴ * V₀) * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ)) * (V₀ᴴ * V₀) * Uᴴ := by
      simp [hV₀_star_mul]
    _ = (U * V₀ᴴ) * (V₀ * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ)) * V₀ᴴ) * (U * V₀ᴴ)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]

/-- **Characteristic polynomial preservation (Theorem 5.1, `main_doc.tex:344-346`)**: if
$\rho_0 = V_0 \mathrm{diag}(\lambda_0) V_0^*$ with $V_0 \in U(N)$ and $V_{\mathrm{sel}}$ selects
unitary matrices, then every iterate $\rho_k$ has the same characteristic polynomial as $\rho_0$. -/
theorem charpoly_conservativeRKTrajectory {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) {V_sel : Matrix N N ℂ → Matrix N N ℂ}
    (hV_sel : ∀ A, V_sel A ∈ Matrix.unitaryGroup N ℂ)
    {V₀ : Matrix N N ℂ} {lam₀ : N → ℝ} {ρ₀ : Matrix N N ℂ}
    (hV₀ : V₀ ∈ Matrix.unitaryGroup N ℂ)
    (hρ₀ : ρ₀ = V₀ * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ)) * V₀ᴴ)
    (h : ℝ) (k : ℕ) :
    (conservativeRKTrajectory T f V_sel lam₀ h ρ₀ k).charpoly = ρ₀.charpoly := by
  obtain ⟨W, hW, hWk⟩ := exists_unitary_conj_conservativeRKTrajectory T f hV_sel hV₀ hρ₀ h k
  have hW_star : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  calc (conservativeRKTrajectory T f V_sel lam₀ h ρ₀ k).charpoly
    _ = ((W * ρ₀) * Wᴴ).charpoly := by rw [hWk]
    _ = (Wᴴ * (W * ρ₀)).charpoly := Matrix.charpoly_mul_comm (W * ρ₀) Wᴴ
    _ = ((Wᴴ * W) * ρ₀).charpoly := by rw [Matrix.mul_assoc]
    _ = ρ₀.charpoly := by rw [hW_star, Matrix.one_mul]

/-- Characteristic polynomial preservation using `canonicalEigenUnitary` and
`hρ₀.eigenvalues`. -/
theorem charpoly_conservativeRKTrajectory_canonical {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.IsHermitian)
    (h : ℝ) (k : ℕ) :
    (conservativeRKTrajectory T f canonicalEigenUnitary hρ₀.eigenvalues h ρ₀ k).charpoly =
      ρ₀.charpoly :=
  charpoly_conservativeRKTrajectory T f canonicalEigenUnitary_mem_unitaryGroup
    hρ₀.eigenvectorUnitary.prop (spectral_decomp_of_isHermitian hρ₀) h k

/-- **Spectrum preservation (Theorem 5.1, `main_doc.tex:344-346`)**: if
$\rho_0 = V_0 \mathrm{diag}(\lambda_0) V_0^*$ with $V_0 \in U(N)$ and $V_{\mathrm{sel}}$ selects
unitary matrices, then at every step $k \in \mathbb{N}$ the sorted eigenvalues
$\lambda(\rho_k)$ equal $\lambda(\rho_0)$. -/
theorem eigenvalues₀_conservativeRKTrajectory {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) {V_sel : Matrix N N ℂ → Matrix N N ℂ}
    (hV_sel : ∀ A, V_sel A ∈ Matrix.unitaryGroup N ℂ)
    {V₀ : Matrix N N ℂ} {lam₀ : N → ℝ} {ρ₀ : Matrix N N ℂ}
    (hV₀ : V₀ ∈ Matrix.unitaryGroup N ℂ)
    (hρ₀ : ρ₀ = V₀ * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ)) * V₀ᴴ)
    (h : ℝ) (k : ℕ) :
    (isHermitian_conservativeRKTrajectory T f V_sel lam₀ h
        (isHermitian_of_unitary_decomp hρ₀) k).eigenvalues₀ =
      (isHermitian_of_unitary_decomp hρ₀).eigenvalues₀ := by
  have hρk := isHermitian_conservativeRKTrajectory T f V_sel lam₀ h
    (isHermitian_of_unitary_decomp hρ₀) k
  rw [← List.ofFn_inj, ← hρk.sort_roots_charpoly_eq_eigenvalues₀,
    ← (isHermitian_of_unitary_decomp hρ₀).sort_roots_charpoly_eq_eigenvalues₀,
    charpoly_conservativeRKTrajectory T f hV_sel hV₀ hρ₀ h k]

/-- Sorted spectrum preservation using `canonicalEigenUnitary` and `hρ₀.eigenvalues`. -/
theorem eigenvalues₀_conservativeRKTrajectory_canonical {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.IsHermitian)
    (h : ℝ) (k : ℕ) :
    (isHermitian_conservativeRKTrajectory T f canonicalEigenUnitary
        hρ₀.eigenvalues h hρ₀ k).eigenvalues₀ =
      hρ₀.eigenvalues₀ :=
  eigenvalues₀_conservativeRKTrajectory T f canonicalEigenUnitary_mem_unitaryGroup
    hρ₀.eigenvectorUnitary.prop (spectral_decomp_of_isHermitian hρ₀) h k

/-- Indexed spectrum preservation using `canonicalEigenUnitary` and `hρ₀.eigenvalues`. -/
theorem eigenvalues_conservativeRKTrajectory_canonical {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.IsHermitian)
    (h : ℝ) (k : ℕ) :
    (isHermitian_conservativeRKTrajectory T f canonicalEigenUnitary
        hρ₀.eigenvalues h hρ₀ k).eigenvalues =
      hρ₀.eigenvalues :=
  (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff
    (isHermitian_conservativeRKTrajectory T f canonicalEigenUnitary hρ₀.eigenvalues h hρ₀ k)
    hρ₀).mpr (charpoly_conservativeRKTrajectory_canonical T f hρ₀ h k)

/-- If all target eigenvalues $\lambda_{0,i}$ are non-negative, then every conservative
Runge–Kutta step $\rho_{k+1}$ is positive semidefinite. -/
theorem posSemidef_conservativeRKStep {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    {lam₀ : N → ℝ} (hlam₀ : ∀ i : N, 0 ≤ lam₀ i) (h : ℝ) (ρ : Matrix N N ℂ) :
    (conservativeRKStep T f V_sel lam₀ h ρ).PosSemidef :=
  posSemidef_isospectralProject V_sel hlam₀ _

/-- **Non-negativity (positive semidefiniteness) preservation for conservative Runge–Kutta
schemes (Theorem 5.1, `main_doc.tex:344-346`)**: if $\rho_0$ is positive semidefinite and
$\lambda_{0,i} \ge 0$ for all $i$, then every iterate $\rho_k$ ($k \in \mathbb{N}$) of the
conservative Runge–Kutta trajectory is positive semidefinite. -/
theorem posSemidef_conservativeRKTrajectory {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) (V_sel : Matrix N N ℂ → Matrix N N ℂ)
    {lam₀ : N → ℝ} (hlam₀ : ∀ i : N, 0 ≤ lam₀ i) (h : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.PosSemidef) (k : ℕ) :
    (conservativeRKTrajectory T f V_sel lam₀ h ρ₀ k).PosSemidef := by
  cases k with
  | zero => exact hρ₀
  | succ k =>
    rw [conservativeRKTrajectory_succ]
    exact posSemidef_conservativeRKStep T f V_sel hlam₀ h _

/-- When $V_{\mathrm{sel}}$ selects unitary matrices, the trace of the $m$-th power of a single
conservative Runge–Kutta step equals $\sum_i \lambda_{0,i}^m$. -/
theorem trace_pow_conservativeRKStep {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) {V_sel : Matrix N N ℂ → Matrix N N ℂ}
    (hV_sel : ∀ A, V_sel A ∈ Matrix.unitaryGroup N ℂ)
    (lam₀ : N → ℝ) (h : ℝ) (ρ : Matrix N N ℂ) (m : ℕ) :
    ((conservativeRKStep T f V_sel lam₀ h ρ) ^ m).trace = ∑ i : N, (lam₀ i : ℂ) ^ m :=
  trace_pow_isospectralProject (hV_sel _) lam₀ m

/-- **Trace-power conservation for conservative Runge–Kutta schemes (Theorem 5.1,
`main_doc.tex:344-346`)**: if $\rho_0 = V_0 \mathrm{diag}(\lambda_0) V_0^*$ with $V_0 \in U(N)$
and $V_{\mathrm{sel}}$ selects unitary matrices, then for every time step $k \in \mathbb{N}$ and
every matrix power $m \in \mathbb{N}$, $\mathrm{Tr}(\rho_k^m) = \mathrm{Tr}(\rho_0^m)$. -/
theorem trace_pow_conservativeRKTrajectory {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) {V_sel : Matrix N N ℂ → Matrix N N ℂ}
    (hV_sel : ∀ A, V_sel A ∈ Matrix.unitaryGroup N ℂ)
    {V₀ : Matrix N N ℂ} {lam₀ : N → ℝ} {ρ₀ : Matrix N N ℂ}
    (hV₀ : V₀ ∈ Matrix.unitaryGroup N ℂ)
    (hρ₀ : ρ₀ = V₀ * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ)) * V₀ᴴ)
    (h : ℝ) (k m : ℕ) :
    ((conservativeRKTrajectory T f V_sel lam₀ h ρ₀ k) ^ m).trace = (ρ₀ ^ m).trace := by
  obtain ⟨U, hU, hUk⟩ :=
    exists_unitary_decomp_conservativeRKTrajectory T f hV_sel hV₀ hρ₀ h k
  rw [hUk, trace_pow_of_unitary_conj_diagonal hU lam₀ m, hρ₀,
    trace_pow_of_unitary_conj_diagonal hV₀ lam₀ m]

/-- For any Hermitian initial matrix $\rho_0$, the conservative Runge–Kutta trajectory using
`canonicalEigenUnitary` and $\lambda_0 = \mathrm{eigenvalues}(\rho_0)$ preserves the trace of all
matrix powers $\mathrm{Tr}(\rho_k^m) = \mathrm{Tr}(\rho_0^m)$ for all $k, m \in \mathbb{N}$. -/
theorem trace_pow_conservativeRKTrajectory_canonical {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.IsHermitian)
    (h : ℝ) (k m : ℕ) :
    ((conservativeRKTrajectory T f canonicalEigenUnitary hρ₀.eigenvalues h ρ₀ k) ^ m).trace =
      (ρ₀ ^ m).trace :=
  trace_pow_conservativeRKTrajectory T f canonicalEigenUnitary_mem_unitaryGroup
    hρ₀.eigenvectorUnitary.prop (spectral_decomp_of_isHermitian hρ₀) h k m

/-- Trace-power conservation using `ascendingEigenUnitary` and `ascendingEigenvalues`
(`main_doc.tex:342,344-346`). -/
theorem trace_pow_conservativeRKTrajectory_ascending {s : ℕ} (T : ButcherTableau s)
    (f : Matrix N N ℂ → Matrix N N ℂ) {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.IsHermitian)
    (h : ℝ) (k m : ℕ) :
    ((conservativeRKTrajectory T f ascendingEigenUnitary
        (ascendingEigenvalues ρ₀) h ρ₀ k) ^ m).trace =
      (ρ₀ ^ m).trace :=
  trace_pow_conservativeRKTrajectory T f ascendingEigenUnitary_mem_unitaryGroup
    (ascendingEigenUnitary_mem_unitaryGroup ρ₀) (spectral_decomp_ascendingEigenUnitary hρ₀) h k m

/-- **Density-matrix preservation for conservative Runge–Kutta schemes**: if $\rho_0$ is a
canonical `Matrix.IsDensityMatrix`, then at every time step $k \in \mathbb{N}$ the conservative
Runge–Kutta iterate for the standard-form q-LLG equation is a `Matrix.IsDensityMatrix`. -/
theorem isDensityMatrix_conservativeRKTrajectory {s : ℕ} (T : ButcherTableau s)
    (H : Matrix N N ℂ) (hbar κ h : ℝ) {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.IsDensityMatrix)
    (k : ℕ) :
    (conservativeRKTrajectory T (qllgVectorField H hbar κ) canonicalEigenUnitary
      hρ₀.isHermitian.eigenvalues h ρ₀ k).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨posSemidef_conservativeRKTrajectory T (qllgVectorField H hbar κ) canonicalEigenUnitary
    (fun i ↦ hρ₀.posSemidef.eigenvalues_nonneg i) h hρ₀.posSemidef k, ?_⟩
  have h_tr := trace_pow_conservativeRKTrajectory_canonical T (qllgVectorField H hbar κ)
    hρ₀.isHermitian h k 1
  simpa only [pow_one, hρ₀.trace] using h_tr

/-- Density-matrix preservation for conservative Runge–Kutta using the increasing-order selector
`ascendingEigenUnitary` and `ascendingEigenvalues` (`main_doc.tex:342`). -/
theorem isDensityMatrix_conservativeRKTrajectory_ascending {s : ℕ} (T : ButcherTableau s)
    (H : Matrix N N ℂ) (hbar κ h : ℝ) {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.IsDensityMatrix)
    (k : ℕ) :
    (conservativeRKTrajectory T (qllgVectorField H hbar κ) ascendingEigenUnitary
      (ascendingEigenvalues ρ₀) h ρ₀ k).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨posSemidef_conservativeRKTrajectory T (qllgVectorField H hbar κ) ascendingEigenUnitary
    (fun j ↦ by
      rw [ascendingEigenvalues_def, dite_eq_left hρ₀.isHermitian]
      exact hρ₀.posSemidef.eigenvalues_nonneg _) h hρ₀.posSemidef k, ?_⟩
  have h_tr := trace_pow_conservativeRKTrajectory_ascending T (qllgVectorField H hbar κ)
    hρ₀.isHermitian h k 1
  simpa only [pow_one, hρ₀.trace] using h_tr

end StructurePreservingRK

/-! ### Section 6: Specialization of Conservative RK4 to Quantum Spin Systems -/

section SpinSystemSpecialization

/-- **Structure preservation of the conservative 4-stage RK4 solver on the many-body
Heisenberg–DMI–Zeeman spin system (`main_doc.tex:355-389,442`)**: for any $n$-spin system
($n > 0$, $\hbar \neq 0$) with antisymmetric Dzyaloshinskii–Moriya vectors $D_{ij} = -D_{ji}$
and initial probability distribution $p : \mathrm{Fin}\,5 \to \mathbb{R}$ ($p_l \ge 0$,
$\sum_l p_l = 1$), the conservative RK4 iterate $\rho_k$ at every time step $k \in \mathbb{N}$:
1. is a positive semidefinite unit-trace density matrix (`Matrix.IsDensityMatrix`),
2. has a Hermitian standard-form q-LLG rate matrix $f(\rho_k)$,
3. induces a valid two-qubit density matrix `reducedTwoSpinMatrix i j ρ_k` for all $i \neq j$,
4. conserves the trace of all matrix powers $\mathrm{Tr}(\rho_k^m) = \mathrm{Tr}(\rho(0)^m)$ for
   all $m \in \mathbb{N}$,
5. preserves the characteristic polynomial $\mathrm{charpoly}(\rho_k) = \mathrm{charpoly}(\rho(0))$
   and sorted spectrum $\lambda(\rho_k) = \lambda(\rho(0))$. -/
theorem conservativeRK4_spinSystem_preserves_structure {n : ℕ} (hn : 0 < n)
    {hbar : ℝ} (hhbar : hbar ≠ 0) (J : ℝ) (D : Fin n → Fin n → Fin 3 → ℝ)
    (mu : ℝ) (B : Fin 3 → ℝ) (hD : ∀ i j v, D i j v = -D j i v)
    (κ h : ℝ) {p : Fin 5 → ℝ} (hp_nonneg : ∀ i : Fin 5, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 5, p i = 1) (k : ℕ) :
    let H := spinHamiltonian hbar J D mu B
    let ρ₀ := initialSpinDensity n hbar p
    let lam₀ := (isHermitian_initialSpinDensity n hbar p).eigenvalues
    let ρ_k := conservativeRKTrajectory classicalRK4Tableau
      (qllgVectorField H hbar κ) canonicalEigenUnitary lam₀ h ρ₀ k
    ρ_k.IsDensityMatrix ∧
      (qllgVectorField H hbar κ ρ_k).IsHermitian ∧
      (∀ i j : Fin n, i ≠ j → (reducedTwoSpinMatrix i j ρ_k).IsDensityMatrix) ∧
      (∀ m : ℕ, (ρ_k ^ m).trace = (ρ₀ ^ m).trace) ∧
      ρ_k.charpoly = ρ₀.charpoly ∧
      (isHermitian_conservativeRKTrajectory classicalRK4Tableau (qllgVectorField H hbar κ)
        canonicalEigenUnitary lam₀ h (isHermitian_initialSpinDensity n hbar p) k).eigenvalues₀ =
        (isHermitian_initialSpinDensity n hbar p).eigenvalues₀ := by
  dsimp only
  have hH : (spinHamiltonian hbar J D mu B).IsHermitian :=
    isHermitian_spinHamiltonian hbar J D mu B hD
  have hρ₀_dens : (initialSpinDensity n hbar p).IsDensityMatrix :=
    isDensityMatrix_initialSpinDensity hn hhbar hp_nonneg hp_sum
  have hρ_k_dens :=
    isDensityMatrix_conservativeRKTrajectory classicalRK4Tableau
      (spinHamiltonian hbar J D mu B) hbar κ h hρ₀_dens k
  refine ⟨hρ_k_dens, isHermitian_qllgVectorField hH hbar κ _,
    fun i j hij ↦ isDensityMatrix_reducedTwoSpinMatrix hij hρ_k_dens,
    fun m ↦ trace_pow_conservativeRKTrajectory_canonical classicalRK4Tableau
      (qllgVectorField (spinHamiltonian hbar J D mu B) hbar κ)
      (isHermitian_initialSpinDensity n hbar p) h k m,
    charpoly_conservativeRKTrajectory_canonical classicalRK4Tableau
      (qllgVectorField (spinHamiltonian hbar J D mu B) hbar κ)
      (isHermitian_initialSpinDensity n hbar p) h k,
    eigenvalues₀_conservativeRKTrajectory_canonical classicalRK4Tableau
      (qllgVectorField (spinHamiltonian hbar J D mu B) hbar κ)
      (isHermitian_initialSpinDensity n hbar p) h k⟩

/-- Concrete Section 6 two-spin benchmark contrast (`main_doc.tex:363,375,399-401,420,442`):
at step size $h = 0.02 = 2 / 100$ with $\hbar = 0.658$, $J = 1$, $|D| = 0.4$,
$\mu = -\mu_B g / \hbar$ ($\mu_B = 0.058, g = 2$), $|B| = 1$, $\kappa = 0.5$, and pure initial
state $\rho_0 = \ket{\mathrm{AF}_1}\bra{\mathrm{AF}_1} = \ket{01}\bra{01}$, whereas explicit Euler
violates positivity and trace-power conservation (`twoSpinBenchmark_h_two_div_hundred_failure`),
the conservative RK4 trajectory preserves `Matrix.IsDensityMatrix`, the reduced two-spin density
matrix, all traces $\mathrm{Tr}(\rho_k^m)$, the characteristic polynomial, and nonnegativity of the
sorted spectrum for every step $k \in \mathbb{N}$. -/
theorem conservativeRK4_twoSpinBenchmark_preserves_structure (k : ℕ) :
    let hbar : ℝ := 658 / 1000
    let J : ℝ := 1
    let dMag : ℝ := 4 / 10
    let mu : ℝ := gyromagneticConst (58 / 1000) 2 hbar
    let bMag : ℝ := 1
    let κ : ℝ := 1 / 2
    let h : ℝ := 2 / 100
    let H := twoSpinBenchmarkHamiltonian hbar J dMag mu bMag
    let ρ₀ := afDensityMatrix 2 1
    let lam₀ := (isHermitian_afDensityMatrix 2 1).eigenvalues
    let ρ_k := conservativeRKTrajectory classicalRK4Tableau
      (qllgVectorField H hbar κ) canonicalEigenUnitary lam₀ h ρ₀ k
    ρ_k.IsDensityMatrix ∧
      (qllgVectorField H hbar κ ρ_k).IsHermitian ∧
      (reducedTwoSpinMatrix 0 1 ρ_k).IsDensityMatrix ∧
      (∀ m : ℕ, (ρ_k ^ m).trace = (ρ₀ ^ m).trace) ∧
      ρ_k.charpoly = ρ₀.charpoly ∧
      ∀ idx : Fin (Fintype.card (SpinConfig 2)),
        0 ≤ (isHermitian_conservativeRKTrajectory classicalRK4Tableau
          (qllgVectorField H hbar κ) canonicalEigenUnitary lam₀ h
          (isHermitian_afDensityMatrix 2 1) k).eigenvalues₀ idx := by
  dsimp only
  have hH := isHermitian_twoSpinBenchmarkHamiltonian (658 / 1000) 1 (4 / 10)
    (gyromagneticConst (58 / 1000) 2 (658 / 1000)) 1
  have hρ₀ := isDensityMatrix_afDensityMatrix 2 1
  have hρ_k := isDensityMatrix_conservativeRKTrajectory classicalRK4Tableau
    (twoSpinBenchmarkHamiltonian (658 / 1000) 1 (4 / 10)
      (gyromagneticConst (58 / 1000) 2 (658 / 1000)) 1)
    (658 / 1000) (1 / 2) (2 / 100) hρ₀ k
  have h_eig := eigenvalues₀_conservativeRKTrajectory_canonical classicalRK4Tableau
    (qllgVectorField (twoSpinBenchmarkHamiltonian (658 / 1000) 1 (4 / 10)
      (gyromagneticConst (58 / 1000) 2 (658 / 1000)) 1) (658 / 1000) (1 / 2))
    (isHermitian_afDensityMatrix 2 1) (2 / 100) k
  refine ⟨hρ_k, isHermitian_qllgVectorField hH (658 / 1000) (1 / 2) _,
    isDensityMatrix_reducedTwoSpinMatrix (by decide) hρ_k,
    fun m ↦ trace_pow_conservativeRKTrajectory_canonical classicalRK4Tableau _
      (isHermitian_afDensityMatrix 2 1) (2 / 100) k m,
    charpoly_conservativeRKTrajectory_canonical classicalRK4Tableau _
      (isHermitian_afDensityMatrix 2 1) (2 / 100) k,
    fun idx ↦ ?_⟩
  rw [h_eig]
  exact (posSemidef_afDensityMatrix 2 1).eigenvalues₀_nonneg idx

/-- Canonical equivalence identifying `SiteSpinConfig TriangularTorus16Site` with
`SpinConfig 16` via `finProdFinEquiv`. -/
def torus16ConfigEquiv : SiteSpinConfig TriangularTorus16Site ≃ SpinConfig 16 :=
  Equiv.piCongrLeft' (fun _ ↦ Fin 2) finProdFinEquiv

/-- Transfer of the 16-spin five-component initial density matrix `initialSpinDensity 16 hbar p`
onto `SiteSpinConfig TriangularTorus16Site` via `finProdFinEquiv`. -/
noncomputable def triangularTorus16InitialDensity (hbar : ℝ) (p : Fin 5 → ℝ) :
    Matrix (SiteSpinConfig TriangularTorus16Site) (SiteSpinConfig TriangularTorus16Site) ℂ :=
  (initialSpinDensity 16 hbar p).submatrix torus16ConfigEquiv torus16ConfigEquiv

/-- Definitional expansion of `triangularTorus16InitialDensity`. -/
theorem triangularTorus16InitialDensity_def (hbar : ℝ) (p : Fin 5 → ℝ) :
    triangularTorus16InitialDensity hbar p =
      (initialSpinDensity 16 hbar p).submatrix torus16ConfigEquiv torus16ConfigEquiv := by
  rfl

/-- `triangularTorus16InitialDensity hbar p` is Hermitian for all $p$. -/
theorem isHermitian_triangularTorus16InitialDensity (hbar : ℝ) (p : Fin 5 → ℝ) :
    (triangularTorus16InitialDensity hbar p).IsHermitian := by
  rw [triangularTorus16InitialDensity_def, Matrix.IsHermitian, Matrix.conjTranspose_submatrix,
    (isHermitian_initialSpinDensity 16 hbar p).eq]

/-- `triangularTorus16InitialDensity hbar p` is a canonical `Matrix.IsDensityMatrix` whenever
$\hbar \neq 0$, $p_l \ge 0$, and $\sum_l p_l = 1$. -/
theorem isDensityMatrix_triangularTorus16InitialDensity {hbar : ℝ} (hhbar : hbar ≠ 0)
    {p : Fin 5 → ℝ} (hp_nonneg : ∀ i : Fin 5, 0 ≤ p i) (hp_sum : ∑ i : Fin 5, p i = 1) :
    (triangularTorus16InitialDensity hbar p).IsDensityMatrix := by
  have h16 := isDensityMatrix_initialSpinDensity (by decide : 0 < 16) hhbar hp_nonneg hp_sum
  rw [Matrix.isDensityMatrix_iff, triangularTorus16InitialDensity_def]
  refine ⟨h16.posSemidef.submatrix torus16ConfigEquiv, ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact (Equiv.sum_comp torus16ConfigEquiv fun x ↦ initialSpinDensity 16 hbar p x x).trans
    h16.trace

/-- **16-spin periodic triangular-lattice conservative RK4 invariance (`main_doc.tex:365-376,
442,496`)**: under `triangularTorus16Hamiltonian` with $\hbar = 0.658$, $\kappa = 0.5$, time step
$h = 0.02$, and initial density matrix `triangularTorus16InitialDensity hbar p`, conservative RK4
preserves `Matrix.IsDensityMatrix`, Hermiticity of the q-LLG rate, `Matrix.IsDensityMatrix` of
all distinct-site reduced two-spin matrices `genReducedTwoSpinMatrix i j`, all matrix-power traces
$\mathrm{Tr}(\rho_k^m)$, the characteristic polynomial, and the sorted spectrum. -/
theorem conservativeRK4_triangularTorus16_preserves_structure
    (J dMag mu bMag : ℝ) {p : Fin 5 → ℝ} (hp_nonneg : ∀ i : Fin 5, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 5, p i = 1) (k : ℕ) :
    let hbar : ℝ := 658 / 1000
    let κ : ℝ := 1 / 2
    let h : ℝ := 2 / 100
    let H := triangularTorus16Hamiltonian hbar J dMag mu bMag
    let ρ₀ := triangularTorus16InitialDensity hbar p
    let lam₀ := (isHermitian_triangularTorus16InitialDensity hbar p).eigenvalues
    let ρ_k := conservativeRKTrajectory classicalRK4Tableau
      (qllgVectorField H hbar κ) canonicalEigenUnitary lam₀ h ρ₀ k
    ρ_k.IsDensityMatrix ∧
      (qllgVectorField H hbar κ ρ_k).IsHermitian ∧
      (∀ i j : TriangularTorus16Site, i ≠ j →
        (genReducedTwoSpinMatrix i j ρ_k).IsDensityMatrix) ∧
      (∀ m : ℕ, (ρ_k ^ m).trace = (ρ₀ ^ m).trace) ∧
      ρ_k.charpoly = ρ₀.charpoly := by
  dsimp only
  have hbar_ne : (658 / 1000 : ℝ) ≠ 0 := by norm_num
  have hH := isHermitian_triangularTorus16Hamiltonian (658 / 1000) J dMag mu bMag
  have hρ₀ := isDensityMatrix_triangularTorus16InitialDensity hbar_ne hp_nonneg hp_sum
  have hρ_k := isDensityMatrix_conservativeRKTrajectory classicalRK4Tableau
    (triangularTorus16Hamiltonian (658 / 1000) J dMag mu bMag) (658 / 1000) (1 / 2) (2 / 100)
    hρ₀ k
  refine ⟨hρ_k, isHermitian_qllgVectorField hH (658 / 1000) (1 / 2) _,
    fun i j hij ↦ isDensityMatrix_genReducedTwoSpinMatrix hij hρ_k,
    fun m ↦ trace_pow_conservativeRKTrajectory_canonical classicalRK4Tableau _
      (isHermitian_triangularTorus16InitialDensity (658 / 1000) p) (2 / 100) k m,
    charpoly_conservativeRKTrajectory_canonical classicalRK4Tableau _
      (isHermitian_triangularTorus16InitialDensity (658 / 1000) p) (2 / 100) k⟩

end SpinSystemSpecialization

end Papers.arxiv_2506_19594
