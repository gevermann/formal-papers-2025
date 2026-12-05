module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davoud Mirzaei, Behnam Hashemi, and Vahid
   Azimi-Mousolou, "LREI: A fast numerical solver for quantum Landau–Lifshitz equations",
   arXiv:2508.21200 (v1), https://arxiv.org/abs/2508.21200v1 (DOI: 10.1137/25m1792852). Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.LinearAlgebra.HouseholderComplement
public import Papers.arxiv_2508_21200.ContinuousDynamics
public import Papers.arxiv_2508_21200.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Full Eigenmode Sylvester Transformation, Closed-Form Solvability, and EI Projection

Formalization of the full-rank eigenmode integration (EI) transformation, Sylvester-type velocity
equation, componentwise division (`cwd` / `vecCwd`) closed-form solution, spectral
projection, and computational bottleneck complexity comparison for the quantum
Landau–Lifshitz–Gilbert (q-LLG) equation from Mirzaei, Hashemi, and Azimi-Mousolou, *LREI: A fast
numerical solver for quantum Landau–Lifshitz equations* (`arXiv:2508.21200`). In Section 2 (line
230), solvability of $(I + S) X - X S = D$ is motivated via disjointness of the spectra of $I + S$
and $-S$ (from $-\mathrm{i} / (2\kappa) \notin \mathrm{spectrum}(\rho)$); since
$\mathrm{Re}(1 + s_j) = 1$ while $\mathrm{Re}(\pm s_\ell) = 0$ for all real $\kappa$ and $\lambda$,
both pairs $(I + S, S)$ and $(I + S, -S)$ have unconditionally disjoint spectra, and all three
spectral statements are proved below.

## Main declarations (in `namespace Papers.arxiv_2508_21200`)

- `IsFullEigenDecomp`, `isFullEigenDecomp_of_isHermitian`,
  `exists_isFullEigenDecomp_of_isHermitian`, `zeroPadSpectrum`,
  `IsLowRankEigenDecomp.isFullEigenDecomp_concatOrthonormalCols`: full unitary spectral
  factorization $\rho = V \mathrm{diag}(\lambda) V^{\mathrm{H}}$ and zero-padded completion of
  partial low-rank eigendecompositions via `Matrix.concatOrthonormalCols`.
- `qLLGSylvesterDiag`, `qLLGSylvesterS`, `qLLGSylvesterD`,
  `qLLGSylvesterL`, `qLLGAllOnes`, `qLLGSylvesterDenom`,
  `conjTranspose_qLLGSylvesterL`, `qLLGSylvesterDenom_eq_add_sub_transpose`,
  `qLLGSylvesterDenom_eq_add_add_conjTranspose`, `isHermitian_qLLGSylvesterDenom`,
  `re_qLLGSylvesterDenom_apply`, `qLLGSylvesterDenom_apply_ne_zero`: eigenmode
  Sylvester operators and unconditional denominator nonvanishing.
- `neg_I_div_two_mul_notMem_spectrum_of_isHermitian`,
  `disjoint_spectrum_one_add_qLLGSylvesterS`,
  `disjoint_spectrum_one_add_qLLGSylvesterS_neg`,
  `isCoprime_charpoly_one_add_qLLGSylvesterS`,
  `bijective_sylvesterMap_one_add_qLLGSylvesterS`, `qLLGSylvesterSol`,
  `one_add_qLLGSylvesterS_mul_sub_mul_eq_hadamard`,
  `one_add_qLLGSylvesterS_mul_sub_mul_eq_iff`, `qLLGSylvesterSol_col_eq_vecCwd`:
  spectral disjointness, Sylvester–Rosenblum coprimality, and closed-form Hadamard/columnwise
  solution.
- `eiQLLGRHS`, `IsFullEigenDecomp.isQLLGVelocity_iff_sylvester`,
  `IsFullEigenDecomp.isQLLGVelocity_iff_eq_eiQLLGRHS`,
  `IsFullEigenDecomp.existsUnique_isQLLGVelocity`,
  `eiQLLGRHS_eq_of_isFullEigenDecomp`, `eiProject`,
  `eiProject_concatOrthonormalCols_zeroPadSpectrum`,
  `IsFullEigenDecomp.isDensityMatrix_eiProject`,
  `IsFullEigenDecomp.trace_pow_eiProject_eq`: change-of-variables equivalence with
  `IsQLLGVelocity`, basis invariance, and EI spectral projection invariants.
- `eiStepFlops`, `lreiStepFlops`, `eiStepStorage`, `lreiStepStorage`,
  `lreiStepFlops_lt_eiStepFlops`, `lreiStepStorage_lt_eiStepStorage`,
  `exists_isFullEigenDecomp_fin_two`,
  `exists_qLLGSylvesterSol_offDiag_ne_zero_fin_two`: bottleneck complexity comparisons and
  concrete `Fin 2` witnesses.

## Source correspondence

- `main_doc.tex`: Section 2 (`\label{sect:oldmethod}`, lines 196–234), Subsection 2.1 (lines
  235–237), and Section 3.3 (lines 278–293).

## Formalization notes

None.
-/

public section

open Matrix Polynomial
open scoped Matrix ComplexOrder

namespace Papers.arxiv_2508_21200

/-! ### 1. Full Unitary Eigendecomposition and Zero-Padded Low-Rank Completion -/

section FullEigenDecomp

/-- Full unitary spectral decomposition $\rho = V \mathrm{diag}(\lambda) V^{\mathrm{H}}$ with
$V \in U(N)$ and real eigenvalue tuple $\lambda : N \to \mathbb{R}$. -/
def IsFullEigenDecomp {N : Type*} [Fintype N] [DecidableEq N]
    (ρ V : Matrix N N ℂ) (lam : N → ℝ) : Prop :=
  V ∈ unitaryGroup N ℂ ∧ ρ = V * diagonal (fun j ↦ (lam j : ℂ)) * Vᴴ
/-- Definitional unfolding of `IsFullEigenDecomp`. -/
lemma isFullEigenDecomp_def {N : Type*} [Fintype N] [DecidableEq N]
    (ρ V : Matrix N N ℂ) (lam : N → ℝ) :
    IsFullEigenDecomp ρ V lam ↔
      V ∈ unitaryGroup N ℂ ∧ ρ = V * diagonal (fun j ↦ (lam j : ℂ)) * Vᴴ := by rfl
@[simp, grind =] lemma isFullEigenDecomp_iff {N : Type*} [Fintype N] [DecidableEq N]
    {ρ V : Matrix N N ℂ} {lam : N → ℝ} :
    IsFullEigenDecomp ρ V lam ↔
      V ∈ unitaryGroup N ℂ ∧ ρ = V * diagonal (fun j ↦ (lam j : ℂ)) * Vᴴ := by rfl

section FullEigenDecompProps

variable {N : Type*} [Fintype N] [DecidableEq N] {ρ V : Matrix N N ℂ} {lam : N → ℝ}

/-- Unitary-group membership projection $V \in U(N)$ from `IsFullEigenDecomp`. -/
lemma IsFullEigenDecomp.mem_unitaryGroup (h : IsFullEigenDecomp ρ V lam) :
    V ∈ unitaryGroup N ℂ := h.1
/-- Orthonormal-column projection `V.IsUnitaryCols` from `IsFullEigenDecomp`. -/
lemma IsFullEigenDecomp.isUnitaryCols (h : IsFullEigenDecomp ρ V lam) : V.IsUnitaryCols :=
  IsUnitaryCols.of_mem_unitaryGroup h.1
/-- Left unitary cancellation $V^{\mathrm{H}} V = I$ for `IsFullEigenDecomp`. -/
lemma IsFullEigenDecomp.conjTranspose_mul_self (h : IsFullEigenDecomp ρ V lam) : Vᴴ * V = 1 :=
  isUnitaryCols_iff.mp h.isUnitaryCols
/-- Right unitary cancellation $V V^{\mathrm{H}} = I$ for `IsFullEigenDecomp`. -/
lemma IsFullEigenDecomp.mul_conjTranspose_self (h : IsFullEigenDecomp ρ V lam) : V * Vᴴ = 1 := by
  simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp h.1
/-- Spectral factorization projection $\rho = V \mathrm{diag}(\lambda) V^{\mathrm{H}}$. -/
lemma IsFullEigenDecomp.eq_mul_diagonal_mul_conjTranspose (h : IsFullEigenDecomp ρ V lam) :
    ρ = V * diagonal (fun j ↦ (lam j : ℂ)) * Vᴴ := h.2

/-- Right eigenmode relation $\rho V = V \mathrm{diag}(\lambda)$. -/
theorem IsFullEigenDecomp.mul_eq_mul_diagonal (h : IsFullEigenDecomp ρ V lam) :
    ρ * V = V * diagonal (fun j ↦ (lam j : ℂ)) := by
  rw [h.2, Matrix.mul_assoc, h.conjTranspose_mul_self, Matrix.mul_one]
/-- Left eigenmode relation $V^{\mathrm{H}} \rho = \mathrm{diag}(\lambda) V^{\mathrm{H}}$. -/
theorem IsFullEigenDecomp.conjTranspose_mul_eq_diagonal_mul (h : IsFullEigenDecomp ρ V lam) :
    Vᴴ * ρ = diagonal (fun j ↦ (lam j : ℂ)) * Vᴴ := by
  calc
    Vᴴ * ρ = (Vᴴ * V) * diagonal (fun j ↦ (lam j : ℂ)) * Vᴴ := by
      rw [h.2]; simp only [Matrix.mul_assoc]
    _ = diagonal (fun j ↦ (lam j : ℂ)) * Vᴴ := by rw [h.conjTranspose_mul_self, Matrix.one_mul]
/-- Diagonalization identity $V^{\mathrm{H}} \rho V = \mathrm{diag}(\lambda)$. -/
theorem IsFullEigenDecomp.conjTranspose_mul_mul_eq_diagonal (h : IsFullEigenDecomp ρ V lam) :
    Vᴴ * ρ * V = diagonal (fun j ↦ (lam j : ℂ)) := by
  rw [h.conjTranspose_mul_eq_diagonal_mul, Matrix.mul_assoc, h.conjTranspose_mul_self,
    Matrix.mul_one]
/-- Any matrix admitting a full unitary eigendecomposition with real eigenvalues is Hermitian. -/
theorem IsFullEigenDecomp.isHermitian (h : IsFullEigenDecomp ρ V lam) : ρ.IsHermitian := by
  rw [h.2, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    diagonal_conjTranspose, show star (fun j : N ↦ (lam j : ℂ)) = fun j ↦ (lam j : ℂ) from
      funext fun j ↦ Complex.conj_ofReal (lam j), Matrix.mul_assoc]
/-- Characteristic polynomial factorization $\chi_\rho(X) = \prod_j (X - \lambda_j)$ for a full
unitary eigendecomposition. -/
theorem IsFullEigenDecomp.charpoly_eq (h : IsFullEigenDecomp ρ V lam) :
    ρ.charpoly = ∏ j : N, (Polynomial.X - Polynomial.C (lam j : ℂ)) := by
  rw [h.2, (isDensityMatrix_conj_of_mem_unitaryGroup h.1).1, Matrix.charpoly_diagonal]
/-- Spectrum identification $\mathrm{spectrum}_{\mathbb{C}}(\rho) = \mathrm{range}(\lambda)$ for a
full unitary eigendecomposition. -/
theorem IsFullEigenDecomp.spectrum_eq (h : IsFullEigenDecomp ρ V lam) :
    spectrum ℂ ρ = Set.range (fun j ↦ (lam j : ℂ)) := by
  ext z
  simp only [mem_spectrum_iff_isRoot_charpoly, h.charpoly_eq, Polynomial.IsRoot.def,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero, Set.mem_range]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩
/-- Matrix power formula $\rho^m = V \mathrm{diag}(\lambda^m) V^{\mathrm{H}}$ for all
$m \in \mathbb{N}$. -/
theorem IsFullEigenDecomp.pow_eq (h : IsFullEigenDecomp ρ V lam) :
    ∀ m : ℕ, ρ ^ m = V * diagonal (fun j ↦ (lam j : ℂ) ^ m) * Vᴴ
  | 0 => by simp [h.mul_conjTranspose_self]
  | m + 1 => by
    rw [pow_succ, h.pow_eq m]; conv_lhs => rw [h.2]
    calc
      (V * diagonal (fun j ↦ (lam j : ℂ) ^ m) * Vᴴ) *
          (V * diagonal (fun j ↦ (lam j : ℂ)) * Vᴴ)
        = V * (diagonal (fun j ↦ (lam j : ℂ) ^ m) *
            ((Vᴴ * V) * diagonal (fun j ↦ (lam j : ℂ)))) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * diagonal (fun j ↦ (lam j : ℂ) ^ (m + 1)) * Vᴴ := by
          rw [h.conjTranspose_mul_self, Matrix.one_mul, diagonal_mul_diagonal]; simp only [pow_succ]
/-- Power-trace formula $\mathrm{Tr}(\rho^m) = \sum_j \lambda_j^m$ for all $m \in \mathbb{N}$. -/
theorem IsFullEigenDecomp.trace_pow_eq (h : IsFullEigenDecomp ρ V lam) (m : ℕ) :
    (ρ ^ m).trace = ∑ j : N, (lam j : ℂ) ^ m := by
  rw [h.pow_eq m, Matrix.trace_mul_cycle, h.conjTranspose_mul_self, Matrix.one_mul, trace_diagonal]
/-- Trace formula $\mathrm{Tr}(\rho) = \sum_j \lambda_j$ for `IsFullEigenDecomp`. -/
theorem IsFullEigenDecomp.trace_eq (h : IsFullEigenDecomp ρ V lam) :
    ρ.trace = ∑ j : N, (lam j : ℂ) := by simpa using h.trace_pow_eq 1
end FullEigenDecompProps

/-- Canonical full unitary eigendecomposition of a Hermitian matrix $\rho \in M_N(\mathbb{C})$ from
`hρ.eigenvectorUnitary` and `hρ.eigenvalues`. -/
theorem isFullEigenDecomp_of_isHermitian {N : Type*} [Fintype N] [DecidableEq N]
    {ρ : Matrix N N ℂ} (hρ : ρ.IsHermitian) :
    IsFullEigenDecomp ρ hρ.eigenvectorUnitary.1 hρ.eigenvalues :=
  ⟨hρ.eigenvectorUnitary.2, by
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hρ.spectral_theorem⟩

/-- Every Hermitian matrix $\rho \in M_N(\mathbb{C})$ admits a full unitary eigendecomposition. -/
theorem exists_isFullEigenDecomp_of_isHermitian {N : Type*} [Fintype N] [DecidableEq N]
    {ρ : Matrix N N ℂ} (hρ : ρ.IsHermitian) :
    ∃ (V : Matrix N N ℂ) (lam : N → ℝ), IsFullEigenDecomp ρ V lam :=
  ⟨hρ.eigenvectorUnitary.1, hρ.eigenvalues, isFullEigenDecomp_of_isHermitian hρ⟩

/-- Zero-padded eigenvalue vector $(\lambda_1, \dots, \lambda_r, 0, \dots, 0) \in \mathbb{R}^N$
extending `lam₁ : Fin r → ℝ` across `Fin N` via the canonical block equivalence for `r ≤ N`. -/
def zeroPadSpectrum {r N : ℕ} (hr : r ≤ N) (lam₁ : Fin r → ℝ) : Fin N → ℝ :=
  Sum.elim lam₁ 0 ∘ (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))).symm
/-- Definitional formula for `zeroPadSpectrum`. -/
lemma zeroPadSpectrum_def {r N : ℕ} (hr : r ≤ N) (lam₁ : Fin r → ℝ) :
    zeroPadSpectrum hr lam₁ =
      Sum.elim lam₁ 0 ∘ (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))).symm := by rfl

@[simp, grind =] lemma zeroPadSpectrum_apply {r N : ℕ} (hr : r ≤ N) (lam₁ : Fin r → ℝ) (j : Fin N) :
    zeroPadSpectrum hr lam₁ j = if h : j.1 < r then lam₁ ⟨j.1, h⟩ else 0 := by
  let e : Fin r ⊕ Fin (N - r) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  change Sum.elim lam₁ 0 (e.symm j) = _
  by_cases hj : j.1 < r
  · have he : e.symm j = Sum.inl ⟨j.1, hj⟩ := e.symm_apply_eq.mpr (by ext; simp [e])
    rw [he]; simp [hj]
  · have he : e.symm j = Sum.inr ⟨j.1 - r, by omega⟩ :=
      e.symm_apply_eq.mpr (by ext; simp [e]; omega)
    rw [he]; simp [hj]

/-- Active-index evaluation of `zeroPadSpectrum` for `j.1 < r`. -/
lemma zeroPadSpectrum_apply_of_lt {r N : ℕ} (hr : r ≤ N) (lam₁ : Fin r → ℝ)
    {j : Fin N} (hj : j.1 < r) :
    zeroPadSpectrum hr lam₁ j = lam₁ ⟨j.1, hj⟩ := by simp [hj]
/-- Kernel-index evaluation of `zeroPadSpectrum` for `r ≤ j.1`. -/
lemma zeroPadSpectrum_apply_of_le {r N : ℕ} (hr : r ≤ N) (lam₁ : Fin r → ℝ)
    {j : Fin N} (hj : r ≤ j.1) :
    zeroPadSpectrum hr lam₁ j = 0 := by simp [Nat.not_lt.mpr hj]

private lemma sum_fin_split_complex {r N : ℕ} (hr : r ≤ N) (f : Fin N → ℂ) :
    (∑ k : Fin N, f k) =
      (∑ i : Fin r, f ⟨i.1, by omega⟩) + (∑ j : Fin (N - r), f ⟨r + j.1, by omega⟩) := by
  let e : Fin r ⊕ Fin (N - r) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]; congr 1

/-- Completing a partial low-rank eigendecomposition `IsLowRankEigenDecomp ρ V₁ lam₁` (`r ≤ N`) with
any orthonormal complement `V₂` (`V₂.IsUnitaryCols`, `V₁ᴴ * V₂ = 0`) yields a full unitary
eigendecomposition of `ρ` with `concatOrthonormalCols hr V₁ V₂` and `zeroPadSpectrum hr lam₁`. -/
theorem IsLowRankEigenDecomp.isFullEigenDecomp_concatOrthonormalCols {r N : ℕ}
    (hr : r ≤ N) {ρ : Matrix (Fin N) (Fin N) ℂ} {V₁ : Matrix (Fin N) (Fin r) ℂ}
    {lam₁ : Fin r → ℝ} (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁)
    {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ} (hV₂ : V₂.IsUnitaryCols) (horth : V₁ᴴ * V₂ = 0) :
    IsFullEigenDecomp ρ (concatOrthonormalCols hr V₁ V₂) (zeroPadSpectrum hr lam₁) := by
  refine ⟨concatOrthonormalCols_mem_unitaryGroup hr h₁.isUnitaryCols hV₂ horth, ?_⟩
  rw [h₁.eq_mul_diagonal_mul_conjTranspose]
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin_split_complex hr]
  simp only [Matrix.mul_diagonal, conjTranspose_apply]
  have hzero : ∑ j : Fin (N - r),
      concatOrthonormalCols hr V₁ V₂ a ⟨r + j.1, by omega⟩ *
        (zeroPadSpectrum hr lam₁ ⟨r + j.1, by omega⟩ : ℂ) *
        star (concatOrthonormalCols hr V₁ V₂ b ⟨r + j.1, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [zeroPadSpectrum_apply_of_le hr lam₁ (by omega : r ≤ r + j.1)]; simp
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]

end FullEigenDecomp

/-! ### 2. Eigenmode Sylvester Operators and Denominator Matrix Algebra -/

section EigenmodeOperators

private lemma star_I_mul_ofReal_local (kappa : ℝ) :
    star (Complex.I * (kappa : ℂ)) = -(Complex.I * (kappa : ℂ)) := by simp [mul_comm]

private lemma star_I_div_ofReal_local (hbar : ℝ) :
    star (Complex.I / (hbar : ℂ)) = -(Complex.I / (hbar : ℂ)) := by
  rw [star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_div]

/-- Diagonal entry vector $s_j = -\mathrm{i}\kappa\lambda_j$ of the eigenmode Sylvester matrix
$S = -\mathrm{i}\kappa\Lambda$. -/
noncomputable def qLLGSylvesterDiag {N : Type*} (kappa : ℝ) (lam : N → ℝ) : N → ℂ :=
  fun j ↦ -(Complex.I * (kappa : ℂ)) * (lam j : ℂ)
/-- Definitional formula for `qLLGSylvesterDiag`. -/
lemma qLLGSylvesterDiag_def {N : Type*} (kappa : ℝ) (lam : N → ℝ) :
    qLLGSylvesterDiag kappa lam = fun j ↦ -(Complex.I * (kappa : ℂ)) * (lam j : ℂ) := by rfl
@[simp, grind =] lemma qLLGSylvesterDiag_apply {N : Type*} (kappa : ℝ) (lam : N → ℝ) (j : N) :
    qLLGSylvesterDiag kappa lam j = -(Complex.I * (kappa : ℂ)) * (lam j : ℂ) := by rfl
/-- Every entry of `qLLGSylvesterDiag` is purely imaginary (zero real part). -/
theorem re_qLLGSylvesterDiag {N : Type*} (kappa : ℝ) (lam : N → ℝ) (j : N) :
    (qLLGSylvesterDiag kappa lam j).re = 0 := by simp [qLLGSylvesterDiag_apply]
/-- Complex conjugation negates `qLLGSylvesterDiag`. -/
theorem star_qLLGSylvesterDiag {N : Type*} (kappa : ℝ) (lam : N → ℝ) (j : N) :
    star (qLLGSylvesterDiag kappa lam j) = -qLLGSylvesterDiag kappa lam j := by
  rw [qLLGSylvesterDiag_apply, star_mul', star_neg, star_I_mul_ofReal_local, neg_neg,
    Complex.star_def, Complex.conj_ofReal]; ring

section SylvesterS
variable {N : Type*} [DecidableEq N]

/-- Diagonal damping matrix $S = -\mathrm{i}\kappa\Lambda = \mathrm{diag}(-\mathrm{i}\kappa\lambda)$
in the transformed q-LLG Sylvester equation $(I + S) X - X S = D$. -/
noncomputable def qLLGSylvesterS (kappa : ℝ) (lam : N → ℝ) : Matrix N N ℂ :=
  diagonal (fun j ↦ -(Complex.I * (kappa : ℂ)) * (lam j : ℂ))
/-- Definitional formula for `qLLGSylvesterS`. -/
lemma qLLGSylvesterS_def (kappa : ℝ) (lam : N → ℝ) :
    qLLGSylvesterS kappa lam =
      diagonal (fun j ↦ -(Complex.I * (kappa : ℂ)) * (lam j : ℂ)) := by rfl
/-- Representation of `qLLGSylvesterS` as `diagonal (qLLGSylvesterDiag kappa lam)`. -/
lemma qLLGSylvesterS_eq_diagonal (kappa : ℝ) (lam : N → ℝ) :
    qLLGSylvesterS kappa lam = diagonal (qLLGSylvesterDiag kappa lam) := by rfl
@[simp, grind =] lemma qLLGSylvesterS_apply (kappa : ℝ) (lam : N → ℝ) (i j : N) :
    qLLGSylvesterS kappa lam i j =
      if i = j then -(Complex.I * (kappa : ℂ)) * (lam i : ℂ) else 0 := by
  simp [qLLGSylvesterS_def, Matrix.diagonal_apply]
/-- Diagonal evaluation `(qLLGSylvesterS kappa lam) j j = qLLGSylvesterDiag kappa lam j`. -/
lemma qLLGSylvesterS_apply_self (kappa : ℝ) (lam : N → ℝ) (j : N) :
    qLLGSylvesterS kappa lam j j = qLLGSylvesterDiag kappa lam j := by simp
/-- `qLLGSylvesterS` is skew-Hermitian: $S^{\mathrm{H}} = -S$. -/
@[simp] theorem conjTranspose_qLLGSylvesterS (kappa : ℝ) (lam : N → ℝ) :
    (qLLGSylvesterS kappa lam)ᴴ = -qLLGSylvesterS kappa lam := by
  rw [qLLGSylvesterS_eq_diagonal, diagonal_conjTranspose, diagonal_neg]
  exact congr_arg diagonal (funext fun j ↦ star_qLLGSylvesterDiag kappa lam j)
/-- `qLLGSylvesterS` is symmetric under transposition: $S^{\mathsf{T}} = S$. -/
@[simp] theorem transpose_qLLGSylvesterS (kappa : ℝ) (lam : N → ℝ) :
    (qLLGSylvesterS kappa lam)ᵀ = qLLGSylvesterS kappa lam := by
  rw [qLLGSylvesterS_def, diagonal_transpose]
end SylvesterS

/-- Transformed eigenmode commutator matrix
$D = \frac{\mathrm{i}}{\hslash} V^{\mathrm{H}} [\rho, H] V$ on the right-hand side of
$(I + S) X - X S = D$. -/
noncomputable def qLLGSylvesterD {N : Type*} [Fintype N]
    (hbar : ℝ) (H ρ V : Matrix N N ℂ) : Matrix N N ℂ :=
  (Complex.I / (hbar : ℂ)) • (Vᴴ * ⁅ρ, H⁆ * V)
/-- Definitional formula for `qLLGSylvesterD`. -/
lemma qLLGSylvesterD_def {N : Type*} [Fintype N] (hbar : ℝ) (H ρ V : Matrix N N ℂ) :
    qLLGSylvesterD hbar H ρ V = (Complex.I / (hbar : ℂ)) • (Vᴴ * ⁅ρ, H⁆ * V) := by rfl
@[simp, grind =] lemma qLLGSylvesterD_apply {N : Type*} [Fintype N]
    (hbar : ℝ) (H ρ V : Matrix N N ℂ) (j ℓ : N) :
    qLLGSylvesterD hbar H ρ V j ℓ = (Complex.I / (hbar : ℂ)) * (Vᴴ * ⁅ρ, H⁆ * V) j ℓ := by rfl
/-- When $H$ and $\rho$ are Hermitian, `qLLGSylvesterD hbar H ρ V` is Hermitian for every $V$. -/
theorem isHermitian_qLLGSylvesterD {N : Type*} [Fintype N]
    (hbar : ℝ) (V : Matrix N N ℂ) {H ρ : Matrix N N ℂ}
    (hH : H.IsHermitian) (hρ : ρ.IsHermitian) :
    (qLLGSylvesterD hbar H ρ V).IsHermitian := by
  rw [IsHermitian, qLLGSylvesterD_def, conjTranspose_smul, star_I_div_ofReal_local,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_lie,
    hρ.eq, hH.eq, Matrix.neg_mul, Matrix.mul_neg, neg_smul, smul_neg, neg_neg, Matrix.mul_assoc]

section SylvesterDFullDecomp
variable {N : Type*} [Fintype N] [DecidableEq N] {ρ V : Matrix N N ℂ} {lam : N → ℝ}

/-- Under `IsFullEigenDecomp ρ V lam`, conjugating `⁅ρ, M⁆` by `Vᴴ` and `V` yields the diagonal
commutator `diag(lam) * (Vᴴ * M * V) - (Vᴴ * M * V) * diag(lam)`. -/
theorem IsFullEigenDecomp.conjTranspose_mul_lie_mul (h : IsFullEigenDecomp ρ V lam)
    (M : Matrix N N ℂ) :
    Vᴴ * ⁅ρ, M⁆ * V =
      diagonal (fun j ↦ (lam j : ℂ)) * (Vᴴ * M * V) -
        (Vᴴ * M * V) * diagonal (fun j ↦ (lam j : ℂ)) := by
  rw [Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul]
  calc
    Vᴴ * (ρ * M) * V - Vᴴ * (M * ρ) * V
      = (Vᴴ * ρ) * M * V - Vᴴ * M * (ρ * V) := by simp only [Matrix.mul_assoc]
    _ = diagonal (fun j ↦ (lam j : ℂ)) * (Vᴴ * M * V) -
          (Vᴴ * M * V) * diagonal (fun j ↦ (lam j : ℂ)) := by
        rw [h.conjTranspose_mul_eq_diagonal_mul, h.mul_eq_mul_diagonal]
        simp only [Matrix.mul_assoc]
/-- Under `IsFullEigenDecomp ρ V lam`, entry `(j, ℓ)` of `qLLGSylvesterD hbar H ρ V` equals
$\frac{\mathrm{i}}{\hslash}(\lambda_j - \lambda_\ell)(V^{\mathrm{H}} H V)_{j \ell}$. -/
theorem IsFullEigenDecomp.qLLGSylvesterD_apply (h : IsFullEigenDecomp ρ V lam)
    (hbar : ℝ) (H : Matrix N N ℂ) (j ℓ : N) :
    qLLGSylvesterD hbar H ρ V j ℓ =
      (Complex.I / (hbar : ℂ)) * ((lam j : ℂ) - (lam ℓ : ℂ)) * (Vᴴ * H * V) j ℓ := by
  rw [Papers.arxiv_2508_21200.qLLGSylvesterD_apply, h.conjTranspose_mul_lie_mul H,
    Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
/-- Under `IsFullEigenDecomp ρ V lam`, all diagonal entries of `qLLGSylvesterD` vanish. -/
theorem IsFullEigenDecomp.qLLGSylvesterD_apply_self (h : IsFullEigenDecomp ρ V lam)
    (hbar : ℝ) (H : Matrix N N ℂ) (j : N) : qLLGSylvesterD hbar H ρ V j j = 0 := by
  rw [h.qLLGSylvesterD_apply]; simp
/-- Under `IsFullEigenDecomp ρ V lam` and Hermitian $H$, `qLLGSylvesterD` is Hermitian. -/
theorem IsFullEigenDecomp.isHermitian_qLLGSylvesterD (h : IsFullEigenDecomp ρ V lam)
    (hbar : ℝ) {H : Matrix N N ℂ} (hH : H.IsHermitian) :
    (qLLGSylvesterD hbar H ρ V).IsHermitian :=
  Papers.arxiv_2508_21200.isHermitian_qLLGSylvesterD hbar V hH h.isHermitian
end SylvesterDFullDecomp

/-- Rank-one column-replicated matrix $L = -\mathrm{i}\kappa [\lambda\;\lambda\;\dots\;\lambda] \in
M_N(\mathbb{C})$ with $(j, \ell)$-entry $-\mathrm{i}\kappa\lambda_j$. -/
noncomputable def qLLGSylvesterL {N : Type*} (kappa : ℝ) (lam : N → ℝ) : Matrix N N ℂ :=
  of fun j _ ↦ -(Complex.I * (kappa : ℂ)) * (lam j : ℂ)
/-- Definitional formula for `qLLGSylvesterL`. -/
lemma qLLGSylvesterL_def {N : Type*} (kappa : ℝ) (lam : N → ℝ) :
    qLLGSylvesterL kappa lam = of fun j _ ↦ -(Complex.I * (kappa : ℂ)) * (lam j : ℂ) := by rfl
@[simp, grind =] lemma qLLGSylvesterL_apply {N : Type*} (kappa : ℝ) (lam : N → ℝ) (j ℓ : N) :
    qLLGSylvesterL kappa lam j ℓ = -(Complex.I * (kappa : ℂ)) * (lam j : ℂ) := by rfl
/-- Conjugate-transpose skew-symmetry $(L)^{\mathrm{H}} = -L^{\mathsf{T}}$ of `qLLGSylvesterL`. -/
theorem conjTranspose_qLLGSylvesterL {N : Type*} (kappa : ℝ) (lam : N → ℝ) :
    (qLLGSylvesterL kappa lam)ᴴ = -(qLLGSylvesterL kappa lam)ᵀ := by
  ext j ℓ
  rw [conjTranspose_apply, Matrix.neg_apply, Matrix.transpose_apply, qLLGSylvesterL_apply,
    ← qLLGSylvesterDiag_apply, star_qLLGSylvesterDiag, qLLGSylvesterDiag_apply]
/-- For zero-padded spectra `zeroPadSpectrum hr lam₁`, the bottom `N - r` rows (`r ≤ j.1`) of
`qLLGSylvesterL` vanish identically. -/
theorem qLLGSylvesterL_zeroPadSpectrum_of_le {r N : ℕ} (hr : r ≤ N)
    (kappa : ℝ) (lam₁ : Fin r → ℝ) {j : Fin N} (hj : r ≤ j.1) (ℓ : Fin N) :
    qLLGSylvesterL kappa (zeroPadSpectrum hr lam₁) j ℓ = 0 := by
  rw [qLLGSylvesterL_apply, zeroPadSpectrum_apply_of_le hr lam₁ hj]; simp

/-- All-ones matrix $E \in M_N(\mathbb{C})$ with $E_{j \ell} = 1$ for all $j, \ell$. -/
def qLLGAllOnes (N : Type*) : Matrix N N ℂ := of fun _ _ ↦ 1
/-- Definitional formula for `qLLGAllOnes`. -/
lemma qLLGAllOnes_def (N : Type*) : qLLGAllOnes N = of fun _ _ ↦ 1 := by rfl
@[simp, grind =] lemma qLLGAllOnes_apply {N : Type*} (j ℓ : N) : qLLGAllOnes N j ℓ = 1 := by rfl
@[simp] lemma conjTranspose_qLLGAllOnes (N : Type*) : (qLLGAllOnes N)ᴴ = qLLGAllOnes N := by
  ext j ℓ; simp
@[simp] lemma transpose_qLLGAllOnes (N : Type*) : (qLLGAllOnes N)ᵀ = qLLGAllOnes N := by
  ext j ℓ; simp
/-- The all-ones matrix $E \in M_N(\mathbb{C})$ is Hermitian. -/
theorem isHermitian_qLLGAllOnes (N : Type*) : (qLLGAllOnes N).IsHermitian :=
  conjTranspose_qLLGAllOnes N

section DenomAlgebra
variable {N : Type*}

/-- Eigenmode Sylvester denominator matrix $\Delta_{j \ell} = 1 - \mathrm{i}\kappa(\lambda_j -
\lambda_\ell)$ governing componentwise division $X = \mathrm{cwd}(D, E + L - L^{\mathsf{T}})$. -/
noncomputable def qLLGSylvesterDenom (kappa : ℝ) (lam : N → ℝ) : Matrix N N ℂ :=
  of fun j ℓ ↦ 1 - Complex.I * (kappa : ℂ) * ((lam j : ℂ) - (lam ℓ : ℂ))
/-- Definitional formula for `qLLGSylvesterDenom`. -/
lemma qLLGSylvesterDenom_def (kappa : ℝ) (lam : N → ℝ) :
    qLLGSylvesterDenom kappa lam =
      of fun j ℓ ↦ 1 - Complex.I * (kappa : ℂ) * ((lam j : ℂ) - (lam ℓ : ℂ)) := by rfl
@[simp, grind =] lemma qLLGSylvesterDenom_apply (kappa : ℝ) (lam : N → ℝ) (j ℓ : N) :
    qLLGSylvesterDenom kappa lam j ℓ =
      1 - Complex.I * (kappa : ℂ) * ((lam j : ℂ) - (lam ℓ : ℂ)) := by rfl
/-- Expression of `qLLGSylvesterDenom kappa lam j ℓ` via `qLLGSylvesterDiag`. -/
theorem qLLGSylvesterDenom_apply_eq_diag (kappa : ℝ) (lam : N → ℝ) (j ℓ : N) :
    qLLGSylvesterDenom kappa lam j ℓ =
      1 + qLLGSylvesterDiag kappa lam j - qLLGSylvesterDiag kappa lam ℓ := by
  simp only [qLLGSylvesterDenom_apply, qLLGSylvesterDiag_apply]; ring
/-- Every diagonal entry of `qLLGSylvesterDenom` equals `1`. -/
theorem qLLGSylvesterDenom_apply_self (kappa : ℝ) (lam : N → ℝ) (j : N) :
    qLLGSylvesterDenom kappa lam j j = 1 := by simp
/-- Matrix decomposition $E + L - L^{\mathsf{T}}$ of `qLLGSylvesterDenom`. -/
theorem qLLGSylvesterDenom_eq_add_sub_transpose (kappa : ℝ) (lam : N → ℝ) :
    qLLGSylvesterDenom kappa lam =
      qLLGAllOnes N + qLLGSylvesterL kappa lam - (qLLGSylvesterL kappa lam)ᵀ := by
  ext j ℓ
  rw [qLLGSylvesterDenom_apply, Matrix.sub_apply, Matrix.add_apply, qLLGAllOnes_apply,
    qLLGSylvesterL_apply, Matrix.transpose_apply, qLLGSylvesterL_apply]; ring
/-- Hermitian decomposition $E + L + L^{\mathrm{H}}$ of `qLLGSylvesterDenom`. -/
theorem qLLGSylvesterDenom_eq_add_add_conjTranspose (kappa : ℝ) (lam : N → ℝ) :
    qLLGSylvesterDenom kappa lam =
      qLLGAllOnes N + qLLGSylvesterL kappa lam + (qLLGSylvesterL kappa lam)ᴴ := by
  rw [qLLGSylvesterDenom_eq_add_sub_transpose, conjTranspose_qLLGSylvesterL, sub_eq_add_neg]
/-- `qLLGSylvesterDenom kappa lam` is unconditionally Hermitian for all $\kappa$ and
$\lambda$. -/
theorem isHermitian_qLLGSylvesterDenom (kappa : ℝ) (lam : N → ℝ) :
    (qLLGSylvesterDenom kappa lam).IsHermitian := by
  rw [qLLGSylvesterDenom_eq_add_add_conjTranspose, IsHermitian, conjTranspose_add,
    conjTranspose_add, conjTranspose_conjTranspose, conjTranspose_qLLGAllOnes]; abel
/-- Every entry of `qLLGSylvesterDenom` has real part identically equal to `1`. -/
theorem re_qLLGSylvesterDenom_apply (kappa : ℝ) (lam : N → ℝ) (j ℓ : N) :
    (qLLGSylvesterDenom kappa lam j ℓ).re = 1 := by rw [qLLGSylvesterDenom_apply_eq_diag]; simp
/-- Imaginary part formula $-\kappa (\lambda_j - \lambda_\ell)$ for `qLLGSylvesterDenom`. -/
theorem im_qLLGSylvesterDenom_apply (kappa : ℝ) (lam : N → ℝ) (j ℓ : N) :
    (qLLGSylvesterDenom kappa lam j ℓ).im = -kappa * (lam j - lam ℓ) := by
  simp only [qLLGSylvesterDenom_apply]
  rw [show 1 - Complex.I * (kappa : ℂ) * ((lam j : ℂ) - (lam ℓ : ℂ)) =
      1 - Complex.I * ((kappa * (lam j - lam ℓ) : ℝ) : ℂ) by push_cast; ring]
  simp [neg_mul]
/-- Unconditional nonvanishing of every entry of `qLLGSylvesterDenom` for all
$\kappa \in \mathbb{R}$, $\lambda : N \to \mathbb{R}$, and $j, \ell : N$, safeguarding `cwd`. -/
theorem qLLGSylvesterDenom_apply_ne_zero (kappa : ℝ) (lam : N → ℝ) (j ℓ : N) :
    qLLGSylvesterDenom kappa lam j ℓ ≠ 0 := by
  intro h; have hre := congr_arg Complex.re h
  rw [re_qLLGSylvesterDenom_apply, Complex.zero_re] at hre; exact one_ne_zero hre
/-- Every entry of `qLLGSylvesterDenom` has complex modulus at least `1`. -/
theorem one_le_norm_qLLGSylvesterDenom_apply (kappa : ℝ) (lam : N → ℝ) (j ℓ : N) :
    1 ≤ ‖qLLGSylvesterDenom kappa lam j ℓ‖ := by
  calc
    (1 : ℝ) = |(qLLGSylvesterDenom kappa lam j ℓ).re| := by simp
    _ ≤ ‖qLLGSylvesterDenom kappa lam j ℓ‖ := Complex.abs_re_le_norm _
end DenomAlgebra

/-- Top-right block simplification $E_{12} + L_{12}$ of `qLLGSylvesterDenom` for zero-padded
spectra (`j.1 < r`, `r ≤ ℓ.1`). -/
theorem qLLGSylvesterDenom_zeroPadSpectrum_of_lt_of_le {r N : ℕ} (hr : r ≤ N)
    (kappa : ℝ) (lam₁ : Fin r → ℝ) {j ℓ : Fin N} (hj : j.1 < r) (hℓ : r ≤ ℓ.1) :
    qLLGSylvesterDenom kappa (zeroPadSpectrum hr lam₁) j ℓ =
      1 + qLLGSylvesterL kappa (zeroPadSpectrum hr lam₁) j ℓ := by
  rw [qLLGSylvesterDenom_apply, qLLGSylvesterL_apply, zeroPadSpectrum_apply_of_lt hr lam₁ hj,
    zeroPadSpectrum_apply_of_le hr lam₁ hℓ]
  simp only [Complex.ofReal_zero, sub_zero]; ring
/-- Bottom-right block simplification $E_{22} = 1$ of `qLLGSylvesterDenom` for zero-padded spectra
(`r ≤ j.1`, `r ≤ ℓ.1`). -/
theorem qLLGSylvesterDenom_zeroPadSpectrum_of_le_of_le {r N : ℕ} (hr : r ≤ N)
    (kappa : ℝ) (lam₁ : Fin r → ℝ) {j ℓ : Fin N} (hj : r ≤ j.1) (hℓ : r ≤ ℓ.1) :
    qLLGSylvesterDenom kappa (zeroPadSpectrum hr lam₁) j ℓ = 1 := by
  rw [qLLGSylvesterDenom_apply, zeroPadSpectrum_apply_of_le hr lam₁ hj,
    zeroPadSpectrum_apply_of_le hr lam₁ hℓ]; simp
end EigenmodeOperators

/-! ### 3. Spectral Disjointness, Coprimality, and Unique Closed-Form Solution -/

section SpectralAndClosedForm

private lemma spectrum_diagonal_complex {N : Type*} [Fintype N] [DecidableEq N] (d : N → ℂ) :
    spectrum ℂ (diagonal d) = Set.range d := by
  ext z
  simp only [mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_diagonal, Polynomial.IsRoot.def,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero, Set.mem_range]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩

private lemma isCoprime_X_sub_C_of_ne {a b : ℂ} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
  calc
    Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
        -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b)
      = Polynomial.C (b - a)⁻¹ * (Polynomial.C b - Polynomial.C a) := by ring
    _ = Polynomial.C ((b - a)⁻¹ * (b - a)) := by rw [← map_sub, ← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]

private lemma isCoprime_charpoly_diagonal_of_forall_ne {N : Type*} [Fintype N] [DecidableEq N]
    {f g : N → ℂ} (hne : ∀ i j : N, f i ≠ g j) :
    IsCoprime (diagonal f).charpoly (diagonal g).charpoly := by
  rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal]
  exact IsCoprime.prod_left fun i _ ↦ IsCoprime.prod_right fun j _ ↦
    isCoprime_X_sub_C_of_ne (hne i j)

/-- A Hermitian matrix $\rho \in M_N(\mathbb{C})$ never has $-\mathrm{i} / (2\kappa)$ in its
complex spectrum when $\kappa \ne 0$. -/
theorem neg_I_div_two_mul_notMem_spectrum_of_isHermitian {N : Type*} [Fintype N] [DecidableEq N]
    {ρ : Matrix N N ℂ} (hρ : ρ.IsHermitian) {kappa : ℝ} (hkappa : kappa ≠ 0) :
    -(Complex.I / (2 * (kappa : ℂ))) ∉ spectrum ℂ ρ := by
  rw [(isFullEigenDecomp_of_isHermitian hρ).spectrum_eq]
  rintro ⟨j, hj⟩
  have him := congr_arg Complex.im hj
  have hrhs : (-(Complex.I / (2 * (kappa : ℂ)))).im = -(2 * kappa)⁻¹ := by
    rw [show -(Complex.I / (2 * (kappa : ℂ))) = Complex.I * ((-(2 * kappa)⁻¹ : ℝ) : ℂ) by
      push_cast; ring]
    simp
  rw [Complex.ofReal_im, hrhs] at him
  have hinv : (2 * kappa)⁻¹ = 0 := by linarith
  exact mul_ne_zero two_ne_zero hkappa (inv_eq_zero.mp hinv)

section DecidableSpectrum
variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Spectrum of `qLLGSylvesterS kappa lam` equals `Set.range (qLLGSylvesterDiag kappa lam)`. -/
theorem spectrum_qLLGSylvesterS (kappa : ℝ) (lam : N → ℝ) :
    spectrum ℂ (qLLGSylvesterS kappa lam) = Set.range (qLLGSylvesterDiag kappa lam) := by
  rw [qLLGSylvesterS_eq_diagonal, spectrum_diagonal_complex]
/-- Spectrum of `-qLLGSylvesterS kappa lam` equals `Set.range (-qLLGSylvesterDiag kappa lam)`. -/
theorem spectrum_neg_qLLGSylvesterS (kappa : ℝ) (lam : N → ℝ) :
    spectrum ℂ (-qLLGSylvesterS kappa lam) =
      Set.range (fun j ↦ -qLLGSylvesterDiag kappa lam j) := by
  rw [qLLGSylvesterS_eq_diagonal, diagonal_neg, spectrum_diagonal_complex]
/-- Spectrum of `1 + qLLGSylvesterS kappa lam` equals
`Set.range (fun j ↦ 1 + qLLGSylvesterDiag kappa lam j)`. -/
theorem spectrum_one_add_qLLGSylvesterS (kappa : ℝ) (lam : N → ℝ) :
    spectrum ℂ (1 + qLLGSylvesterS kappa lam) =
      Set.range (fun j ↦ 1 + qLLGSylvesterDiag kappa lam j) := by
  rw [qLLGSylvesterS_eq_diagonal, ← diagonal_one, diagonal_add, spectrum_diagonal_complex]

/-- Unconditional spectral disjointness of $I + S$ and $S$ for all $\kappa \in \mathbb{R}$ and
$\lambda : N \to \mathbb{R}$. -/
theorem disjoint_spectrum_one_add_qLLGSylvesterS (kappa : ℝ) (lam : N → ℝ) :
    Disjoint (spectrum ℂ (1 + qLLGSylvesterS kappa lam))
      (spectrum ℂ (qLLGSylvesterS kappa lam)) := by
  rw [Set.disjoint_left, spectrum_one_add_qLLGSylvesterS, spectrum_qLLGSylvesterS]
  rintro z ⟨i, rfl⟩ ⟨j, hj⟩; have hre := congr_arg Complex.re hj; simp at hre
/-- Unconditional spectral disjointness of $I + S$ and $-S$ for all $\kappa \in \mathbb{R}$ and
$\lambda : N \to \mathbb{R}$. -/
theorem disjoint_spectrum_one_add_qLLGSylvesterS_neg (kappa : ℝ) (lam : N → ℝ) :
    Disjoint (spectrum ℂ (1 + qLLGSylvesterS kappa lam))
      (spectrum ℂ (-qLLGSylvesterS kappa lam)) := by
  rw [Set.disjoint_left, spectrum_one_add_qLLGSylvesterS, spectrum_neg_qLLGSylvesterS]
  rintro z ⟨i, rfl⟩ ⟨j, hj⟩; have hre := congr_arg Complex.re hj; simp at hre

/-- Characteristic-polynomial coprimality of $I + S$ and $S$ in `Polynomial ℂ` for all $\kappa \in
\mathbb{R}$ and $\lambda : N \to \mathbb{R}$. -/
theorem isCoprime_charpoly_one_add_qLLGSylvesterS (kappa : ℝ) (lam : N → ℝ) :
    IsCoprime (1 + qLLGSylvesterS kappa lam).charpoly (qLLGSylvesterS kappa lam).charpoly := by
  rw [qLLGSylvesterS_eq_diagonal, ← diagonal_one, diagonal_add]
  refine isCoprime_charpoly_diagonal_of_forall_ne fun i j h ↦ ?_
  have hre := congr_arg Complex.re h; simp at hre
/-- Characteristic-polynomial coprimality of $I + S$ and $-S$ in `Polynomial ℂ` for all $\kappa \in
\mathbb{R}$ and $\lambda : N \to \mathbb{R}$. -/
theorem isCoprime_charpoly_one_add_qLLGSylvesterS_neg (kappa : ℝ) (lam : N → ℝ) :
    IsCoprime (1 + qLLGSylvesterS kappa lam).charpoly (-qLLGSylvesterS kappa lam).charpoly := by
  rw [qLLGSylvesterS_eq_diagonal, ← diagonal_one, diagonal_add, diagonal_neg]
  refine isCoprime_charpoly_diagonal_of_forall_ne fun i j h ↦ ?_
  have hre := congr_arg Complex.re h; simp at hre

/-- Bijectivity of `Matrix.sylvesterMap (1 + qLLGSylvesterS kappa lam) (qLLGSylvesterS kappa lam)`
via the Sylvester–Rosenblum theorem. -/
theorem bijective_sylvesterMap_one_add_qLLGSylvesterS (kappa : ℝ) (lam : N → ℝ) :
    Function.Bijective
      (sylvesterMap (1 + qLLGSylvesterS kappa lam) (qLLGSylvesterS kappa lam)) :=
  bijective_sylvesterMap_of_isCoprime_charpoly _ _
    (isCoprime_charpoly_one_add_qLLGSylvesterS kappa lam)
/-- Unique solvability of $(I + S) X - X S = C$ for every $C \in M_N(\mathbb{C})$ via the
Sylvester–Rosenblum theorem. -/
theorem existsUnique_sylvester_one_add_qLLGSylvesterS
    (kappa : ℝ) (lam : N → ℝ) (C : Matrix N N ℂ) :
    ∃! X : Matrix N N ℂ,
      (1 + qLLGSylvesterS kappa lam) * X - X * qLLGSylvesterS kappa lam = C :=
  existsUnique_sylvester_of_isCoprime_charpoly _ _
    (isCoprime_charpoly_one_add_qLLGSylvesterS kappa lam) C

end DecidableSpectrum

section SylvesterSolProps
variable {N : Type*} [Fintype N]

/-- Closed-form eigenmode Sylvester solution $X = \mathrm{cwd}(D, \Delta)$ of
$(I + S) X - X S = D$. -/
noncomputable def qLLGSylvesterSol (hbar kappa : ℝ) (H ρ V : Matrix N N ℂ) (lam : N → ℝ) :
    Matrix N N ℂ := cwd (qLLGSylvesterD hbar H ρ V) (qLLGSylvesterDenom kappa lam)
/-- Definitional formula for `qLLGSylvesterSol`. -/
lemma qLLGSylvesterSol_def (hbar kappa : ℝ) (H ρ V : Matrix N N ℂ) (lam : N → ℝ) :
    qLLGSylvesterSol hbar kappa H ρ V lam =
      cwd (qLLGSylvesterD hbar H ρ V) (qLLGSylvesterDenom kappa lam) := by rfl
@[simp, grind =] lemma qLLGSylvesterSol_apply
    (hbar kappa : ℝ) (H ρ V : Matrix N N ℂ) (lam : N → ℝ) (j ℓ : N) :
    qLLGSylvesterSol hbar kappa H ρ V lam j ℓ =
      qLLGSylvesterD hbar H ρ V j ℓ / qLLGSylvesterDenom kappa lam j ℓ := by
  rw [qLLGSylvesterSol_def, cwd_apply]
/-- Matrix representation $X = \mathrm{cwd}(D, E + L - L^{\mathsf{T}})$ of `qLLGSylvesterSol`. -/
theorem qLLGSylvesterSol_eq_cwd_add_sub_transpose
    (hbar kappa : ℝ) (H ρ V : Matrix N N ℂ) (lam : N → ℝ) :
    qLLGSylvesterSol hbar kappa H ρ V lam =
      cwd (qLLGSylvesterD hbar H ρ V)
        (qLLGAllOnes N + qLLGSylvesterL kappa lam - (qLLGSylvesterL kappa lam)ᵀ) := by
  rw [qLLGSylvesterSol_def, qLLGSylvesterDenom_eq_add_sub_transpose]
/-- Matrix representation $X = \mathrm{cwd}(D, E + L + L^{\mathrm{H}})$ of `qLLGSylvesterSol`. -/
theorem qLLGSylvesterSol_eq_cwd_add_add_conjTranspose
    (hbar kappa : ℝ) (H ρ V : Matrix N N ℂ) (lam : N → ℝ) :
    qLLGSylvesterSol hbar kappa H ρ V lam =
      cwd (qLLGSylvesterD hbar H ρ V)
        (qLLGAllOnes N + qLLGSylvesterL kappa lam + (qLLGSylvesterL kappa lam)ᴴ) := by
  rw [qLLGSylvesterSol_def, qLLGSylvesterDenom_eq_add_add_conjTranspose]
/-- Columnwise vector-division formula $x_\ell = \mathrm{vecCwd}(d_\ell, e + s - s_\ell e)$ for the
$\ell$-th column of `qLLGSylvesterSol`. -/
theorem qLLGSylvesterSol_col_eq_vecCwd
    (hbar kappa : ℝ) (H ρ V : Matrix N N ℂ) (lam : N → ℝ) (ℓ : N) :
    (fun j ↦ qLLGSylvesterSol hbar kappa H ρ V lam j ℓ) =
      vecCwd (fun j ↦ qLLGSylvesterD hbar H ρ V j ℓ)
        (fun j ↦ 1 + qLLGSylvesterDiag kappa lam j - qLLGSylvesterDiag kappa lam ℓ) := by
  rw [qLLGSylvesterSol_def, cwd_col_eq_vecCwd]
  exact congr_arg _ (funext fun j ↦ qLLGSylvesterDenom_apply_eq_diag kappa lam j ℓ)
/-- When $H$ and $\rho$ are Hermitian, `qLLGSylvesterSol hbar kappa H ρ V lam` is Hermitian. -/
theorem isHermitian_qLLGSylvesterSol
    (hbar kappa : ℝ) (V : Matrix N N ℂ) (lam : N → ℝ) {H ρ : Matrix N N ℂ}
    (hH : H.IsHermitian) (hρ : ρ.IsHermitian) :
    (qLLGSylvesterSol hbar kappa H ρ V lam).IsHermitian := by
  rw [IsHermitian, qLLGSylvesterSol_def, cwd_conjTranspose,
    (isHermitian_qLLGSylvesterD hbar V hH hρ).eq, (isHermitian_qLLGSylvesterDenom kappa lam).eq]

section SylvesterSolDecidable
variable [DecidableEq N]

/-- Exact Hadamard identity $(I + S) X - X S = \Delta \odot X$ for the eigenmode Sylvester
operator. -/
theorem one_add_qLLGSylvesterS_mul_sub_mul_eq_hadamard
    (kappa : ℝ) (lam : N → ℝ) (X : Matrix N N ℂ) :
    (1 + qLLGSylvesterS kappa lam) * X - X * qLLGSylvesterS kappa lam =
      hadamard (qLLGSylvesterDenom kappa lam) X := by
  rw [qLLGSylvesterS_eq_diagonal, ← diagonal_one, diagonal_add]; ext j ℓ
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.hadamard_apply,
    qLLGSylvesterDenom_apply_eq_diag]; ring
/-- Unique closed-form characterization $(I + S) X - X S = D \iff X = \mathrm{qLLGSylvesterSol}$. -/
theorem one_add_qLLGSylvesterS_mul_sub_mul_eq_iff
    (hbar kappa : ℝ) (H ρ V : Matrix N N ℂ) (lam : N → ℝ) (X : Matrix N N ℂ) :
    (1 + qLLGSylvesterS kappa lam) * X - X * qLLGSylvesterS kappa lam =
      qLLGSylvesterD hbar H ρ V ↔ X = qLLGSylvesterSol hbar kappa H ρ V lam := by
  rw [one_add_qLLGSylvesterS_mul_sub_mul_eq_hadamard,
    hadamard_eq_iff_eq_cwd (fun j ℓ ↦ qLLGSylvesterDenom_apply_ne_zero kappa lam j ℓ),
    ← qLLGSylvesterSol_def]
/-- Direct verification that `qLLGSylvesterSol` solves $(I + S) X - X S = D$. -/
theorem one_add_qLLGSylvesterS_mul_qLLGSylvesterSol_sub
    (hbar kappa : ℝ) (H ρ V : Matrix N N ℂ) (lam : N → ℝ) :
    (1 + qLLGSylvesterS kappa lam) * qLLGSylvesterSol hbar kappa H ρ V lam -
      qLLGSylvesterSol hbar kappa H ρ V lam * qLLGSylvesterS kappa lam =
      qLLGSylvesterD hbar H ρ V :=
  (one_add_qLLGSylvesterS_mul_sub_mul_eq_iff hbar kappa H ρ V lam _).mpr rfl

section SylvesterSolFullDecomp
variable {ρ V : Matrix N N ℂ} {lam : N → ℝ}

/-- Explicit scalar formula for `(qLLGSylvesterSol hbar kappa H ρ V lam) j ℓ` under
`IsFullEigenDecomp ρ V lam`. -/
theorem IsFullEigenDecomp.qLLGSylvesterSol_apply (h : IsFullEigenDecomp ρ V lam)
    (hbar kappa : ℝ) (H : Matrix N N ℂ) (j ℓ : N) :
    qLLGSylvesterSol hbar kappa H ρ V lam j ℓ =
      ((Complex.I / (hbar : ℂ)) * ((lam j : ℂ) - (lam ℓ : ℂ)) * (Vᴴ * H * V) j ℓ) /
        (1 - Complex.I * (kappa : ℂ) * ((lam j : ℂ) - (lam ℓ : ℂ))) := by
  rw [Papers.arxiv_2508_21200.qLLGSylvesterSol_apply, h.qLLGSylvesterD_apply,
    qLLGSylvesterDenom_apply]
/-- Under `IsFullEigenDecomp ρ V lam` and Hermitian $H$, `qLLGSylvesterSol` is Hermitian. -/
theorem IsFullEigenDecomp.isHermitian_qLLGSylvesterSol (h : IsFullEigenDecomp ρ V lam)
    (hbar kappa : ℝ) {H : Matrix N N ℂ} (hH : H.IsHermitian) :
    (qLLGSylvesterSol hbar kappa H ρ V lam).IsHermitian :=
  Papers.arxiv_2508_21200.isHermitian_qLLGSylvesterSol hbar kappa V lam hH h.isHermitian
/-- Under `IsFullEigenDecomp ρ V lam`, all diagonal entries of `qLLGSylvesterSol` vanish. -/
theorem IsFullEigenDecomp.qLLGSylvesterSol_apply_self (h : IsFullEigenDecomp ρ V lam)
    (hbar kappa : ℝ) (H : Matrix N N ℂ) (j : N) :
    qLLGSylvesterSol hbar kappa H ρ V lam j j = 0 := by
  rw [Papers.arxiv_2508_21200.qLLGSylvesterSol_apply, h.qLLGSylvesterD_apply_self, zero_div]
/-- Under `IsFullEigenDecomp ρ V lam`, `qLLGSylvesterSol` has trace zero. -/
theorem IsFullEigenDecomp.trace_qLLGSylvesterSol_eq_zero (h : IsFullEigenDecomp ρ V lam)
    (hbar kappa : ℝ) (H : Matrix N N ℂ) :
    (qLLGSylvesterSol hbar kappa H ρ V lam).trace = 0 := by
  rw [Matrix.trace]; exact Finset.sum_eq_zero fun j _ ↦ h.qLLGSylvesterSol_apply_self hbar kappa H j
end SylvesterSolFullDecomp
end SylvesterSolDecidable
end SylvesterSolProps
end SpectralAndClosedForm

/-! ### 4. Change-of-Variables Equivalence with `IsQLLGVelocity` and EI Spectral Projection -/

section ChangeOfVariablesAndEIProject

/-- Explicit full-rank EI q-LLG right-hand side
$V X V^{\mathrm{H}} = V\,\mathrm{qLLGSylvesterSol}(\hslash, \kappa, H, \rho, V, \lambda)\,
V^{\mathrm{H}}$. -/
noncomputable def eiQLLGRHS {N : Type*} [Fintype N]
    (hbar kappa : ℝ) (H ρ V : Matrix N N ℂ) (lam : N → ℝ) : Matrix N N ℂ :=
  V * qLLGSylvesterSol hbar kappa H ρ V lam * Vᴴ
/-- Definitional formula for `eiQLLGRHS`. -/
lemma eiQLLGRHS_def {N : Type*} [Fintype N]
    (hbar kappa : ℝ) (H ρ V : Matrix N N ℂ) (lam : N → ℝ) :
    eiQLLGRHS hbar kappa H ρ V lam = V * qLLGSylvesterSol hbar kappa H ρ V lam * Vᴴ := by rfl
@[simp, grind =] lemma eiQLLGRHS_apply {N : Type*} [Fintype N]
    (hbar kappa : ℝ) (H ρ V : Matrix N N ℂ) (lam : N → ℝ) (i j : N) :
    eiQLLGRHS hbar kappa H ρ V lam i j =
      (V * qLLGSylvesterSol hbar kappa H ρ V lam * Vᴴ) i j := by rfl

private lemma smul_diagonal_lam_eq_neg_qLLGSylvesterS {N : Type*} [DecidableEq N]
    (kappa : ℝ) (lam : N → ℝ) :
    (Complex.I * (kappa : ℂ)) • diagonal (fun j ↦ (lam j : ℂ)) = -qLLGSylvesterS kappa lam := by
  ext i j; by_cases hij : i = j <;> simp [hij]

section VelocityEquivalence
variable {N : Type*} [Fintype N] [DecidableEq N]

private lemma unitary_conjTranspose_mul_mul_inj {V A B : Matrix N N ℂ}
    (hV : V ∈ unitaryGroup N ℂ) : Vᴴ * A * V = Vᴴ * B * V ↔ A = B := by
  have h1 : V * Vᴴ = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  calc
    A = (V * Vᴴ) * A * (V * Vᴴ) := by rw [h1, Matrix.one_mul, Matrix.mul_one]
    _ = V * (Vᴴ * A * V) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * (Vᴴ * B * V) * Vᴴ := by rw [h]
    _ = (V * Vᴴ) * B * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
    _ = B := by rw [h1, Matrix.one_mul, Matrix.mul_one]

section SingleDecomp
variable {ρ V : Matrix N N ℂ} {lam : N → ℝ}

/-- Under `IsFullEigenDecomp ρ V lam`, the implicit q-LLG velocity relation
`IsQLLGVelocity hbar kappa H ρ v` is equivalent under $X := V^{\mathrm{H}} v V$ to the Sylvester
equation $(I + S) X - X S = D$. -/
theorem IsFullEigenDecomp.isQLLGVelocity_iff_sylvester (h : IsFullEigenDecomp ρ V lam)
    (hbar kappa : ℝ) (H v : Matrix N N ℂ) :
    IsQLLGVelocity hbar kappa H ρ v ↔
      (1 + qLLGSylvesterS kappa lam) * (Vᴴ * v * V) -
        (Vᴴ * v * V) * qLLGSylvesterS kappa lam = qLLGSylvesterD hbar H ρ V := by
  rw [isQLLGVelocity_iff, ← unitary_conjTranspose_mul_mul_inj h.1]
  have hrhs : Vᴴ * ((Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆ + (Complex.I * (kappa : ℂ)) • ⁅ρ, v⁆) * V =
      qLLGSylvesterD hbar H ρ V - qLLGSylvesterS kappa lam * (Vᴴ * v * V) +
        (Vᴴ * v * V) * qLLGSylvesterS kappa lam := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, ← qLLGSylvesterD_def, h.conjTranspose_mul_lie_mul v, smul_sub,
      ← Matrix.smul_mul, ← Matrix.mul_smul, smul_diagonal_lam_eq_neg_qLLGSylvesterS,
      Matrix.neg_mul, Matrix.mul_neg]; abel
  rw [hrhs, Matrix.add_mul, Matrix.one_mul]
  exact ⟨fun hv ↦ by
      conv_lhs => enter [1, 1]; rw [hv]
      abel,
    fun hsyl ↦ by rw [← hsyl]; abel⟩
/-- Under `IsFullEigenDecomp ρ V lam`, `IsQLLGVelocity hbar kappa H ρ v` holds iff
$V^{\mathrm{H}} v V = \mathrm{qLLGSylvesterSol}(\hslash, \kappa, H, \rho, V, \lambda)$. -/
theorem IsFullEigenDecomp.isQLLGVelocity_iff_conj_eq_sol (h : IsFullEigenDecomp ρ V lam)
    (hbar kappa : ℝ) (H v : Matrix N N ℂ) :
    IsQLLGVelocity hbar kappa H ρ v ↔
      Vᴴ * v * V = qLLGSylvesterSol hbar kappa H ρ V lam := by
  rw [h.isQLLGVelocity_iff_sylvester, one_add_qLLGSylvesterS_mul_sub_mul_eq_iff]
/-- Under `IsFullEigenDecomp ρ V lam`, `IsQLLGVelocity hbar kappa H ρ v` holds iff
$v = \mathrm{eiQLLGRHS}(\hslash, \kappa, H, \rho, V, \lambda)$. -/
theorem IsFullEigenDecomp.isQLLGVelocity_iff_eq_eiQLLGRHS (h : IsFullEigenDecomp ρ V lam)
    (hbar kappa : ℝ) (H v : Matrix N N ℂ) :
    IsQLLGVelocity hbar kappa H ρ v ↔ v = eiQLLGRHS hbar kappa H ρ V lam := by
  rw [h.isQLLGVelocity_iff_conj_eq_sol]
  conv_rhs => rw [← unitary_conjTranspose_mul_mul_inj h.1, eiQLLGRHS_def]
  have hcancel : Vᴴ * (V * qLLGSylvesterSol hbar kappa H ρ V lam * Vᴴ) * V =
      qLLGSylvesterSol hbar kappa H ρ V lam := by
    calc
      Vᴴ * (V * qLLGSylvesterSol hbar kappa H ρ V lam * Vᴴ) * V
        = (Vᴴ * V) * qLLGSylvesterSol hbar kappa H ρ V lam * (Vᴴ * V) := by
          simp only [Matrix.mul_assoc]
      _ = qLLGSylvesterSol hbar kappa H ρ V lam := by
          rw [h.conjTranspose_mul_self, Matrix.one_mul, Matrix.mul_one]
  rw [hcancel]
/-- `eiQLLGRHS` satisfies `IsQLLGVelocity` whenever `IsFullEigenDecomp ρ V lam`. -/
theorem IsFullEigenDecomp.isQLLGVelocity_eiQLLGRHS (h : IsFullEigenDecomp ρ V lam)
    (hbar kappa : ℝ) (H : Matrix N N ℂ) :
    IsQLLGVelocity hbar kappa H ρ (eiQLLGRHS hbar kappa H ρ V lam) :=
  (h.isQLLGVelocity_iff_eq_eiQLLGRHS hbar kappa H _).mpr rfl
/-- Constructive existence and uniqueness of the q-LLG velocity `v` under
`IsFullEigenDecomp ρ V lam`, witnessed explicitly by `eiQLLGRHS hbar kappa H ρ V lam`. -/
theorem IsFullEigenDecomp.existsUnique_isQLLGVelocity (h : IsFullEigenDecomp ρ V lam)
    (hbar kappa : ℝ) (H : Matrix N N ℂ) :
    ∃! v : Matrix N N ℂ, IsQLLGVelocity hbar kappa H ρ v :=
  ⟨eiQLLGRHS hbar kappa H ρ V lam, h.isQLLGVelocity_eiQLLGRHS hbar kappa H,
    fun v hv ↦ (h.isQLLGVelocity_iff_eq_eiQLLGRHS hbar kappa H v).mp hv⟩
/-- Under `IsFullEigenDecomp ρ V lam` and Hermitian $H$, `eiQLLGRHS` is Hermitian. -/
theorem IsFullEigenDecomp.isHermitian_eiQLLGRHS (h : IsFullEigenDecomp ρ V lam)
    (hbar kappa : ℝ) {H : Matrix N N ℂ} (hH : H.IsHermitian) :
    (eiQLLGRHS hbar kappa H ρ V lam).IsHermitian :=
  (h.isQLLGVelocity_eiQLLGRHS hbar kappa H).isHermitian hH h.isHermitian
/-- Under `IsFullEigenDecomp ρ V lam`, `eiQLLGRHS` has trace zero. -/
theorem IsFullEigenDecomp.trace_eiQLLGRHS_eq_zero (h : IsFullEigenDecomp ρ V lam)
    (hbar kappa : ℝ) (H : Matrix N N ℂ) :
    (eiQLLGRHS hbar kappa H ρ V lam).trace = 0 :=
  (h.isQLLGVelocity_eiQLLGRHS hbar kappa H).trace_eq_zero

end SingleDecomp

/-- Basis invariance of `eiQLLGRHS` across any two full unitary eigendecompositions of `ρ`. -/
theorem eiQLLGRHS_eq_of_isFullEigenDecomp {ρ V₁ V₂ : Matrix N N ℂ} {lam₁ lam₂ : N → ℝ}
    (h₁ : IsFullEigenDecomp ρ V₁ lam₁) (h₂ : IsFullEigenDecomp ρ V₂ lam₂)
    (hbar kappa : ℝ) (H : Matrix N N ℂ) :
    eiQLLGRHS hbar kappa H ρ V₁ lam₁ = eiQLLGRHS hbar kappa H ρ V₂ lam₂ :=
  (h₂.isQLLGVelocity_iff_eq_eiQLLGRHS hbar kappa H _).mp
    (h₁.isQLLGVelocity_eiQLLGRHS hbar kappa H)

end VelocityEquivalence

/-- Every Hermitian state $\rho \in M_N(\mathbb{C})$ admits a unique q-LLG velocity $v$. -/
theorem existsUnique_isQLLGVelocity_of_isHermitian {N : Type*} [Fintype N]
    {ρ : Matrix N N ℂ} (hρ : ρ.IsHermitian) (hbar kappa : ℝ) (H : Matrix N N ℂ) :
    ∃! v : Matrix N N ℂ, IsQLLGVelocity hbar kappa H ρ v := by
  classical exact (isFullEigenDecomp_of_isHermitian hρ).existsUnique_isQLLGVelocity hbar kappa H

/-- Full-rank EI spectral projection $V \mathrm{diag}(\lambda_0) V^{\mathrm{H}}$, replacing an
evolving spectrum with the fixed initial eigenvalue tuple $\lambda_0$. -/
noncomputable def eiProject {N : Type*} [Fintype N] [DecidableEq N]
    (V : Matrix N N ℂ) (lam₀ : N → ℝ) : Matrix N N ℂ :=
  V * diagonal (fun j ↦ (lam₀ j : ℂ)) * Vᴴ
/-- Definitional formula for `eiProject`. -/
lemma eiProject_def {N : Type*} [Fintype N] [DecidableEq N]
    (V : Matrix N N ℂ) (lam₀ : N → ℝ) :
    eiProject V lam₀ = V * diagonal (fun j ↦ (lam₀ j : ℂ)) * Vᴴ := by rfl
@[simp, grind =] lemma eiProject_apply {N : Type*} [Fintype N] [DecidableEq N]
    (V : Matrix N N ℂ) (lam₀ : N → ℝ) (i j : N) :
    eiProject V lam₀ i j = (V * diagonal (fun k ↦ (lam₀ k : ℂ)) * Vᴴ) i j := by rfl

section EIProjectProps
variable {N : Type*} [Fintype N] [DecidableEq N]

/-- `eiProject V lam₀` is Hermitian for any matrix $V$ and real tuple $\lambda_0$. -/
theorem isHermitian_eiProject (V : Matrix N N ℂ) (lam₀ : N → ℝ) :
    (eiProject V lam₀).IsHermitian := by
  rw [eiProject_def, IsHermitian, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, diagonal_conjTranspose,
    show star (fun j : N ↦ (lam₀ j : ℂ)) = fun j ↦ (lam₀ j : ℂ) from
      funext fun j ↦ Complex.conj_ofReal (lam₀ j), Matrix.mul_assoc]
/-- For $V \in U(N)$, `eiProject V lam₀` has full unitary eigendecomposition `(V, lam₀)`. -/
theorem isFullEigenDecomp_eiProject {V : Matrix N N ℂ} (hV : V ∈ unitaryGroup N ℂ)
    (lam₀ : N → ℝ) : IsFullEigenDecomp (eiProject V lam₀) V lam₀ := ⟨hV, rfl⟩
/-- Full-rank EI spectral projection of a zero-padded low-rank basis `[V₁ ; V₂]` depends only on
the active support `V₁` and coincides with `V₁ * diagonal (fun j ↦ (lam₀ j : ℂ)) * V₁ᴴ`. -/
theorem eiProject_concatOrthonormalCols_zeroPadSpectrum {r N : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (V₂ : Matrix (Fin N) (Fin (N - r)) ℂ)
    (lam₀ : Fin r → ℝ) :
    eiProject (concatOrthonormalCols hr V₁ V₂) (zeroPadSpectrum hr lam₀) =
      V₁ * diagonal (fun j ↦ (lam₀ j : ℂ)) * V₁ᴴ := by
  ext a b
  rw [eiProject_apply, Matrix.mul_apply, Matrix.mul_apply, sum_fin_split_complex hr]
  simp only [Matrix.mul_diagonal, conjTranspose_apply]
  have hzero : ∑ j : Fin (N - r),
      concatOrthonormalCols hr V₁ V₂ a ⟨r + j.1, by omega⟩ *
        (zeroPadSpectrum hr lam₀ ⟨r + j.1, by omega⟩ : ℂ) *
        star (concatOrthonormalCols hr V₁ V₂ b ⟨r + j.1, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [zeroPadSpectrum_apply_of_le hr lam₀ (by omega : r ≤ r + j.1)]; simp
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]

private lemma mul_conjTranspose_mem_unitaryGroup {V V₀ : Matrix N N ℂ}
    (hV : V ∈ unitaryGroup N ℂ) (hV₀ : V₀ ∈ unitaryGroup N ℂ) :
    V * V₀ᴴ ∈ unitaryGroup N ℂ := by
  have hV₀_cols : V₀ᴴ * V₀ = 1 :=
    isUnitaryCols_iff.mp (IsUnitaryCols.of_mem_unitaryGroup hV₀)
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc V₀ᴴ, hV₀_cols, Matrix.one_mul]
  simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV

section EIProjectInvariants
variable {ρ₀ V₀ : Matrix N N ℂ} {lam₀ : N → ℝ}

/-- When `IsFullEigenDecomp ρ₀ V₀ lam₀`, `eiProject V lam₀` equals the unitary conjugation
$(V V_0^{\mathrm{H}}) \rho_0 (V V_0^{\mathrm{H}})^{\mathrm{H}}$. -/
theorem IsFullEigenDecomp.eiProject_eq_unitary_conj (h₀ : IsFullEigenDecomp ρ₀ V₀ lam₀)
    (V : Matrix N N ℂ) :
    eiProject V lam₀ = (V * V₀ᴴ) * ρ₀ * (V * V₀ᴴ)ᴴ := by
  rw [eiProject_def, conjTranspose_mul, conjTranspose_conjTranspose]
  calc
    V * diagonal (fun j ↦ (lam₀ j : ℂ)) * Vᴴ
      = V * (V₀ᴴ * ρ₀ * V₀) * Vᴴ := by rw [h₀.conjTranspose_mul_mul_eq_diagonal]
    _ = (V * V₀ᴴ) * ρ₀ * (V₀ * Vᴴ) := by simp only [Matrix.mul_assoc]
/-- For $V \in U(N)$ and `IsFullEigenDecomp ρ₀ V₀ lam₀`, `eiProject V lam₀` preserves
`ρ₀.charpoly`. -/
theorem IsFullEigenDecomp.charpoly_eiProject_eq {V : Matrix N N ℂ}
    (h₀ : IsFullEigenDecomp ρ₀ V₀ lam₀) (hV : V ∈ unitaryGroup N ℂ) :
    (eiProject V lam₀).charpoly = ρ₀.charpoly := by
  rw [h₀.eiProject_eq_unitary_conj V]
  exact (isDensityMatrix_conj_of_mem_unitaryGroup
    (mul_conjTranspose_mem_unitaryGroup hV h₀.1)).1
/-- For $V \in U(N)$ and `IsFullEigenDecomp ρ₀ V₀ lam₀`, `eiProject V lam₀` preserves
`spectrum ℂ ρ₀`. -/
theorem IsFullEigenDecomp.spectrum_eiProject_eq {V : Matrix N N ℂ}
    (h₀ : IsFullEigenDecomp ρ₀ V₀ lam₀) (hV : V ∈ unitaryGroup N ℂ) :
    spectrum ℂ (eiProject V lam₀) = spectrum ℂ ρ₀ := by
  rw [h₀.eiProject_eq_unitary_conj V]
  exact (isDensityMatrix_conj_of_mem_unitaryGroup
    (mul_conjTranspose_mem_unitaryGroup hV h₀.1)).2.1
/-- For $V \in U(N)$ and `IsFullEigenDecomp ρ₀ V₀ lam₀`, `eiProject V lam₀` preserves `ρ₀.rank`. -/
theorem IsFullEigenDecomp.rank_eiProject_eq {V : Matrix N N ℂ}
    (h₀ : IsFullEigenDecomp ρ₀ V₀ lam₀) (hV : V ∈ unitaryGroup N ℂ) :
    (eiProject V lam₀).rank = ρ₀.rank := by
  rw [h₀.eiProject_eq_unitary_conj V]
  exact (isDensityMatrix_conj_of_mem_unitaryGroup
    (mul_conjTranspose_mem_unitaryGroup hV h₀.1)).2.2.1
/-- For $V \in U(N)$ and `IsFullEigenDecomp ρ₀ V₀ lam₀`, `eiProject V lam₀` preserves
`PosSemidef`. -/
theorem IsFullEigenDecomp.posSemidef_eiProject {V : Matrix N N ℂ}
    (h₀ : IsFullEigenDecomp ρ₀ V₀ lam₀) (hV : V ∈ unitaryGroup N ℂ) (hpsd : ρ₀.PosSemidef) :
    (eiProject V lam₀).PosSemidef := by
  rw [h₀.eiProject_eq_unitary_conj V]
  exact (isDensityMatrix_conj_of_mem_unitaryGroup
    (mul_conjTranspose_mem_unitaryGroup hV h₀.1)).2.2.2.2.1 hpsd
/-- For $V \in U(N)$ and `IsFullEigenDecomp ρ₀ V₀ lam₀`, `eiProject V lam₀` preserves
`IsDensityMatrix`. -/
theorem IsFullEigenDecomp.isDensityMatrix_eiProject {V : Matrix N N ℂ}
    (h₀ : IsFullEigenDecomp ρ₀ V₀ lam₀) (hV : V ∈ unitaryGroup N ℂ) (hρ₀ : IsDensityMatrix ρ₀) :
    IsDensityMatrix (eiProject V lam₀) := by
  rw [h₀.eiProject_eq_unitary_conj V]
  exact (isDensityMatrix_conj_of_mem_unitaryGroup
    (mul_conjTranspose_mem_unitaryGroup hV h₀.1)).2.2.2.2.2 hρ₀
/-- For $V \in U(N)$ and `IsFullEigenDecomp ρ₀ V₀ lam₀`, `eiProject V lam₀` preserves all power
traces $\mathrm{Tr}((V \mathrm{diag}(\lambda_0) V^{\mathrm{H}})^m) = \mathrm{Tr}(\rho_0^m)$. -/
theorem IsFullEigenDecomp.trace_pow_eiProject_eq {V : Matrix N N ℂ}
    (h₀ : IsFullEigenDecomp ρ₀ V₀ lam₀) (hV : V ∈ unitaryGroup N ℂ) (m : ℕ) :
    ((eiProject V lam₀) ^ m).trace = (ρ₀ ^ m).trace := by
  rw [(isFullEigenDecomp_eiProject hV lam₀).trace_pow_eq m, h₀.trace_pow_eq m]
/-- For $V \in U(N)$ and `IsFullEigenDecomp ρ₀ V₀ lam₀`, `eiProject V lam₀` preserves trace. -/
theorem IsFullEigenDecomp.trace_eiProject_eq {V : Matrix N N ℂ}
    (h₀ : IsFullEigenDecomp ρ₀ V₀ lam₀) (hV : V ∈ unitaryGroup N ℂ) :
    (eiProject V lam₀).trace = ρ₀.trace := by simpa using h₀.trace_pow_eiProject_eq hV 1

end EIProjectInvariants
end EIProjectProps
end ChangeOfVariablesAndEIProject

/-! ### 5. Bottleneck Complexity Comparison and Concrete `Fin 2` Witnesses -/

section BottleneckAndWitnesses

/-- Leading-order per-step arithmetic operation scale `s * N ^ 3` of an `s`-stage full-rank EI
Runge–Kutta step on `N × N` density matrices. -/
def eiStepFlops (s N : ℕ) : ℕ := s * N ^ 3
/-- Definitional formula for `eiStepFlops`. -/
lemma eiStepFlops_def (s N : ℕ) : eiStepFlops s N = s * N ^ 3 := by rfl
@[simp, grind =] lemma eiStepFlops_zero_left (N : ℕ) : eiStepFlops 0 N = 0 := by simp [eiStepFlops]
@[simp, grind =] lemma eiStepFlops_zero_right (s : ℕ) : eiStepFlops s 0 = 0 := by simp [eiStepFlops]
/-- Leading-order per-step arithmetic operation scale `s * r ^ 2 * N` of an `s`-stage low-rank
LREI Runge–Kutta step for rank `r` on dimension `N`. -/
def lreiStepFlops (s r N : ℕ) : ℕ := s * r ^ 2 * N
/-- Definitional formula for `lreiStepFlops`. -/
lemma lreiStepFlops_def (s r N : ℕ) : lreiStepFlops s r N = s * r ^ 2 * N := by rfl
@[simp, grind =] lemma lreiStepFlops_zero_left (r N : ℕ) : lreiStepFlops 0 r N = 0 := by
  simp [lreiStepFlops]
@[simp, grind =] lemma lreiStepFlops_zero_mid (s N : ℕ) : lreiStepFlops s 0 N = 0 := by
  simp [lreiStepFlops]
@[simp, grind =] lemma lreiStepFlops_zero_right (s r : ℕ) : lreiStepFlops s r 0 = 0 := by
  simp [lreiStepFlops]
/-- Per-step stage-matrix storage scale `s * N ^ 2` of an `s`-stage full-rank EI Runge–Kutta
scheme. -/
def eiStepStorage (s N : ℕ) : ℕ := s * N ^ 2
/-- Definitional formula for `eiStepStorage`. -/
lemma eiStepStorage_def (s N : ℕ) : eiStepStorage s N = s * N ^ 2 := by rfl
@[simp, grind =] lemma eiStepStorage_zero_left (N : ℕ) : eiStepStorage 0 N = 0 := by
  simp [eiStepStorage]
@[simp, grind =] lemma eiStepStorage_zero_right (s : ℕ) : eiStepStorage s 0 = 0 := by
  simp [eiStepStorage]
/-- Per-step stage-factor storage scale `s * r * N` of an `s`-stage low-rank LREI Runge–Kutta
scheme for rank `r` on dimension `N`. -/
def lreiStepStorage (s r N : ℕ) : ℕ := s * r * N
/-- Definitional formula for `lreiStepStorage`. -/
lemma lreiStepStorage_def (s r N : ℕ) : lreiStepStorage s r N = s * r * N := by rfl
@[simp, grind =] lemma lreiStepStorage_zero_left (r N : ℕ) : lreiStepStorage 0 r N = 0 := by
  simp [lreiStepStorage]
@[simp, grind =] lemma lreiStepStorage_zero_mid (s N : ℕ) : lreiStepStorage s 0 N = 0 := by
  simp [lreiStepStorage]
@[simp, grind =] lemma lreiStepStorage_zero_right (s r : ℕ) : lreiStepStorage s r 0 = 0 := by
  simp [lreiStepStorage]

/-- For an `n`-spin Hilbert space of dimension `N = 2 ^ n`, `eiStepFlops s (2 ^ n) = s * 8 ^ n`. -/
theorem eiStepFlops_two_pow (s n : ℕ) : eiStepFlops s (2 ^ n) = s * 8 ^ n := by
  rw [eiStepFlops_def, ← Nat.pow_mul, Nat.mul_comm n 3, Nat.pow_mul]
/-- For an `n`-spin Hilbert space (`N = 2 ^ n`), `eiStepStorage s (2 ^ n) = s * 4 ^ n`. -/
theorem eiStepStorage_two_pow (s n : ℕ) : eiStepStorage s (2 ^ n) = s * 4 ^ n := by
  rw [eiStepStorage_def, ← Nat.pow_mul, Nat.mul_comm n 2, Nat.pow_mul]

/-- Strict arithmetic complexity reduction `s * r ^ 2 * N < s * N ^ 3` whenever `0 < s` and
`r < N`. -/
theorem lreiStepFlops_lt_eiStepFlops {s r N : ℕ} (hs : 0 < s) (hr : r < N) :
    lreiStepFlops s r N < eiStepFlops s N := by
  rw [lreiStepFlops_def, eiStepFlops_def]
  have hN : 0 < N := Nat.zero_le r |>.trans_lt hr
  have hsq : r ^ 2 < N ^ 2 := Nat.pow_lt_pow_left hr (by decide)
  calc
    s * r ^ 2 * N = r ^ 2 * (s * N) := by ring
    _ < N ^ 2 * (s * N) := Nat.mul_lt_mul_of_pos_right hsq (Nat.mul_pos hs hN)
    _ = s * N ^ 3 := by ring
/-- Strict memory complexity reduction `s * r * N < s * N ^ 2` whenever `0 < s` and `r < N`. -/
theorem lreiStepStorage_lt_eiStepStorage {s r N : ℕ} (hs : 0 < s) (hr : r < N) :
    lreiStepStorage s r N < eiStepStorage s N := by
  rw [lreiStepStorage_def, eiStepStorage_def]
  have hN : 0 < N := Nat.zero_le r |>.trans_lt hr
  calc
    s * r * N = r * (s * N) := by ring
    _ < N * (s * N) := Nat.mul_lt_mul_of_pos_right hr (Nat.mul_pos hs hN)
    _ = s * N ^ 2 := by ring
/-- Spin-network arithmetic complexity reduction
`lreiStepFlops s r (2 ^ n) < eiStepFlops s (2 ^ n)` whenever `0 < s` and `r < 2 ^ n`. -/
theorem lreiStepFlops_lt_eiStepFlops_two_pow {s r n : ℕ} (hs : 0 < s) (hr : r < 2 ^ n) :
    lreiStepFlops s r (2 ^ n) < eiStepFlops s (2 ^ n) :=
  lreiStepFlops_lt_eiStepFlops hs hr
/-- Spin-network storage complexity reduction
`lreiStepStorage s r (2 ^ n) < eiStepStorage s (2 ^ n)` whenever `0 < s` and `r < 2 ^ n`. -/
theorem lreiStepStorage_lt_eiStepStorage_two_pow {s r n : ℕ} (hs : 0 < s) (hr : r < 2 ^ n) :
    lreiStepStorage s r (2 ^ n) < eiStepStorage s (2 ^ n) :=
  lreiStepStorage_lt_eiStepStorage hs hr

/-- Concrete positive witness for `IsFullEigenDecomp` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_isFullEigenDecomp_fin_two :
    ∃ (ρ V : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℝ),
      IsDensityMatrix ρ ∧ IsFullEigenDecomp ρ V lam := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ :=
    pureStateDensity (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
  refine ⟨ρ, 1, ![1, 0], isPureDensityMatrix_single_zero_fin_two.isDensityMatrix,
    Submonoid.one_mem _, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [ρ]

/-- Concrete negative witnesses for `IsFullEigenDecomp` on `Matrix (Fin 2) (Fin 2) ℂ`:
both non-unitary factor failure (`V = 0`) and universal non-existence for a non-Hermitian matrix. -/
theorem exists_not_isFullEigenDecomp_fin_two :
    (∃ (ρ V : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℝ), ¬ IsFullEigenDecomp ρ V lam) ∧
      ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ,
        ∀ (V : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℝ), ¬ IsFullEigenDecomp ρ V lam := by
  refine ⟨⟨0, 0, 0, fun h ↦ not_isUnitaryCols_zero h.isUnitaryCols⟩,
    ⟨single 0 1 1, fun V lam h ↦ ?_⟩⟩
  have hherm := congr_fun (congr_fun h.isHermitian.eq 1) 0; simp at hherm

/-- Active 1-qubit (`Fin 2`) positive and negative witnesses for `qLLGSylvesterSol` and
`eiQLLGRHS` with Pauli-X Hamiltonian and spin-up pure state, exhibiting a strictly nonzero
off-diagonal velocity entry `(-1 + I) / 2`. -/
theorem exists_qLLGSylvesterSol_offDiag_ne_zero_fin_two :
    ∃ (H ρ₀ V : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℝ),
      H.IsHermitian ∧ IsDensityMatrix ρ₀ ∧ IsFullEigenDecomp ρ₀ V lam ∧
        qLLGSylvesterSol 1 1 H ρ₀ V lam 0 1 = (-1 + Complex.I) / 2 ∧
        qLLGSylvesterSol 1 1 H ρ₀ V lam 0 1 ≠ 0 ∧
        IsQLLGVelocity 1 1 H ρ₀ (eiQLLGRHS 1 1 H ρ₀ V lam) ∧
        eiQLLGRHS 1 1 H ρ₀ V lam 0 1 ≠ 0 ∧
        ¬ IsQLLGVelocity 1 1 H ρ₀ 0 := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := of fun i j ↦ if i = j then 0 else 1
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    pureStateDensity (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
  let lam : Fin 2 → ℝ := ![1, 0]
  have hH : H.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hρ₀_dens : IsDensityMatrix ρ₀ := isPureDensityMatrix_single_zero_fin_two.isDensityMatrix
  have hfull : IsFullEigenDecomp ρ₀ 1 lam := by
    refine ⟨Submonoid.one_mem _, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₀, lam]
  have hsol01 : qLLGSylvesterSol 1 1 H ρ₀ 1 lam 0 1 = (-1 + Complex.I) / 2 := by
    rw [hfull.qLLGSylvesterSol_apply]
    have hVHV : ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * H * (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 =
        1 := by simp [H]
    rw [hVHV]
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.ofReal_one, Complex.ofReal_zero, sub_zero, div_one, mul_one]
    have h1I : (1 : ℂ) - Complex.I ≠ 0 := by
      intro h0; have him := congr_arg Complex.im h0; simp at him
    rw [div_eq_iff h1I]; ring_nf; simp [Complex.I_sq]
  have hsol_ne : qLLGSylvesterSol 1 1 H ρ₀ 1 lam 0 1 ≠ 0 := by
    rw [hsol01]; intro h0; have him := congr_arg Complex.im h0; simp at him
  have hei_eq : eiQLLGRHS 1 1 H ρ₀ 1 lam = qLLGSylvesterSol 1 1 H ρ₀ 1 lam := by
    simp [eiQLLGRHS_def]
  refine ⟨H, ρ₀, 1, lam, hH, hρ₀_dens, hfull, hsol01, hsol_ne,
    hfull.isQLLGVelocity_eiQLLGRHS 1 1 H, by rwa [hei_eq], ?_⟩
  intro hv0
  have heq0 := (hfull.isQLLGVelocity_iff_eq_eiQLLGRHS 1 1 H 0).mp hv0
  rw [hei_eq] at heq0
  exact hsol_ne (congr_fun (congr_fun heq0.symm 0) 1)

end BottleneckAndWitnesses

end Papers.arxiv_2508_21200
