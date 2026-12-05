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

public import Papers.arxiv_2506_19594.QLLGEquation

/-!
# Conversion of the Quantum LLG Equation to Standard Explicit Form

This module formalizes Section 3 of Vahid Azimi-Mousolou and Davoud Mirzaei,
*"Numerical solution of quantum Landau-Lifshitz-Gilbert equation"* (`arXiv:2506.19594v1`).

Starting from the implicit q-LLG rate equation `IsQLLGRate` defined in
`Papers.arxiv_2506_19594.QLLGEquation` using Mathlib's ring Lie bracket `⁅A, B⁆`, we
formalize:
1. The rearranged linear-in-$\dot{\rho}$ form (`Eq. (3.1)`):
   $$(I - \mathrm{i}\kappa\rho)\dot{\rho} + \dot{\rho}(\mathrm{i}\kappa\rho) =
   \frac{\mathrm{i}}{\hbar}[\rho, H].$$
2. Reduction under a unitary spectral decomposition $\rho = V\Lambda V^*$ (`Eqs. (3.2)–(3.3)`)
to the diagonal Sylvester equation
   $$(I + S)X - XS = D, \qquad S = -\mathrm{i}\kappa\Lambda,\quad
   X = V^*\dot{\rho}V,\quad D = \frac{\mathrm{i}}{\hbar}V^*[\rho, H]V.$$
3. Decoupling into $N$ diagonal column systems $(I + S - s_\ell I)\bm{x}_\ell = \bm{d}_\ell$
   and componentwise-division solution $\bm{x}_\ell = \mathrm{cwd}(\bm{d}_\ell, \bm{e} + \bm{s} -
   s_\ell\bm{e})$ (`Eq. (3.4)`), with non-vanishing denominators
   $1 - \mathrm{i}\kappa(\lambda_j - \lambda_\ell) \neq 0$.
4. Reconstruction of the explicit standard-form vector field $f(\rho) = V X V^*$ (`Eq. (3.5)`),
together with its unitary basis-independence, Hermiticity, trace
   vanishing, and trace-orthogonality $\mathrm{Tr}(\rho^k f(\rho)) = 0$ (in particular for
   density matrices satisfying `Matrix.IsDensityMatrix`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2506_19594.IsQLLGStandardLHS` and
  `Papers.arxiv_2506_19594.isQLLGRate_iff_isQLLGStandardLHS`: rearranged linear-in-$\dot{\rho}$
  q-LLG equation (`Eq. (3.1)`).
* `Papers.arxiv_2506_19594.sylvesterDiagVec`, `Papers.arxiv_2506_19594.sylvesterDiagMat`,
  `Papers.arxiv_2506_19594.sylvesterRHS`, `Papers.arxiv_2506_19594.IsSylvesterSol`, and
  `Papers.arxiv_2506_19594.isQLLGStandardLHS_iff_isSylvesterSol`: spectral-basis Sylvester
  reduction (`Eqs. (3.2)–(3.3)`).
* `Papers.arxiv_2506_19594.sylvesterCol`,
  `Papers.arxiv_2506_19594.isSylvesterSol_iff_forall_col_mulVec`,
  `Papers.arxiv_2506_19594.cwd`, `Papers.arxiv_2506_19594.sylvesterDenom`,
  `Papers.arxiv_2506_19594.sylvesterDenom_ne_zero`, and
  `Papers.arxiv_2506_19594.sylvesterSolMatrix`: column-wise decoupling and componentwise-division
  solution (`Eq. (3.4)`).
* `Papers.arxiv_2506_19594.qllgSpectraRHS`, `Papers.arxiv_2506_19594.qllgVectorField`,
  `Papers.arxiv_2506_19594.qllgSpectraRHS_eq_of_unitary_decomp`,
  `Papers.arxiv_2506_19594.isQLLGRate_iff_eq_qllgVectorField`,
  `Papers.arxiv_2506_19594.isHermitian_qllgVectorField`, and
  `Papers.arxiv_2506_19594.trace_pow_mul_qllgVectorField`: canonical explicit vector field
  (`Eq. (3.5)`).

## Source correspondence

* Section 3, Eq. `\label{eq:q-LLG-2}` (`main_doc.tex:168-170`): `IsQLLGStandardLHS`,
  `isQLLGRate_iff_isQLLGStandardLHS`.
* Section 3, Eqs. `\label{eq:Xdef}` and `\label{eq:q-LLG-3}` (`main_doc.tex:190-200`):
  `sylvesterDiagVec`, `sylvesterDiagMat`, `sylvesterRHS`, `IsSylvesterSol`,
  `isQLLGStandardLHS_iff_isSylvesterSol`.
* Section 3, Eq. `\label{eq:x_ell_sol}` (`main_doc.tex:204-221`): `sylvesterCol`,
  `isSylvesterSol_iff_forall_col_mulVec`, `sylvesterCol_mulVec_cwd`,
  `cwd_col_eq_sylvesterSolMatrix`, `cwd`, `sylvesterDenom`, `sylvesterDenom_ne_zero`,
  `sylvesterSolMatrix`, `isSylvesterSol_iff_eq_sylvesterSolMatrix`, `existsUnique_isSylvesterSol`.
* Section 3, Eq. `\label{eq:q-LLG-final}` (`main_doc.tex:223-231`): `qllgSpectraRHS`,
  `qllgVectorField`, `isQLLGRate_iff_eq_qllgSpectraRHS`,
  `qllgSpectraRHS_eq_of_unitary_decomp`, `isQLLGRate_iff_eq_qllgVectorField`,
  `IsQLLGTrajectory.eq_qllgVectorField`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_19594

open scoped ComplexOrder Matrix

/-! ### Diagonal Shift, Componentwise Division, and Sylvester Denominators -/

section SylvesterPointwise

variable {N : Type*}

/-- Diagonal entries $s_j = -\mathrm{i}\kappa\lambda_j$ of the spectral shift matrix
$S = -\mathrm{i}\kappa\Lambda$. -/
def sylvesterDiagVec (κ : ℝ) (lam : N → ℝ) (j : N) : ℂ :=
  -Complex.I * (κ : ℂ) * (lam j : ℂ)

/-- Definitional expansion of `sylvesterDiagVec`. -/
theorem sylvesterDiagVec_def (κ : ℝ) (lam : N → ℝ) :
    sylvesterDiagVec κ lam = fun j ↦ -Complex.I * (κ : ℂ) * (lam j : ℂ) := by
  rfl

/-- Entrywise evaluation of `sylvesterDiagVec`. -/
@[simp, grind =]
theorem sylvesterDiagVec_apply (κ : ℝ) (lam : N → ℝ) (j : N) :
    sylvesterDiagVec κ lam j = -Complex.I * (κ : ℂ) * (lam j : ℂ) := by
  rfl

/-- Each entry $s_j = -\mathrm{i}\kappa\lambda_j$ is purely imaginary:
$\overline{s_j} = -s_j$. -/
theorem star_sylvesterDiagVec (κ : ℝ) (lam : N → ℝ) (j : N) :
    star (sylvesterDiagVec κ lam j) = -sylvesterDiagVec κ lam j := by
  simp [sylvesterDiagVec]

/-- Componentwise division $\mathrm{cwd}(\bm{x}, \bm{y})_j = x_j / y_j$ of two complex vectors
indexed by `N`. -/
noncomputable def cwd (x y : N → ℂ) (j : N) : ℂ :=
  x j / y j

/-- Definitional expansion of `cwd`. -/
theorem cwd_def (x y : N → ℂ) :
    cwd x y = fun j ↦ x j / y j := by
  rfl

/-- Entrywise evaluation of `cwd`. -/
@[simp, grind =]
theorem cwd_apply (x y : N → ℂ) (j : N) :
    cwd x y j = x j / y j := by
  rfl

/-- The Sylvester denominator entry
$(\bm{e} + \bm{s} - s_\ell\bm{e})_j = 1 + s_j - s_\ell =
1 - \mathrm{i}\kappa(\lambda_j - \lambda_\ell)$ appearing in the componentwise solution of the
diagonal Sylvester system. -/
def sylvesterDenom (κ : ℝ) (lam : N → ℝ) (j ℓ : N) : ℂ :=
  1 + sylvesterDiagVec κ lam j - sylvesterDiagVec κ lam ℓ

/-- Definitional expansion of `sylvesterDenom`. -/
theorem sylvesterDenom_def (κ : ℝ) (lam : N → ℝ) :
    sylvesterDenom κ lam = fun j ℓ ↦ 1 + sylvesterDiagVec κ lam j - sylvesterDiagVec κ lam ℓ := by
  rfl

/-- Entrywise evaluation of `sylvesterDenom`. -/
@[simp, grind =]
theorem sylvesterDenom_apply (κ : ℝ) (lam : N → ℝ) (j ℓ : N) :
    sylvesterDenom κ lam j ℓ = 1 + sylvesterDiagVec κ lam j - sylvesterDiagVec κ lam ℓ := by
  rfl

/-- Explicit real-imaginary decomposition of the Sylvester denominator:
$1 + s_j - s_\ell = 1 - \mathrm{i}\kappa(\lambda_j - \lambda_\ell)$. -/
theorem sylvesterDenom_eq (κ : ℝ) (lam : N → ℝ) (j ℓ : N) :
    sylvesterDenom κ lam j ℓ =
      1 - Complex.I * (κ : ℂ) * ((lam j : ℂ) - (lam ℓ : ℂ)) := by
  simp only [sylvesterDenom, sylvesterDiagVec]
  ring

/-- On the diagonal $j = \ell$, the Sylvester denominator is equal to $1$. -/
theorem sylvesterDenom_self (κ : ℝ) (lam : N → ℝ) (j : N) :
    sylvesterDenom κ lam j j = 1 := by
  simp

/-- The real part of the Sylvester denominator $1 - \mathrm{i}\kappa(\lambda_j - \lambda_\ell)$
is identically $1$ for all real $\kappa, \lambda_j, \lambda_\ell \in \mathbb{R}$. -/
theorem re_sylvesterDenom (κ : ℝ) (lam : N → ℝ) (j ℓ : N) :
    (sylvesterDenom κ lam j ℓ).re = 1 := by
  simp

/-- Because $\kappa, \lambda_j, \lambda_\ell \in \mathbb{R}$, the purely imaginary difference
$s_\ell - s_j = -\mathrm{i}\kappa(\lambda_\ell - \lambda_j)$ never equals $1$, so the Sylvester
denominator $1 + s_j - s_\ell$ is always non-zero. -/
theorem sylvesterDenom_ne_zero (κ : ℝ) (lam : N → ℝ) (j ℓ : N) :
    sylvesterDenom κ lam j ℓ ≠ 0 := by
  intro h
  have h_re := re_sylvesterDenom κ lam j ℓ
  rw [h, Complex.zero_re] at h_re
  exact zero_ne_one h_re

/-- Complex conjugation swaps the indices of the Sylvester denominator:
$\overline{1 + s_j - s_\ell} = 1 + s_\ell - s_j$. -/
theorem star_sylvesterDenom (κ : ℝ) (lam : N → ℝ) (j ℓ : N) :
    star (sylvesterDenom κ lam j ℓ) = sylvesterDenom κ lam ℓ j := by
  simp only [sylvesterDenom, star_sub, star_add, star_one, star_sylvesterDiagVec]
  ring

/-- Explicit solution matrix $X$ of the diagonal Sylvester equation $(I + S) X - X S = D$,
whose $\ell$-th column is given by componentwise division
$\bm{x}_\ell = \mathrm{cwd}(\bm{d}_\ell, \bm{e} + \bm{s} - s_\ell\bm{e})$, i.e.,
$X_{j\ell} = D_{j\ell} / (1 + s_j - s_\ell)$. -/
noncomputable def sylvesterSolMatrix (κ : ℝ) (lam : N → ℝ) (D : Matrix N N ℂ) :
    Matrix N N ℂ :=
  Matrix.of fun j ℓ ↦ cwd (fun i ↦ D i ℓ) (fun i ↦ sylvesterDenom κ lam i ℓ) j

/-- Definitional expansion of `sylvesterSolMatrix`. -/
theorem sylvesterSolMatrix_def (κ : ℝ) (lam : N → ℝ) (D : Matrix N N ℂ) :
    sylvesterSolMatrix κ lam D =
      Matrix.of fun j ℓ ↦ cwd (fun i ↦ D i ℓ) (fun i ↦ sylvesterDenom κ lam i ℓ) j := by
  rfl

/-- Entrywise evaluation of `sylvesterSolMatrix`. -/
@[simp, grind =]
theorem sylvesterSolMatrix_apply (κ : ℝ) (lam : N → ℝ) (D : Matrix N N ℂ) (j ℓ : N) :
    sylvesterSolMatrix κ lam D j ℓ = D j ℓ / sylvesterDenom κ lam j ℓ := by
  rfl

/-- Column-wise Eq. (3.4): componentwise division of the $\ell$-th
column $\bm{d}_\ell$ by $\bm{e} + \bm{s} - s_\ell\bm{e}$ yields the $\ell$-th column of
`sylvesterSolMatrix κ lam D`. -/
theorem cwd_col_eq_sylvesterSolMatrix (κ : ℝ) (lam : N → ℝ) (D : Matrix N N ℂ) (ℓ : N) :
    cwd (fun j ↦ D j ℓ)
      (fun j ↦ 1 + sylvesterDiagVec κ lam j - sylvesterDiagVec κ lam ℓ) =
      fun j ↦ sylvesterSolMatrix κ lam D j ℓ := by
  rfl

/-- The diagonal entries of the Sylvester solution matrix coincide with those of the right-hand
side: $X_{jj} = D_{jj}$. -/
theorem sylvesterSolMatrix_diag (κ : ℝ) (lam : N → ℝ) (D : Matrix N N ℂ) (j : N) :
    sylvesterSolMatrix κ lam D j j = D j j := by
  simp [sylvesterSolMatrix_apply]

/-- If the right-hand side matrix $D$ is Hermitian, then the Sylvester solution matrix $X$ is also
Hermitian. -/
theorem isHermitian_sylvesterSolMatrix {D : Matrix N N ℂ} (hD : D.IsHermitian)
    (κ : ℝ) (lam : N → ℝ) :
    (sylvesterSolMatrix κ lam D).IsHermitian := by
  ext j ℓ
  rw [Matrix.conjTranspose_apply, sylvesterSolMatrix_apply, sylvesterSolMatrix_apply,
    star_div₀, star_sylvesterDenom]
  have hD_entry : star (D ℓ j) = D j ℓ := by
    rw [← Matrix.conjTranspose_apply, hD.eq]
  rw [hD_entry]

variable [DecidableEq N]

/-- Diagonal shift matrix $S = -\mathrm{i}\kappa\Lambda = \mathrm{diag}(s_1, \dots, s_N)$
with $s_j = -\mathrm{i}\kappa\lambda_j$. -/
def sylvesterDiagMat (κ : ℝ) (lam : N → ℝ) : Matrix N N ℂ :=
  Matrix.diagonal (sylvesterDiagVec κ lam)

/-- Definitional expansion of `sylvesterDiagMat`. -/
theorem sylvesterDiagMat_def (κ : ℝ) (lam : N → ℝ) :
    sylvesterDiagMat κ lam = Matrix.diagonal (sylvesterDiagVec κ lam) := by
  rfl

/-- Entrywise evaluation of `sylvesterDiagMat`. -/
@[simp, grind =]
theorem sylvesterDiagMat_apply (κ : ℝ) (lam : N → ℝ) (i j : N) :
    sylvesterDiagMat κ lam i j = if i = j then sylvesterDiagVec κ lam i else 0 := by
  simp [sylvesterDiagMat, Matrix.diagonal_apply]

/-- The diagonal shift matrix satisfies $S = -\mathrm{i}\kappa\,\mathrm{diag}(\lambda)$. -/
theorem sylvesterDiagMat_eq_neg_smul_diagonal (κ : ℝ) (lam : N → ℝ) :
    sylvesterDiagMat κ lam =
      -((Complex.I * (κ : ℂ)) • Matrix.diagonal (fun i ↦ (lam i : ℂ))) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [sylvesterDiagMat_apply, neg_mul]
  · simp [sylvesterDiagMat_apply, hij]

/-- Diagonal operator $I + S - s_\ell I$ acting on the $\ell$-th column $\bm{x}_\ell$ of the
Sylvester system `(I + S) X - X S = D`. -/
def sylvesterCol (κ : ℝ) (lam : N → ℝ) (ℓ : N) : Matrix N N ℂ :=
  1 + sylvesterDiagMat κ lam - (sylvesterDiagVec κ lam ℓ) • 1

/-- Definitional expansion of `sylvesterCol`. -/
theorem sylvesterCol_def (κ : ℝ) (lam : N → ℝ) (ℓ : N) :
    sylvesterCol κ lam ℓ = 1 + sylvesterDiagMat κ lam - (sylvesterDiagVec κ lam ℓ) • 1 := by
  rfl

/-- The column-wise operator $I + S - s_\ell I$ is the diagonal matrix with diagonal entries
`sylvesterDenom κ lam j ℓ = 1 + s_j - s_\ell`. -/
theorem sylvesterCol_eq_diagonal (κ : ℝ) (lam : N → ℝ) (ℓ : N) :
    sylvesterCol κ lam ℓ = Matrix.diagonal (fun j ↦ sylvesterDenom κ lam j ℓ) := by
  rw [sylvesterCol_def, sylvesterDiagMat_def, ← Matrix.diagonal_one, Matrix.diagonal_add,
    ← Matrix.diagonal_smul, Matrix.diagonal_sub]
  congr 1
  ext j
  simp [sylvesterDenom_apply]

end SylvesterPointwise

/-! ### Sylvester Right-Hand Side and Spectral Matrix Traces -/

section SylvesterFintype

variable {N : Type*} [Fintype N]

/-- The trace of the Sylvester solution matrix $X$ equals the trace of the right-hand side matrix
$D$: $\mathrm{Tr}(X) = \mathrm{Tr}(D)$. -/
@[simp]
theorem trace_sylvesterSolMatrix (κ : ℝ) (lam : N → ℝ) (D : Matrix N N ℂ) :
    (sylvesterSolMatrix κ lam D).trace = D.trace := by
  simp [Matrix.trace]

/-- Right-hand side $D = \frac{\mathrm{i}}{\hbar} V^* [\rho, H] V$ of the spectral-basis
Sylvester equation. -/
noncomputable def sylvesterRHS (H : Matrix N N ℂ) (hbar : ℝ) (V ρ : Matrix N N ℂ) :
    Matrix N N ℂ :=
  (Complex.I / (hbar : ℂ)) • (Vᴴ * ⁅ρ, H⁆ * V)

/-- Definitional expansion of `sylvesterRHS`. -/
theorem sylvesterRHS_def (H : Matrix N N ℂ) (hbar : ℝ) (V ρ : Matrix N N ℂ) :
    sylvesterRHS H hbar V ρ = (Complex.I / (hbar : ℂ)) • (Vᴴ * ⁅ρ, H⁆ * V) := by
  rfl

/-- Entrywise evaluation of `sylvesterRHS`. -/
@[simp, grind =]
theorem sylvesterRHS_apply (H : Matrix N N ℂ) (hbar : ℝ) (V ρ : Matrix N N ℂ) (i j : N) :
    sylvesterRHS H hbar V ρ i j =
      (Complex.I / (hbar : ℂ)) * (Vᴴ * ⁅ρ, H⁆ * V) i j := by
  simp [sylvesterRHS]

/-- If $\rho$ and $H$ are Hermitian, then $D = \frac{\mathrm{i}}{\hbar} V^* [\rho, H] V$ is
Hermitian for any matrix $V$. -/
theorem isHermitian_sylvesterRHS {H : Matrix N N ℂ} {hbar : ℝ} {V ρ : Matrix N N ℂ}
    (hρ : ρ.IsHermitian) (hH : H.IsHermitian) :
    (sylvesterRHS H hbar V ρ).IsHermitian := by
  have h_comm : ((Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆).IsHermitian :=
    isHermitian_I_div_ofReal_smul_lie hρ hH hbar
  have h_eq : sylvesterRHS H hbar V ρ =
      Vᴴ * ((Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆) * V := by
    simp [sylvesterRHS_def]
  rw [h_eq, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, h_comm.eq, mul_assoc]

/-- Explicit standard-form q-LLG right-hand side $V X V^*$ associated with a spectral frame
$(V, \lambda)$, where $X$ is the componentwise solution of the Sylvester equation with right-hand
side $D = \frac{\mathrm{i}}{\hbar} V^* [\rho, H] V$. -/
noncomputable def qllgSpectraRHS (H : Matrix N N ℂ) (hbar κ : ℝ)
    (V : Matrix N N ℂ) (lam : N → ℝ) (ρ : Matrix N N ℂ) : Matrix N N ℂ :=
  V * sylvesterSolMatrix κ lam (sylvesterRHS H hbar V ρ) * Vᴴ

/-- Definitional expansion of `qllgSpectraRHS`. -/
theorem qllgSpectraRHS_def (H : Matrix N N ℂ) (hbar κ : ℝ)
    (V : Matrix N N ℂ) (lam : N → ℝ) (ρ : Matrix N N ℂ) :
    qllgSpectraRHS H hbar κ V lam ρ =
      V * sylvesterSolMatrix κ lam (sylvesterRHS H hbar V ρ) * Vᴴ := by
  rfl

/-- If $\rho$ and $H$ are Hermitian, then `qllgSpectraRHS H hbar κ V lam ρ` is Hermitian for any
spectral frame $(V, \lambda)$. -/
theorem isHermitian_qllgSpectraRHS {H : Matrix N N ℂ} {hbar κ : ℝ}
    {V : Matrix N N ℂ} {lam : N → ℝ} {ρ : Matrix N N ℂ}
    (hρ : ρ.IsHermitian) (hH : H.IsHermitian) :
    (qllgSpectraRHS H hbar κ V lam ρ).IsHermitian := by
  have hX : (sylvesterSolMatrix κ lam (sylvesterRHS H hbar V ρ)).IsHermitian :=
    isHermitian_sylvesterSolMatrix (isHermitian_sylvesterRHS hρ hH) κ lam
  rw [qllgSpectraRHS_def, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX.eq, mul_assoc]

private theorem trace_lie_mat (A B : Matrix N N ℂ) :
    ⁅A, B⁆.trace = 0 := by
  change (A * B - B * A).trace = 0
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

end SylvesterFintype

/-! ### Standard-Form Reduction, Column-Wise Solution, and Canonical Vector Field -/

section SylvesterMatrix

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- If $V \in \mathrm{U}(N)$ is unitary, then $D = \frac{\mathrm{i}}{\hbar} V^* [\rho, H] V$
has trace zero. -/
theorem trace_sylvesterRHS (H : Matrix N N ℂ) (hbar : ℝ) {V : Matrix N N ℂ}
    (hV : V ∈ Matrix.unitaryGroup N ℂ) (ρ : Matrix N N ℂ) :
    (sylvesterRHS H hbar V ρ).trace = 0 := by
  have hVV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  rw [sylvesterRHS_def, Matrix.trace_smul, Matrix.trace_mul_comm, ← mul_assoc,
    hVV, one_mul, trace_lie_mat, smul_zero]

/-- If $V \in \mathrm{U}(N)$ is unitary, then `qllgSpectraRHS H hbar κ V lam ρ` has trace zero. -/
theorem trace_qllgSpectraRHS (H : Matrix N N ℂ) (hbar κ : ℝ) {V : Matrix N N ℂ}
    (hV : V ∈ Matrix.unitaryGroup N ℂ) (lam : N → ℝ) (ρ : Matrix N N ℂ) :
    (qllgSpectraRHS H hbar κ V lam ρ).trace = 0 := by
  have hV_star_mul : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  rw [qllgSpectraRHS_def, Matrix.trace_mul_comm, ← mul_assoc, hV_star_mul, one_mul,
    trace_sylvesterSolMatrix, trace_sylvesterRHS H hbar hV ρ]

/-- Rearranged standard left-hand side form of the q-LLG rate equation (`Eq. (3.1)`):
$$(I - \mathrm{i}\kappa\rho)\dot{\rho} + \dot{\rho}(\mathrm{i}\kappa\rho) =
  \frac{\mathrm{i}}{\hbar}[\rho, H].$$ -/
def IsQLLGStandardLHS (H : Matrix N N ℂ) (hbar κ : ℝ) (ρ ρ_dot : Matrix N N ℂ) : Prop :=
  (1 - (Complex.I * (κ : ℂ)) • ρ) * ρ_dot + ρ_dot * ((Complex.I * (κ : ℂ)) • ρ) =
    (Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆

/-- Definitional expansion of `IsQLLGStandardLHS`. -/
theorem isQLLGStandardLHS_def (H : Matrix N N ℂ) (hbar κ : ℝ) (ρ ρ_dot : Matrix N N ℂ) :
    IsQLLGStandardLHS H hbar κ ρ ρ_dot =
      ((1 - (Complex.I * (κ : ℂ)) • ρ) * ρ_dot + ρ_dot * ((Complex.I * (κ : ℂ)) • ρ) =
        (Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆) := by
  rfl

/-- Characterization of `IsQLLGStandardLHS`. -/
@[simp, grind =]
theorem isQLLGStandardLHS_iff {H : Matrix N N ℂ} {hbar κ : ℝ} {ρ ρ_dot : Matrix N N ℂ} :
    IsQLLGStandardLHS H hbar κ ρ ρ_dot ↔
      (1 - (Complex.I * (κ : ℂ)) • ρ) * ρ_dot + ρ_dot * ((Complex.I * (κ : ℂ)) • ρ) =
        (Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆ :=
  Iff.rfl

/-- Equivalence (`Eq. (3.1)`) between the implicit q-LLG rate equation
$\dot{\rho} = \frac{\mathrm{i}}{\hbar}[\rho, H] + \mathrm{i}\kappa[\rho, \dot{\rho}]$ and the
rearranged linear-in-$\dot{\rho}$ equation
$(I - \mathrm{i}\kappa\rho)\dot{\rho} + \dot{\rho}(\mathrm{i}\kappa\rho) =
\frac{\mathrm{i}}{\hbar}[\rho, H]$. -/
theorem isQLLGRate_iff_isQLLGStandardLHS {H : Matrix N N ℂ} {hbar κ : ℝ}
    {ρ ρ_dot : Matrix N N ℂ} :
    IsQLLGRate H hbar κ ρ ρ_dot ↔ IsQLLGStandardLHS H hbar κ ρ ρ_dot := by
  have h_lhs :
      (1 - (Complex.I * (κ : ℂ)) • ρ) * ρ_dot + ρ_dot * ((Complex.I * (κ : ℂ)) • ρ) =
        ρ_dot - (Complex.I * (κ : ℂ)) • ⁅ρ, ρ_dot⁆ := by
    change (1 - (Complex.I * (κ : ℂ)) • ρ) * ρ_dot + ρ_dot * ((Complex.I * (κ : ℂ)) • ρ) =
      ρ_dot - (Complex.I * (κ : ℂ)) • (ρ * ρ_dot - ρ_dot * ρ)
    simp only [sub_mul, one_mul, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  rw [isQLLGRate_iff, isQLLGStandardLHS_iff, h_lhs, sub_eq_iff_eq_add]

/-- Diagonal Sylvester equation $(I + S) X - X S = D$ (`Eq. (3.3)`) in
the eigenbasis of $\rho$, where $S = -\mathrm{i}\kappa\Lambda$. -/
def IsSylvesterSol (κ : ℝ) (lam : N → ℝ) (D X : Matrix N N ℂ) : Prop :=
  (1 + sylvesterDiagMat κ lam) * X - X * sylvesterDiagMat κ lam = D

/-- Definitional expansion of `IsSylvesterSol`. -/
theorem isSylvesterSol_def (κ : ℝ) (lam : N → ℝ) (D X : Matrix N N ℂ) :
    IsSylvesterSol κ lam D X =
      ((1 + sylvesterDiagMat κ lam) * X - X * sylvesterDiagMat κ lam = D) := by
  rfl

/-- Characterization of `IsSylvesterSol`. -/
@[simp, grind =]
theorem isSylvesterSol_iff {κ : ℝ} {lam : N → ℝ} {D X : Matrix N N ℂ} :
    IsSylvesterSol κ lam D X ↔
      (1 + sylvesterDiagMat κ lam) * X - X * sylvesterDiagMat κ lam = D :=
  Iff.rfl

/-- Under a unitary spectral decomposition $\rho = V\Lambda V^*$ with $V \in \mathrm{U}(N)$ and
$\Lambda = \mathrm{diag}(\lambda)$, the rearranged q-LLG equation (`Eq. (3.1)`) is equivalent to
the diagonal Sylvester equation $(I + S) X - X S = D$ (`Eq. (3.3)`) for $X = V^*\dot{\rho} V$
(`Eq. (3.2)`) and $D = \frac{\mathrm{i}}{\hbar} V^* [\rho, H] V$. -/
theorem isQLLGStandardLHS_iff_isSylvesterSol {H : Matrix N N ℂ} {hbar κ : ℝ}
    {V : Matrix N N ℂ} {lam : N → ℝ} {ρ ρ_dot : Matrix N N ℂ}
    (hV : V ∈ Matrix.unitaryGroup N ℂ)
    (hρ : ρ = V * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Vᴴ) :
    IsQLLGStandardLHS H hbar κ ρ ρ_dot ↔
      IsSylvesterSol κ lam (sylvesterRHS H hbar V ρ) (Vᴴ * ρ_dot * V) := by
  have hV_star_mul : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hV_mul_star : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have h_conj_inj : ∀ A B : Matrix N N ℂ, A = B ↔ Vᴴ * A * V = Vᴴ * B * V := by
    intro A B
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    calc A = (V * Vᴴ) * A * (V * Vᴴ) := by simp [hV_mul_star]
      _ = V * (Vᴴ * A * V) * Vᴴ := by simp only [mul_assoc]
      _ = V * (Vᴴ * B * V) * Vᴴ := by rw [h]
      _ = (V * Vᴴ) * B * (V * Vᴴ) := by simp only [mul_assoc]
      _ = B := by simp [hV_mul_star]
  have h_smul_ρ : Vᴴ * ((Complex.I * (κ : ℂ)) • ρ) * V = -sylvesterDiagMat κ lam := by
    rw [hρ, sylvesterDiagMat_eq_neg_smul_diagonal, neg_neg]
    simp only [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc Vᴴ * (V * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Vᴴ) * V
      _ = (Vᴴ * V) * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * (Vᴴ * V) := by
        simp only [mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (lam i : ℂ)) := by
        simp [hV_star_mul]
  have h_lhs_conj :
      Vᴴ * ((1 - (Complex.I * (κ : ℂ)) • ρ) * ρ_dot +
        ρ_dot * ((Complex.I * (κ : ℂ)) • ρ)) * V =
      (1 + sylvesterDiagMat κ lam) * (Vᴴ * ρ_dot * V) -
        (Vᴴ * ρ_dot * V) * sylvesterDiagMat κ lam := by
    have h1 : Vᴴ * ((1 - (Complex.I * (κ : ℂ)) • ρ) * ρ_dot) * V =
        (Vᴴ * (1 - (Complex.I * (κ : ℂ)) • ρ) * V) * (Vᴴ * ρ_dot * V) := by
      calc Vᴴ * ((1 - (Complex.I * (κ : ℂ)) • ρ) * ρ_dot) * V
        _ = Vᴴ * (1 - (Complex.I * (κ : ℂ)) • ρ) * (1 * ρ_dot) * V := by
          simp only [one_mul, mul_assoc]
        _ = (Vᴴ * (1 - (Complex.I * (κ : ℂ)) • ρ) * V) * (Vᴴ * ρ_dot * V) := by
          rw [← hV_mul_star]
          simp only [mul_assoc]
    have h2 : Vᴴ * (ρ_dot * ((Complex.I * (κ : ℂ)) • ρ)) * V =
        (Vᴴ * ρ_dot * V) * (Vᴴ * ((Complex.I * (κ : ℂ)) • ρ) * V) := by
      calc Vᴴ * (ρ_dot * ((Complex.I * (κ : ℂ)) • ρ)) * V
        _ = Vᴴ * ρ_dot * (1 * ((Complex.I * (κ : ℂ)) • ρ)) * V := by
          simp only [one_mul, mul_assoc]
        _ = (Vᴴ * ρ_dot * V) * (Vᴴ * ((Complex.I * (κ : ℂ)) • ρ) * V) := by
          rw [← hV_mul_star]
          simp only [mul_assoc]
    have h3 : Vᴴ * (1 - (Complex.I * (κ : ℂ)) • ρ) * V = 1 + sylvesterDiagMat κ lam := by
      rw [mul_sub, sub_mul, mul_one, hV_star_mul, h_smul_ρ, sub_neg_eq_add]
    rw [mul_add, add_mul, h1, h2, h3, h_smul_ρ, mul_neg, ← sub_eq_add_neg]
  have h_rhs_conj :
      Vᴴ * ((Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆) * V = sylvesterRHS H hbar V ρ := by
    simp [sylvesterRHS_def]
  rw [isQLLGStandardLHS_iff, h_conj_inj, h_lhs_conj, h_rhs_conj, isSylvesterSol_iff]

/-- Entrywise evaluation of the left-hand side $(I + S) X - X S$ of the diagonal Sylvester
equation: $((I + S) X - X S)_{j\ell} = (1 + s_j - s_\ell) X_{j\ell}$. -/
theorem sylvesterLHS_apply (κ : ℝ) (lam : N → ℝ) (X : Matrix N N ℂ) (j ℓ : N) :
    ((1 + sylvesterDiagMat κ lam) * X - X * sylvesterDiagMat κ lam) j ℓ =
      sylvesterDenom κ lam j ℓ * X j ℓ := by
  have h_one_add : (1 : Matrix N N ℂ) + sylvesterDiagMat κ lam =
      Matrix.diagonal (fun i ↦ 1 + sylvesterDiagVec κ lam i) := by
    rw [← Matrix.diagonal_one, sylvesterDiagMat_def, Matrix.diagonal_add]
  rw [Matrix.sub_apply, h_one_add, sylvesterDiagMat_def, Matrix.diagonal_mul,
    Matrix.mul_diagonal, sylvesterDenom_apply]
  ring

/-- Column-wise decoupling of the diagonal Sylvester equation:
$(I + S) X - X S = D$ holds if and only if every column $\bm{x}_\ell$ solves
$(I + S - s_\ell I) \bm{x}_\ell = \bm{d}_\ell$. -/
theorem isSylvesterSol_iff_forall_col_mulVec {κ : ℝ} {lam : N → ℝ} {D X : Matrix N N ℂ} :
    IsSylvesterSol κ lam D X ↔
      ∀ ℓ : N, sylvesterCol κ lam ℓ *ᵥ (fun j ↦ X j ℓ) = fun j ↦ D j ℓ := by
  rw [isSylvesterSol_iff]
  constructor
  · intro hX ℓ
    ext j
    rw [sylvesterCol_eq_diagonal, Matrix.mulVec_diagonal, ← sylvesterLHS_apply κ lam X j ℓ, hX]
  · intro hcol
    ext j ℓ
    have hj := congrFun (hcol ℓ) j
    rw [sylvesterCol_eq_diagonal, Matrix.mulVec_diagonal] at hj
    rw [sylvesterLHS_apply, hj]

/-- Column-wise Eq. (3.4): the componentwise-division vector
$\bm{x}_\ell = \mathrm{cwd}(\bm{d}_\ell, \bm{e} + \bm{s} - s_\ell\bm{e})$ satisfies
$(I + S - s_\ell I) \bm{x}_\ell = \bm{d}_\ell$ for every $\ell \in N$. -/
theorem sylvesterCol_mulVec_cwd (κ : ℝ) (lam : N → ℝ) (D : Matrix N N ℂ) (ℓ : N) :
    (sylvesterCol κ lam ℓ) *ᵥ
      (cwd (fun j ↦ D j ℓ)
        (fun j ↦ 1 + sylvesterDiagVec κ lam j - sylvesterDiagVec κ lam ℓ)) =
      fun j ↦ D j ℓ := by
  ext j
  rw [sylvesterCol_eq_diagonal, Matrix.mulVec_diagonal, cwd_apply]
  exact mul_div_cancel₀ (D j ℓ) (sylvesterDenom_ne_zero κ lam j ℓ)

/-- The componentwise-division matrix `sylvesterSolMatrix κ lam D` solves the diagonal Sylvester
equation $(I + S) X - X S = D$. -/
theorem isSylvesterSol_sylvesterSolMatrix (κ : ℝ) (lam : N → ℝ) (D : Matrix N N ℂ) :
    IsSylvesterSol κ lam D (sylvesterSolMatrix κ lam D) := by
  rw [isSylvesterSol_iff]
  ext j ℓ
  rw [sylvesterLHS_apply, sylvesterSolMatrix_apply,
    mul_div_cancel₀ _ (sylvesterDenom_ne_zero κ lam j ℓ)]

/-- Any solution $X$ of the diagonal Sylvester equation $(I + S) X - X S = D$ is equal to
`sylvesterSolMatrix κ lam D`. -/
theorem eq_sylvesterSolMatrix_of_isSylvesterSol {κ : ℝ} {lam : N → ℝ} {D X : Matrix N N ℂ}
    (hX : IsSylvesterSol κ lam D X) :
    X = sylvesterSolMatrix κ lam D := by
  rw [isSylvesterSol_iff] at hX
  ext j ℓ
  rw [sylvesterSolMatrix_apply, eq_div_iff (sylvesterDenom_ne_zero κ lam j ℓ),
    mul_comm, ← sylvesterLHS_apply, hX]

/-- A matrix $X$ solves the diagonal Sylvester equation $(I + S) X - X S = D$ if and only if
$X = \mathrm{sylvesterSolMatrix}(\kappa, \lambda, D)$. -/
theorem isSylvesterSol_iff_eq_sylvesterSolMatrix {κ : ℝ} {lam : N → ℝ} {D X : Matrix N N ℂ} :
    IsSylvesterSol κ lam D X ↔ X = sylvesterSolMatrix κ lam D :=
  ⟨eq_sylvesterSolMatrix_of_isSylvesterSol, fun h ↦ h ▸ isSylvesterSol_sylvesterSolMatrix κ lam D⟩

/-- For any $\kappa \in \mathbb{R}$, eigenvalue vector $\lambda : N \to \mathbb{R}$, and right-hand
side $D \in M_N(\mathbb{C})$, there exists a unique matrix $X \in M_N(\mathbb{C})$ solving the
Sylvester equation $(I + S) X - X S = D$. -/
theorem existsUnique_isSylvesterSol (κ : ℝ) (lam : N → ℝ) (D : Matrix N N ℂ) :
    ∃! X : Matrix N N ℂ, IsSylvesterSol κ lam D X := by
  refine ⟨sylvesterSolMatrix κ lam D, isSylvesterSol_sylvesterSolMatrix κ lam D, ?_⟩
  intro X hX
  exact eq_sylvesterSolMatrix_of_isSylvesterSol hX

/-- Under a unitary spectral decomposition $\rho = V\Lambda V^*$ with $V \in \mathrm{U}(N)$ and
$\Lambda = \mathrm{diag}(\lambda)$, a rate matrix $\dot{\rho}$ satisfies the implicit q-LLG rate
equation if and only if $\dot{\rho} = V X V^* = \mathrm{qllgSpectraRHS}(H, \hbar, \kappa, V,
\lambda, \rho)$. -/
theorem isQLLGRate_iff_eq_qllgSpectraRHS {H : Matrix N N ℂ} {hbar κ : ℝ}
    {V : Matrix N N ℂ} {lam : N → ℝ} {ρ ρ_dot : Matrix N N ℂ}
    (hV : V ∈ Matrix.unitaryGroup N ℂ)
    (hρ_decomp : ρ = V * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Vᴴ) :
    IsQLLGRate H hbar κ ρ ρ_dot ↔ ρ_dot = qllgSpectraRHS H hbar κ V lam ρ := by
  have hV_star_mul : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hV_mul_star : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  rw [isQLLGRate_iff_isQLLGStandardLHS,
    isQLLGStandardLHS_iff_isSylvesterSol hV hρ_decomp,
    isSylvesterSol_iff_eq_sylvesterSolMatrix, qllgSpectraRHS_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc ρ_dot = (V * Vᴴ) * ρ_dot * (V * Vᴴ) := by simp [hV_mul_star]
      _ = V * (Vᴴ * ρ_dot * V) * Vᴴ := by simp only [mul_assoc]
      _ = V * sylvesterSolMatrix κ lam (sylvesterRHS H hbar V ρ) * Vᴴ := by rw [h]
  · rw [h]
    calc Vᴴ * (V * sylvesterSolMatrix κ lam (sylvesterRHS H hbar V ρ) * Vᴴ) * V
      _ = (Vᴴ * V) * sylvesterSolMatrix κ lam (sylvesterRHS H hbar V ρ) * (Vᴴ * V) := by
        simp only [mul_assoc]
      _ = sylvesterSolMatrix κ lam (sylvesterRHS H hbar V ρ) := by
        simp [hV_star_mul]

/-- If $\rho = V\,\mathrm{diag}(\lambda) V^*$ with $V \in \mathrm{U}(N)$, then `qllgSpectraRHS`
satisfies `IsQLLGRate H hbar κ ρ (qllgSpectraRHS H hbar κ V lam ρ)`. -/
theorem isQLLGRate_qllgSpectraRHS {H : Matrix N N ℂ} {hbar κ : ℝ}
    {V : Matrix N N ℂ} {lam : N → ℝ} {ρ : Matrix N N ℂ}
    (hV : V ∈ Matrix.unitaryGroup N ℂ)
    (hρ_decomp : ρ = V * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Vᴴ) :
    IsQLLGRate H hbar κ ρ (qllgSpectraRHS H hbar κ V lam ρ) :=
  (isQLLGRate_iff_eq_qllgSpectraRHS hV hρ_decomp).mpr rfl

/-- Under a unitary spectral decomposition $\rho = V\,\mathrm{diag}(\lambda) V^*$ with
$V \in \mathrm{U}(N)$, there exists a unique rate matrix $\dot{\rho}$ satisfying the implicit
q-LLG rate equation `IsQLLGRate H hbar κ ρ ρ_dot`. -/
theorem existsUnique_isQLLGRate {H : Matrix N N ℂ} {hbar κ : ℝ}
    {V : Matrix N N ℂ} {lam : N → ℝ} {ρ : Matrix N N ℂ}
    (hV : V ∈ Matrix.unitaryGroup N ℂ)
    (hρ_decomp : ρ = V * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Vᴴ) :
    ∃! ρ_dot : Matrix N N ℂ, IsQLLGRate H hbar κ ρ ρ_dot := by
  refine ⟨qllgSpectraRHS H hbar κ V lam ρ, isQLLGRate_qllgSpectraRHS hV hρ_decomp,
    fun _ h_rate ↦ (isQLLGRate_iff_eq_qllgSpectraRHS hV hρ_decomp).mp h_rate⟩

/-- **Basis-independence of the standard-form q-LLG right-hand side**: if
$\rho = V_1\,\mathrm{diag}(\lambda_1) V_1^* = V_2\,\mathrm{diag}(\lambda_2) V_2^*$ are any two
unitary spectral decompositions of $\rho$ (allowing arbitrary eigenvalue permutations or unitary
rotations within degenerate eigenspaces), then they yield the identical standard-form rate matrix
$V_1 X_1 V_1^* = V_2 X_2 V_2^*$. -/
theorem qllgSpectraRHS_eq_of_unitary_decomp {H : Matrix N N ℂ} {hbar κ : ℝ}
    {V₁ V₂ : Matrix N N ℂ} {lam₁ lam₂ : N → ℝ} {ρ : Matrix N N ℂ}
    (hV₁ : V₁ ∈ Matrix.unitaryGroup N ℂ)
    (hρ₁ : ρ = V₁ * Matrix.diagonal (fun i ↦ (lam₁ i : ℂ)) * V₁ᴴ)
    (hV₂ : V₂ ∈ Matrix.unitaryGroup N ℂ)
    (hρ₂ : ρ = V₂ * Matrix.diagonal (fun i ↦ (lam₂ i : ℂ)) * V₂ᴴ) :
    qllgSpectraRHS H hbar κ V₁ lam₁ ρ = qllgSpectraRHS H hbar κ V₂ lam₂ ρ :=
  (isQLLGRate_iff_eq_qllgSpectraRHS hV₂ hρ₂).mp (isQLLGRate_qllgSpectraRHS hV₁ hρ₁)

/-- Any matrix admitting a unitary spectral decomposition $\rho = V\,\mathrm{diag}(\lambda) V^*$
with real eigenvalues $\lambda : N \to \mathbb{R}$ is Hermitian. -/
theorem isHermitian_of_unitary_decomp {V : Matrix N N ℂ} {lam : N → ℝ} {ρ : Matrix N N ℂ}
    (hρ_decomp : ρ = V * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Vᴴ) :
    ρ.IsHermitian := by
  have h_diag : (Matrix.diagonal (fun i ↦ (lam i : ℂ))).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  rw [hρ_decomp, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, h_diag.eq, mul_assoc]

/-- Canonical standard-form q-LLG vector field $f(\rho) = V X V^*$ (`Eq. (3.5)`) on
$M_N(\mathbb{C})$, defined for Hermitian $\rho$ via its spectral
decomposition and extended by $0$ off the Hermitian subspace. -/
noncomputable def qllgVectorField (H : Matrix N N ℂ) (hbar κ : ℝ)
    (ρ : Matrix N N ℂ) : Matrix N N ℂ :=
  if hρ : ρ.IsHermitian then
    qllgSpectraRHS H hbar κ (hρ.eigenvectorUnitary : Matrix N N ℂ) hρ.eigenvalues ρ
  else 0

/-- Definitional expansion of `qllgVectorField`. -/
theorem qllgVectorField_def (H : Matrix N N ℂ) (hbar κ : ℝ) (ρ : Matrix N N ℂ) :
    qllgVectorField H hbar κ ρ =
      if hρ : ρ.IsHermitian then
        qllgSpectraRHS H hbar κ (hρ.eigenvectorUnitary : Matrix N N ℂ) hρ.eigenvalues ρ
      else 0 := by
  rfl

/-- For a Hermitian matrix $\rho$, `qllgVectorField` evaluates to `qllgSpectraRHS` in the
canonical eigenbasis of $\rho$. -/
theorem qllgVectorField_of_isHermitian (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ : Matrix N N ℂ} (hρ : ρ.IsHermitian) :
    qllgVectorField H hbar κ ρ =
      qllgSpectraRHS H hbar κ (hρ.eigenvectorUnitary : Matrix N N ℂ) hρ.eigenvalues ρ := by
  simp [qllgVectorField, hρ]

private theorem spectral_decomp_of_isHermitian {ρ : Matrix N N ℂ} (hρ : ρ.IsHermitian) :
    ρ = (hρ.eigenvectorUnitary : Matrix N N ℂ) *
      Matrix.diagonal (fun i ↦ (hρ.eigenvalues i : ℂ)) *
      (hρ.eigenvectorUnitary : Matrix N N ℂ)ᴴ := by
  have h_spec := hρ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h_spec
  exact h_spec

/-- For any unitary spectral decomposition $\rho = V\,\mathrm{diag}(\lambda) V^*$ with
$V \in \mathrm{U}(N)$ and $\lambda : N \to \mathbb{R}$, the canonical vector field
`qllgVectorField H hbar κ ρ` equals `qllgSpectraRHS H hbar κ V lam ρ`. -/
theorem qllgVectorField_eq_qllgSpectraRHS (H : Matrix N N ℂ) (hbar κ : ℝ)
    {V : Matrix N N ℂ} {lam : N → ℝ} {ρ : Matrix N N ℂ}
    (hV : V ∈ Matrix.unitaryGroup N ℂ)
    (hρ_decomp : ρ = V * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Vᴴ) :
    qllgVectorField H hbar κ ρ = qllgSpectraRHS H hbar κ V lam ρ := by
  have hρ : ρ.IsHermitian := isHermitian_of_unitary_decomp hρ_decomp
  rw [qllgVectorField_of_isHermitian H hbar κ hρ]
  exact qllgSpectraRHS_eq_of_unitary_decomp hρ.eigenvectorUnitary.prop
    (spectral_decomp_of_isHermitian hρ) hV hρ_decomp

/-- For any Hermitian matrix $\rho$, the standard-form vector field $f(\rho)$ satisfies the
implicit q-LLG rate equation `IsQLLGRate H hbar κ ρ (qllgVectorField H hbar κ ρ)`. -/
theorem isQLLGRate_qllgVectorField (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ : Matrix N N ℂ} (hρ : ρ.IsHermitian) :
    IsQLLGRate H hbar κ ρ (qllgVectorField H hbar κ ρ) := by
  rw [qllgVectorField_of_isHermitian H hbar κ hρ]
  exact isQLLGRate_qllgSpectraRHS hρ.eigenvectorUnitary.prop
    (spectral_decomp_of_isHermitian hρ)

/-- For any Hermitian matrix $\rho$ (in particular any `Matrix.IsDensityMatrix`), a rate matrix
$\dot{\rho}$ satisfies the implicit q-LLG rate equation `IsQLLGRate H hbar κ ρ ρ_dot` if and
only if $\dot{\rho} = \mathrm{qllgVectorField}(H, \hbar, \kappa, \rho)$ (`Eq. (3.5)`). -/
theorem isQLLGRate_iff_eq_qllgVectorField {H : Matrix N N ℂ} {hbar κ : ℝ}
    {ρ ρ_dot : Matrix N N ℂ} (hρ : ρ.IsHermitian) :
    IsQLLGRate H hbar κ ρ ρ_dot ↔ ρ_dot = qllgVectorField H hbar κ ρ := by
  rw [qllgVectorField_of_isHermitian H hbar κ hρ]
  exact isQLLGRate_iff_eq_qllgSpectraRHS hρ.eigenvectorUnitary.prop
    (spectral_decomp_of_isHermitian hρ)

/-- Standard-form ODE equivalence along trajectories (`Eq. (3.5)`): for any q-LLG trajectory
$\rho$ under a Hermitian Hamiltonian $H$ with Hermitian initial condition $\rho(0)$ (for instance,
a density matrix `(ρ 0).IsDensityMatrix`), the rate $\dot{\rho}(t)$ equals
`qllgVectorField H hbar κ (ρ t)` for every $t \in \mathbb{R}$. -/
theorem IsQLLGTrajectory.eq_qllgVectorField {H : Matrix N N ℂ} (hH : H.IsHermitian)
    {hbar κ : ℝ} {ρ ρ_dot : ℝ → Matrix N N ℂ} (h : IsQLLGTrajectory H hbar κ ρ ρ_dot)
    (hρ₀ : (ρ 0).IsHermitian) (t : ℝ) :
    ρ_dot t = qllgVectorField H hbar κ (ρ t) :=
  (isQLLGRate_iff_eq_qllgVectorField
    (isHermitian_of_isQLLGTrajectory hH h hρ₀ t)).mp (h.isQLLGRate t)

/-- Whenever the Hamiltonian $H$ is Hermitian, the standard-form q-LLG vector field
$f(\rho) = \mathrm{qllgVectorField}(H, \hbar, \kappa, \rho)$ is Hermitian for every matrix
$\rho \in M_N(\mathbb{C})$. -/
theorem isHermitian_qllgVectorField {H : Matrix N N ℂ} (hH : H.IsHermitian)
    (hbar κ : ℝ) (ρ : Matrix N N ℂ) :
    (qllgVectorField H hbar κ ρ).IsHermitian := by
  by_cases hρ : ρ.IsHermitian
  · rw [qllgVectorField_of_isHermitian H hbar κ hρ]
    exact isHermitian_qllgSpectraRHS hρ hH
  · simp [qllgVectorField, hρ, Matrix.isHermitian_zero]

/-- The trace of the standard-form q-LLG vector field vanishes identically:
$\mathrm{Tr}(f(\rho)) = 0$. -/
@[simp]
theorem trace_qllgVectorField (H : Matrix N N ℂ) (hbar κ : ℝ) (ρ : Matrix N N ℂ) :
    (qllgVectorField H hbar κ ρ).trace = 0 := by
  by_cases hρ : ρ.IsHermitian
  · rw [qllgVectorField_of_isHermitian H hbar κ hρ]
    exact trace_qllgSpectraRHS H hbar κ hρ.eigenvectorUnitary.prop hρ.eigenvalues ρ
  · simp [qllgVectorField, hρ]

/-- For every $k \in \mathbb{N}$ and every matrix $\rho \in M_N(\mathbb{C})$,
$\mathrm{Tr}(\rho^k f(\rho)) = 0$. -/
theorem trace_pow_mul_qllgVectorField (H : Matrix N N ℂ) (hbar κ : ℝ)
    (ρ : Matrix N N ℂ) (k : ℕ) :
    (ρ ^ k * qllgVectorField H hbar κ ρ).trace = 0 := by
  by_cases hρ : ρ.IsHermitian
  · exact (isQLLGRate_qllgVectorField H hbar κ hρ).trace_pow_mul_eq_zero k
  · simp [qllgVectorField, hρ]

/-- The standard-form q-LLG vector field $f(\rho)$ is trace-orthogonal to $\rho$:
$\mathrm{Tr}(\rho f(\rho)) = 0$. -/
@[simp]
theorem trace_mul_qllgVectorField (H : Matrix N N ℂ) (hbar κ : ℝ) (ρ : Matrix N N ℂ) :
    (ρ * qllgVectorField H hbar κ ρ).trace = 0 := by
  simpa only [pow_one] using trace_pow_mul_qllgVectorField H hbar κ ρ 1

/-- The standard-form q-LLG vector field $f(\rho)$ satisfies $\mathrm{Tr}(f(\rho)\rho) = 0$. -/
@[simp]
theorem trace_qllgVectorField_mul (H : Matrix N N ℂ) (hbar κ : ℝ) (ρ : Matrix N N ℂ) :
    (qllgVectorField H hbar κ ρ * ρ).trace = 0 := by
  rw [Matrix.trace_mul_comm, trace_mul_qllgVectorField]

end SylvesterMatrix

end Papers.arxiv_2506_19594
