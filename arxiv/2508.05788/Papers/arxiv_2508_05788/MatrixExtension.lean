module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho-Neto and Cesar E. T. Ledesma,
"There and Back Again: Revisiting the Failure of Concatenation in Mittag-Leffler Functions",
arXiv:2508.05788 (v1), https://arxiv.org/abs/2508.05788v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2508_05788/README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.MittagLeffler

import Papers.arxiv_2508_05788.SemigroupAbsence

/-!
# Matrix Extension of Semigroup Absence for Mittag-Leffler Functions

Formalizes Section 3 of Paulo M. Carvalho-Neto and Cesar E. T. Ledesma,
*"There and Back Again: Revisiting the Failure of Concatenation in Mittag-Leffler Functions"*
(`arXiv:2508.05788v1`).

## Main declarations

- `Papers.arxiv_2508_05788.mittagLefflerOne_smul_rpow_eq_conj_diagonal`: spectral representation
  $E_\alpha(t^\alpha A) = P \, \mathrm{diag}(E_\alpha(d_j t^\alpha)) \, P^{-1}$ for a
  similarity-diagonalized square real matrix $A$ with $P^{-1} A P = \mathrm{diag}(d)$ and
  $\alpha > 0$.
- `Papers.arxiv_2508_05788.mittagLefflerOne_smul_rpow_add_eq_mul_of_eq_one_or_eq_zero`:
  unconditional sufficiency of $\alpha = 1$ or $A = 0$ for the matrix concatenation identity
  $E_\alpha((t + s)^\alpha A) = E_\alpha(t^\alpha A) E_\alpha(s^\alpha A)$ on $t, s \ge 0$,
  for arbitrary square real matrices without requiring diagonalizability.
- `Papers.arxiv_2508_05788.mittagLefflerOne_smul_rpow_add_eq_mul_iff_of_isDiagonalizable`:
  general finite-index characterization showing that for any similarity-diagonalizable square real
  matrix $A$ and $\alpha \in (0, 1]$, matrix Mittag-Leffler concatenation holds on $[0, \infty)$ if
  and only if $\alpha = 1$ or $A = 0$.
- `Papers.arxiv_2508_05788.mittagLefflerOne_smul_rpow_add_eq_mul_iff`: specialization to
  $n \times n$ real diagonalizable matrices ($n \in \mathbb{N}$).
- `Papers.arxiv_2508_05788.isDiagonalizable_coupledDissipative_fin_two`,
  `Papers.arxiv_2508_05788.coupledDissipative_fin_two_mittagLefflerOne_witness`,
  `Papers.arxiv_2508_05788.isDiagonalizable_ones_fin_two_real`,
  `Papers.arxiv_2508_05788.ones_fin_two_mittagLefflerOne_witness`:
  concrete non-diagonal real symmetric $2 \times 2$ intended-domain witnesses (both invertible and
  singular rank-$1$) demonstrating failure of concatenation at $\alpha = 1 / 2$ and recovery of
  exponential concatenation at $\alpha = 1$.

## Source correspondence

* `Arxiv.tex` (`arXiv:2508.05788v1`, Section 3):
  - Spectral representation (`Arxiv.tex`, line 256):
    `Papers.arxiv_2508_05788.mittagLefflerOne_smul_rpow_eq_conj_diagonal`.
  - Unlabelled Corollary (`Arxiv.tex`, lines 258--268, equation `\label{202508041616}`):
    `Papers.arxiv_2508_05788.mittagLefflerOne_smul_rpow_add_eq_mul_iff`, together with the
    general finite-index characterization
    `Papers.arxiv_2508_05788.mittagLefflerOne_smul_rpow_add_eq_mul_iff_of_isDiagonalizable` and
    unconditional sufficiency
    `Papers.arxiv_2508_05788.mittagLefflerOne_smul_rpow_add_eq_mul_of_eq_one_or_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Matrix

abbrev IsDiagonalizable {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) : Prop :=
  PaperLib.Matrix.IsDiagonalizable A

end Matrix

namespace Papers.arxiv_2508_05788

/-! ### Matrix Mittag-Leffler Spectral Formula and Concatenation Criteria -/

/-- For a similarity-diagonalized square real matrix $A$ with $P^{-1} A P = \mathrm{diag}(d)$,
any $\alpha > 0$, and any $t \in \mathbb{R}$, the matrix Mittag-Leffler function satisfies
$E_\alpha(t^\alpha A) = P \, \mathrm{diag}(E_\alpha(d_j t^\alpha)) \, P^{-1}$. -/
theorem mittagLefflerOne_smul_rpow_eq_conj_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    {P : (Matrix m m ℝ)ˣ} {A : Matrix m m ℝ} {d : m → ℝ}
    (hP : (↑P⁻¹ : Matrix m m ℝ) * A * (P : Matrix m m ℝ) = Matrix.diagonal d)
    {α : ℝ} (hα : 0 < α) (t : ℝ) :
    NormedSpace.mittagLefflerOne α (t ^ α • A) =
      (P : Matrix m m ℝ) *
        (Matrix.diagonal fun j ↦ Real.mittagLefflerOne α (d j * t ^ α)) *
        (↑P⁻¹ : Matrix m m ℝ) :=
  Matrix.mittagLefflerOne_smul_eq_conj_diagonal hP hα (t ^ α)

/-- For any square real matrix $A$ (without assuming diagonalizability), if $\alpha = 1$ or
$A = 0$, then $t \mapsto E_\alpha(t^\alpha A)$ satisfies the concatenation identity
$E_\alpha((t + s)^\alpha A) = E_\alpha(t^\alpha A) E_\alpha(s^\alpha A)$ for all
$t, s \in [0, \infty)$. -/
theorem mittagLefflerOne_smul_rpow_add_eq_mul_of_eq_one_or_eq_zero {m : Type*} [Fintype m]
    [DecidableEq m] (A : Matrix m m ℝ) {α : ℝ} (h : α = 1 ∨ A = 0) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ),
      NormedSpace.mittagLefflerOne α ((t + s) ^ α • A) =
        NormedSpace.mittagLefflerOne α (t ^ α • A) *
          NormedSpace.mittagLefflerOne α (s ^ α • A) := by
  intro t _ s _
  rcases h with rfl | rfl
  · simp only [Real.rpow_one, NormedSpace.mittagLefflerOne_one, add_smul]
    exact Matrix.exp_add_of_commute (t • A) (s • A) (((Commute.refl A).smul_left t).smul_right s)
  · simp only [smul_zero, NormedSpace.mittagLefflerOne_zero, mul_one]

/-- For any finite-index similarity-diagonalizable square real matrix $A$ and any
$\alpha \in (0, 1]$, the matrix concatenation identity
$E_\alpha((t + s)^\alpha A) = E_\alpha(t^\alpha A) E_\alpha(s^\alpha A)$ holds for all
$t, s \in [0, \infty)$ if and only if either $\alpha = 1$ or $A = 0$. -/
theorem mittagLefflerOne_smul_rpow_add_eq_mul_iff_of_isDiagonalizable {m : Type*} [Fintype m]
    [DecidableEq m] {A : Matrix m m ℝ} (hA : A.IsDiagonalizable) {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) :
    (∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ),
      NormedSpace.mittagLefflerOne α ((t + s) ^ α • A) =
        NormedSpace.mittagLefflerOne α (t ^ α • A) *
          NormedSpace.mittagLefflerOne α (s ^ α • A)) ↔
      α = 1 ∨ A = 0 := by
  refine ⟨fun hmul ↦ ?_, fun h ↦ mittagLefflerOne_smul_rpow_add_eq_mul_of_eq_one_or_eq_zero A h⟩
  rcases eq_or_ne α 1 with rfl | hα_ne
  · exact Or.inl rfl
  · refine Or.inr ?_
    obtain ⟨P, d, hP⟩ := (PaperLib.Matrix.isDiagonalizable_iff A).mp hA
    have hd : d = 0 := by
      ext i
      have hentry : ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ),
          Real.mittagLefflerOne α (d i * (t + s) ^ α) =
            Real.mittagLefflerOne α (d i * t ^ α) *
              Real.mittagLefflerOne α (d i * s ^ α) := by
        intro t ht s hs
        have hconj := congrArg
          (fun M : Matrix m m ℝ ↦ (↑P⁻¹ : Matrix m m ℝ) * M * (P : Matrix m m ℝ)) (hmul t ht s hs)
        have hlhs : (↑P⁻¹ : Matrix m m ℝ) * NormedSpace.mittagLefflerOne α ((t + s) ^ α • A) *
            (P : Matrix m m ℝ) =
            Matrix.diagonal fun j ↦ Real.mittagLefflerOne α (d j * (t + s) ^ α) :=
          Matrix.mittagLefflerOne_smul_of_conj_eq_diagonal hP hα.1 ((t + s) ^ α)
        have hrhs : (↑P⁻¹ : Matrix m m ℝ) *
            (NormedSpace.mittagLefflerOne α (t ^ α • A) *
              NormedSpace.mittagLefflerOne α (s ^ α • A)) *
            (P : Matrix m m ℝ) =
            Matrix.diagonal fun j ↦
              Real.mittagLefflerOne α (d j * t ^ α) * Real.mittagLefflerOne α (d j * s ^ α) := by
          calc
            (↑P⁻¹ : Matrix m m ℝ) *
                (NormedSpace.mittagLefflerOne α (t ^ α • A) *
                  NormedSpace.mittagLefflerOne α (s ^ α • A)) *
                (P : Matrix m m ℝ) =
              ((↑P⁻¹ : Matrix m m ℝ) * NormedSpace.mittagLefflerOne α (t ^ α • A) *
                ((P : Matrix m m ℝ) * (↑P⁻¹ : Matrix m m ℝ))) *
                NormedSpace.mittagLefflerOne α (s ^ α • A) * (P : Matrix m m ℝ) := by
                  simp only [Matrix.mul_assoc, Units.mul_inv, mul_one]
            _ = ((↑P⁻¹ : Matrix m m ℝ) * NormedSpace.mittagLefflerOne α (t ^ α • A) *
                (P : Matrix m m ℝ)) *
                ((↑P⁻¹ : Matrix m m ℝ) * NormedSpace.mittagLefflerOne α (s ^ α • A) *
                  (P : Matrix m m ℝ)) := by
                  simp only [Matrix.mul_assoc]
            _ = (Matrix.diagonal fun j ↦ Real.mittagLefflerOne α (d j * t ^ α)) *
                (Matrix.diagonal fun j ↦ Real.mittagLefflerOne α (d j * s ^ α)) := by
                  rw [Matrix.mittagLefflerOne_smul_of_conj_eq_diagonal hP hα.1 (t ^ α),
                    Matrix.mittagLefflerOne_smul_of_conj_eq_diagonal hP hα.1 (s ^ α)]
            _ = Matrix.diagonal fun j ↦
                Real.mittagLefflerOne α (d j * t ^ α) * Real.mittagLefflerOne α (d j * s ^ α) :=
                  Matrix.diagonal_mul_diagonal _ _
        rw [hlhs, hrhs] at hconj
        have hdiag_ii := congrArg (fun M : Matrix m m ℝ ↦ M i i) hconj
        simpa only [Matrix.diagonal_apply_eq] using hdiag_ii
      exact ((mittagLefflerOne_mul_rpow_add_eq_mul_iff hα (d i)).mp hentry).resolve_left hα_ne
    calc
      A = (P : Matrix m m ℝ) * ((↑P⁻¹ : Matrix m m ℝ) * A * (P : Matrix m m ℝ)) *
          (↑P⁻¹ : Matrix m m ℝ) := by
        simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
      _ = (P : Matrix m m ℝ) * Matrix.diagonal d * (↑P⁻¹ : Matrix m m ℝ) := by rw [hP]
      _ = 0 := by simp [hd]

/-- Let $n \in \mathbb{N}$, let $A$ be a diagonalizable real $n \times n$ matrix, and let
$\alpha \in (0, 1]$. Then the functional equation
$E_\alpha((t + s)^\alpha A) = E_\alpha(t^\alpha A) E_\alpha(s^\alpha A)$ holds for all
$t, s \in [0, \infty)$ if and only if either $\alpha = 1$ or $A = 0$. -/
theorem mittagLefflerOne_smul_rpow_add_eq_mul_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsDiagonalizable) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    (∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ),
      NormedSpace.mittagLefflerOne α ((t + s) ^ α • A) =
        NormedSpace.mittagLefflerOne α (t ^ α • A) *
          NormedSpace.mittagLefflerOne α (s ^ α • A)) ↔
      α = 1 ∨ A = 0 :=
  mittagLefflerOne_smul_rpow_add_eq_mul_iff_of_isDiagonalizable hA hα

/-! ### Concrete Non-Diagonal Real Symmetric $2 \times 2$ Witnesses -/

/-- The coupled dissipative non-diagonal real symmetric $2 \times 2$ matrix
$\begin{pmatrix} -2 & 1 \\ 1 & -2 \end{pmatrix}$ is similarity diagonalizable over $\mathbb{R}$,
with eigenvalues $-1$ and $-3$. -/
theorem isDiagonalizable_coupledDissipative_fin_two :
    (Matrix.of ![![(-2 : ℝ), 1], ![1, -2]]).IsDiagonalizable := by
  refine (PaperLib.Matrix.isDiagonalizable_iff _).mpr ⟨⟨
    Matrix.of ![![(1 : ℝ), 1], ![1, -1]],
    Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, -1 / 2]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num⟩,
    ![(-1 : ℝ), -3], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Joint intended-domain witness on the coupled dissipative invertible non-diagonal real symmetric
$2 \times 2$ matrix $A = \begin{pmatrix} -2 & 1 \\ 1 & -2 \end{pmatrix}$: $A$ is nonzero,
non-diagonal, symmetric, invertible, and diagonalizable, while $E_\alpha(t^\alpha A)$ fails the
concatenation identity at $\alpha = 1 / 2 \in (0, 1]$ and satisfies it at $\alpha = 1$. -/
theorem coupledDissipative_fin_two_mittagLefflerOne_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-2 : ℝ), 1], ![1, -2]]
    A ≠ 0 ∧ ¬ A.IsDiag ∧ A.IsSymm ∧ IsUnit A.det ∧ A.IsDiagonalizable ∧
      (1 / 2 : ℝ) ∈ Set.Ioc 0 1 ∧
      (¬ ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ),
        NormedSpace.mittagLefflerOne (1 / 2) ((t + s) ^ (1 / 2 : ℝ) • A) =
          NormedSpace.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ) • A) *
            NormedSpace.mittagLefflerOne (1 / 2) (s ^ (1 / 2 : ℝ) • A)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ),
        NormedSpace.mittagLefflerOne 1 ((t + s) ^ (1 : ℝ) • A) =
          NormedSpace.mittagLefflerOne 1 (t ^ (1 : ℝ) • A) *
            NormedSpace.mittagLefflerOne 1 (s ^ (1 : ℝ) • A)) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-2 : ℝ), 1], ![1, -2]]
  have hne : A ≠ 0 := by
    intro h0
    have h01 : A 0 1 = 0 := by rw [h0]; rfl
    norm_num [A] at h01
  have hnotdiag : ¬ A.IsDiag := by
    intro hd
    have h01 : A 0 1 = 0 := hd (by decide)
    norm_num [A] at h01
  have hsymm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdet : IsUnit A.det := by
    refine IsUnit.mk0 _ ?_
    rw [Matrix.det_fin_two]
    norm_num [A]
  have hdiag : A.IsDiagonalizable := isDiagonalizable_coupledDissipative_fin_two
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hfail : ¬ ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ),
      NormedSpace.mittagLefflerOne (1 / 2) ((t + s) ^ (1 / 2 : ℝ) • A) =
        NormedSpace.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ) • A) *
          NormedSpace.mittagLefflerOne (1 / 2) (s ^ (1 / 2 : ℝ) • A) := by
    rw [mittagLefflerOne_smul_rpow_add_eq_mul_iff hdiag hmem]
    push Not
    exact ⟨by norm_num, hne⟩
  have hpass : ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ),
      NormedSpace.mittagLefflerOne 1 ((t + s) ^ (1 : ℝ) • A) =
        NormedSpace.mittagLefflerOne 1 (t ^ (1 : ℝ) • A) *
          NormedSpace.mittagLefflerOne 1 (s ^ (1 : ℝ) • A) :=
    (mittagLefflerOne_smul_rpow_add_eq_mul_iff hdiag ⟨zero_lt_one, le_rfl⟩).mpr (Or.inl rfl)
  exact ⟨hne, hnotdiag, hsymm, hdet, hdiag, hmem, hfail, hpass⟩

/-- The singular rank-$1$ non-diagonal real symmetric $2 \times 2$ all-ones matrix
$\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ is similarity diagonalizable over $\mathbb{R}$,
with eigenvalues $2$ and $0$. -/
theorem isDiagonalizable_ones_fin_two_real :
    (Matrix.of ![![(1 : ℝ), 1], ![1, 1]]).IsDiagonalizable := by
  refine (PaperLib.Matrix.isDiagonalizable_iff _).mpr ⟨⟨
    Matrix.of ![![(1 : ℝ), 1], ![1, -1]],
    Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, -1 / 2]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num⟩,
    ![(2 : ℝ), 0], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Singular rank-$1$ non-diagonal real symmetric witness on $M = \begin{pmatrix} 1 & 1 \\ 1 & 1
\end{pmatrix}$: although $M$ is singular ($\det M = 0$), it is nonzero, non-diagonal, symmetric,
and diagonalizable with a single nonzero eigenvalue $2$, which already breaks concatenation at
$\alpha = 1 / 2$. -/
theorem ones_fin_two_mittagLefflerOne_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
    M ≠ 0 ∧ ¬ M.IsDiag ∧ M.IsSymm ∧ M.det = 0 ∧ M.IsDiagonalizable ∧
      ¬ ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ),
        NormedSpace.mittagLefflerOne (1 / 2) ((t + s) ^ (1 / 2 : ℝ) • M) =
          NormedSpace.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ) • M) *
            NormedSpace.mittagLefflerOne (1 / 2) (s ^ (1 / 2 : ℝ) • M) := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
  have hne : M ≠ 0 := by
    intro h0
    have h01 : M 0 1 = 0 := by rw [h0]; rfl
    norm_num [M] at h01
  have hnotdiag : ¬ M.IsDiag := by
    intro hd
    have h01 : M 0 1 = 0 := hd (by decide)
    norm_num [M] at h01
  have hsymm : M.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdet : M.det = 0 := by
    rw [Matrix.det_fin_two]
    norm_num [M]
  have hdiag : M.IsDiagonalizable := isDiagonalizable_ones_fin_two_real
  have hfail : ¬ ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ),
      NormedSpace.mittagLefflerOne (1 / 2) ((t + s) ^ (1 / 2 : ℝ) • M) =
        NormedSpace.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ) • M) *
          NormedSpace.mittagLefflerOne (1 / 2) (s ^ (1 / 2 : ℝ) • M) := by
    rw [mittagLefflerOne_smul_rpow_add_eq_mul_iff hdiag ⟨by norm_num, by norm_num⟩]
    push Not
    exact ⟨by norm_num, hne⟩
  exact ⟨hne, hnotdiag, hsymm, hdet, hdiag, hfail⟩

end Papers.arxiv_2508_05788
