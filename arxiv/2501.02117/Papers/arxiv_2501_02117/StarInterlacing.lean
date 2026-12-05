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

public import Papers.arxiv_2501_02117.StarReduction
public import PaperLib.Analysis.Matrix.Interlacing

import Mathlib.Tactic.FinCases

/-!
# Weighted Orthonormal Block Diagonalization, Interlacing, and SLEM Reduction

This module formalizes the weighted orthonormal change of basis, exact block diagonalization of the
symmetrized friendship transition matrix and its deflated counterpart, Cauchy/Poincaré eigenvalue
interlacing between the star and friendship graphs, SLEM reduction (`eq:Eq201811023654`), and the
source discrepancy counterexamples (Section 4.1 `eq:20181011335` and `ArXiv_Format.tex` line
4828) of
Saber Jafarizadeh, *"Fastest mixing reversible Markov chain on friendship graph: Trade-off between
transition probabilities among friends and convergence rate"* (arXiv:2501.02117v1) in Lean under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_02117.orthLiftCol`, `orthFriendCol`, `orthLiftMat`, `orthFriendMat`,
  `orthBasisMat`, `orthBasisMat_transpose_mul_self`, `orthBasisMat_mul_transpose`: weighted
  orthonormal basis on `Fin (2 * m + 1)` adapting `eq:20181011335` to non-uniform $\pi$.
* `Papers.arxiv_2501_02117.orthBasisMat_conj_symmTransition`,
  `orthBasisMat_conj_deflatedSymmTransition`: exact block diagonalization into the star block
  and the diagonal matrix of `friendEigenvalue`s.
* `Papers.arxiv_2501_02117.star_interlaces_friendship`,
  `deflatedStar_interlaces_deflatedFriendship`, `slem_balancedFriendshipWeights_le_iff`,
  `slem_eq_starSlem_of_abs_friend_le`, `max_slem_star_friend`: eigenvalue interlacing and exact
  SLEM reduction (`eq:Eq201811023654`).
* `Papers.arxiv_2501_02117.erratum1a_unweighted_not_eigenvector`,
  `erratum1b_feasible`, `erratum1b_starSlem_eq`, `erratum1b_abs_friend_le`,
  `erratum1b_not_tightlyInterlaces`: genuine-carrier counterexamples to the unweighted basis claim
  (`eq:20181011335`) and the tight-interlacing claim (`ArXiv_Format.tex` line 4828).

## Source correspondence

* Section 4.1 (`\subsection{Interlacing}`), Eqs. `(eq:20181011335)`–`(eq:20181013903)` and
  `(eq:Eq201811023654)`: `orthLiftCol`, `orthFriendCol`, `orthBasisMat`,
  `orthBasisMat_conj_symmTransition`, `star_interlaces_friendship`,
  `slem_balancedFriendshipWeights_le_iff`, `slem_eq_starSlem_of_abs_friend_le`.

## Formalization Notes

* Eq. `(eq:20181011335)`: `unweightedFriendCol` fails to be an eigenvector or block-diagonalize
  `P` or `symmTransition` when $\pi_{2i-1} \ne \pi_{2i}$ (`erratum1a_unweighted_not_eigenvector`).
* Section 4.1 (`ArXiv_Format.tex` line 4828): $|\overline{s}_i| \le \mu(\boldsymbol{P}_0)$
  implies `slem π q = slem πS qS` (`slem_eq_starSlem_of_abs_friend_le`), NOT
  `Matrix.TightlyInterlaces` (`erratum1b_not_tightlyInterlaces`).
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace Papers.arxiv_2501_02117

/-! ### Weighted Orthonormal Basis on $\mathcal{F}_m$ -/

/-- Weighted orthonormal star-lift basis column $j \in \mathrm{Fin}(m + 1)$ in $\mathbb{R}^{2m+1}$:
$e_0$ for $j = 0$, and $(\sqrt{\pi_{2i-1}} e_{2i-1} + \sqrt{\pi_{2i}} e_{2i}) /
\sqrt{\pi_{2i-1} + \pi_{2i}}$ for $j = i + 1$. -/
noncomputable def orthLiftCol {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    Fin (m + 1) → Fin (2 * m + 1) → ℝ :=
  Fin.cases (Pi.single (0 : Fin (2 * m + 1)) 1) fun i ↦
    (Real.sqrt (π (bladeLeft i)) / Real.sqrt (π (bladeLeft i) + π (bladeRight i))) •
        Pi.single (bladeLeft i) 1 +
      (Real.sqrt (π (bladeRight i)) / Real.sqrt (π (bladeLeft i) + π (bladeRight i))) •
        Pi.single (bladeRight i) 1

/-- Weighted orthonormal friend-blade basis column $i \in \mathrm{Fin}(m)$ in
$\mathbb{R}^{2m+1}$: $(\sqrt{\pi_{2i}} e_{2i-1} - \sqrt{\pi_{2i-1}} e_{2i}) /
\sqrt{\pi_{2i-1} + \pi_{2i}}$. -/
noncomputable def orthFriendCol {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m) :
    Fin (2 * m + 1) → ℝ :=
  (Real.sqrt (π (bladeRight i)) / Real.sqrt (π (bladeLeft i) + π (bladeRight i))) •
      Pi.single (bladeLeft i) 1 -
    (Real.sqrt (π (bladeLeft i)) / Real.sqrt (π (bladeLeft i) + π (bladeRight i))) •
      Pi.single (bladeRight i) 1

/-- Definitional formula for `orthLiftCol`. -/
theorem orthLiftCol_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) : orthLiftCol π =
    Fin.cases (Pi.single (0 : Fin (2 * m + 1)) 1) fun i ↦
      (Real.sqrt (π (bladeLeft i)) / Real.sqrt (π (bladeLeft i) + π (bladeRight i))) •
          Pi.single (bladeLeft i) 1 +
        (Real.sqrt (π (bladeRight i)) / Real.sqrt (π (bladeLeft i) + π (bladeRight i))) •
          Pi.single (bladeRight i) 1 := by rfl

/-- Definitional formula for `orthFriendCol`. -/
theorem orthFriendCol_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m) : orthFriendCol π i =
    (Real.sqrt (π (bladeRight i)) / Real.sqrt (π (bladeLeft i) + π (bladeRight i))) •
        Pi.single (bladeLeft i) 1 -
      (Real.sqrt (π (bladeLeft i)) / Real.sqrt (π (bladeLeft i) + π (bladeRight i))) •
        Pi.single (bladeRight i) 1 := by rfl

@[simp, grind =]
theorem orthLiftCol_zero {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    orthLiftCol π 0 = Pi.single (0 : Fin (2 * m + 1)) 1 := by rfl

@[simp, grind =]
theorem orthLiftCol_succ {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m) :
    orthLiftCol π i.succ =
      (Real.sqrt (π (bladeLeft i)) / Real.sqrt (π (bladeLeft i) + π (bladeRight i))) •
          Pi.single (bladeLeft i) 1 +
        (Real.sqrt (π (bladeRight i)) / Real.sqrt (π (bladeLeft i) + π (bladeRight i))) •
          Pi.single (bladeRight i) 1 := by rfl

@[simp, grind =]
theorem orthLiftCol_succ_apply_zero {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m) :
    orthLiftCol π i.succ 0 = 0 := by
  simp [orthLiftCol_succ, (bladeLeft_ne_zero i).symm, (bladeRight_ne_zero i).symm]

@[simp, grind =]
theorem orthLiftCol_succ_apply_bladeLeft {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m) :
    orthLiftCol π i.succ (bladeLeft i) =
      Real.sqrt (π (bladeLeft i)) / Real.sqrt (π (bladeLeft i) + π (bladeRight i)) := by
  simp [orthLiftCol_succ, (bladeLeft_ne_bladeRight i).symm]

@[simp, grind =]
theorem orthLiftCol_succ_apply_bladeRight {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m) :
    orthLiftCol π i.succ (bladeRight i) =
      Real.sqrt (π (bladeRight i)) / Real.sqrt (π (bladeLeft i) + π (bladeRight i)) := by
  simp [orthLiftCol_succ, bladeLeft_ne_bladeRight i]

@[simp, grind =]
theorem orthFriendCol_apply_zero {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m) :
    orthFriendCol π i 0 = 0 := by
  simp [orthFriendCol_def, (bladeLeft_ne_zero i).symm, (bladeRight_ne_zero i).symm]

@[simp, grind =]
theorem orthFriendCol_apply_bladeLeft {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m) :
    orthFriendCol π i (bladeLeft i) =
      Real.sqrt (π (bladeRight i)) / Real.sqrt (π (bladeLeft i) + π (bladeRight i)) := by
  simp [orthFriendCol_def, (bladeLeft_ne_bladeRight i).symm]

@[simp, grind =]
theorem orthFriendCol_apply_bladeRight {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m) :
    orthFriendCol π i (bladeRight i) =
      -(Real.sqrt (π (bladeLeft i)) / Real.sqrt (π (bladeLeft i) + π (bladeRight i))) := by
  simp [orthFriendCol_def, bladeLeft_ne_bladeRight i]

private theorem orthLiftCol_succ_apply_bladeLeft_of_ne {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    {i j : Fin m} (hij : i ≠ j) : orthLiftCol π i.succ (bladeLeft j) = 0 := by
  simp [orthLiftCol_succ, bladeLeft_inj.not.mpr hij, bladeRight_ne_bladeLeft_of_all i j]

private theorem orthLiftCol_succ_apply_bladeRight_of_ne {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    {i j : Fin m} (hij : i ≠ j) : orthLiftCol π i.succ (bladeRight j) = 0 := by
  simp [orthLiftCol_succ, bladeLeft_ne_bladeRight_of_all i j, bladeRight_inj.not.mpr hij]

private theorem orthFriendCol_apply_bladeLeft_of_ne {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    {i j : Fin m} (hij : i ≠ j) : orthFriendCol π i (bladeLeft j) = 0 := by
  simp [orthFriendCol_def, bladeLeft_inj.not.mpr hij, bladeRight_ne_bladeLeft_of_all i j]

private theorem orthFriendCol_apply_bladeRight_of_ne {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    {i j : Fin m} (hij : i ≠ j) : orthFriendCol π i (bladeRight j) = 0 := by
  simp [orthFriendCol_def, bladeLeft_ne_bladeRight_of_all i j, bladeRight_inj.not.mpr hij]

/-- Matrix `orthLiftMat π` whose columns are `orthLiftCol π`. -/
noncomputable def orthLiftMat {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    Matrix (Fin (2 * m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun u j ↦ orthLiftCol π j u

/-- Matrix `orthFriendMat π` whose columns are `orthFriendCol π`. -/
noncomputable def orthFriendMat {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    Matrix (Fin (2 * m + 1)) (Fin m) ℝ :=
  Matrix.of fun u i ↦ orthFriendCol π i u

/-- Combined orthogonal basis matrix `[orthLiftMat π | orthFriendMat π]` indexed by
`Fin (m + 1) ⊕ Fin m`. -/
noncomputable def orthBasisMat {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    Matrix (Fin (2 * m + 1)) (Fin (m + 1) ⊕ Fin m) ℝ :=
  Matrix.of fun u s ↦ Sum.elim (orthLiftCol π) (orthFriendCol π) s u

/-- Definitional formula for `orthLiftMat`. -/
theorem orthLiftMat_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    orthLiftMat π = Matrix.of fun u j ↦ orthLiftCol π j u := by rfl

/-- Definitional formula for `orthFriendMat`. -/
theorem orthFriendMat_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    orthFriendMat π = Matrix.of fun u i ↦ orthFriendCol π i u := by rfl

/-- Definitional formula for `orthBasisMat`. -/
theorem orthBasisMat_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    orthBasisMat π = Matrix.of fun u s ↦ Sum.elim (orthLiftCol π) (orthFriendCol π) s u := by rfl

@[simp, grind =]
theorem orthLiftMat_apply {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (u : Fin (2 * m + 1))
    (j : Fin (m + 1)) : orthLiftMat π u j = orthLiftCol π j u := by rfl

@[simp, grind =]
theorem orthFriendMat_apply {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (u : Fin (2 * m + 1)) (i : Fin m) :
    orthFriendMat π u i = orthFriendCol π i u := by rfl

@[simp, grind =]
theorem orthBasisMat_apply_inl {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (u : Fin (2 * m + 1))
    (j : Fin (m + 1)) : orthBasisMat π u (Sum.inl j) = orthLiftCol π j u := by rfl

@[simp, grind =]
theorem orthBasisMat_apply_inr {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (u : Fin (2 * m + 1))
    (i : Fin m) : orthBasisMat π u (Sum.inr i) = orthFriendCol π i u := by rfl

private theorem orthLiftCol_dotProduct {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m)
    (w : Fin (2 * m + 1) → ℝ) :
    orthLiftCol π i.succ ⬝ᵥ w =
      (Real.sqrt (π (bladeLeft i)) / Real.sqrt (π (bladeLeft i) + π (bladeRight i))) *
          w (bladeLeft i) +
        (Real.sqrt (π (bladeRight i)) / Real.sqrt (π (bladeLeft i) + π (bladeRight i))) *
          w (bladeRight i) := by
  rw [orthLiftCol_succ, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    single_dotProduct, single_dotProduct, one_mul, one_mul]

private theorem orthFriendCol_dotProduct {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m)
    (w : Fin (2 * m + 1) → ℝ) :
    orthFriendCol π i ⬝ᵥ w =
      (Real.sqrt (π (bladeRight i)) / Real.sqrt (π (bladeLeft i) + π (bladeRight i))) *
          w (bladeLeft i) -
        (Real.sqrt (π (bladeLeft i)) / Real.sqrt (π (bladeLeft i) + π (bladeRight i))) *
          w (bladeRight i) := by
  rw [orthFriendCol_def, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    single_dotProduct, single_dotProduct, one_mul, one_mul]

/-- The columns of `orthLiftMat π` are orthonormal: `(orthLiftMat π)ᵀ * orthLiftMat π = 1`. -/
theorem orthLiftMat_transpose_mul_self {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) :
    (orthLiftMat π)ᵀ * orthLiftMat π = 1 := by
  ext a b
  change orthLiftCol π a ⬝ᵥ orthLiftCol π b = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) a b
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
  · rw [orthLiftCol_zero, single_dotProduct, one_mul, Pi.single_eq_same, Matrix.one_apply_eq]
  · rw [orthLiftCol_zero, single_dotProduct, one_mul, orthLiftCol_succ_apply_zero,
      Matrix.one_apply_ne (Fin.succ_ne_zero j).symm]
  · rw [orthLiftCol_dotProduct, orthLiftCol_zero, Pi.single_eq_of_ne (bladeLeft_ne_zero i),
      Pi.single_eq_of_ne (bladeRight_ne_zero i), mul_zero, mul_zero, add_zero,
      Matrix.one_apply_ne (Fin.succ_ne_zero i)]
  · rw [orthLiftCol_dotProduct]
    by_cases hij : i = j
    · subst hij
      simp only [orthLiftCol_succ_apply_bladeLeft, orthLiftCol_succ_apply_bladeRight,
        Matrix.one_apply_eq]
      have hsum_pos : 0 < π (bladeLeft i) + π (bladeRight i) :=
        add_pos (hπ.pos _) (hπ.pos _)
      have hsq : Real.sqrt (π (bladeLeft i) + π (bladeRight i)) ≠ 0 :=
        (Real.sqrt_pos.mpr hsum_pos).ne'
      field_simp [hsq]
      rw [Real.sq_sqrt (hπ.nonneg _), Real.sq_sqrt (hπ.nonneg _), Real.sq_sqrt hsum_pos.le]
    · simp [orthLiftCol_succ_apply_bladeLeft_of_ne π (Ne.symm hij),
        orthLiftCol_succ_apply_bladeRight_of_ne π (Ne.symm hij),
        Matrix.one_apply_ne (Fin.succ_injective _ |>.ne hij)]

/-- The columns of `orthFriendMat π` are orthonormal: `(orthFriendMat π)ᵀ * orthFriendMat π = 1`.
-/
theorem orthFriendMat_transpose_mul_self {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) :
    (orthFriendMat π)ᵀ * orthFriendMat π = 1 := by
  ext i j
  change orthFriendCol π i ⬝ᵥ orthFriendCol π j = (1 : Matrix (Fin m) (Fin m) ℝ) i j
  rw [orthFriendCol_dotProduct]
  by_cases hij : i = j
  · subst hij
    simp only [orthFriendCol_apply_bladeLeft, orthFriendCol_apply_bladeRight, Matrix.one_apply_eq]
    have hsum_pos : 0 < π (bladeLeft i) + π (bladeRight i) := add_pos (hπ.pos _) (hπ.pos _)
    have hsq : Real.sqrt (π (bladeLeft i) + π (bladeRight i)) ≠ 0 :=
      (Real.sqrt_pos.mpr hsum_pos).ne'
    field_simp [hsq]
    rw [Real.sq_sqrt (hπ.nonneg _), Real.sq_sqrt (hπ.nonneg _), Real.sq_sqrt hsum_pos.le]
    ring
  · simp [orthFriendCol_apply_bladeLeft_of_ne π (Ne.symm hij),
      orthFriendCol_apply_bladeRight_of_ne π (Ne.symm hij), Matrix.one_apply_ne hij]

/-- `orthLiftMat π` and `orthFriendMat π` are mutually orthogonal:
`(orthLiftMat π)ᵀ * orthFriendMat π = 0`. -/
theorem orthLiftMat_transpose_mul_orthFriendMat {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    (orthLiftMat π)ᵀ * orthFriendMat π = 0 := by
  ext a j
  change orthLiftCol π a ⬝ᵥ orthFriendCol π j = 0
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
  · rw [orthLiftCol_zero, single_dotProduct, one_mul, orthFriendCol_apply_zero]
  · rw [orthLiftCol_dotProduct]
    by_cases hij : i = j
    · subst hij
      simp only [orthFriendCol_apply_bladeLeft, orthFriendCol_apply_bladeRight]
      ring
    · simp [orthFriendCol_apply_bladeLeft_of_ne π (Ne.symm hij),
        orthFriendCol_apply_bladeRight_of_ne π (Ne.symm hij)]

/-- `orthFriendMat π` and `orthLiftMat π` are mutually orthogonal:
`(orthFriendMat π)ᵀ * orthLiftMat π = 0`. -/
theorem orthFriendMat_transpose_mul_orthLiftMat {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    (orthFriendMat π)ᵀ * orthLiftMat π = 0 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_zero, orthLiftMat_transpose_mul_orthFriendMat]

/-- `orthBasisMat π` has orthonormal columns: `(orthBasisMat π)ᵀ * orthBasisMat π = 1`. -/
theorem orthBasisMat_transpose_mul_self {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) :
    (orthBasisMat π)ᵀ * orthBasisMat π = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rcases s with i | i <;> rcases t with j | j
  · have h := congrFun (congrFun (orthLiftMat_transpose_mul_self hπ) i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  · have h := congrFun (congrFun (orthLiftMat_transpose_mul_orthFriendMat π) i) j
    simpa [Matrix.mul_apply] using h
  · have h := congrFun (congrFun (orthFriendMat_transpose_mul_orthLiftMat π) i) j
    simpa [Matrix.mul_apply] using h
  · have h := congrFun (congrFun (orthFriendMat_transpose_mul_self hπ) i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- `orthBasisMat π` is orthogonal on the right as well: `orthBasisMat π * (orthBasisMat π)ᵀ = 1`.
-/
theorem orthBasisMat_mul_transpose {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) :
    orthBasisMat π * (orthBasisMat π)ᵀ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv
    ((finSumFinEquiv.trans (finCongr (show (m + 1) + m = 2 * m + 1 by omega))).symm)).mpr
    (orthBasisMat_transpose_mul_self hπ)

/-! ### Exact Block Diagonalization of `symmTransition` and `deflatedSymmTransition` -/

/-- Exact factorization
`orthLiftMat π = diagSqrtPi π * liftMat m * diagInvSqrtPi (starEquilibria π)`. -/
theorem orthLiftMat_eq_diagSqrtPi_mul_liftMat {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) :
    orthLiftMat π = diagSqrtPi π * liftMat m * diagInvSqrtPi (starEquilibria π) := by
  ext u j
  rw [orthLiftMat_apply, diagSqrtPi_def, diagInvSqrtPi_def, Matrix.mul_assoc, diagonal_mul,
    mul_diagonal]
  rcases eq_center_or_bladeLeft_or_bladeRight u with rfl | ⟨⟨k, rfl⟩ | ⟨k, rfl⟩⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · rw [centerVertex_eq_zero, orthLiftCol_zero, Pi.single_eq_same, liftMat_apply,
      ite_eq_left_iff.mpr (by simp), starEquilibria_zero, one_mul,
      mul_inv_cancel₀ (hπ.sqrt_ne_zero 0)]
  · rw [centerVertex_eq_zero, orthLiftCol_succ_apply_zero, liftMat_apply,
      ite_eq_right_iff.mpr (by simp), zero_mul, mul_zero]
  · rw [orthLiftCol_zero, Pi.single_eq_of_ne (bladeLeft_ne_zero k), liftMat_apply,
      ite_eq_right_iff.mpr (by simp [bladeLeft_val]), zero_mul, mul_zero]
  · by_cases hki : k = i
    · subst hki
      rw [orthLiftCol_succ_apply_bladeLeft, liftMat_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [bladeLeft_val]; omega) h),
        one_mul, starEquilibria_succ, div_eq_mul_inv]
    · rw [orthLiftCol_succ_apply_bladeLeft_of_ne π (Ne.symm hki), liftMat_apply,
        ite_eq_right_iff.mpr (by simp [bladeLeft_val]; omega), zero_mul, mul_zero]
  · rw [orthLiftCol_zero, Pi.single_eq_of_ne (bladeRight_ne_zero k), liftMat_apply,
      ite_eq_right_iff.mpr (by simp [bladeRight_val]), zero_mul, mul_zero]
  · by_cases hki : k = i
    · subst hki
      rw [orthLiftCol_succ_apply_bladeRight, liftMat_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [bladeRight_val]; omega) h),
        one_mul, starEquilibria_succ, div_eq_mul_inv]
    · rw [orthLiftCol_succ_apply_bladeRight_of_ne π (Ne.symm hki), liftMat_apply,
        ite_eq_right_iff.mpr (by simp [bladeRight_val]; omega), zero_mul, mul_zero]

/-- Matrix intertwining identity for the symmetrized transition matrix:
`symmTransition π q * orthLiftMat π = orthLiftMat π * symmTransition πS qS`. -/
theorem symmTransition_mul_orthLiftMat {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (qFriend μ : Fin m → ℝ) :
    symmTransition π (balancedFriendshipWeights π qFriend μ) * orthLiftMat π =
      orthLiftMat π *
        symmTransition (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) := by
  let q := balancedFriendshipWeights π qFriend μ
  let πS := starEquilibria π
  have hπS : IsPositiveDist πS := isPositiveDist_starEquilibria hπ
  have hLift := liftMat_mul_starTransition_eq hπ (isSymm_balancedFriendshipWeights π qFriend μ)
    (fun u v ↦ balancedFriendshipWeights_zero_of_not_adj π qFriend μ)
    (hasBalancedSpokeRatios_balancedFriendshipWeights hπ qFriend μ)
  have hspoke : spokeRate π q = μ := funext (spokeRate_balancedFriendshipWeights hπ qFriend μ)
  rw [hspoke] at hLift
  rw [← symmTransition_eq_conj hπ q, ← symmTransition_eq_conj hπS,
    orthLiftMat_eq_diagSqrtPi_mul_liftMat hπ]
  calc
    (diagSqrtPi π * transitionMatrix π q * diagInvSqrtPi π) *
        (diagSqrtPi π * liftMat m * diagInvSqrtPi πS)
        = diagSqrtPi π * (transitionMatrix π q * (diagInvSqrtPi π * diagSqrtPi π) * liftMat m) *
            diagInvSqrtPi πS := by simp only [Matrix.mul_assoc]
    _ = diagSqrtPi π * (transitionMatrix π q * liftMat m) * diagInvSqrtPi πS := by
        rw [diagInvSqrtPi_mul_diagSqrtPi hπ, Matrix.mul_one]
    _ = diagSqrtPi π * (liftMat m * transitionMatrix πS (starWeightMatrix πS μ)) *
          diagInvSqrtPi πS := by rw [← hLift]
    _ = diagSqrtPi π * liftMat m * ((diagInvSqrtPi πS * diagSqrtPi πS) *
          transitionMatrix πS (starWeightMatrix πS μ) * diagInvSqrtPi πS) := by
        rw [diagInvSqrtPi_mul_diagSqrtPi hπS, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = (diagSqrtPi π * liftMat m * diagInvSqrtPi πS) *
          (diagSqrtPi πS * transitionMatrix πS (starWeightMatrix πS μ) * diagInvSqrtPi πS) := by
        simp only [Matrix.mul_assoc]

/-- Exact block-compression of `symmTransition π q` onto the lifted star subspace:
`(orthLiftMat π)ᵀ * symmTransition π q * orthLiftMat π = symmTransition πS qS`. -/
theorem orthLiftMat_transpose_mul_symmTransition_mul {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (qFriend μ : Fin m → ℝ) :
    (orthLiftMat π)ᵀ * symmTransition π (balancedFriendshipWeights π qFriend μ) *
        orthLiftMat π =
      symmTransition (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) := by
  rw [Matrix.mul_assoc, symmTransition_mul_orthLiftMat hπ qFriend μ, ← Matrix.mul_assoc,
    orthLiftMat_transpose_mul_self hπ, Matrix.one_mul]

/-- Each weighted friend-blade basis vector `orthFriendCol π i` is an eigenvector of
`symmTransition π (balancedFriendshipWeights π qFriend μ)` with eigenvalue `friendEigenvalue π q i`.
-/
theorem symmTransition_mulVec_orthFriendCol {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (qFriend μ : Fin m → ℝ) (i : Fin m) :
    symmTransition π (balancedFriendshipWeights π qFriend μ) *ᵥ orthFriendCol π i =
      friendEigenvalue π (balancedFriendshipWeights π qFriend μ) i • orthFriendCol π i := by
  let q := balancedFriendshipWeights π qFriend μ
  let L := bladeLeft i
  let R := bladeRight i
  let S := π L + π R
  have hS_pos : 0 < S := add_pos (hπ.pos L) (hπ.pos R)
  have hsqS_ne : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
  let y : Fin (2 * m + 1) → ℝ := diagInvSqrtPi π *ᵥ orthFriendCol π i
  have hyL : y L = Real.sqrt (π R) / (Real.sqrt (π L) * Real.sqrt S) := by
    simp only [y, diagInvSqrtPi_def, mulVec_diagonal, L, R, S, orthFriendCol_apply_bladeLeft]
    ring
  have hyR : y R = -(Real.sqrt (π L) / (Real.sqrt (π R) * Real.sqrt S)) := by
    simp only [y, diagInvSqrtPi_def, mulVec_diagonal, L, R, S, orthFriendCol_apply_bladeRight]
    ring
  have hy0 : y 0 = 0 := by
    simp [y, diagInvSqrtPi_def, mulVec_diagonal, orthFriendCol_apply_zero]
  have hy_neL : ∀ k : Fin m, k ≠ i → y (bladeLeft k) = 0 := fun k hki ↦ by
    simp [y, diagInvSqrtPi_def, mulVec_diagonal, orthFriendCol_apply_bladeLeft_of_ne π hki.symm]
  have hy_neR : ∀ k : Fin m, k ≠ i → y (bladeRight k) = 0 := fun k hki ↦ by
    simp [y, diagInvSqrtPi_def, mulVec_diagonal, orthFriendCol_apply_bladeRight_of_ne π hki.symm]
  have hLy0 : (symmLaplacian q *ᵥ y) 0 = 0 := by
    rw [symmLaplacian_mulVec_apply, sum_fin_two_mul_add_one]
    simp only [centerVertex_eq_zero, hy0, sub_self, mul_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · simp only [zero_sub, q, balancedFriendshipWeights_zero_bladeLeft,
        balancedFriendshipWeights_zero_bladeRight, hyL, hyR, L, R]
      have hL := hπ.sqrt_ne_zero (bladeLeft i)
      have hR := hπ.sqrt_ne_zero (bladeRight i)
      field_simp [hL, hR, hsqS_ne]
      rw [Real.sq_sqrt (hπ.nonneg _), Real.sq_sqrt (hπ.nonneg _)]
      ring
    · intro k _ hki
      simp [hy_neL k hki, hy_neR k hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hLy_neL : ∀ k : Fin m, k ≠ i → (symmLaplacian q *ᵥ y) (bladeLeft k) = 0 := fun k hki ↦ by
    rw [symmLaplacian_mulVec_apply, sum_fin_two_mul_add_one]
    simp only [centerVertex_eq_zero, hy_neL k hki, hy0, sub_zero, zero_sub, mul_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · have h1 : q (bladeLeft k) L = 0 := balancedFriendshipWeights_zero_of_not_adj _ _ _ (by
        rw [friendshipGraph_adj_bladeLeft_iff]; rintro (h | h)
        · exact bladeLeft_ne_zero i h
        · exact bladeLeft_ne_bladeRight_of_all i k h)
      have h2 : q (bladeLeft k) R = 0 := balancedFriendshipWeights_zero_of_not_adj _ _ _ (by
        rw [friendshipGraph_adj_bladeLeft_iff]; rintro (h | h)
        · exact bladeRight_ne_zero i h
        · exact hki (bladeRight_injective m h.symm))
      simp [L, R, h1, h2]
    · intro j _ hji
      simp [hy_neL j hji, hy_neR j hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hLy_neR : ∀ k : Fin m, k ≠ i → (symmLaplacian q *ᵥ y) (bladeRight k) = 0 := fun k hki ↦ by
    rw [symmLaplacian_mulVec_apply, sum_fin_two_mul_add_one]
    simp only [centerVertex_eq_zero, hy_neR k hki, hy0, sub_zero, zero_sub, mul_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · have h1 : q (bladeRight k) L = 0 := balancedFriendshipWeights_zero_of_not_adj _ _ _ (by
        rw [friendshipGraph_adj_bladeRight_iff]; rintro (h | h)
        · exact bladeLeft_ne_zero i h
        · exact hki (bladeLeft_injective m h.symm))
      have h2 : q (bladeRight k) R = 0 := balancedFriendshipWeights_zero_of_not_adj _ _ _ (by
        rw [friendshipGraph_adj_bladeRight_iff]; rintro (h | h)
        · exact bladeRight_ne_zero i h
        · exact bladeRight_ne_bladeLeft_of_all i k h)
      simp [L, R, h1, h2]
    · intro j _ hji
      simp [hy_neL j hji, hy_neR j hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hLyL : (symmLaplacian q *ᵥ y) L = μ i * π L * y L + qFriend i * (y L - y R) := by
    rw [symmLaplacian_mulVec_apply, sum_fin_two_mul_add_one]
    have h0 : q L (centerVertex m) * (y L - y (centerVertex m)) = μ i * π L * y L := by
      simp [centerVertex_eq_zero, hy0, q, L]
    rw [h0, add_right_inj, Finset.sum_eq_single i]
    · simp [L, R, q]
    · intro j _ hji
      have h1 : q L (bladeLeft j) = 0 := balancedFriendshipWeights_zero_of_not_adj _ _ _ (by
        rw [friendshipGraph_adj_bladeLeft_iff]; rintro (h | h)
        · exact bladeLeft_ne_zero j h
        · exact bladeLeft_ne_bladeRight_of_all j i h)
      have h2 : q L (bladeRight j) = 0 := balancedFriendshipWeights_zero_of_not_adj _ _ _ (by
        rw [friendshipGraph_adj_bladeLeft_iff]; rintro (h | h)
        · exact bladeRight_ne_zero j h
        · exact hji (bladeRight_injective m h))
      simp [L, h1, h2]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hLyR : (symmLaplacian q *ᵥ y) R = μ i * π R * y R + qFriend i * (y R - y L) := by
    rw [symmLaplacian_mulVec_apply, sum_fin_two_mul_add_one]
    have h0 : q R (centerVertex m) * (y R - y (centerVertex m)) = μ i * π R * y R := by
      simp [centerVertex_eq_zero, hy0, q, R]
    rw [h0, add_right_inj, Finset.sum_eq_single i]
    · simp [L, R, q]
    · intro j _ hji
      have h1 : q R (bladeLeft j) = 0 := balancedFriendshipWeights_zero_of_not_adj _ _ _ (by
        rw [friendshipGraph_adj_bladeRight_iff]; rintro (h | h)
        · exact bladeLeft_ne_zero j h
        · exact hji (bladeLeft_injective m h))
      have h2 : q R (bladeRight j) = 0 := balancedFriendshipWeights_zero_of_not_adj _ _ _ (by
        rw [friendshipGraph_adj_bladeRight_iff]; rintro (h | h)
        · exact bladeRight_ne_zero j h
        · exact bladeRight_ne_bladeLeft_of_all j i h)
      simp [R, h1, h2]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [symmTransition_def, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  change orthFriendCol π i - diagInvSqrtPi π *ᵥ (symmLaplacian q *ᵥ y) =
    friendEigenvalue π q i • orthFriendCol π i
  ext u
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, diagInvSqrtPi_def, mulVec_diagonal,
    friendEigenvalue_balancedFriendshipWeights hπ]
  rcases eq_center_or_bladeLeft_or_bladeRight u with rfl | ⟨⟨k, rfl⟩ | ⟨k, rfl⟩⟩
  · simp [centerVertex_eq_zero, hLy0]
  · by_cases hki : k = i
    · subst hki
      change orthFriendCol π k L - (Real.sqrt (π L))⁻¹ * (symmLaplacian q *ᵥ y) L = _
      rw [hLyL, hyL, hyR, orthFriendCol_apply_bladeLeft]
      have hL := hπ.sqrt_ne_zero L
      have hR := hπ.sqrt_ne_zero R
      have hπL := hπ.ne_zero L
      have hπR := hπ.ne_zero R
      dsimp [L, R, S] at hL hR hπL hπR hsqS_ne ⊢
      field_simp [hL, hR, hπL, hπR, hsqS_ne]
      rw [Real.sq_sqrt (hπ.nonneg (bladeLeft k)), Real.sq_sqrt (hπ.nonneg (bladeRight k))]
      ring
    · simp [orthFriendCol_apply_bladeLeft_of_ne π (Ne.symm hki), hLy_neL k hki]
  · by_cases hki : k = i
    · subst hki
      change orthFriendCol π k R - (Real.sqrt (π R))⁻¹ * (symmLaplacian q *ᵥ y) R = _
      rw [hLyR, hyL, hyR, orthFriendCol_apply_bladeRight]
      have hL := hπ.sqrt_ne_zero L
      have hR := hπ.sqrt_ne_zero R
      have hπL := hπ.ne_zero L
      have hπR := hπ.ne_zero R
      dsimp [L, R, S] at hL hR hπL hπR hsqS_ne ⊢
      field_simp [hL, hR, hπL, hπR, hsqS_ne]
      rw [Real.sq_sqrt (hπ.nonneg (bladeLeft k)), Real.sq_sqrt (hπ.nonneg (bladeRight k))]
      ring
    · simp [orthFriendCol_apply_bladeRight_of_ne π (Ne.symm hki), hLy_neR k hki]

/-- Matrix intertwining for the friend-blade columns:
`symmTransition π q * orthFriendMat π = orthFriendMat π * Matrix.diagonal (friendEigenvalue π q)`.
-/
theorem symmTransition_mul_orthFriendMat {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (qFriend μ : Fin m → ℝ) :
    symmTransition π (balancedFriendshipWeights π qFriend μ) * orthFriendMat π =
      orthFriendMat π *
        Matrix.diagonal (friendEigenvalue π (balancedFriendshipWeights π qFriend μ)) := by
  ext u i
  rw [Matrix.mul_diagonal, orthFriendMat_apply]
  have hi := congrFun (symmTransition_mulVec_orthFriendCol hπ qFriend μ i) u
  simpa [Matrix.mul_apply, mulVec, dotProduct, mul_comm] using hi

/-- Exact diagonalization of `symmTransition π q` on the friend-blade subspace:
`(orthFriendMat π)ᵀ * symmTransition π q * orthFriendMat π = diagonal (friendEigenvalue π q)`. -/
theorem orthFriendMat_transpose_mul_symmTransition_mul {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (qFriend μ : Fin m → ℝ) :
    (orthFriendMat π)ᵀ * symmTransition π (balancedFriendshipWeights π qFriend μ) *
        orthFriendMat π =
      Matrix.diagonal (friendEigenvalue π (balancedFriendshipWeights π qFriend μ)) := by
  rw [Matrix.mul_assoc, symmTransition_mul_orthFriendMat hπ qFriend μ, ← Matrix.mul_assoc,
    orthFriendMat_transpose_mul_self hπ, Matrix.one_mul]

/-- Off-diagonal block vanishing for `symmTransition π q`:
`(orthLiftMat π)ᵀ * symmTransition π q * orthFriendMat π = 0`. -/
theorem orthLiftMat_transpose_mul_symmTransition_mul_orthFriendMat {m : ℕ}
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) (qFriend μ : Fin m → ℝ) :
    (orthLiftMat π)ᵀ * symmTransition π (balancedFriendshipWeights π qFriend μ) *
        orthFriendMat π = 0 := by
  rw [Matrix.mul_assoc, symmTransition_mul_orthFriendMat hπ qFriend μ, ← Matrix.mul_assoc,
    orthLiftMat_transpose_mul_orthFriendMat, Matrix.zero_mul]

private theorem orthLiftMat_transpose_mulVec_sqrt {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) :
    (orthLiftMat π)ᵀ *ᵥ (fun v ↦ Real.sqrt (π v)) =
      fun j ↦ Real.sqrt (starEquilibria π j) := by
  ext j
  change orthLiftCol π j ⬝ᵥ (fun v ↦ Real.sqrt (π v)) = Real.sqrt (starEquilibria π j)
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · rw [orthLiftCol_zero, single_dotProduct, one_mul, starEquilibria_zero]
  · rw [orthLiftCol_dotProduct, starEquilibria_succ]
    have hsum_pos : 0 < π (bladeLeft i) + π (bladeRight i) := add_pos (hπ.pos _) (hπ.pos _)
    have hsq : Real.sqrt (π (bladeLeft i) + π (bladeRight i)) ≠ 0 :=
      (Real.sqrt_pos.mpr hsum_pos).ne'
    field_simp [hsq]
    rw [Real.sq_sqrt (hπ.nonneg _), Real.sq_sqrt (hπ.nonneg _), Real.sq_sqrt hsum_pos.le]

private theorem orthFriendMat_transpose_mulVec_sqrt {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    (orthFriendMat π)ᵀ *ᵥ (fun v ↦ Real.sqrt (π v)) = 0 := by
  ext i
  change orthFriendCol π i ⬝ᵥ (fun v ↦ Real.sqrt (π v)) = 0
  rw [orthFriendCol_dotProduct]
  ring

/-- Compression of the stationary projector `projJ π` onto the star subspace yields `projJ πS`. -/
theorem orthLiftMat_transpose_mul_projJ_mul {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) :
    (orthLiftMat π)ᵀ * projJ π * orthLiftMat π = projJ (starEquilibria π) := by
  have hv := orthLiftMat_transpose_mulVec_sqrt hπ
  ext a b
  simp only [Matrix.mul_apply, projJ_apply, div_eq_inv_mul, sum_starEquilibria]
  have hL : ∑ x : Fin (2 * m + 1), orthLiftMat π x a * Real.sqrt (π x) =
      Real.sqrt (starEquilibria π a) := by
    simpa [mulVec, dotProduct] using congrFun hv a
  have hR : ∑ y : Fin (2 * m + 1), Real.sqrt (π y) * orthLiftMat π y b =
      Real.sqrt (starEquilibria π b) := by
    simpa [mulVec, dotProduct, mul_comm] using congrFun hv b
  calc
    ∑ x : Fin (2 * m + 1), (∑ y : Fin (2 * m + 1),
        orthLiftMat π y a * ((∑ k : Fin (2 * m + 1), π k)⁻¹ *
          (Real.sqrt (π y) * Real.sqrt (π x)))) * orthLiftMat π x b
        = (∑ k : Fin (2 * m + 1), π k)⁻¹ *
            ((∑ x : Fin (2 * m + 1), Real.sqrt (π x) * orthLiftMat π x b) *
              (∑ y : Fin (2 * m + 1), orthLiftMat π y a * Real.sqrt (π y))) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          ring
    _ = (∑ k : Fin (2 * m + 1), π k)⁻¹ *
          (Real.sqrt (starEquilibria π a) * Real.sqrt (starEquilibria π b)) := by
        rw [hL, hR, mul_comm (Real.sqrt (starEquilibria π b))]

/-- The friend-blade subspace lies in the kernel of `projJ π`: `projJ π * orthFriendMat π = 0`.
-/
theorem projJ_mul_orthFriendMat {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    projJ π * orthFriendMat π = 0 := by
  have hv := orthFriendMat_transpose_mulVec_sqrt π
  ext u i
  simp only [Matrix.mul_apply, projJ_apply, Matrix.zero_apply]
  have hi : ∑ v : Fin (2 * m + 1), Real.sqrt (π v) * orthFriendMat π v i = 0 := by
    simpa [mulVec, dotProduct, mul_comm] using congrFun hv i
  calc
    ∑ v : Fin (2 * m + 1),
        Real.sqrt (π u) * Real.sqrt (π v) / (∑ k : Fin (2 * m + 1), π k) * orthFriendMat π v i
        = (Real.sqrt (π u) / ∑ k : Fin (2 * m + 1), π k) *
            ∑ v : Fin (2 * m + 1), Real.sqrt (π v) * orthFriendMat π v i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
    _ = 0 := by rw [hi, mul_zero]

/-- Block-compression of `deflatedSymmTransition π q` onto the star subspace yields
`deflatedSymmTransition πS qS`. -/
theorem orthLiftMat_transpose_mul_deflatedSymmTransition_mul {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (qFriend μ : Fin m → ℝ) :
    (orthLiftMat π)ᵀ * deflatedSymmTransition π (balancedFriendshipWeights π qFriend μ) *
        orthLiftMat π =
      deflatedSymmTransition (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) := by
  rw [deflatedSymmTransition_eq_symmTransition_sub_projJ, Matrix.mul_sub, Matrix.sub_mul,
    orthLiftMat_transpose_mul_symmTransition_mul hπ qFriend μ,
    orthLiftMat_transpose_mul_projJ_mul hπ, deflatedSymmTransition_eq_symmTransition_sub_projJ]

/-- Exact diagonalization of `deflatedSymmTransition π q` on the friend-blade subspace. -/
theorem orthFriendMat_transpose_mul_deflatedSymmTransition_mul {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (qFriend μ : Fin m → ℝ) :
    (orthFriendMat π)ᵀ * deflatedSymmTransition π (balancedFriendshipWeights π qFriend μ) *
        orthFriendMat π =
      Matrix.diagonal (friendEigenvalue π (balancedFriendshipWeights π qFriend μ)) := by
  rw [deflatedSymmTransition_eq_symmTransition_sub_projJ, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc ((orthFriendMat π)ᵀ) (projJ π) (orthFriendMat π),
    projJ_mul_orthFriendMat π, Matrix.mul_zero, sub_zero,
    orthFriendMat_transpose_mul_symmTransition_mul hπ qFriend μ]

/-- Off-diagonal block vanishing for `deflatedSymmTransition π q`. -/
theorem orthLiftMat_transpose_mul_deflatedSymmTransition_mul_orthFriendMat {m : ℕ}
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) (qFriend μ : Fin m → ℝ) :
    (orthLiftMat π)ᵀ * deflatedSymmTransition π (balancedFriendshipWeights π qFriend μ) *
        orthFriendMat π = 0 := by
  rw [deflatedSymmTransition_eq_symmTransition_sub_projJ, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc ((orthLiftMat π)ᵀ) (projJ π) (orthFriendMat π),
    projJ_mul_orthFriendMat π, Matrix.mul_zero, sub_zero,
    orthLiftMat_transpose_mul_symmTransition_mul_orthFriendMat hπ qFriend μ]

private theorem orthBasisMat_conj_eq_fromBlocks {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) :
    (orthBasisMat π)ᵀ * M * orthBasisMat π =
      Matrix.fromBlocks
        ((orthLiftMat π)ᵀ * M * orthLiftMat π)
        ((orthLiftMat π)ᵀ * M * orthFriendMat π)
        ((orthFriendMat π)ᵀ * M * orthLiftMat π)
        ((orthFriendMat π)ᵀ * M * orthFriendMat π) := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rcases s with i | i <;> rcases t with j | j <;>
    simp [Matrix.fromBlocks, Matrix.mul_apply]

/-- Complete block-diagonalization of `symmTransition π q` in the weighted orthonormal basis
`orthBasisMat π`. -/
theorem orthBasisMat_conj_symmTransition {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (qFriend μ : Fin m → ℝ) :
    (orthBasisMat π)ᵀ * symmTransition π (balancedFriendshipWeights π qFriend μ) *
        orthBasisMat π =
      Matrix.fromBlocks
        (symmTransition (starEquilibria π) (starWeightMatrix (starEquilibria π) μ)) 0 0
        (Matrix.diagonal (friendEigenvalue π (balancedFriendshipWeights π qFriend μ))) := by
  have htr : (orthFriendMat π)ᵀ * symmTransition π (balancedFriendshipWeights π qFriend μ) *
      orthLiftMat π = 0 := by
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose,
      (isSymm_symmTransition π (isSymm_balancedFriendshipWeights π qFriend μ)).eq,
      Matrix.transpose_zero, ← Matrix.mul_assoc,
      orthLiftMat_transpose_mul_symmTransition_mul_orthFriendMat hπ qFriend μ]
  rw [orthBasisMat_conj_eq_fromBlocks, orthLiftMat_transpose_mul_symmTransition_mul hπ qFriend μ,
    orthLiftMat_transpose_mul_symmTransition_mul_orthFriendMat hπ qFriend μ, htr,
    orthFriendMat_transpose_mul_symmTransition_mul hπ qFriend μ]

/-- Complete block-diagonalization of `deflatedSymmTransition π q` in the weighted orthonormal basis
`orthBasisMat π`. -/
theorem orthBasisMat_conj_deflatedSymmTransition {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (qFriend μ : Fin m → ℝ) :
    (orthBasisMat π)ᵀ * deflatedSymmTransition π (balancedFriendshipWeights π qFriend μ) *
        orthBasisMat π =
      Matrix.fromBlocks
        (deflatedSymmTransition (starEquilibria π) (starWeightMatrix (starEquilibria π) μ)) 0 0
        (Matrix.diagonal (friendEigenvalue π (balancedFriendshipWeights π qFriend μ))) := by
  have htr : (orthFriendMat π)ᵀ *
      deflatedSymmTransition π (balancedFriendshipWeights π qFriend μ) * orthLiftMat π = 0 := by
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose,
      (isSymm_deflatedSymmTransition π (isSymm_balancedFriendshipWeights π qFriend μ)).eq,
      Matrix.transpose_zero, ← Matrix.mul_assoc,
      orthLiftMat_transpose_mul_deflatedSymmTransition_mul_orthFriendMat hπ qFriend μ]
  rw [orthBasisMat_conj_eq_fromBlocks,
    orthLiftMat_transpose_mul_deflatedSymmTransition_mul hπ qFriend μ,
    orthLiftMat_transpose_mul_deflatedSymmTransition_mul_orthFriendMat hπ qFriend μ, htr,
    orthFriendMat_transpose_mul_deflatedSymmTransition_mul hπ qFriend μ]

/-! ### Cauchy/Poincaré Interlacing and Exact SLEM Reduction -/

private lemma interlaces_of_eq_left {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {B₁ B₂ : Matrix α α ℝ} {A : Matrix β β ℝ}
    (h : B₁ = B₂) {hB₁ : B₁.IsHermitian} {hB₂ : B₂.IsHermitian} {hA : A.IsHermitian}
    (hInt : Matrix.Interlaces hB₁ hA) : Matrix.Interlaces hB₂ hA := by
  refine ⟨hInt.card_le, fun i ↦ ?_⟩
  rw [← IsHermitian.eigenvaluesInc_congr h hB₁ hB₂]
  exact hInt.2 i

/-- **Cauchy/Poincaré interlacing**: the eigenvalues of the reduced star chain
`symmTransition (starEquilibria π) (starWeightMatrix (starEquilibria π) μ)` interlace those of the
friendship chain `symmTransition π (balancedFriendshipWeights π qFriend μ)`. -/
theorem star_interlaces_friendship {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (qFriend μ : Fin m → ℝ) :
    Matrix.Interlaces
      (isHermitian_symmTransition (starEquilibria π)
        (isSymm_starWeightMatrix (starEquilibria π) μ))
      (isHermitian_symmTransition π (isSymm_balancedFriendshipWeights π qFriend μ)) := by
  have hU : (orthLiftMat π)ᴴ * orthLiftMat π = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact orthLiftMat_transpose_mul_self hπ
  have hconj := Matrix.Interlaces.conjTranspose_mul_mul
    (isHermitian_symmTransition π (isSymm_balancedFriendshipWeights π qFriend μ)) hU
  have heq : (orthLiftMat π)ᴴ * symmTransition π (balancedFriendshipWeights π qFriend μ) *
      orthLiftMat π =
      symmTransition (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact orthLiftMat_transpose_mul_symmTransition_mul hπ qFriend μ
  exact interlaces_of_eq_left heq hconj

/-- **Deflated interlacing**: the non-stationary eigenvalues of the reduced star chain interlace
those of the deflated friendship chain. -/
theorem deflatedStar_interlaces_deflatedFriendship {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (qFriend μ : Fin m → ℝ) :
    Matrix.Interlaces
      (isHermitian_deflatedSymmTransition (starEquilibria π)
        (isSymm_starWeightMatrix (starEquilibria π) μ))
      (isHermitian_deflatedSymmTransition π (isSymm_balancedFriendshipWeights π qFriend μ)) := by
  have hU : (orthLiftMat π)ᴴ * orthLiftMat π = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact orthLiftMat_transpose_mul_self hπ
  have hconj := Matrix.Interlaces.conjTranspose_mul_mul
    (isHermitian_deflatedSymmTransition π (isSymm_balancedFriendshipWeights π qFriend μ)) hU
  have heq : (orthLiftMat π)ᴴ *
      deflatedSymmTransition π (balancedFriendshipWeights π qFriend μ) * orthLiftMat π =
      deflatedSymmTransition (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact orthLiftMat_transpose_mul_deflatedSymmTransition_mul hπ qFriend μ
  exact interlaces_of_eq_left heq hconj

private lemma posSemidef_fromBlocks_zero_iff {α β : Type*} [Finite α] [Finite β]
    (A : Matrix α α ℝ) (D : Matrix β β ℝ) :
    (Matrix.fromBlocks A (0 : Matrix α β ℝ) (0 : Matrix β α ℝ) D).PosSemidef ↔
      A.PosSemidef ∧ D.PosSemidef := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : (Matrix.fromBlocks A 0 0 D).IsHermitian ↔ A.IsHermitian ∧ D.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.IsHermitian, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.fromBlocks_inj]
    simp
  have hdot : ∀ (x : α → ℝ) (y : β → ℝ),
      dotProduct (Sum.elim x y) (Matrix.fromBlocks A 0 0 D *ᵥ Sum.elim x y) =
        dotProduct x (A *ᵥ x) + dotProduct y (D *ᵥ y) := fun x y ↦ by
    simp [dotProduct, mulVec, Fintype.sum_sum_type]
  constructor
  · rintro ⟨hM, hquad⟩
    obtain ⟨hA, hD⟩ := hH.mp hM
    refine ⟨⟨hA, fun x ↦ ?_⟩, ⟨hD, fun y ↦ ?_⟩⟩
    · have hx := hquad (Sum.elim x 0)
      simpa [hdot] using hx
    · have hy := hquad (Sum.elim 0 y)
      simpa [hdot] using hy
  · rintro ⟨⟨hA, hqA⟩, ⟨hD, hqD⟩⟩
    refine ⟨hH.mpr ⟨hA, hD⟩, fun z ↦ ?_⟩
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
      ext s; rcases s with i | i <;> rfl
    simp only [star_trivial]
    rw [hz, hdot]
    exact add_nonneg (hqA _) (hqD _)

private lemma posSemidef_conj_orthBasis_iff {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) :
    M.PosSemidef ↔ ((orthBasisMat π)ᵀ * M * orthBasisMat π).PosSemidef := by
  constructor
  · intro hM
    have h := hM.conjTranspose_mul_mul_same (orthBasisMat π)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · intro hM
    have h := hM.conjTranspose_mul_mul_same (orthBasisMat π)ᵀ
    have heq : ((orthBasisMat π)ᵀ)ᴴ * ((orthBasisMat π)ᵀ * M * orthBasisMat π) *
        (orthBasisMat π)ᵀ = M := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      calc orthBasisMat π * ((orthBasisMat π)ᵀ * M * orthBasisMat π) * (orthBasisMat π)ᵀ
          = (orthBasisMat π * (orthBasisMat π)ᵀ) * M * (orthBasisMat π * (orthBasisMat π)ᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = M := by rw [orthBasisMat_mul_transpose hπ, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at h

/-- **Exact SLEM reduction (`eq:Eq201811023654`)**: for $\pi > 0$, `slem π q ≤ s` holds if and
only if the star-chain SLEM is at most `s` and every friend-blade eigenvalue satisfies
`|friendEigenvalue π q i| ≤ s`. -/
theorem slem_balancedFriendshipWeights_le_iff {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (qFriend μ : Fin m → ℝ) (s : ℝ) :
    slem π (balancedFriendshipWeights π qFriend μ) ≤ s ↔
      slem (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) ≤ s ∧
        ∀ i : Fin m, |friendEigenvalue π (balancedFriendshipWeights π qFriend μ) i| ≤ s := by
  let q := balancedFriendshipWeights π qFriend μ
  let πS := starEquilibria π
  let qS := starWeightMatrix πS μ
  let d := friendEigenvalue π q
  let U := orthBasisMat π
  have hq := isSymm_balancedFriendshipWeights π qFriend μ
  have hqS := isSymm_starWeightMatrix πS μ
  have hsub_eq : (s - 1) • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) +
      diagInvSqrtPi π * symmLaplacian q * diagInvSqrtPi π + projJ π =
      s • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) - deflatedSymmTransition π q := by
    rw [deflatedSymmTransition_def, sub_smul, one_smul]; abel
  have hadd_eq : (s + 1) • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) -
      diagInvSqrtPi π * symmLaplacian q * diagInvSqrtPi π - projJ π =
      s • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) + deflatedSymmTransition π q := by
    rw [deflatedSymmTransition_def, add_smul, one_smul]; abel
  have hsubS_eq : (s - 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) +
      diagInvSqrtPi πS * symmLaplacian qS * diagInvSqrtPi πS + projJ πS =
      s • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - deflatedSymmTransition πS qS := by
    rw [deflatedSymmTransition_def, sub_smul, one_smul]; abel
  have haddS_eq : (s + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
      diagInvSqrtPi πS * symmLaplacian qS * diagInvSqrtPi πS - projJ πS =
      s • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) + deflatedSymmTransition πS qS := by
    rw [deflatedSymmTransition_def, add_smul, one_smul]; abel
  have hs_one : s • (1 : Matrix (Fin (m + 1) ⊕ Fin m) (Fin (m + 1) ⊕ Fin m) ℝ) =
      Matrix.fromBlocks (s • 1) 0 0 (s • 1) := by
    simp only [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  have hdiag_sub : s • (1 : Matrix (Fin m) (Fin m) ℝ) - Matrix.diagonal d =
      Matrix.diagonal fun i ↦ s - d i := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiag_add : s • (1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.diagonal d =
      Matrix.diagonal fun i ↦ s + d i := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hconj_sub : Uᵀ * (s • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) -
      deflatedSymmTransition π q) * U =
      Matrix.fromBlocks (s • 1 - deflatedSymmTransition πS qS) 0 0
        (Matrix.diagonal fun i ↦ s - d i) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      orthBasisMat_transpose_mul_self hπ, orthBasisMat_conj_deflatedSymmTransition hπ qFriend μ,
      hs_one, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp only [neg_zero, add_zero, ← sub_eq_add_neg]
    change Matrix.fromBlocks (s • 1 - deflatedSymmTransition πS qS) 0 0
      (s • 1 - Matrix.diagonal d) = _
    rw [hdiag_sub]
  have hconj_add : Uᵀ * (s • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) +
      deflatedSymmTransition π q) * U =
      Matrix.fromBlocks (s • 1 + deflatedSymmTransition πS qS) 0 0
        (Matrix.diagonal fun i ↦ s + d i) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      orthBasisMat_transpose_mul_self hπ, orthBasisMat_conj_deflatedSymmTransition hπ qFriend μ,
      hs_one, Matrix.fromBlocks_add]
    simp only [add_zero]
    change Matrix.fromBlocks (s • 1 + deflatedSymmTransition πS qS) 0 0
      (s • 1 + Matrix.diagonal d) = _
    rw [hdiag_add]
  rw [slem_le_iff_posSemidef π hq s, hsub_eq, hadd_eq,
    posSemidef_conj_orthBasis_iff hπ, posSemidef_conj_orthBasis_iff hπ,
    hconj_sub, hconj_add, posSemidef_fromBlocks_zero_iff, posSemidef_fromBlocks_zero_iff,
    Matrix.posSemidef_diagonal_iff, Matrix.posSemidef_diagonal_iff,
    slem_le_iff_posSemidef πS hqS s, hsubS_eq, haddS_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨⟨h1, h3⟩, fun i ↦ abs_le.mpr ⟨by linarith [h4 i], by linarith [h2 i]⟩⟩
  · rintro ⟨⟨h1, h3⟩, h5⟩
    refine ⟨⟨h1, fun i ↦ ?_⟩, ⟨h3, fun i ↦ ?_⟩⟩ <;> linarith [(abs_le.mp (h5 i)).1,
      (abs_le.mp (h5 i)).2]

/-- Equality of SLEMs when all friend-blade eigenvalues lie within the star-chain SLEM. -/
theorem slem_eq_starSlem_of_abs_friend_le {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {qFriend μ : Fin m → ℝ}
    (hfr : ∀ i : Fin m, |friendEigenvalue π (balancedFriendshipWeights π qFriend μ) i| ≤
      slem (starEquilibria π) (starWeightMatrix (starEquilibria π) μ)) :
    slem π (balancedFriendshipWeights π qFriend μ) =
      slem (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) := by
  apply le_antisymm
  · exact (slem_balancedFriendshipWeights_le_iff hπ qFriend μ _).mpr ⟨le_rfl, hfr⟩
  · exact ((slem_balancedFriendshipWeights_le_iff hπ qFriend μ _).mp le_rfl).1

/-- Exact formula for the friendship SLEM as the maximum of the star-chain SLEM and the
supremum of the friend-blade eigenvalue moduli. -/
theorem max_slem_star_friend {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (qFriend μ : Fin m → ℝ) :
    slem π (balancedFriendshipWeights π qFriend μ) =
      max (slem (starEquilibria π) (starWeightMatrix (starEquilibria π) μ))
        (⨆ i : Fin m, |friendEigenvalue π (balancedFriendshipWeights π qFriend μ) i|) := by
  apply le_antisymm
  · refine (slem_balancedFriendshipWeights_le_iff hπ qFriend μ _).mpr ⟨le_max_left _ _, fun i ↦ ?_⟩
    exact le_trans (le_ciSup (Set.Finite.bddAbove (Set.finite_range
      (fun j : Fin m ↦ |friendEigenvalue π (balancedFriendshipWeights π qFriend μ) j|))) i)
      (le_max_right _ _)
  · refine max_le (((slem_balancedFriendshipWeights_le_iff hπ qFriend μ _).mp le_rfl).1) ?_
    by_cases hm : m = 0
    · subst hm
      simp [slem_nonneg]
    · have hne : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      exact ciSup_le (((slem_balancedFriendshipWeights_le_iff hπ qFriend μ _).mp le_rfl).2)

/-! ### Source Discrepancy Counterexamples (`eq:20181011335` and `ArXiv_Format.tex` L4828) -/

/-- Unweighted star-lift basis column (`eq:20181011335`). -/
noncomputable def unweightedLiftCol {m : ℕ} : Fin (m + 1) → Fin (2 * m + 1) → ℝ :=
  Fin.cases (Pi.single (0 : Fin (2 * m + 1)) 1) fun i ↦
    (1 / Real.sqrt 2) • Pi.single (bladeLeft i) 1 +
      (1 / Real.sqrt 2) • Pi.single (bladeRight i) 1

/-- Unweighted friend-blade basis column $e_{i,-} = (e_{2i-1} - e_{2i}) / \sqrt{2}$
(`eq:20181011335`). -/
noncomputable def unweightedFriendCol {m : ℕ} (i : Fin m) : Fin (2 * m + 1) → ℝ :=
  (1 / Real.sqrt 2) • Pi.single (bladeLeft i) 1 - (1 / Real.sqrt 2) • Pi.single (bladeRight i) 1

/-- Unweighted orthogonal basis matrix claimed in `eq:20181011335`. -/
noncomputable def unweightedBasisMat {m : ℕ} :
    Matrix (Fin (2 * m + 1)) (Fin (m + 1) ⊕ Fin m) ℝ :=
  Matrix.of fun u s ↦ Sum.elim unweightedLiftCol unweightedFriendCol s u

/-- Definitional formula for `unweightedLiftCol`. -/
theorem unweightedLiftCol_def {m : ℕ} : unweightedLiftCol (m := m) =
    Fin.cases (Pi.single (0 : Fin (2 * m + 1)) 1) fun i ↦
      (1 / Real.sqrt 2) • Pi.single (bladeLeft i) 1 +
        (1 / Real.sqrt 2) • Pi.single (bladeRight i) 1 := by rfl

/-- Definitional formula for `unweightedFriendCol`. -/
theorem unweightedFriendCol_def {m : ℕ} (i : Fin m) : unweightedFriendCol i =
    (1 / Real.sqrt 2) • Pi.single (bladeLeft i) 1 -
      (1 / Real.sqrt 2) • Pi.single (bladeRight i) 1 := by rfl

/-- Definitional formula for `unweightedBasisMat`. -/
theorem unweightedBasisMat_def {m : ℕ} :
    unweightedBasisMat (m := m) =
      Matrix.of fun u s ↦ Sum.elim unweightedLiftCol unweightedFriendCol s u := by rfl

@[simp, grind =]
theorem unweightedLiftCol_zero {m : ℕ} :
    unweightedLiftCol (m := m) 0 = Pi.single (0 : Fin (2 * m + 1)) 1 := by rfl

@[simp, grind =]
theorem unweightedFriendCol_apply_zero {m : ℕ} (i : Fin m) :
    unweightedFriendCol i 0 = 0 := by
  simp [unweightedFriendCol_def, (bladeLeft_ne_zero i).symm, (bladeRight_ne_zero i).symm]

@[simp, grind =]
theorem unweightedFriendCol_apply_bladeLeft {m : ℕ} (i : Fin m) :
    unweightedFriendCol i (bladeLeft i) = 1 / Real.sqrt 2 := by
  simp [unweightedFriendCol_def, (bladeLeft_ne_bladeRight i).symm]

@[simp, grind =]
theorem unweightedFriendCol_apply_bladeRight {m : ℕ} (i : Fin m) :
    unweightedFriendCol i (bladeRight i) = -(1 / Real.sqrt 2) := by
  simp [unweightedFriendCol_def, bladeLeft_ne_bladeRight i]

/-- **Erratum 1a (`eq:20181011335`)**: For a genuine feasible reversible chain on $\mathcal{F}_2$
with asymmetric blade weights ($\pi = [6, 1, 2, 1, 1]$, $\mu = [1/2, 1/2]$,
$q_{\mathrm{friend}} = [0, 0]$), the unweighted vector $e_{1,-} = (e_1 - e_2)/\sqrt{2}$ is neither
an eigenvector of `P` nor of `symmTransition π q`, and `unweightedBasisMat` fails to
block-diagonalize either matrix. -/
theorem erratum1a_unweighted_not_eigenvector :
    let π : Fin (2 * 2 + 1) → ℝ := ![6, 1, 2, 1, 1]
    let μ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let qFriend : Fin 2 → ℝ := ![0, 0]
    let q := balancedFriendshipWeights π qFriend μ
    IsPositiveDist π ∧ IsFeasibleGivenFriends π qFriend q ∧
      (¬ ∃ lam : ℝ, transitionMatrix π q *ᵥ unweightedFriendCol (0 : Fin 2) =
        lam • unweightedFriendCol (0 : Fin 2)) ∧
      (¬ ∃ lam : ℝ, symmTransition π q *ᵥ unweightedFriendCol (0 : Fin 2) =
        lam • unweightedFriendCol (0 : Fin 2)) ∧
      ((unweightedBasisMat (m := 2))ᵀ * transitionMatrix π q *
        unweightedBasisMat (m := 2)) (Sum.inl 0) (Sum.inr 0) ≠ 0 ∧
      ((unweightedBasisMat (m := 2))ᵀ * symmTransition π q *
        unweightedBasisMat (m := 2)) (Sum.inl 0) (Sum.inr 0) ≠ 0 := by
  intro π μ qFriend q
  have hπ : IsPositiveDist π := (isPositiveDist_def π).mpr fun v ↦ by
    fin_cases v <;> norm_num [π]
  have hpi0 : π 0 = 6 := rfl
  have hpi1 : π (bladeLeft (0 : Fin 2)) = 1 := rfl
  have hpi2 : π (bladeRight (0 : Fin 2)) = 2 := rfl
  have hpi3 : π (bladeLeft (1 : Fin 2)) = 1 := rfl
  have hpi4 : π (bladeRight (1 : Fin 2)) = 1 := rfl
  have hfeas : IsFeasibleGivenFriends π qFriend q := by
    refine (isFeasibleGivenFriends_balancedFriendshipWeights_iff hπ qFriend μ).mpr
      ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [qFriend]
    · fin_cases i <;> norm_num [μ]
    · fin_cases i <;> dsimp
      · rw [hpi1]; norm_num [μ, qFriend]
      · rw [hpi3]; norm_num [μ, qFriend]
    · fin_cases i <;> dsimp
      · rw [hpi2]; norm_num [μ, qFriend]
      · rw [hpi4]; norm_num [μ, qFriend]
    · rw [Fin.sum_univ_two, starSqrtRatio_sq hπ, starSqrtRatio_sq hπ, hpi0, hpi1, hpi2, hpi3, hpi4]
      norm_num [μ]
  have hmv : ∀ M : Matrix (Fin 5) (Fin 5) ℝ,
      (M *ᵥ unweightedFriendCol (0 : Fin 2)) 0 = (M 0 1 - M 0 2) / Real.sqrt 2 := fun M ↦ by
    rw [mulVec, unweightedFriendCol_def, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, dotProduct_single, dotProduct_single, mul_one, mul_one]
    change (1 / Real.sqrt 2) * M 0 1 - (1 / Real.sqrt 2) * M 0 2 = _
    ring
  have hq01 : q 0 1 = 1 / 2 := by
    dsimp [q]
    rw [show (1 : Fin 5) = bladeLeft (0 : Fin 2) from rfl,
      balancedFriendshipWeights_zero_bladeLeft, hpi1]
    norm_num [μ]
  have hq02 : q 0 2 = 1 := by
    dsimp [q]
    rw [show (2 : Fin 5) = bladeRight (0 : Fin 2) from rfl,
      balancedFriendshipWeights_zero_bladeRight, hpi2]
    norm_num [μ]
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hP0 : (transitionMatrix π q *ᵥ unweightedFriendCol (0 : Fin 2)) 0 ≠ 0 := by
    rw [hmv, transitionMatrix_apply_of_ne π q (by decide : (0 : Fin 5) ≠ 1),
      transitionMatrix_apply_of_ne π q (by decide : (0 : Fin 5) ≠ 2), hq01, hq02, hpi0]
    exact div_ne_zero (by norm_num) hsq2
  have hS0 : (symmTransition π q *ᵥ unweightedFriendCol (0 : Fin 2)) 0 ≠ 0 := by
    have hpi1' : π 1 = 1 := rfl
    have hpi2' : π 2 = 2 := rfl
    have hs1 : symmTransition π q 0 1 = (1 / 2) / Real.sqrt 6 := by
      rw [symmTransition_def]
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, diagInvSqrtPi_def,
        diagonal_apply, hpi0, hpi1', hq01, eq_false (by decide : (0 : Fin 5) ≠ 1), ↓reduceIte,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_mul, zero_mul,
        Finset.sum_ite_eq, symmLaplacian_apply_of_ne _ (by decide : (0 : Fin 5) ≠ 1),
        Real.sqrt_one, zero_sub, mul_neg, neg_mul, neg_neg]
      ring
    have hs2 : symmTransition π q 0 2 = 1 / (Real.sqrt 6 * Real.sqrt 2) := by
      rw [symmTransition_def]
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, diagInvSqrtPi_def,
        diagonal_apply, hpi0, hpi2', hq02, eq_false (by decide : (0 : Fin 5) ≠ 2), ↓reduceIte,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_mul, zero_mul,
        Finset.sum_ite_eq, symmLaplacian_apply_of_ne _ (by decide : (0 : Fin 5) ≠ 2),
        zero_sub, mul_neg, neg_mul, neg_neg]
      ring
    rw [hmv, hs1, hs2]
    refine div_ne_zero (sub_ne_zero.mpr fun h ↦ ?_) hsq2
    have h1 : Real.sqrt 2 = 2 := by
      have := congrArg (· * (2 * Real.sqrt 6 * Real.sqrt 2)) h
      field_simp [hsq2, hsq6] at this
      linarith
    have h2 : (Real.sqrt 2) ^ 2 = 2 ^ 2 := congrArg (· ^ 2) h1
    rw [Real.sq_sqrt (by norm_num)] at h2
    norm_num at h2
  have hblk_eq : ∀ M : Matrix (Fin 5) (Fin 5) ℝ,
      ((unweightedBasisMat (m := 2))ᵀ * M * unweightedBasisMat (m := 2))
        (Sum.inl 0) (Sum.inr 0) = (M *ᵥ unweightedFriendCol (0 : Fin 2)) 0 := fun M ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, unweightedBasisMat_def, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, unweightedLiftCol_zero, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single (0 : Fin 5)]
    · rw [Pi.single_eq_same, one_mul]
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_mul, zero_mul]
    · intro h0; exact absurd (Finset.mem_univ (0 : Fin 5)) h0
  refine ⟨hπ, hfeas, ?_, ?_, ?_, ?_⟩
  · rintro ⟨lam, hlam⟩
    exact hP0 (by simpa [unweightedFriendCol_apply_zero] using congrFun hlam 0)
  · rintro ⟨lam, hlam⟩
    exact hS0 (by simpa [unweightedFriendCol_apply_zero] using congrFun hlam 0)
  · rw [hblk_eq]; exact hP0
  · rw [hblk_eq]; exact hS0

/-- Equilibrium weights for Erratum 1b (`m = 2`): $\pi = [10, 1, 1, 1, 1]$. -/
private def err1bPi : Fin (2 * 2 + 1) → ℝ := ![10, 1, 1, 1, 1]

/-- Spoke rates for Erratum 1b (`m = 2`): $\mu = [9/10, 4/5]$. -/
private noncomputable def err1bMu : Fin 2 → ℝ := ![9 / 10, 4 / 5]

/-- Friend weights for Erratum 1b (`m = 2`): $q_{\mathrm{friend}} = [0, 0]$. -/
private def err1bQFriend : Fin 2 → ℝ := ![0, 0]

private lemma err1bPi_pos : IsPositiveDist err1bPi :=
  (isPositiveDist_def err1bPi).mpr fun v ↦ by fin_cases v <;> norm_num [err1bPi]

private lemma err1bPi_left0 : err1bPi (bladeLeft (0 : Fin 2)) = 1 := rfl
private lemma err1bPi_right0 : err1bPi (bladeRight (0 : Fin 2)) = 1 := rfl
private lemma err1bPi_left1 : err1bPi (bladeLeft (1 : Fin 2)) = 1 := rfl
private lemma err1bPi_right1 : err1bPi (bladeRight (1 : Fin 2)) = 1 := rfl

private noncomputable def err1bW : Fin 3 → Fin 3 → ℝ :=
  ![![-Real.sqrt 5, 3, 2], ![-Real.sqrt 5, -15, 20], ![Real.sqrt 5, 1, 1]]

private noncomputable def err1bScale : Fin 3 → ℝ :=
  ![3 * Real.sqrt 2, 3 * Real.sqrt 70, Real.sqrt 7]

private noncomputable def err1bLam : Fin 3 → ℝ := ![-1 / 5, 4 / 25, 1]

private noncomputable def err1bStarU : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ err1bW j i / err1bScale j

private lemma err1bW_dot (i j : Fin 3) :
    err1bW i ⬝ᵥ err1bW j = if i = j then (err1bScale i) ^ 2 else 0 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h70 : Real.sqrt 70 ^ 2 = 70 := Real.sq_sqrt (by norm_num)
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [err1bW, err1bScale, dotProduct, Fin.sum_univ_three] <;> nlinarith

private lemma err1bStarU_transpose_mul_self : err1bStarUᵀ * err1bStarU = 1 := by
  have hs0 : err1bScale 0 ≠ 0 := by
    simp only [err1bScale, Matrix.cons_val_zero]; positivity
  have hs1 : err1bScale 1 ≠ 0 := by
    simp only [err1bScale, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity
  have hs2 : err1bScale 2 ≠ 0 := by
    simp only [err1bScale, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; positivity
  ext i j
  have hmul : (err1bStarUᵀ * err1bStarU) i j =
      (err1bW i ⬝ᵥ err1bW j) / (err1bScale i * err1bScale j) := by
    simp [Matrix.mul_apply, err1bStarU, dotProduct, Fin.sum_univ_three, div_mul_div_comm]
    ring
  rw [hmul, err1bW_dot]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.one_apply_eq]
    have hsi : err1bScale i ≠ 0 := by
      fin_cases i <;> first | exact hs0 | exact hs1 | exact hs2
    rw [sq, div_self (mul_ne_zero hsi hsi)]
  · simp [hij, Matrix.one_apply_ne hij]

private lemma err1bStarP_mulVec_w (j : Fin 3) :
    symmTransition (starEquilibria err1bPi) (starWeightMatrix (starEquilibria err1bPi) err1bMu) *ᵥ
        err1bW j = err1bLam j • err1bW j := by
  have hP0 := symmTransition_star_eq_one_sub_sum err1bPi_pos err1bMu
  have hs0 : starSqrtRatio err1bPi 0 = 1 / Real.sqrt 5 := by
    rw [starSqrtRatio_def]
    have hval : (err1bPi (bladeLeft (0 : Fin 2)) + err1bPi (bladeRight (0 : Fin 2))) /
        err1bPi 0 = 1 / 5 := by
      rw [err1bPi_left0, err1bPi_right0]; norm_num [err1bPi]
    rw [hval, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hs1 : starSqrtRatio err1bPi 1 = 1 / Real.sqrt 5 := by
    rw [starSqrtRatio_def]
    have hval : (err1bPi (bladeLeft (1 : Fin 2)) + err1bPi (bladeRight (1 : Fin 2))) /
        err1bPi 0 = 1 / 5 := by
      rw [err1bPi_left1, err1bPi_right1]; norm_num [err1bPi]
    rw [hval, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [hP0]
  ext i
  fin_cases j <;> fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.vecMulVec_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, err1bW, err1bLam, err1bMu, vStar_def, hs0, hs1] <;>
    field_simp [h5] <;> nlinarith

private lemma err1bStar_conj :
    err1bStarUᵀ * symmTransition (starEquilibria err1bPi)
        (starWeightMatrix (starEquilibria err1bPi) err1bMu) * err1bStarU =
      Matrix.diagonal err1bLam := by
  let P₀ := symmTransition (starEquilibria err1bPi)
    (starWeightMatrix (starEquilibria err1bPi) err1bMu)
  have hmul : P₀ * err1bStarU = err1bStarU * Matrix.diagonal err1bLam := by
    ext i j
    have hj := congrFun (err1bStarP_mulVec_w j) i
    have hleft : (P₀ * err1bStarU) i j = (P₀ *ᵥ err1bW j) i / err1bScale j := by
      simp [Matrix.mul_apply, mulVec, dotProduct, err1bStarU, Fin.sum_univ_three, mul_div_assoc',
        ← Finset.sum_div]
    have hright : (err1bStarU * Matrix.diagonal err1bLam) i j =
        (err1bLam j * err1bW j i) / err1bScale j := by
      simp [Matrix.mul_diagonal, err1bStarU, mul_div_assoc', mul_comm]
    rw [hleft, hj, hright]; rfl
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, err1bStarU_transpose_mul_self, Matrix.one_mul]

private lemma err1bStar_eigenvaluesInc (i : Fin 3) :
    (isHermitian_symmTransition (starEquilibria err1bPi)
      (isSymm_starWeightMatrix (starEquilibria err1bPi) err1bMu)).eigenvaluesInc i =
        err1bLam i := by
  have hP₀ := isHermitian_symmTransition (starEquilibria err1bPi)
    (isSymm_starWeightMatrix (starEquilibria err1bPi) err1bMu)
  have hU : err1bStarUᴴ * err1bStarU = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact err1bStarU_transpose_mul_self
  have heigU := hP₀.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU
    (Fin.cast (Fintype.card_fin 3).symm i)
  have hmono : Monotone err1bLam := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [err1bLam] at hab ⊢ <;> norm_num
  have hD : (Matrix.diagonal err1bLam).IsHermitian := isHermitian_diagonal _
  have hcongr := IsHermitian.eigenvaluesInc_congr
    (by rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact err1bStar_conj)
    (isHermitian_conjTranspose_mul_mul err1bStarU hP₀) hD
  have hdiag := hD.eigenvaluesInc_diagonal hmono (Fin.cast (Fintype.card_fin 3).symm i)
  have h1 := congrFun hcongr (Fin.cast (Fintype.card_fin 3).symm i)
  rw [heigU] at h1
  exact h1.trans hdiag

/-- Feasibility of the Erratum 1b configuration (`m = 2`, `π = ![10, 1, 1, 1, 1]`,
`μ = ![9/10, 4/5]`, `qFriend = ![0, 0]`). -/
theorem erratum1b_feasible :
    let π : Fin (2 * 2 + 1) → ℝ := ![10, 1, 1, 1, 1]
    let μ : Fin 2 → ℝ := ![9 / 10, 4 / 5]
    let qFriend : Fin 2 → ℝ := ![0, 0]
    IsFeasibleGivenFriends π qFriend (balancedFriendshipWeights π qFriend μ) := by
  change IsFeasibleGivenFriends err1bPi err1bQFriend
    (balancedFriendshipWeights err1bPi err1bQFriend err1bMu)
  refine (isFeasibleGivenFriends_balancedFriendshipWeights_iff err1bPi_pos err1bQFriend
    err1bMu).mpr ?_
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [err1bQFriend]
  · fin_cases i <;> norm_num [err1bMu]
  · fin_cases i <;> dsimp
    · rw [err1bPi_left0]; norm_num [err1bMu, err1bQFriend]
    · rw [err1bPi_left1]; norm_num [err1bMu, err1bQFriend]
  · fin_cases i <;> dsimp
    · rw [err1bPi_right0]; norm_num [err1bMu, err1bQFriend]
    · rw [err1bPi_right1]; norm_num [err1bMu, err1bQFriend]
  · rw [Fin.sum_univ_two, starSqrtRatio_sq err1bPi_pos 0, starSqrtRatio_sq err1bPi_pos 1,
      err1bPi_left0, err1bPi_right0, err1bPi_left1, err1bPi_right1]
    norm_num [err1bMu, err1bPi]

/-- Star-chain SLEM of the Erratum 1b configuration equals `1 / 5`. -/
theorem erratum1b_starSlem_eq :
    let π : Fin (2 * 2 + 1) → ℝ := ![10, 1, 1, 1, 1]
    let μ : Fin 2 → ℝ := ![9 / 10, 4 / 5]
    slem (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) = 1 / 5 := by
  change slem (starEquilibria err1bPi) (starWeightMatrix (starEquilibria err1bPi) err1bMu) = 1 / 5
  let πS := starEquilibria err1bPi
  let qS := starWeightMatrix πS err1bMu
  have hπS := isPositiveDist_starEquilibria err1bPi_pos
  have hqS := isSymm_starWeightMatrix πS err1bMu
  have hnonneg : ∀ u v : Fin 3, 0 ≤ qS u v := fun u v ↦ by
    dsimp only [qS, πS]
    rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨j, rfl⟩
    · simp
    · simp only [starWeightMatrix_zero_succ, starEquilibria_succ]
      fin_cases j <;> dsimp
      · rw [err1bPi_left0, err1bPi_right0]; norm_num [err1bMu]
      · rw [err1bPi_left1, err1bPi_right1]; norm_num [err1bMu]
    · simp only [starWeightMatrix_succ_zero, starEquilibria_succ]
      fin_cases i <;> dsimp
      · rw [err1bPi_left0, err1bPi_right0]; norm_num [err1bMu]
      · rw [err1bPi_left1, err1bPi_right1]; norm_num [err1bMu]
    · simp
  rw [slem_eq_max_second_neg_last hπS hqS hnonneg (by decide)]
  have h1 : ∀ h : 1 < Fintype.card (Fin (2 + 1)),
      (isHermitian_symmTransition πS hqS).eigenvalues₀ ⟨1, h⟩ = 4 / 25 := fun h ↦ by
    have hr := (isHermitian_symmTransition πS hqS).eigenvaluesInc_rev_eq_eigenvalues₀ ⟨1, h⟩
    have hrev : Fin.rev (⟨1, h⟩ : Fin (Fintype.card (Fin (2 + 1)))) = (1 : Fin 3) :=
      Fin.ext (by simp)
    have hs : (isHermitian_symmTransition πS hqS).eigenvaluesInc
        (Fin.rev (⟨1, h⟩ : Fin (Fintype.card (Fin (2 + 1))))) = err1bLam 1 := by
      rw [hrev]; exact err1bStar_eigenvaluesInc 1
    rw [← hr, hs]
    norm_num [err1bLam]
  have h2 : ∀ h : Fintype.card (Fin (2 + 1)) - 1 < Fintype.card (Fin (2 + 1)),
      (isHermitian_symmTransition πS hqS).eigenvalues₀
        ⟨Fintype.card (Fin (2 + 1)) - 1, h⟩ = -1 / 5 := fun h ↦ by
    have hr := (isHermitian_symmTransition πS hqS).eigenvaluesInc_rev_eq_eigenvalues₀
      ⟨Fintype.card (Fin (2 + 1)) - 1, h⟩
    have hrev : Fin.rev (⟨Fintype.card (Fin (2 + 1)) - 1, h⟩ :
        Fin (Fintype.card (Fin (2 + 1)))) = (0 : Fin 3) := Fin.ext (by simp)
    have hs : (isHermitian_symmTransition πS hqS).eigenvaluesInc
        (Fin.rev (⟨Fintype.card (Fin (2 + 1)) - 1, h⟩ :
          Fin (Fintype.card (Fin (2 + 1))))) = err1bLam 0 := by
      rw [hrev]; exact err1bStar_eigenvaluesInc 0
    rw [← hr, hs]
    norm_num [err1bLam]
  rw [h1, h2]
  norm_num

/-- All friend-blade eigenvalues of the Erratum 1b configuration satisfy
`|friendEigenvalue π q i| ≤ slem πS qS`. -/
theorem erratum1b_abs_friend_le (i : Fin 2) :
    let π : Fin (2 * 2 + 1) → ℝ := ![10, 1, 1, 1, 1]
    let μ : Fin 2 → ℝ := ![9 / 10, 4 / 5]
    let qFriend : Fin 2 → ℝ := ![0, 0]
    |friendEigenvalue π (balancedFriendshipWeights π qFriend μ) i| ≤
      slem (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) := by
  change |friendEigenvalue err1bPi (balancedFriendshipWeights err1bPi err1bQFriend err1bMu) i| ≤
    slem (starEquilibria err1bPi) (starWeightMatrix (starEquilibria err1bPi) err1bMu)
  have hslem : slem (starEquilibria err1bPi) (starWeightMatrix (starEquilibria err1bPi) err1bMu) =
      1 / 5 := erratum1b_starSlem_eq
  rw [hslem, friendEigenvalue_balancedFriendshipWeights err1bPi_pos]
  fin_cases i <;> dsimp
  · rw [err1bPi_left0, err1bPi_right0]; norm_num [err1bMu, err1bQFriend]
  · rw [err1bPi_left1, err1bPi_right1]; norm_num [err1bMu, err1bQFriend]

private def err1bPerm : Fin 5 ≃ Fin 3 ⊕ Fin 2 where
  toFun
    | 0 => Sum.inl 0
    | 1 => Sum.inr 0
    | 2 => Sum.inl 1
    | 3 => Sum.inr 1
    | 4 => Sum.inl 2
  invFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 2
    | Sum.inl 2 => 4
    | Sum.inr 0 => 1
    | Sum.inr 1 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv s := by rcases s with i | i <;> fin_cases i <;> rfl

private lemma submatrix_id_conj (U : Matrix (Fin 5) (Fin 3 ⊕ Fin 2) ℝ)
    (A : Matrix (Fin 5) (Fin 5) ℝ) (e : Fin 5 ≃ Fin 3 ⊕ Fin 2) (i j : Fin 5) :
    ((U.submatrix id e)ᵀ * A * (U.submatrix id e)) i j = (Uᵀ * A * U) (e i) (e j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]

/-- **Erratum 1b (`ArXiv_Format.tex` line 4828)**: Despite $|\overline{s}_i| \le \mu(P_0)$ for
both blades ($1/10, 1/5 \le 1/5$), the eigenvalues of `P₀` (`[-1/5, 4/25, 1]`) do NOT tightly
interlace those of `P` (`[-1/5, 1/10, 4/25, 1/5, 1]`), refuting the claim at
`ArXiv_Format.tex` line 4828 while `slem π q = slem πS qS = 1 / 5` still holds. -/
theorem erratum1b_not_tightlyInterlaces :
    let π : Fin (2 * 2 + 1) → ℝ := ![10, 1, 1, 1, 1]
    let μ : Fin 2 → ℝ := ![9 / 10, 4 / 5]
    let qFriend : Fin 2 → ℝ := ![0, 0]
    ¬ Matrix.TightlyInterlaces
      (isHermitian_symmTransition (starEquilibria π)
        (isSymm_starWeightMatrix (starEquilibria π) μ))
      (isHermitian_symmTransition π (isSymm_balancedFriendshipWeights π qFriend μ)) := by
  change ¬ Matrix.TightlyInterlaces
    (isHermitian_symmTransition (starEquilibria err1bPi)
      (isSymm_starWeightMatrix (starEquilibria err1bPi) err1bMu))
    (isHermitian_symmTransition err1bPi
      (isSymm_balancedFriendshipWeights err1bPi err1bQFriend err1bMu))
  let q := balancedFriendshipWeights err1bPi err1bQFriend err1bMu
  let P := symmTransition err1bPi q
  let πS := starEquilibria err1bPi
  let qS := starWeightMatrix πS err1bMu
  let P₀ := symmTransition πS qS
  let Dfr : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 10, 1 / 5]
  let B : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ := Matrix.fromBlocks err1bStarU 0 0 1
  let W : Matrix (Fin 5) (Fin 5) ℝ := (orthBasisMat err1bPi * B).submatrix id err1bPerm
  have hB : Bᵀ * B = 1 := by
    simp only [B, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one, err1bStarU_transpose_mul_self, Matrix.fromBlocks_one]
  have hW : Wᵀ * W = 1 := by
    ext i j
    have h1 := submatrix_id_conj (orthBasisMat err1bPi * B) 1 err1bPerm i j
    simp only [Matrix.mul_one] at h1
    have h2 : (orthBasisMat err1bPi * B)ᵀ * (orthBasisMat err1bPi * B) = 1 := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (orthBasisMat err1bPi)ᵀ (orthBasisMat err1bPi) B,
        orthBasisMat_transpose_mul_self err1bPi_pos, Matrix.one_mul, hB]
    simp only [h2, Matrix.one_apply, Equiv.apply_eq_iff_eq] at h1
    simpa [W, Matrix.one_apply] using h1
  have hDfr : Matrix.diagonal (friendEigenvalue err1bPi q) = Dfr := by
    have hf : friendEigenvalue err1bPi q = ![1 / 10, 1 / 5] := funext fun i ↦ by
      dsimp [q]
      rw [friendEigenvalue_balancedFriendshipWeights err1bPi_pos]
      fin_cases i <;> dsimp
      · rw [err1bPi_left0, err1bPi_right0]; norm_num [err1bMu, err1bQFriend]
      · rw [err1bPi_left1, err1bPi_right1]; norm_num [err1bMu, err1bQFriend]
    rw [hf]
  have hW_diag : Wᴴ * P * W =
      Matrix.diagonal (![-1 / 5, 1 / 10, 4 / 25, 1 / 5, 1] : Fin 5 → ℝ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    have hBconj : Bᵀ * Matrix.fromBlocks P₀ 0 0 Dfr * B =
        Matrix.fromBlocks (Matrix.diagonal err1bLam) 0 0 Dfr := by
      simp only [B, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.mul_one, Matrix.one_mul]
      rw [err1bStar_conj]
    have hU : (orthBasisMat err1bPi * B)ᵀ * P * (orthBasisMat err1bPi * B) =
        Matrix.fromBlocks (Matrix.diagonal err1bLam) 0 0 Dfr := by
      calc (orthBasisMat err1bPi * B)ᵀ * P * (orthBasisMat err1bPi * B)
          = Bᵀ * ((orthBasisMat err1bPi)ᵀ * P * orthBasisMat err1bPi) * B := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Bᵀ * Matrix.fromBlocks P₀ 0 0 Dfr * B := by
              rw [orthBasisMat_conj_symmTransition err1bPi_pos err1bQFriend err1bMu, hDfr]
        _ = Matrix.fromBlocks (Matrix.diagonal err1bLam) 0 0 Dfr := hBconj
    ext i j
    rw [submatrix_id_conj (orthBasisMat err1bPi * B) P err1bPerm i j, hU,
      Matrix.fromBlocks_diagonal]
    fin_cases i <;> fin_cases j <;> simp [err1bPerm, err1bLam]
  have hP := isHermitian_symmTransition err1bPi
    (isSymm_balancedFriendshipWeights err1bPi err1bQFriend err1bMu)
  have hW' : Wᴴ * W = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hW
  have hmono5 : Monotone (![-1 / 5, 1 / 10, 4 / 25, 1 / 5, 1] : Fin 5 → ℝ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num
  have hD5 : (Matrix.diagonal (![-1 / 5, 1 / 10, 4 / 25, 1 / 5, 1] : Fin 5 → ℝ)).IsHermitian :=
    isHermitian_diagonal _
  have hPeig : ∀ i : Fin 5, hP.eigenvaluesInc i =
      (![-1 / 5, 1 / 10, 4 / 25, 1 / 5, 1] : Fin 5 → ℝ) i := fun i ↦ by
    have heig := hP.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hW'
      (Fin.cast (Fintype.card_fin 5).symm i)
    have hcongr := IsHermitian.eigenvaluesInc_congr hW_diag
      (isHermitian_conjTranspose_mul_mul W hP) hD5
    have hdiag := hD5.eigenvaluesInc_diagonal hmono5 (Fin.cast (Fintype.card_fin 5).symm i)
    have h1 := congrFun hcongr (Fin.cast (Fintype.card_fin 5).symm i)
    rw [heig] at h1
    exact h1.trans hdiag
  rintro ⟨hcard, htight⟩
  have hstar1 : (isHermitian_symmTransition (starEquilibria err1bPi)
      (isSymm_starWeightMatrix (starEquilibria err1bPi) err1bMu)).eigenvaluesInc
      ⟨1, by decide⟩ = err1bLam 1 :=
    err1bStar_eigenvaluesInc 1
  rcases htight ⟨1, by decide⟩ with hlow | hhigh
  · have hl : hP.eigenvaluesInc (Fin.castLE hcard ⟨1, by decide⟩) = 1 / 10 := by
      have hp1 : hP.eigenvaluesInc (Fin.castLE hcard ⟨1, by decide⟩) =
          hP.eigenvaluesInc (1 : Fin 5) := by congr 1
      rw [hp1, hPeig 1]; norm_num
    rw [hl, hstar1] at hlow
    norm_num [err1bLam] at hlow
  · have hh : hP.eigenvaluesInc
        ⟨(⟨1, by decide⟩ : Fin (Fintype.card (Fin (2 + 1)))).1 +
          (Fintype.card (Fin (2 * 2 + 1)) - Fintype.card (Fin (2 + 1))),
          by simp⟩ = 1 / 5 := by
      have hp3 : hP.eigenvaluesInc
          ⟨(⟨1, by decide⟩ : Fin (Fintype.card (Fin (2 + 1)))).1 +
            (Fintype.card (Fin (2 * 2 + 1)) - Fintype.card (Fin (2 + 1))),
            by simp⟩ = hP.eigenvaluesInc (3 : Fin 5) := by congr 1
      rw [hp3, hPeig 3]; norm_num
    rw [hh, hstar1] at hhigh
    norm_num [err1bLam] at hhigh

end Papers.arxiv_2501_02117
