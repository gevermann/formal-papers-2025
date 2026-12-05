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

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2506_03947.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Analysis of the Block $\alpha$-Circulant Preconditioned System

Formalizes Section 2.1 (Lemma 1, Theorem 1, and repaired Remark 1) of `arXiv:2506.03947`:

1. Explicit lower-triangular block inverse $\mathcal{A}^{-1}$ and the block selection identity
   $E_{\ell-1}^\top \mathcal{A}^{-1} E_0 = A^{-\ell}$.
2. **Lemma 1 (`lemma:Zalpha`)**: invertibility of $Z_\alpha$ and $\mathcal{P}_\alpha$, and the
   Woodbury inverse formula
   $\mathcal{P}_\alpha^{-1} = \mathcal{A}^{-1} + \mathcal{A}^{-1} E_0 Z_\alpha^{-1}
   E_{\ell-1}^\top \mathcal{A}^{-1}$.
3. **Theorem 1 (`thm:evals`) & Remark 1 (repaired)**: block upper-triangular form of
   $\mathcal{P}_\alpha^{-1} \mathcal{A}$, exact characteristic polynomial, unit-eigenvalue
   multiplicity $(\ell - 1)|n|$, exact spectrum characterization, and the eigenvalue clustering
   bound $|\lambda - 1| \le \alpha / (1 - \eta)$ under $1 \le \mu_{\min}(A)$.

## Source correspondence

- Lemma 1 (`lemma:Zalpha`), Theorem 1 (`thm:evals`), and Remark 1 (repaired) of
  `arXiv:2506.03947` (`Resubmission.tex`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2506_03947/Errata.lean`.
-/

namespace Papers.arxiv_2506_03947

open Matrix Polynomial
open scoped Matrix

public section

/-! ### Section 1: Explicit block inverse of $\mathcal{A}$ and block embeddings -/

section AllAtOnceInverse

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Explicit block lower-triangular inverse of $\mathcal{A}$: the $(i, j)$ block is
$(A^{-1})^{i - j + 1}$ for $j \le i$ and $0$ for $j > i$. -/
noncomputable def allAtOnceInv (ℓ : ℕ) (A : Matrix n n ℝ) :
    Matrix (Fin ℓ × n) (Fin ℓ × n) ℝ :=
  Matrix.of fun ip jq ↦
    if jq.1.1 ≤ ip.1.1 then ((A⁻¹) ^ (ip.1.1 - jq.1.1 + 1)) ip.2 jq.2 else 0

/-- Definitional expansion of `allAtOnceInv`. -/
theorem allAtOnceInv_def (ℓ : ℕ) (A : Matrix n n ℝ) :
    allAtOnceInv ℓ A = Matrix.of fun ip jq ↦
      if jq.1.1 ≤ ip.1.1 then ((A⁻¹) ^ (ip.1.1 - jq.1.1 + 1)) ip.2 jq.2 else 0 := by
  rfl

/-- Entrywise formula for `allAtOnceInv`. -/
@[simp]
theorem allAtOnceInv_apply (ℓ : ℕ) (A : Matrix n n ℝ) (i j : Fin ℓ) (p q : n) :
    allAtOnceInv ℓ A (i, p) (j, q) =
      if j.1 ≤ i.1 then ((A⁻¹) ^ (i.1 - j.1 + 1)) p q else 0 := by
  rfl

/-- Right-inverse identity $\mathcal{A} \mathcal{A}^{-1} = I$ whenever $A$ is invertible. -/
theorem allAtOnceMatrix_mul_allAtOnceInv (ℓ : ℕ) {A : Matrix n n ℝ} (hA : IsUnit A) :
    allAtOnceMatrix ℓ A * allAtOnceInv ℓ A = 1 := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  have hAAinv : A * A⁻¹ = 1 := mul_nonsing_inv A hdet
  ext ⟨i, p⟩ ⟨j, q⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hrow : ∀ k : Fin ℓ,
      (∑ r : n, allAtOnceMatrix ℓ A (i, p) (k, r) * allAtOnceInv ℓ A (k, r) (j, q)) =
        (if i = k then (if j.1 ≤ k.1 then (A * (A⁻¹) ^ (k.1 - j.1 + 1)) p q else 0) else 0) -
          (if i.1 = k.1 + 1 then (if j.1 ≤ k.1 then ((A⁻¹) ^ (k.1 - j.1 + 1)) p q else 0)
            else 0) := by
    intro k
    have hsplit :
        (∑ r : n, allAtOnceMatrix ℓ A (i, p) (k, r) * allAtOnceInv ℓ A (k, r) (j, q)) =
          (∑ r : n, (if i = k then A p r else 0) * allAtOnceInv ℓ A (k, r) (j, q)) -
            (∑ r : n, (if i.1 = k.1 + 1 ∧ p = r then (1 : ℝ) else 0) *
              allAtOnceInv ℓ A (k, r) (j, q)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [allAtOnceMatrix_apply, sub_mul]
    rw [hsplit]
    congr 1
    · by_cases hik : i = k
      · by_cases hjk : j.1 ≤ k.1
        · simp [hik, hjk, Matrix.mul_apply]
        · simp [hik, hjk]
      · simp [hik]
    · by_cases hsub : i.1 = k.1 + 1
      · rw [Finset.sum_eq_single p]
        · by_cases hjk : j.1 ≤ k.1 <;> simp [hsub, hjk]
        · intro r _ hr; simp [Ne.symm hr]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      · simp [hsub]
  simp_rw [hrow, Finset.sum_sub_distrib]
  have h1 :
      (∑ k : Fin ℓ, if i = k then
          (if j.1 ≤ k.1 then (A * (A⁻¹) ^ (k.1 - j.1 + 1)) p q else 0) else 0) =
        if j.1 ≤ i.1 then (A * (A⁻¹) ^ (i.1 - j.1 + 1)) p q else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 :
      (∑ k : Fin ℓ, if i.1 = k.1 + 1 then
          (if j.1 ≤ k.1 then ((A⁻¹) ^ (k.1 - j.1 + 1)) p q else 0) else 0) =
        if j.1 < i.1 then ((A⁻¹) ^ (i.1 - j.1)) p q else 0 := by
    by_cases hi0 : i.1 = 0
    · have hnotlt : ¬ j.1 < i.1 := by omega
      simp only [hnotlt, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : i.1 ≠ k.1 + 1 := by omega
      simp [hne]
    · have hklt : i.1 - 1 < ℓ := by omega
      let k₀ : Fin ℓ := ⟨i.1 - 1, hklt⟩
      rw [Finset.sum_eq_single k₀]
      · have hsucc : i.1 = k₀.1 + 1 := by dsimp [k₀]; omega
        have hle_iff : j.1 ≤ k₀.1 ↔ j.1 < i.1 := by dsimp [k₀]; omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hsucc h]
        by_cases hlt : j.1 < i.1
        · have hexp : k₀.1 - j.1 + 1 = i.1 - j.1 := by dsimp [k₀]; omega
          simp only [hle_iff, hlt, ↓reduceIte, hexp]
        · simp only [hle_iff, hlt, ↓reduceIte]
      · intro k _ hk
        have hne : i.1 ≠ k.1 + 1 := by
          intro heq
          apply hk
          ext
          dsimp [k₀]
          omega
        simp [hne]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
  rw [h1, h2, Matrix.one_apply]
  simp only [Prod.mk.injEq]
  by_cases hlt : j.1 < i.1
  · have hle : j.1 ≤ i.1 := hlt.le
    have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
    have hpow : A * (A⁻¹) ^ (i.1 - j.1 + 1) = (A⁻¹) ^ (i.1 - j.1) := by
      rw [pow_succ', ← Matrix.mul_assoc, hAAinv, Matrix.one_mul]
    simp only [hlt, hle, hne, false_and, ↓reduceIte, hpow, sub_self]
  · by_cases heq : i = j
    · subst heq
      simp [hAAinv, Matrix.one_apply]
    · have hnotle : ¬ j.1 ≤ i.1 := by
        intro hle
        exact heq (Fin.ext (by omega))
      simp [hlt, heq, hnotle]

/-- Left-inverse identity $\mathcal{A}^{-1} \mathcal{A} = I$ whenever $A$ is invertible. -/
theorem allAtOnceInv_mul_allAtOnceMatrix (ℓ : ℕ) {A : Matrix n n ℝ} (hA : IsUnit A) :
    allAtOnceInv ℓ A * allAtOnceMatrix ℓ A = 1 :=
  mul_eq_one_comm.mp (allAtOnceMatrix_mul_allAtOnceInv ℓ hA)

/-- Invertibility of $\mathcal{A}$ whenever $A$ is invertible. -/
theorem allAtOnceMatrix_isUnit (ℓ : ℕ) {A : Matrix n n ℝ} (hA : IsUnit A) :
    IsUnit (allAtOnceMatrix ℓ A) :=
  ⟨⟨allAtOnceMatrix ℓ A, allAtOnceInv ℓ A,
    allAtOnceMatrix_mul_allAtOnceInv ℓ hA, allAtOnceInv_mul_allAtOnceMatrix ℓ hA⟩, rfl⟩

/-- Explicit formula for $\mathcal{A}^{-1}$ whenever $A$ is invertible. -/
theorem allAtOnceMatrix_inv_eq (ℓ : ℕ) {A : Matrix n n ℝ} (hA : IsUnit A) :
    (allAtOnceMatrix ℓ A)⁻¹ = allAtOnceInv ℓ A :=
  Matrix.inv_eq_right_inv (allAtOnceMatrix_mul_allAtOnceInv ℓ hA)

private lemma mul_blockEmb_apply {ℓ : ℕ} (M : Matrix (Fin ℓ × n) (Fin ℓ × n) ℝ) (k : Fin ℓ)
    (i : Fin ℓ) (p q : n) :
    (M * blockEmb ℓ n k) (i, p) q = M (i, p) (k, q) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single q]
    · simp [blockEmb_apply]
    · intro r _ hr; simp [blockEmb_apply, hr]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  · intro j _ hj
    exact Finset.sum_eq_zero fun r _ ↦ by simp [blockEmb_apply, hj]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma blockEmb_transpose_mul_apply {ℓ : ℕ} {m : Type*} (k : Fin ℓ)
    (M : Matrix (Fin ℓ × n) m ℝ) (p : n) (q : m) :
    ((blockEmb ℓ n k)ᵀ * M) p q = M (k, p) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single p]
    · simp [blockEmb_apply]
    · intro r _ hr; simp [blockEmb_apply, hr]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · intro i _ hi
    exact Finset.sum_eq_zero fun r _ ↦ by simp [blockEmb_apply, hi]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma mul_blockEmb_transpose_apply {ℓ : ℕ} (M : Matrix (Fin ℓ × n) n ℝ) (k : Fin ℓ)
    (i : Fin ℓ) (p : n) (j : Fin ℓ) (q : n) :
    (M * (blockEmb ℓ n k)ᵀ) (i, p) (j, q) = if j = k then M (i, p) q else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single q]
  · by_cases hjk : j = k <;> simp [blockEmb_apply, hjk]
  · intro r _ hr; simp [blockEmb_apply, Ne.symm hr]
  · intro hq; exact absurd (Finset.mem_univ q) hq

/-- Block selection identity $E_{\ell-1}^\top \mathcal{A}^{-1} E_0 = A^{-\ell}$ (Lemma 1 proof). -/
theorem blockEmb_transpose_mul_inv_mul_blockEmb {ℓ : ℕ} (hℓ : 0 < ℓ) {A : Matrix n n ℝ}
    (hA : IsUnit A) :
    (blockEmb ℓ n ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩)ᵀ * (allAtOnceMatrix ℓ A)⁻¹ *
        blockEmb ℓ n ⟨0, hℓ⟩ =
      (A⁻¹) ^ ℓ := by
  rw [allAtOnceMatrix_inv_eq ℓ hA]
  ext p q
  rw [Matrix.mul_assoc, blockEmb_transpose_mul_apply, mul_blockEmb_apply, allAtOnceInv_apply]
  have hexp : ℓ - 1 + 1 = ℓ := by omega
  simp [hexp]

end AllAtOnceInverse

/-! ### Section 2: Spectral diagonalization helpers and Lemma 1 (`lemma:Zalpha`) -/

section Lemma1AndSpectrumHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma orthog_mul_transpose {A : Matrix n n ℝ} (hA : A.PosDef) :
    (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
        (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary

private lemma orthog_transpose_mul {A : Matrix n n ℝ} (hA : A.PosDef) :
    (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᵀ *
        (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary

private lemma posDef_spectral_eq {A : Matrix n n ℝ} (hA : A.PosDef) :
    A = (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal hA.isHermitian.eigenvalues *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  have h := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using h

private lemma orthog_conj_mul {Q : Matrix n n ℝ} (hQtQ : Qᵀ * Q = 1) (B C : Matrix n n ℝ) :
    (Q * B * Qᵀ) * (Q * C * Qᵀ) = Q * (B * C) * Qᵀ := by
  calc
    (Q * B * Qᵀ) * (Q * C * Qᵀ) = Q * B * (Qᵀ * Q) * C * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (B * C) * Qᵀ := by rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma orthog_conj_pow {Q : Matrix n n ℝ} (hQQt : Q * Qᵀ = 1) (hQtQ : Qᵀ * Q = 1)
    (B : Matrix n n ℝ) (k : ℕ) :
    (Q * B * Qᵀ) ^ k = Q * B ^ k * Qᵀ := by
  induction k with
  | zero => simp [hQQt]
  | succ k ih => rw [pow_succ, pow_succ, ih, orthog_conj_mul hQtQ]

private lemma isUnit_diagonal_of_ne_zero (d : n → ℝ) (hd : ∀ j, d j ≠ 0) :
    IsUnit (Matrix.diagonal d) := by
  refine ⟨⟨Matrix.diagonal d, Matrix.diagonal (fun j ↦ (d j)⁻¹), ?_, ?_⟩, rfl⟩
  · rw [diagonal_mul_diagonal]
    convert diagonal_one with j
    exact mul_inv_cancel₀ (hd j)
  · rw [diagonal_mul_diagonal]
    convert diagonal_one with j
    exact inv_mul_cancel₀ (hd j)

private lemma orthog_conj_inv {Q : Matrix n n ℝ} (hQQt : Q * Qᵀ = 1) (hQtQ : Qᵀ * Q = 1)
    {d : n → ℝ} (hd : ∀ j, d j ≠ 0) :
    (Q * Matrix.diagonal d * Qᵀ)⁻¹ = Q * Matrix.diagonal (fun j ↦ (d j)⁻¹) * Qᵀ := by
  apply Matrix.inv_eq_right_inv
  rw [orthog_conj_mul hQtQ, diagonal_mul_diagonal]
  have h1 : Matrix.diagonal (fun j ↦ d j * (d j)⁻¹) = 1 := by
    convert diagonal_one with j
    exact mul_inv_cancel₀ (hd j)
  rw [h1, Matrix.mul_one, hQQt]

private lemma posDef_inv_eq_orthog_conj {A : Matrix n n ℝ} (hA : A.PosDef) :
    A⁻¹ = (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal (fun j ↦ (hA.isHermitian.eigenvalues j)⁻¹) *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  conv_lhs => rw [posDef_spectral_eq hA]
  exact orthog_conj_inv (orthog_mul_transpose hA) (orthog_transpose_mul hA)
    fun j ↦ (hA.eigenvalues_pos j).ne'

private lemma posDef_inv_pow_eq_orthog_conj (ℓ : ℕ) {A : Matrix n n ℝ} (hA : A.PosDef) :
    (A⁻¹) ^ ℓ = (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal (fun j ↦ ((hA.isHermitian.eigenvalues j) ^ ℓ)⁻¹) *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  rw [posDef_inv_eq_orthog_conj hA,
    orthog_conj_pow (orthog_mul_transpose hA) (orthog_transpose_mul hA), diagonal_pow]
  congr 2
  apply congrArg Matrix.diagonal
  ext j
  simp [inv_pow]

private lemma woodburyZ_eq_orthog_conj (ℓ : ℕ) (α : ℝ) {A : Matrix n n ℝ} (hA : A.PosDef) :
    woodburyZ ℓ α A = (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal (fun j ↦
        α⁻¹ * (1 - α * ((hA.isHermitian.eigenvalues j) ^ ℓ)⁻¹)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  set Q : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  have hQQt : Q * Qᵀ = 1 := orthog_mul_transpose hA
  rw [woodburyZ_def, posDef_inv_pow_eq_orthog_conj ℓ hA]
  have h1 : (1 : Matrix n n ℝ) = Q * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Qᵀ := by
    rw [diagonal_one, Matrix.mul_one, hQQt]
  conv_lhs => rw [h1]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub,
    ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma woodburyZ_diag_ne_zero (ℓ : ℕ) {α : ℝ} (hα : 0 < α) {A : Matrix n n ℝ}
    (hA : A.PosDef) (hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ) (j : n) :
    α⁻¹ * (1 - α * ((hA.isHermitian.eigenvalues j) ^ ℓ)⁻¹) ≠ 0 := by
  have hμpow : (hA.isHermitian.eigenvalues j) ^ ℓ ≠ 0 :=
    pow_ne_zero ℓ (hA.eigenvalues_pos j).ne'
  refine mul_ne_zero (inv_ne_zero hα.ne') ?_
  intro h0
  have h1 : α * ((hA.isHermitian.eigenvalues j) ^ ℓ)⁻¹ = 1 := by linarith
  have h2 : α = (hA.isHermitian.eigenvalues j) ^ ℓ := by
    calc
      α = α * (((hA.isHermitian.eigenvalues j) ^ ℓ)⁻¹ * (hA.isHermitian.eigenvalues j) ^ ℓ) := by
        rw [inv_mul_cancel₀ hμpow, mul_one]
      _ = (α * ((hA.isHermitian.eigenvalues j) ^ ℓ)⁻¹) * (hA.isHermitian.eigenvalues j) ^ ℓ := by
        ring
      _ = (hA.isHermitian.eigenvalues j) ^ ℓ := by rw [h1, one_mul]
  exact hα_ne j h2

/-- **Lemma 1 (Part 1, `lemma:Zalpha`)**: if $A$ is SPD, $\alpha > 0$, and $\alpha \ne \mu_j^\ell$
for every eigenvalue $\mu_j$ of $A$, then $Z_\alpha = \alpha^{-1}(I - \alpha A^{-\ell})$ is
invertible. -/
theorem woodburyZ_isUnit {ℓ : ℕ} {α : ℝ} (hα : 0 < α) {A : Matrix n n ℝ} (hA : A.PosDef)
    (hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ) :
    IsUnit (woodburyZ ℓ α A) := by
  rw [woodburyZ_eq_orthog_conj ℓ α hA]
  set Q : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  have hQ : IsUnit Q := ⟨⟨Q, Qᵀ, orthog_mul_transpose hA, orthog_transpose_mul hA⟩, rfl⟩
  have hQt : IsUnit Qᵀ := ⟨⟨Qᵀ, Q, orthog_transpose_mul hA, orthog_mul_transpose hA⟩, rfl⟩
  exact (hQ.mul (isUnit_diagonal_of_ne_zero _ (woodburyZ_diag_ne_zero ℓ hα hA hα_ne))).mul hQt

private lemma woodburyZ_inv_eq_orthog_conj (ℓ : ℕ) {α : ℝ} (hα : 0 < α) {A : Matrix n n ℝ}
    (hA : A.PosDef) (hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ) :
    (woodburyZ ℓ α A)⁻¹ = (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal (fun j ↦
        α * (hA.isHermitian.eigenvalues j) ^ ℓ / ((hA.isHermitian.eigenvalues j) ^ ℓ - α)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  rw [woodburyZ_eq_orthog_conj ℓ α hA,
    orthog_conj_inv (orthog_mul_transpose hA) (orthog_transpose_mul hA)
      (woodburyZ_diag_ne_zero ℓ hα hA hα_ne)]
  congr 2
  apply congrArg Matrix.diagonal
  ext j
  have hμpow : (hA.isHermitian.eigenvalues j) ^ ℓ ≠ 0 :=
    pow_ne_zero ℓ (hA.eigenvalues_pos j).ne'
  have hsub : (hA.isHermitian.eigenvalues j) ^ ℓ - α ≠ 0 := sub_ne_zero.mpr (hα_ne j).symm
  field_simp [hα.ne', hμpow, hsub]

private lemma inv_neg_of_isUnit {M : Matrix n n ℝ} (hM : IsUnit M) : (-M)⁻¹ = -M⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM)]

/-- **Lemma 1 (Part 2, `lemma:Zalpha`)**: under the hypotheses of Lemma 1, the block
$\alpha$-circulant preconditioner $\mathcal{P}_\alpha$ is invertible. -/
theorem blockAlphaPrecond_isUnit {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα : 0 < α) {A : Matrix n n ℝ}
    (hA : A.PosDef) (hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ) :
    IsUnit (blockAlphaPrecond ℓ α A) := by
  rw [blockAlphaPrecond_eq_allAtOnce_sub hℓ α A, sub_eq_add_neg, ← neg_smul]
  rw [Matrix.isUnit_add_smul_mul_iff _ _ (neg_ne_zero.mpr hα.ne')
    (allAtOnceMatrix_isUnit ℓ hA.isUnit)]
  rw [blockEmb_transpose_mul_inv_mul_blockEmb hℓ hA.isUnit]
  have hcap : (-α)⁻¹ • (1 : Matrix n n ℝ) + (A⁻¹) ^ ℓ = -woodburyZ ℓ α A := by
    rw [woodburyZ_eq_smul_sub hα.ne' A, inv_neg, neg_smul]
    abel
  rw [hcap, IsUnit.neg_iff]
  exact woodburyZ_isUnit hα hA hα_ne

/-- **Lemma 1 (Part 3, `lemma:Zalpha`)**: Sherman–Morrison–Woodbury inverse formula
$\mathcal{P}_\alpha^{-1} = \mathcal{A}^{-1} + \mathcal{A}^{-1} E_0 Z_\alpha^{-1}
E_{\ell-1}^\top \mathcal{A}^{-1}$. -/
theorem blockAlphaPrecond_inv_eq {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα : 0 < α) {A : Matrix n n ℝ}
    (hA : A.PosDef) (hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ) :
    (blockAlphaPrecond ℓ α A)⁻¹ =
      (allAtOnceMatrix ℓ A)⁻¹ +
        (allAtOnceMatrix ℓ A)⁻¹ * blockEmb ℓ n ⟨0, hℓ⟩ * (woodburyZ ℓ α A)⁻¹ *
          (blockEmb ℓ n ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩)ᵀ * (allAtOnceMatrix ℓ A)⁻¹ := by
  have hcap :
      (-α)⁻¹ • (1 : Matrix n n ℝ) +
        (blockEmb ℓ n ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩)ᵀ * (allAtOnceMatrix ℓ A)⁻¹ *
          blockEmb ℓ n ⟨0, hℓ⟩ = -woodburyZ ℓ α A := by
    rw [blockEmb_transpose_mul_inv_mul_blockEmb hℓ hA.isUnit, woodburyZ_eq_smul_sub hα.ne' A,
      inv_neg, neg_smul]
    abel
  have hZU : IsUnit (woodburyZ ℓ α A) := woodburyZ_isUnit hα hA hα_ne
  have hcapU : IsUnit ((-α)⁻¹ • (1 : Matrix n n ℝ) +
      (blockEmb ℓ n ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩)ᵀ * (allAtOnceMatrix ℓ A)⁻¹ *
        blockEmb ℓ n ⟨0, hℓ⟩) := by
    rw [hcap, IsUnit.neg_iff]
    exact hZU
  rw [blockAlphaPrecond_eq_allAtOnce_sub hℓ α A, sub_eq_add_neg, ← neg_smul,
    Matrix.woodbury_inv_add_smul_mul (neg_ne_zero.mpr hα.ne')
      (allAtOnceMatrix_isUnit ℓ hA.isUnit) hcapU, hcap, inv_neg_of_isUnit hZU]
  simp only [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]

end Lemma1AndSpectrumHelpers

/-! ### Section 3: Theorem 1 (`thm:evals`) and Remark 1 (repaired) -/

section Theorem1AndRemark1

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Preconditioned operator factorization
$\mathcal{P}_\alpha^{-1} \mathcal{A} = I + \mathcal{A}^{-1} E_0 Z_\alpha^{-1} E_{\ell-1}^\top$.
-/
theorem precond_mul_allAtOnce_eq_one_add {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα : 0 < α)
    {A : Matrix n n ℝ} (hA : A.PosDef)
    (hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ) :
    (blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A =
      1 + (allAtOnceMatrix ℓ A)⁻¹ * blockEmb ℓ n ⟨0, hℓ⟩ * (woodburyZ ℓ α A)⁻¹ *
        (blockEmb ℓ n ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩)ᵀ := by
  have hdetA : IsUnit (allAtOnceMatrix ℓ A).det :=
    (isUnit_iff_isUnit_det _).mp (allAtOnceMatrix_isUnit ℓ hA.isUnit)
  rw [blockAlphaPrecond_inv_eq hℓ hα hA hα_ne, Matrix.add_mul,
    nonsing_inv_mul _ hdetA, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, nonsing_inv_mul _ hdetA, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- Explicit block upper-triangular entrywise formula for $\mathcal{P}_\alpha^{-1} \mathcal{A}$
(Theorem 1 proof). -/
theorem precond_mul_allAtOnce_apply {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα : 0 < α)
    {A : Matrix n n ℝ} (hA : A.PosDef)
    (hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ)
    (i j : Fin ℓ) (p q : n) :
    ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A) (i, p) (j, q) =
      if i = j ∧ i.1 < ℓ - 1 then (1 : Matrix n n ℝ) p q
      else if i.1 < ℓ - 1 ∧ j.1 = ℓ - 1 then ((A⁻¹) ^ (i.1 + 1) * (woodburyZ ℓ α A)⁻¹) p q
      else if i.1 = ℓ - 1 ∧ j.1 = ℓ - 1 then (1 + (A⁻¹) ^ ℓ * (woodburyZ ℓ α A)⁻¹) p q
      else 0 := by
  rw [precond_mul_allAtOnce_eq_one_add hℓ hα hA hα_ne, Matrix.add_apply,
    allAtOnceMatrix_inv_eq ℓ hA.isUnit]
  have hcol :
      (allAtOnceInv ℓ A * blockEmb ℓ n ⟨0, hℓ⟩ * (woodburyZ ℓ α A)⁻¹) (i, p) q =
        ((A⁻¹) ^ (i.1 + 1) * (woodburyZ ℓ α A)⁻¹) p q := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_blockEmb_apply, allAtOnceInv_apply]
    simp
  have hterm :
      (allAtOnceInv ℓ A * blockEmb ℓ n ⟨0, hℓ⟩ * (woodburyZ ℓ α A)⁻¹ *
          (blockEmb ℓ n ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩)ᵀ) (i, p) (j, q) =
        if j.1 = ℓ - 1 then ((A⁻¹) ^ (i.1 + 1) * (woodburyZ ℓ α A)⁻¹) p q else 0 := by
    rw [mul_blockEmb_transpose_apply, hcol]
    have hfin : j = ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ ↔ j.1 = ℓ - 1 := Fin.ext_iff
    simp [hfin]
  rw [hterm, Matrix.one_apply]
  simp only [Prod.mk.injEq]
  by_cases hi : i.1 < ℓ - 1
  · by_cases hij : i = j
    · subst hij
      have hjne : i.1 ≠ ℓ - 1 := hi.ne
      simp [hi, hjne, Matrix.one_apply]
    · by_cases hj : j.1 = ℓ - 1
      · simp [hi, hij, hj]
      · simp [hi, hij, hj]
  · have hi_eq : i.1 = ℓ - 1 := by omega
    by_cases hj : j.1 = ℓ - 1
    · have hij : i = j := Fin.ext (hi_eq.trans hj.symm)
      have hexp : ℓ - 1 + 1 = ℓ := by omega
      simp [hj, hij, hexp, Matrix.add_apply, Matrix.one_apply]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi_eq)
      simp [hi_eq, hj, hij]

/-- Orthogonal diagonalization of the bottom-right block
$I_n + A^{-\ell} Z_\alpha^{-1} = Q \, \mathrm{diag}(\mu_j^\ell / (\mu_j^\ell - \alpha)) \, Q^\top$.
-/
theorem lastBlock_eq_orthog_conj {ℓ : ℕ} {α : ℝ} (hα : 0 < α) {A : Matrix n n ℝ}
    (hA : A.PosDef) (hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ) :
    (1 : Matrix n n ℝ) + (A⁻¹) ^ ℓ * (woodburyZ ℓ α A)⁻¹ =
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
        Matrix.diagonal (fun j ↦
          (hA.isHermitian.eigenvalues j) ^ ℓ / ((hA.isHermitian.eigenvalues j) ^ ℓ - α)) *
        (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  set Q : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  have hQQt : Q * Qᵀ = 1 := orthog_mul_transpose hA
  have hQtQ : Qᵀ * Q = 1 := orthog_transpose_mul hA
  rw [posDef_inv_pow_eq_orthog_conj ℓ hA, woodburyZ_inv_eq_orthog_conj ℓ hα hA hα_ne,
    orthog_conj_mul hQtQ, diagonal_mul_diagonal]
  have h1 : (1 : Matrix n n ℝ) = Q * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Qᵀ := by
    rw [diagonal_one, Matrix.mul_one, hQQt]
  conv_lhs => rw [h1]
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  congr 2
  apply congrArg Matrix.diagonal
  ext j
  have hμpow : (hA.isHermitian.eigenvalues j) ^ ℓ ≠ 0 :=
    pow_ne_zero ℓ (hA.eigenvalues_pos j).ne'
  have hsub : (hA.isHermitian.eigenvalues j) ^ ℓ - α ≠ 0 := sub_ne_zero.mpr (hα_ne j).symm
  field_simp [hμpow, hsub]
  ring

/-- Identity $I_n + A^{-\ell} Z_\alpha^{-1} = I_n - \alpha (\alpha I_n - A^\ell)^{-1}$
(Theorem 2 proof, line 225). -/
theorem lastBlock_eq_one_sub_smul_inv {ℓ : ℕ} {α : ℝ} (hα : 0 < α) {A : Matrix n n ℝ}
    (hA : A.PosDef) (hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ) :
    (1 : Matrix n n ℝ) + (A⁻¹) ^ ℓ * (woodburyZ ℓ α A)⁻¹ =
      (1 : Matrix n n ℝ) - α • (α • (1 : Matrix n n ℝ) - A ^ ℓ)⁻¹ := by
  rw [lastBlock_eq_orthog_conj hα hA hα_ne]
  set Q : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  have hQQt : Q * Qᵀ = 1 := orthog_mul_transpose hA
  have hQtQ : Qᵀ * Q = 1 := orthog_transpose_mul hA
  have hApow : A ^ ℓ = Q * Matrix.diagonal (fun j ↦ (hA.isHermitian.eigenvalues j) ^ ℓ) * Qᵀ := by
    conv_lhs => rw [posDef_spectral_eq hA]
    rw [orthog_conj_pow hQQt hQtQ, diagonal_pow]
    rfl
  have hshift : α • (1 : Matrix n n ℝ) - A ^ ℓ =
      Q * Matrix.diagonal (fun j ↦ α - (hA.isHermitian.eigenvalues j) ^ ℓ) * Qᵀ := by
    have h1 : α • (1 : Matrix n n ℝ) = Q * Matrix.diagonal (fun _ ↦ α) * Qᵀ := by
      have hdiag : Matrix.diagonal (fun _ : n ↦ α) = α • (1 : Matrix n n ℝ) := by
        rw [← diagonal_one, ← diagonal_smul]
        congr 1
        ext
        simp
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQt]
    rw [h1, hApow, ← Matrix.sub_mul, ← Matrix.mul_sub, ← diagonal_sub]
  have hdne : ∀ j : n, α - (hA.isHermitian.eigenvalues j) ^ ℓ ≠ 0 :=
    fun j ↦ sub_ne_zero.mpr (hα_ne j)
  rw [hshift, orthog_conj_inv hQQt hQtQ hdne]
  have h1 : (1 : Matrix n n ℝ) = Q * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Qᵀ := by
    rw [diagonal_one, Matrix.mul_one, hQQt]
  conv_rhs => rw [h1]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub,
    ← diagonal_smul, diagonal_sub]
  congr 2
  apply congrArg Matrix.diagonal
  ext j
  have hsub : (hA.isHermitian.eigenvalues j) ^ ℓ - α ≠ 0 := sub_ne_zero.mpr (hα_ne j).symm
  have hsub' : α - (hA.isHermitian.eigenvalues j) ^ ℓ ≠ 0 := hdne j
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hsub, hsub']
  ring

/-- **Theorem 1 (`thm:evals`, characteristic polynomial)**:
$\chi_{\mathcal{P}_\alpha^{-1} \mathcal{A}}(X) = (X - 1)^{(\ell - 1)|n|}
\prod_{j \in n} (X - \mu_j^\ell / (\mu_j^\ell - \alpha))$. -/
theorem charpoly_precond_mul_allAtOnce {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα : 0 < α)
    {A : Matrix n n ℝ} (hA : A.PosDef)
    (hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ) :
    ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A).charpoly =
      (X - 1) ^ ((ℓ - 1) * Fintype.card n) *
        ∏ j : n, (X - C ((hA.isHermitian.eigenvalues j) ^ ℓ /
          ((hA.isHermitian.eigenvalues j) ^ ℓ - α))) := by
  set M := (blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A
  by_cases hne : IsEmpty n
  · have : IsEmpty (Fin ℓ × n) := ⟨fun x ↦ hne.false x.2⟩
    simp [M]
  · rw [not_isEmpty_iff] at hne
    have htri : M.BlockTriangular Prod.fst := by
      intro ⟨i, p⟩ ⟨j, q⟩ hji
      dsimp only at hji
      have hneij : i ≠ j := ne_of_gt hji
      have hnotlt : ¬ (j.1 = ℓ - 1) := by omega
      simp [M, precond_mul_allAtOnce_apply hℓ hα hA hα_ne, hneij, hnotlt]
    rw [htri.charpoly]
    have himg : Finset.image Prod.fst (Finset.univ : Finset (Fin ℓ × n)) = Finset.univ := by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨(a, Classical.arbitrary n), rfl⟩
    rw [himg]
    let last : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last), mul_comm]
    let hblock_equiv : ∀ a : Fin ℓ, {x : Fin ℓ × n // x.1 = a} ≃ n := fun a ↦
      { toFun := fun x ↦ x.1.2
        invFun := fun p ↦ ⟨(a, p), rfl⟩
        left_inv := fun ⟨⟨i, p⟩, hi⟩ ↦ by subst hi; rfl
        right_inv := fun _ ↦ rfl }
    have hdiag_lt : ∀ a ∈ Finset.univ.erase last,
        (M.toSquareBlock Prod.fst a).charpoly = (X - 1) ^ Fintype.card n := by
      intro a ha
      have hne_last : a ≠ last := (Finset.mem_erase.mp ha).1
      have ha_lt : a.1 < ℓ - 1 := by
        have hlt : a.1 < ℓ := a.2
        have hne' : a.1 ≠ ℓ - 1 := fun h ↦ hne_last (Fin.ext h)
        omega
      rw [← Matrix.charpoly_reindex (hblock_equiv a)]
      have hre : Matrix.reindex (hblock_equiv a) (hblock_equiv a)
          (M.toSquareBlock Prod.fst a) = 1 := by
        ext p q
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
          hblock_equiv, M, precond_mul_allAtOnce_apply hℓ hα hA hα_ne, ha_lt]
      rw [hre, Matrix.charpoly_one]
    have hprod_lt :
        (∏ a ∈ Finset.univ.erase last, (M.toSquareBlock Prod.fst a).charpoly) =
          (X - 1) ^ ((ℓ - 1) * Fintype.card n) := by
      rw [Finset.prod_congr rfl hdiag_lt, Finset.prod_const, Finset.card_erase_of_mem
        (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    have hdiag_last :
        (M.toSquareBlock Prod.fst last).charpoly =
          ∏ j : n, (X - C ((hA.isHermitian.eigenvalues j) ^ ℓ /
            ((hA.isHermitian.eigenvalues j) ^ ℓ - α))) := by
      rw [← Matrix.charpoly_reindex (hblock_equiv last)]
      have hre : Matrix.reindex (hblock_equiv last) (hblock_equiv last)
          (M.toSquareBlock Prod.fst last) = 1 + (A⁻¹) ^ ℓ * (woodburyZ ℓ α A)⁻¹ := by
        ext p q
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
          hblock_equiv, M, precond_mul_allAtOnce_apply hℓ hα hA hα_ne, last]
      rw [hre, lastBlock_eq_orthog_conj hα hA hα_ne, Matrix.charpoly_mul_comm,
        ← Matrix.mul_assoc, orthog_transpose_mul hA, Matrix.one_mul, Matrix.charpoly_diagonal]
    rw [hprod_lt, hdiag_last]

/-- **Theorem 1 (`thm:evals`, multiplicity of $1$)**: the algebraic multiplicity of the eigenvalue
$1$ of $\mathcal{P}_\alpha^{-1} \mathcal{A}$ is $(\ell - 1)|n|$. -/
theorem rootMultiplicity_one_charpoly_precond_mul_allAtOnce {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ}
    (hα : 0 < α) {A : Matrix n n ℝ} (hA : A.PosDef)
    (hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ) :
    (((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A).charpoly).rootMultiplicity 1 =
      (ℓ - 1) * Fintype.card n := by
  rw [charpoly_precond_mul_allAtOnce hℓ hα hA hα_ne]
  set p₁ : ℝ[X] := (X - 1) ^ ((ℓ - 1) * Fintype.card n)
  set p₂ : ℝ[X] := ∏ j : n, (X - C ((hA.isHermitian.eigenvalues j) ^ ℓ /
    ((hA.isHermitian.eigenvalues j) ^ ℓ - α)))
  have hp₁ : p₁ ≠ 0 := pow_ne_zero _ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ))
  have hp₂_eval : p₂.eval 1 ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hsub : (hA.isHermitian.eigenvalues j) ^ ℓ - α ≠ 0 := sub_ne_zero.mpr (hα_ne j).symm
    intro h0
    have heq : (hA.isHermitian.eigenvalues j) ^ ℓ /
        ((hA.isHermitian.eigenvalues j) ^ ℓ - α) = 1 := by linarith
    have hmul : (hA.isHermitian.eigenvalues j) ^ ℓ =
        (hA.isHermitian.eigenvalues j) ^ ℓ - α := (div_eq_one_iff_eq hsub).mp heq
    linarith
  have hp₂ : p₂ ≠ 0 := fun h0 ↦ hp₂_eval (by rw [h0, Polynomial.eval_zero])
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hp₁ hp₂)]
  have hm₁ : p₁.rootMultiplicity 1 = (ℓ - 1) * Fintype.card n := by
    simpa [p₁] using Polynomial.rootMultiplicity_X_sub_C_pow (1 : ℝ) ((ℓ - 1) * Fintype.card n)
  have hm₂ : p₂.rootMultiplicity 1 = 0 := Polynomial.rootMultiplicity_eq_zero hp₂_eval
  rw [hm₁, hm₂, add_zero]

/-- **Theorem 1 (`thm:evals`, spectrum characterization)**: for $\ell \ge 1$ and nonempty $n$,
the real spectrum of $\mathcal{P}_\alpha^{-1} \mathcal{A}$ consists of $1$ (when $\ell \ge 2$)
together with $\mu_j^\ell / (\mu_j^\ell - \alpha)$ for $j \in n$. -/
theorem spectrum_precond_mul_allAtOnce [Nonempty n] {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα : 0 < α)
    {A : Matrix n n ℝ} (hA : A.PosDef)
    (hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ) (lam : ℝ) :
    lam ∈ spectrum ℝ ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A) ↔
      (2 ≤ ℓ ∧ lam = 1) ∨
        ∃ j : n, lam = (hA.isHermitian.eigenvalues j) ^ ℓ /
          ((hA.isHermitian.eigenvalues j) ^ ℓ - α) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_precond_mul_allAtOnce hℓ hα hA hα_ne]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff',
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  have hcard : Fintype.card n ≠ 0 := Fintype.card_ne_zero
  constructor
  · rintro (⟨hl, hne⟩ | ⟨j, hj⟩)
    · left
      refine ⟨?_, hl⟩
      have hℓ1 : ℓ - 1 ≠ 0 := left_ne_zero_of_mul hne
      omega
    · exact Or.inr ⟨j, hj⟩
  · rintro (⟨h2, hl⟩ | ⟨j, hj⟩)
    · left
      refine ⟨hl, mul_ne_zero (by omega) hcard⟩
    · exact Or.inr ⟨j, hj⟩

/-- `HasEigenvalue` bridge for Theorem 1 (`thm:evals`). -/
theorem hasEigenvalue_precond_mul_allAtOnce_iff [Nonempty n] {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ}
    (hα : 0 < α) {A : Matrix n n ℝ} (hA : A.PosDef)
    (hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ) (lam : ℝ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A)) lam ↔
      (2 ≤ ℓ ∧ lam = 1) ∨
        ∃ j : n, lam = (hA.isHermitian.eigenvalues j) ^ ℓ /
          ((hA.isHermitian.eigenvalues j) ^ ℓ - α) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    ← Matrix.mem_spectrum_iff_isRoot_charpoly]
  exact spectrum_precond_mul_allAtOnce hℓ hα hA hα_ne lam

/-- Lower bound $\mu_{\min}(A) \le \mu_j$ for every spectral eigenvalue $\mu_j$ of an SPD matrix
$A$. -/
theorem minEigenvalue_le_eigenvalues {A : Matrix n n ℝ} (hA : A.PosDef) (j : n) :
    hA.isHermitian.isSymm.minEigenvalue ≤ hA.isHermitian.eigenvalues j := by
  have hv_norm : ‖hA.isHermitian.eigenvectorBasis j‖ = 1 :=
    hA.isHermitian.eigenvectorBasis.orthonormal.1 j
  have hv_ne : (⇑(hA.isHermitian.eigenvectorBasis j) : n → ℝ) ≠ 0 := by
    intro h0
    have hnorm0 : ‖hA.isHermitian.eigenvectorBasis j‖ = 0 := by
      rw [norm_eq_zero]
      exact WithLp.ofLp_injective 2 h0
    linarith
  exact (hA.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne
    (hA.isHermitian.mulVec_eigenvectorBasis j)).1

/-- **Remark 1 (repaired)**: under $1 \le \mu_{\min}(A)$ and $0 < \alpha \le \eta < 1$, every
eigenvalue $\lambda \in \sigma(\mathcal{P}_\alpha^{-1} \mathcal{A})$ satisfies
$|\lambda - 1| \le \alpha / (1 - \eta)$. -/
theorem abs_sub_one_le_of_mem_spectrum_precond [Nonempty n] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {η α : ℝ} (hη1 : η < 1) (hα0 : 0 < α) (hαη : α ≤ η)
    {A : Matrix n n ℝ} (hA : A.PosDef) (hmin : 1 ≤ hA.isHermitian.isSymm.minEigenvalue)
    {lam : ℝ} (hlam : lam ∈ spectrum ℝ ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A)) :
    |lam - 1| ≤ α / (1 - η) := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hμ_ge_one : ∀ j : n, 1 ≤ (hA.isHermitian.eigenvalues j) ^ ℓ := fun j ↦
    one_le_pow₀ (hmin.trans (minEigenvalue_le_eigenvalues hA j))
  have hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ := fun j ↦
    ne_of_lt (lt_of_le_of_lt hαη (lt_of_lt_of_le hη1 (hμ_ge_one j)))
  rcases (spectrum_precond_mul_allAtOnce hℓ hα0 hA hα_ne lam).mp hlam with
    ⟨_, rfl⟩ | ⟨j, rfl⟩
  · rw [sub_self, abs_zero]
    exact div_nonneg hα0.le h1η.le
  · have hden_ge : 1 - η ≤ (hA.isHermitian.eigenvalues j) ^ ℓ - α := by
      linarith [hμ_ge_one j]
    have hden_pos : 0 < (hA.isHermitian.eigenvalues j) ^ ℓ - α := lt_of_lt_of_le h1η hden_ge
    have hdiff : (hA.isHermitian.eigenvalues j) ^ ℓ /
        ((hA.isHermitian.eigenvalues j) ^ ℓ - α) - 1 =
        α / ((hA.isHermitian.eigenvalues j) ^ ℓ - α) := by
      field_simp [hden_pos.ne']
      ring
    rw [hdiff, abs_of_nonneg (div_nonneg hα0.le hden_pos.le)]
    exact div_le_div_of_nonneg_left hα0.le h1η hden_ge

end Theorem1AndRemark1

end

end Papers.arxiv_2506_03947
