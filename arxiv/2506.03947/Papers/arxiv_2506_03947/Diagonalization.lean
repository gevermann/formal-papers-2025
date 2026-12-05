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

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2506_03947.SpectralAnalysis

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonalizability, Extreme Eigenvalues, and Spectral Scaling in $\ell$

Formalizes Theorem 2, Corollary 1 (`cor:extremeevals`), the non-diagonalizability contrast for the
unpreconditioned all-at-once matrix $\mathcal{A}$, and the spectral monotonicity/limit remark of
Section 5.2 in `arXiv:2506.03947`:

1. **Theorem 2 (diagonalizability)**: explicit similarity $\mathcal{P}_\alpha^{-1} \mathcal{A} =
   \widehat{Q} \widehat{\Theta} \widehat{Q}^{-1}$, diagonalizability of
   $\mathcal{P}_\alpha^{-1} \mathcal{A}$ over $\mathbb{R}$, and non-diagonalizability of
   $\mathcal{A}$ for $\ell \ge 2$.
2. **Corollary 1 (`cor:extremeevals`) & Section 5.2 scaling**: exact extreme eigenvalues $1$ and
   $\mu_{\min}^\ell / (\mu_{\min}^\ell - \alpha)$ when $0 < \alpha < \mu_{\min}^\ell$, strictly
   decreasing dependence on $\ell$, and limit $1$ as $\ell \to \infty$.

## Source correspondence

- Theorem 2 (Section 2.1), Corollary 1 (`cor:extremeevals`), and Section 5.2 eigenvalue scaling of
  `arXiv:2506.03947` (`Resubmission.tex`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2506_03947/Errata.lean`.
-/

namespace Papers.arxiv_2506_03947

open Matrix Polynomial Filter
open scoped Matrix Topology

public section

/-! ### Theorem 2: Diagonalizability of $\mathcal{P}_\alpha^{-1} \mathcal{A}$ -/

section Theorem2Diagonalizability

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma orthog_mul_transpose_diag {A : Matrix n n ℝ} (hA : A.PosDef) :
    (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
        (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary

private lemma orthog_transpose_mul_diag {A : Matrix n n ℝ} (hA : A.PosDef) :
    (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᵀ *
        (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary

private lemma isUnit_diagonal_of_ne_zero_diag (d : n → ℝ) (hd : ∀ j, d j ≠ 0) :
    IsUnit (Matrix.diagonal d) := by
  refine ⟨⟨Matrix.diagonal d, Matrix.diagonal (fun j ↦ (d j)⁻¹), ?_, ?_⟩, rfl⟩
  · rw [diagonal_mul_diagonal]
    convert diagonal_one with j
    exact mul_inv_cancel₀ (hd j)
  · rw [diagonal_mul_diagonal]
    convert diagonal_one with j
    exact inv_mul_cancel₀ (hd j)

/-- Diagonal eigenvalue matrix $\widehat{\Theta} = \mathrm{diag}(I_n, \dots, I_n, \Theta)$ in the
explicit diagonalization of $\mathcal{P}_\alpha^{-1} \mathcal{A}$ (Theorem 2). -/
noncomputable def diagMatrixThetaHat (ℓ : ℕ) (α : ℝ) {A : Matrix n n ℝ} (hA : A.PosDef) :
    Matrix (Fin ℓ × n) (Fin ℓ × n) ℝ :=
  Matrix.diagonal fun ip : Fin ℓ × n ↦
    if ip.1.1 + 1 = ℓ then
      (hA.isHermitian.eigenvalues ip.2) ^ ℓ / ((hA.isHermitian.eigenvalues ip.2) ^ ℓ - α)
    else 1

/-- Definitional expansion of `diagMatrixThetaHat`. -/
theorem diagMatrixThetaHat_def (ℓ : ℕ) (α : ℝ) {A : Matrix n n ℝ} (hA : A.PosDef) :
    diagMatrixThetaHat ℓ α hA = Matrix.diagonal fun ip : Fin ℓ × n ↦
      if ip.1.1 + 1 = ℓ then
        (hA.isHermitian.eigenvalues ip.2) ^ ℓ / ((hA.isHermitian.eigenvalues ip.2) ^ ℓ - α)
      else 1 := by
  rfl

/-- Entrywise formula for `diagMatrixThetaHat`. -/
@[simp]
theorem diagMatrixThetaHat_apply (ℓ : ℕ) (α : ℝ) {A : Matrix n n ℝ} (hA : A.PosDef)
    (i j : Fin ℓ) (p q : n) :
    diagMatrixThetaHat ℓ α hA (i, p) (j, q) =
      if i = j ∧ p = q then
        (if i.1 + 1 = ℓ then
          (hA.isHermitian.eigenvalues p) ^ ℓ / ((hA.isHermitian.eigenvalues p) ^ ℓ - α)
        else 1)
      else 0 := by
  rw [diagMatrixThetaHat_def, Matrix.diagonal_apply]
  simp only [Prod.mk.injEq]

/-- Explicit eigenvector matrix $\widehat{Q}$ of $\mathcal{P}_\alpha^{-1} \mathcal{A}$ with blocks
$I_n$ on the first $\ell - 1$ diagonal slots, $W_k = A^{-(k+1)} Z_\alpha^{-1} Q (I - \Theta)^{-1}$
in the last block column ($k < \ell - 1$), and $-Q$ in the $(\ell - 1, \ell - 1)$ block
(Theorem 2). -/
noncomputable def diagMatrixQHat (ℓ : ℕ) (α : ℝ) {A : Matrix n n ℝ} (hA : A.PosDef) :
    Matrix (Fin ℓ × n) (Fin ℓ × n) ℝ :=
  let Q : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  let Θ : Matrix n n ℝ := Matrix.diagonal fun j ↦
    (hA.isHermitian.eigenvalues j) ^ ℓ / ((hA.isHermitian.eigenvalues j) ^ ℓ - α)
  Matrix.of fun ip jq ↦
    if ip.1 = jq.1 ∧ ip.1.1 + 1 < ℓ then (1 : Matrix n n ℝ) ip.2 jq.2
    else if ip.1.1 + 1 < ℓ ∧ jq.1.1 + 1 = ℓ then
      ((A⁻¹) ^ (ip.1.1 + 1) * (woodburyZ ℓ α A)⁻¹ * Q * (1 - Θ)⁻¹) ip.2 jq.2
    else if ip.1.1 + 1 = ℓ ∧ jq.1.1 + 1 = ℓ then (-Q) ip.2 jq.2
    else 0

/-- Definitional expansion of `diagMatrixQHat`. -/
theorem diagMatrixQHat_def (ℓ : ℕ) (α : ℝ) {A : Matrix n n ℝ} (hA : A.PosDef) :
    diagMatrixQHat ℓ α hA =
      let Q : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
      let Θ : Matrix n n ℝ := Matrix.diagonal fun j ↦
        (hA.isHermitian.eigenvalues j) ^ ℓ / ((hA.isHermitian.eigenvalues j) ^ ℓ - α)
      Matrix.of fun ip jq ↦
        if ip.1 = jq.1 ∧ ip.1.1 + 1 < ℓ then (1 : Matrix n n ℝ) ip.2 jq.2
        else if ip.1.1 + 1 < ℓ ∧ jq.1.1 + 1 = ℓ then
          ((A⁻¹) ^ (ip.1.1 + 1) * (woodburyZ ℓ α A)⁻¹ * Q * (1 - Θ)⁻¹) ip.2 jq.2
        else if ip.1.1 + 1 = ℓ ∧ jq.1.1 + 1 = ℓ then (-Q) ip.2 jq.2
        else 0 := by
  rfl

/-- Entrywise formula for `diagMatrixQHat`. -/
@[simp]
theorem diagMatrixQHat_apply (ℓ : ℕ) (α : ℝ) {A : Matrix n n ℝ} (hA : A.PosDef)
    (i j : Fin ℓ) (p q : n) :
    diagMatrixQHat ℓ α hA (i, p) (j, q) =
      let Q : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
      let Θ : Matrix n n ℝ := Matrix.diagonal fun k ↦
        (hA.isHermitian.eigenvalues k) ^ ℓ / ((hA.isHermitian.eigenvalues k) ^ ℓ - α)
      if i = j ∧ i.1 + 1 < ℓ then (1 : Matrix n n ℝ) p q
      else if i.1 + 1 < ℓ ∧ j.1 + 1 = ℓ then
        ((A⁻¹) ^ (i.1 + 1) * (woodburyZ ℓ α A)⁻¹ * Q * (1 - Θ)⁻¹) p q
      else if i.1 + 1 = ℓ ∧ j.1 + 1 = ℓ then (-Q) p q
      else 0 := by
  rfl

/-- Invertibility of the explicit eigenvector matrix $\widehat{Q}$ (Theorem 2). -/
theorem isUnit_diagMatrixQHat (ℓ : ℕ) (α : ℝ) {A : Matrix n n ℝ} (hA : A.PosDef) :
    IsUnit (diagMatrixQHat ℓ α hA) := by
  set Q : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  set Θ : Matrix n n ℝ := Matrix.diagonal fun k ↦
    (hA.isHermitian.eigenvalues k) ^ ℓ / ((hA.isHermitian.eigenvalues k) ^ ℓ - α)
  let W : Fin ℓ → Matrix n n ℝ := fun k ↦
    (A⁻¹) ^ (k.1 + 1) * (woodburyZ ℓ α A)⁻¹ * Q * (1 - Θ)⁻¹
  let QHatInv : Matrix (Fin ℓ × n) (Fin ℓ × n) ℝ := Matrix.of fun ip jq ↦
    if ip.1 = jq.1 ∧ ip.1.1 + 1 < ℓ then (1 : Matrix n n ℝ) ip.2 jq.2
    else if ip.1.1 + 1 < ℓ ∧ jq.1.1 + 1 = ℓ then (W ip.1 * Qᵀ) ip.2 jq.2
    else if ip.1.1 + 1 = ℓ ∧ jq.1.1 + 1 = ℓ then (-Qᵀ) ip.2 jq.2
    else 0
  have hmul : diagMatrixQHat ℓ α hA * QHatInv = 1 := by
    ext ⟨i, p⟩ ⟨j, q⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simp only [Prod.mk.injEq]
    by_cases hi : i.1 + 1 < ℓ
    · by_cases hj : j.1 + 1 < ℓ
      · rw [Finset.sum_eq_single i]
        · have hji_not_last : ¬ (j.1 + 1 = ℓ) := hj.ne
          by_cases hij : i = j
          · subst hij
            simp [QHatInv, hi, Matrix.one_apply]
          · simp [QHatInv, hi, hij, hji_not_last]
        · intro k _ hki
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hk : k.1 + 1 = ℓ
          · have hnot : ¬ (k = j ∧ k.1 + 1 < ℓ) := fun h ↦ by omega
            have hnot2 : ¬ (k.1 + 1 < ℓ ∧ j.1 + 1 = ℓ) := fun h ↦ by omega
            have hnot3 : ¬ (k.1 + 1 = ℓ ∧ j.1 + 1 = ℓ) := fun h ↦ by omega
            simp [QHatInv, hnot, hnot2, hnot3]
          · have hneq : i ≠ k := hki.symm
            simp [diagMatrixQHat_apply, hi, hneq, hk]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      · have hj_eq : j.1 + 1 = ℓ := by omega
        have hij : i ≠ j := fun h ↦ by subst h; omega
        have hsum_two :
            (∑ k : Fin ℓ, ∑ r : n,
                diagMatrixQHat ℓ α hA (i, p) (k, r) * QHatInv (k, r) (j, q)) =
              (∑ r : n, diagMatrixQHat ℓ α hA (i, p) (i, r) * QHatInv (i, r) (j, q)) +
              (∑ r : n, diagMatrixQHat ℓ α hA (i, p) (j, r) * QHatInv (j, r) (j, q)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
          have hrest :
              (∑ k ∈ (Finset.univ.erase i).erase j, ∑ r : n,
                diagMatrixQHat ℓ α hA (i, p) (k, r) * QHatInv (k, r) (j, q)) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun r _ ↦ ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have hk_ne : k.1 + 1 ≠ ℓ := fun h ↦ hkj (Fin.ext (by omega))
            simp [diagMatrixQHat_apply, hi, hki.symm, hk_ne]
          rw [hrest, add_zero]
        rw [hsum_two]
        have ht1 : (∑ r : n, diagMatrixQHat ℓ α hA (i, p) (i, r) * QHatInv (i, r) (j, q)) =
            (W i * Qᵀ) p q := by
          simp [diagMatrixQHat_apply, QHatInv, hi, hj_eq, hij, Matrix.one_apply,
            Finset.sum_ite_eq]
        have ht2 : (∑ r : n, diagMatrixQHat ℓ α hA (i, p) (j, r) * QHatInv (j, r) (j, q)) =
            -((W i * Qᵀ) p q) := by
          have h1 : ∀ r, diagMatrixQHat ℓ α hA (i, p) (j, r) = W i p r := fun r ↦ by
            simp [diagMatrixQHat_apply, hi, hj_eq, hij, W, Q, Θ]
          have h2 : ∀ r, QHatInv (j, r) (j, q) = (-Qᵀ) r q := fun r ↦ by
            simp [QHatInv, hj_eq]
          simp_rw [h1, h2]
          simp [Matrix.mul_apply, Finset.sum_neg_distrib]
        rw [ht1, ht2]
        simp [hij]
    · have hi_eq : i.1 + 1 = ℓ := by omega
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij
          have hmulQ : (∑ r : n, (-Q) p r * (-Qᵀ) r q) = (1 : Matrix n n ℝ) p q := by
            have : (∑ r : n, (-Q) p r * (-Qᵀ) r q) = (Q * Qᵀ) p q := by
              simp [Matrix.mul_apply]
            rw [this, orthog_mul_transpose_diag hA]
          have h1 : ∀ r, diagMatrixQHat ℓ α hA (i, p) (i, r) = (-Q) p r := fun r ↦ by
            simp [diagMatrixQHat_apply, hi_eq, Q]
          have h2 : ∀ r, QHatInv (i, r) (i, q) = (-Qᵀ) r q := fun r ↦ by
            simp [QHatInv, hi_eq]
          simp_rw [h1, h2]
          rw [hmulQ]
          simp [Matrix.one_apply]
        · have hj_ne : j.1 + 1 ≠ ℓ := fun h ↦ hij (Fin.ext (by omega))
          simp [QHatInv, hi_eq, hij, hj_ne]
      · intro k _ hki
        have hk_ne : k.1 + 1 ≠ ℓ := fun h ↦ hki (Fin.ext (by omega))
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [diagMatrixQHat_apply, hi_eq, hki.symm, hk_ne]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
  exact ⟨⟨diagMatrixQHat ℓ α hA, QHatInv, hmul, mul_eq_one_comm.mp hmul⟩, rfl⟩

/-- **Theorem 2 (explicit similarity)**:
$\mathcal{P}_\alpha^{-1} \mathcal{A} = \widehat{Q} \widehat{\Theta} \widehat{Q}^{-1}$. -/
theorem precond_mul_allAtOnce_eq_conj {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα : 0 < α)
    {A : Matrix n n ℝ} (hA : A.PosDef)
    (hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ) :
    (blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A =
      diagMatrixQHat ℓ α hA * diagMatrixThetaHat ℓ α hA * (diagMatrixQHat ℓ α hA)⁻¹ := by
  set Q : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  set dΘ : n → ℝ := fun k ↦
    (hA.isHermitian.eigenvalues k) ^ ℓ / ((hA.isHermitian.eigenvalues k) ^ ℓ - α)
  set Θ : Matrix n n ℝ := Matrix.diagonal dΘ
  have h1subΘ_diag : (1 : Matrix n n ℝ) - Θ = Matrix.diagonal (fun k ↦ 1 - dΘ k) := by
    rw [← diagonal_one, ← diagonal_sub]
  have h1subΘ_ne : ∀ k : n, 1 - dΘ k ≠ 0 := by
    intro k
    have hsub : (hA.isHermitian.eigenvalues k) ^ ℓ - α ≠ 0 := sub_ne_zero.mpr (hα_ne k).symm
    have hcalc : 1 - dΘ k = -α / ((hA.isHermitian.eigenvalues k) ^ ℓ - α) := by
      dsimp only [dΘ]
      field_simp [hsub]
      ring
    rw [hcalc]
    exact div_ne_zero (neg_ne_zero.mpr hα.ne') hsub
  have h1subΘ_inv_mul : (1 - Θ)⁻¹ * (1 - Θ) = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
      (h1subΘ_diag ▸ isUnit_diagonal_of_ne_zero_diag _ h1subΘ_ne))
  have hintertwine :
      ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A) * diagMatrixQHat ℓ α hA =
        diagMatrixQHat ℓ α hA * diagMatrixThetaHat ℓ α hA := by
    ext ⟨i, p⟩ ⟨j, q⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, diagMatrixThetaHat_def, Matrix.mul_diagonal]
    by_cases hj : j.1 + 1 < ℓ
    · have hj_ne : j.1 + 1 ≠ ℓ := hj.ne
      have hj_lt : j.1 < ℓ - 1 := by omega
      simp only [hj_ne, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single j]
      · have hmul1 :
            (∑ r : n, ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A) (i, p) (j, r) *
              (1 : Matrix n n ℝ) r q) =
              ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A) (i, p) (j, q) := by
          simp [Matrix.one_apply, Finset.sum_ite_eq']
        have hdiagQ : ∀ r, diagMatrixQHat ℓ α hA (j, r) (j, q) = (1 : Matrix n n ℝ) r q := by
          intro r; simp [diagMatrixQHat_apply, hj]
        simp_rw [hdiagQ]
        rw [hmul1, precond_mul_allAtOnce_apply hℓ hα hA hα_ne, diagMatrixQHat_apply]
        by_cases hij : i = j
        · subst hij; simp [hj, hj_lt]
        · have hj_not_last : j.1 ≠ ℓ - 1 := by omega
          simp [hij, hj_ne, hj_not_last]
      · intro k _ hkj
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [diagMatrixQHat_apply, hkj, hj_ne]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    · have hj_eq : j.1 + 1 = ℓ := by omega
      have hj_eq' : j.1 = ℓ - 1 := by omega
      simp only [hj_eq, ↓reduceIte]
      by_cases hi : i.1 + 1 < ℓ
      · have hi_lt : i.1 < ℓ - 1 := by omega
        have hij : i ≠ j := fun h ↦ by subst h; omega
        have hsum_two :
            (∑ k : Fin ℓ, ∑ r : n,
              ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A) (i, p) (k, r) *
                diagMatrixQHat ℓ α hA (k, r) (j, q)) =
              (∑ r : n,
                ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A) (i, p) (i, r) *
                  diagMatrixQHat ℓ α hA (i, r) (j, q)) +
              (∑ r : n,
                ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A) (i, p) (j, r) *
                  diagMatrixQHat ℓ α hA (j, r) (j, q)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
          have hrest :
              (∑ k ∈ (Finset.univ.erase i).erase j, ∑ r : n,
                ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A) (i, p) (k, r) *
                  diagMatrixQHat ℓ α hA (k, r) (j, q)) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun r _ ↦ ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have hk_ne' : k.1 ≠ ℓ - 1 := fun h ↦ hkj (Fin.ext (by omega))
            simp [precond_mul_allAtOnce_apply hℓ hα hA hα_ne, hki.symm, hi_lt, hk_ne']
          rw [hrest, add_zero]
        rw [hsum_two]
        let W : Matrix n n ℝ := (A⁻¹) ^ (i.1 + 1) * (woodburyZ ℓ α A)⁻¹ * Q * (1 - Θ)⁻¹
        have ht1 :
            (∑ r : n, ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A) (i, p) (i, r) *
                diagMatrixQHat ℓ α hA (i, r) (j, q)) = W p q := by
          have h1 : ∀ r, ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A) (i, p) (i, r) =
              (1 : Matrix n n ℝ) p r := fun r ↦ by
            simp [precond_mul_allAtOnce_apply hℓ hα hA hα_ne, hi_lt]
          have h2 : ∀ r, diagMatrixQHat ℓ α hA (i, r) (j, q) = W r q := fun r ↦ by
            simp [diagMatrixQHat_apply, hi, hj_eq, hij, W, Q, Θ, dΘ]
          simp_rw [h1, h2]
          simp [Matrix.one_apply, Finset.sum_ite_eq]
        have ht2 :
            (∑ r : n, ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A) (i, p) (j, r) *
                diagMatrixQHat ℓ α hA (j, r) (j, q)) =
              -(((A⁻¹) ^ (i.1 + 1) * (woodburyZ ℓ α A)⁻¹ * Q) p q) := by
          have h1 : ∀ r, ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A) (i, p) (j, r) =
              ((A⁻¹) ^ (i.1 + 1) * (woodburyZ ℓ α A)⁻¹) p r := fun r ↦ by
            simp [precond_mul_allAtOnce_apply hℓ hα hA hα_ne, hij, hi_lt, hj_eq']
          have h2 : ∀ r, diagMatrixQHat ℓ α hA (j, r) (j, q) = (-Q) r q := fun r ↦ by
            simp [diagMatrixQHat_apply, hj_eq, Q]
          simp_rw [h1, h2]
          simp [Matrix.mul_apply, Finset.sum_neg_distrib]
        have hrhs : diagMatrixQHat ℓ α hA (i, p) (j, q) * dΘ q = (W * Θ) p q := by
          rw [diagMatrixQHat_apply, Matrix.mul_diagonal]
          simp [hi, hj_eq, hij, W, Q, Θ, dΘ]
        rw [ht1, ht2, hrhs]
        have hWrel : W - (A⁻¹) ^ (i.1 + 1) * (woodburyZ ℓ α A)⁻¹ * Q = W * Θ := by
          have hW1 : W * (1 - Θ) = (A⁻¹) ^ (i.1 + 1) * (woodburyZ ℓ α A)⁻¹ * Q := by
            dsimp only [W]
            rw [Matrix.mul_assoc, h1subΘ_inv_mul, Matrix.mul_one]
          rw [Matrix.mul_sub, Matrix.mul_one] at hW1
          exact sub_eq_of_eq_add' (sub_eq_iff_eq_add.mp hW1)
        simpa [Matrix.sub_apply, sub_eq_add_neg] using congrFun (congrFun hWrel p) q
      · have hi_eq : i.1 + 1 = ℓ := by omega
        have hij : i = j := Fin.ext (by omega)
        subst hij
        rw [Finset.sum_eq_single i]
        · have h1 : ∀ r, ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A) (i, p) (i, r) =
              (1 + (A⁻¹) ^ ℓ * (woodburyZ ℓ α A)⁻¹) p r := fun r ↦ by
            simp [precond_mul_allAtOnce_apply hℓ hα hA hα_ne, hj_eq']
          have h2 : ∀ r, diagMatrixQHat ℓ α hA (i, r) (i, q) = (-Q) r q := fun r ↦ by
            simp [diagMatrixQHat_apply, hi_eq, Q]
          simp_rw [h1, h2]
          have hlast : (1 + (A⁻¹) ^ ℓ * (woodburyZ ℓ α A)⁻¹) * (-Q) = -(Q * Θ) := by
            rw [lastBlock_eq_orthog_conj hα hA hα_ne, Matrix.mul_neg, Matrix.mul_assoc,
              Matrix.mul_assoc, orthog_transpose_mul_diag hA, Matrix.mul_one]
          have hlhs : (∑ r : n, (1 + (A⁻¹) ^ ℓ * (woodburyZ ℓ α A)⁻¹) p r * (-Q) r q) =
              ((1 + (A⁻¹) ^ ℓ * (woodburyZ ℓ α A)⁻¹) * (-Q)) p q := rfl
          rw [hlhs, hlast]
          simp [Matrix.mul_diagonal, Θ, dΘ]
        · intro k _ hki
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hnotlt : ¬ (i.1 < ℓ - 1) := by omega
          have hk_ne' : k.1 ≠ ℓ - 1 := fun h ↦ hki (Fin.ext (by omega))
          simp [precond_mul_allAtOnce_apply hℓ hα hA hα_ne, hki.symm, hnotlt, hk_ne']
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
  have hdetQ : IsUnit (diagMatrixQHat ℓ α hA).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_diagMatrixQHat ℓ α hA)
  calc
    (blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A
      = ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A) *
          (diagMatrixQHat ℓ α hA * (diagMatrixQHat ℓ α hA)⁻¹) := by
        rw [mul_nonsing_inv _ hdetQ, Matrix.mul_one]
    _ = (((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A) * diagMatrixQHat ℓ α hA) *
          (diagMatrixQHat ℓ α hA)⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = diagMatrixQHat ℓ α hA * diagMatrixThetaHat ℓ α hA * (diagMatrixQHat ℓ α hA)⁻¹ := by
        rw [hintertwine]

/-- **Theorem 2 (diagonalizability)**: for $\ell \ge 1$, SPD $A$, $\alpha > 0$, and
$\alpha \ne \mu_j^\ell$, the preconditioned system $\mathcal{P}_\alpha^{-1} \mathcal{A}$ is
diagonalizable over $\mathbb{R}$. -/
theorem isDiagonalizable_precond_mul_allAtOnce {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα : 0 < α)
    {A : Matrix n n ℝ} (hA : A.PosDef)
    (hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ) :
    PaperLib.Matrix.IsDiagonalizable ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A) := by
  rw [PaperLib.Matrix.isDiagonalizable_iff_exists_isUnit_det]
  have hQunit := isUnit_diagMatrixQHat ℓ α hA
  have hQdet : IsUnit (diagMatrixQHat ℓ α hA).det := (isUnit_iff_isUnit_det _).mp hQunit
  refine ⟨diagMatrixQHat ℓ α hA, fun ip ↦
    if ip.1.1 + 1 = ℓ then
      (hA.isHermitian.eigenvalues ip.2) ^ ℓ / ((hA.isHermitian.eigenvalues ip.2) ^ ℓ - α)
    else 1, hQdet, ?_⟩
  rw [precond_mul_allAtOnce_eq_conj hℓ hα hA hα_ne, Matrix.mul_assoc,
    nonsing_inv_mul _ hQdet, Matrix.mul_one, diagMatrixThetaHat_def]

/-- **Non-diagonalizability of $\mathcal{A}$ (Section 1 & Section 2.1 contrast)**: for any
$\ell \ge 2$, nonempty $n$, and real matrix $A \in \mathbb{R}^{n \times n}$, the unpreconditioned
all-at-once matrix $\mathcal{A}$ is not diagonalizable. -/
theorem not_isDiagonalizable_allAtOnceMatrix [Nonempty n] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (A : Matrix n n ℝ) : ¬PaperLib.Matrix.IsDiagonalizable (allAtOnceMatrix ℓ A) := by
  intro hdiag
  obtain ⟨P, d, hP⟩ := (PaperLib.Matrix.isDiagonalizable_iff _).mp hdiag
  let Ac : Matrix n n ℂ := A.map Complex.ofReal
  have hdeg : Ac.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨μ, hμ_root⟩ := IsAlgClosed.exists_root Ac.charpoly hdeg
  have hdet0 : (μ • (1 : Matrix n n ℂ) - Ac).det = 0 := by
    have hmem : μ ∈ spectrum ℂ Ac := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ_root
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not] at hmem
    exact hmem
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hAv : Ac *ᵥ v = μ • v := by
    have hsub : μ • v - Ac *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hv0
    exact (sub_eq_zero.mp hsub).symm
  let B : Matrix (Fin ℓ × n) (Fin ℓ × n) ℂ :=
    (allAtOnceMatrix ℓ A).map Complex.ofReal - μ • (1 : Matrix (Fin ℓ × n) (Fin ℓ × n) ℂ)
  have hBdiag : PaperLib.Matrix.IsDiagonalizable B := by
    rw [PaperLib.Matrix.isDiagonalizable_sub_smul_one_iff]
    let φ : Matrix (Fin ℓ × n) (Fin ℓ × n) ℝ →+* Matrix (Fin ℓ × n) (Fin ℓ × n) ℂ :=
      RingHom.mapMatrix Complex.ofRealHom
    let Pc : (Matrix (Fin ℓ × n) (Fin ℓ × n) ℂ)ˣ := Units.map φ.toMonoidHom P
    refine (PaperLib.Matrix.isDiagonalizable_iff _).mpr ⟨Pc, Complex.ofReal ∘ d, ?_⟩
    have hmap := congrArg φ hP
    simp only [map_mul] at hmap
    have hPc_inv : (↑Pc⁻¹ : Matrix (Fin ℓ × n) (Fin ℓ × n) ℂ) =
        φ (↑P⁻¹ : Matrix (Fin ℓ × n) (Fin ℓ × n) ℝ) := rfl
    have hPc_val : (Pc : Matrix (Fin ℓ × n) (Fin ℓ × n) ℂ) =
        φ (P : Matrix (Fin ℓ × n) (Fin ℓ × n) ℝ) := rfl
    have hA_map : (allAtOnceMatrix ℓ A).map Complex.ofReal = φ (allAtOnceMatrix ℓ A) := by
      ext ij kl
      simp [φ, Complex.ofRealHom_eq_coe]
    rw [hPc_inv, hPc_val, hA_map, hmap]
    ext ij kl
    by_cases h : ij = kl <;> simp [φ, h, Complex.ofRealHom_eq_coe]
  have hB_action : ∀ (k : Fin ℓ) (w : n → ℂ), Ac *ᵥ w = μ • w →
      B *ᵥ (fun ip : Fin ℓ × n ↦ if ip.1 = k then w ip.2 else 0) =
        fun ip : Fin ℓ × n ↦ if ip.1.1 = k.1 + 1 then -w ip.2 else 0 := by
    intro k w hAw
    ext ⟨i, p⟩
    have hB_eq : B *ᵥ (fun ip : Fin ℓ × n ↦ if ip.1 = k then w ip.2 else 0) =
        (allAtOnceMatrix ℓ A).map Complex.ofReal *ᵥ
            (fun ip : Fin ℓ × n ↦ if ip.1 = k then w ip.2 else 0) -
          μ • (fun ip : Fin ℓ × n ↦ if ip.1 = k then w ip.2 else 0) := by
      dsimp only [B]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hB_eq]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, Matrix.map_apply, allAtOnceMatrix_apply]
      have hsum :
          (∑ q : n, (((if i = k then A p q else 0) -
              (if i.1 = k.1 + 1 ∧ p = q then (1 : ℝ) else 0) : ℝ) : ℂ) * w q) =
            (if i = k then (Ac *ᵥ w) p else 0) - (if i.1 = k.1 + 1 then w p else 0) := by
        simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
        congr 1
        · by_cases hik : i = k
          · simp [hik, Ac, Matrix.mulVec, dotProduct]
          · simp [hik]
        · by_cases hsub : i.1 = k.1 + 1
          · rw [Finset.sum_eq_single p]
            · simp [hsub]
            · intro q _ hqp; simp [Ne.symm hqp]
            · intro hp; exact absurd (Finset.mem_univ p) hp
          · simp [hsub]
      rw [hsum, hAw]
      by_cases hik : i = k
      · subst hik
        simp
      · by_cases hsub : i.1 = k.1 + 1 <;> simp [hik, hsub]
    · intro j _ hjk
      exact Finset.sum_eq_zero fun q _ ↦ by simp [hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  let k₀ : Fin ℓ := ⟨ℓ - 2, by omega⟩
  let k₁ : Fin ℓ := ⟨ℓ - 1, by omega⟩
  let u : Fin ℓ × n → ℂ := fun ip ↦ if ip.1 = k₀ then v ip.2 else 0
  have hBu : B *ᵥ u = fun ip : Fin ℓ × n ↦ if ip.1 = k₁ then -v ip.2 else 0 := by
    rw [hB_action k₀ v hAv]
    ext ⟨i, p⟩
    have hiff : i.1 = k₀.1 + 1 ↔ i = k₁ := by
      rw [Fin.ext_iff]
      dsimp only [k₀, k₁]
      omega
    simp [hiff]
  have hB2u : B *ᵥ (B *ᵥ u) = 0 := by
    rw [hBu]
    have hAneg : Ac *ᵥ (-v) = μ • (-v) := by rw [Matrix.mulVec_neg, hAv, smul_neg]
    have hact := hB_action k₁ (-v) hAneg
    have hfn : (fun ip : Fin ℓ × n ↦ if ip.1 = k₁ then -v ip.2 else 0) =
        (fun ip : Fin ℓ × n ↦ if ip.1 = k₁ then (-v) ip.2 else 0) := rfl
    rw [hfn, hact]
    ext ⟨i, p⟩
    have hne : i.1 ≠ k₁.1 + 1 := by dsimp only [k₁]; omega
    simp [hne]
  have hBu_eq_zero : B *ᵥ u = 0 := by
    obtain ⟨Q, e, hQ⟩ := (PaperLib.Matrix.isDiagonalizable_iff _).mp hBdiag
    let Qm : Matrix (Fin ℓ × n) (Fin ℓ × n) ℂ := Q.val
    let Qinv : Matrix (Fin ℓ × n) (Fin ℓ × n) ℂ := (Q⁻¹).val
    have hQ_mul : Qm * Qinv = 1 := Q.mul_inv
    have hQ_inv_mul : Qinv * Qm = 1 := Q.inv_mul
    have hQ' : Qinv * B * Qm = Matrix.diagonal e := hQ
    have hBQ : B * Qm = Qm * Matrix.diagonal e := by
      calc
        B * Qm = (Qm * Qinv) * B * Qm := by rw [hQ_mul, Matrix.one_mul]
        _ = Qm * (Qinv * B * Qm) := by simp only [Matrix.mul_assoc]
        _ = Qm * Matrix.diagonal e := by rw [hQ']
    let y : Fin ℓ × n → ℂ := Qinv *ᵥ u
    have hQy : Qm *ᵥ y = u := by
      rw [Matrix.mulVec_mulVec, hQ_mul, Matrix.one_mulVec]
    have hD2y : Matrix.diagonal e *ᵥ (Matrix.diagonal e *ᵥ y) = 0 := by
      have h1 : Qm *ᵥ (Matrix.diagonal e *ᵥ (Matrix.diagonal e *ᵥ y)) = 0 := by
        calc
          Qm *ᵥ (Matrix.diagonal e *ᵥ (Matrix.diagonal e *ᵥ y))
            = (Qm * Matrix.diagonal e) *ᵥ (Matrix.diagonal e *ᵥ y) :=
              Matrix.mulVec_mulVec _ _ _
          _ = (B * Qm) *ᵥ (Matrix.diagonal e *ᵥ y) := by rw [← hBQ]
          _ = B *ᵥ (Qm *ᵥ (Matrix.diagonal e *ᵥ y)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
          _ = B *ᵥ ((Qm * Matrix.diagonal e) *ᵥ y) :=
              congrArg (B *ᵥ ·) (Matrix.mulVec_mulVec _ _ _)
          _ = B *ᵥ ((B * Qm) *ᵥ y) := by rw [← hBQ]
          _ = B *ᵥ (B *ᵥ (Qm *ᵥ y)) :=
              congrArg (B *ᵥ ·) (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hQy, hB2u]
      have h2 := congrArg (Qinv *ᵥ ·) h1
      rw [Matrix.mulVec_mulVec, hQ_inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
      exact h2
    have hDy : Matrix.diagonal e *ᵥ y = 0 := by
      ext ip
      have hip := congrFun hD2y ip
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hip ⊢
      rcases mul_eq_zero.mp hip with he | hdy
      · simp [he]
      · exact hdy
    calc
      B *ᵥ u = B *ᵥ (Qm *ᵥ y) := by rw [hQy]
      _ = Qm *ᵥ (Matrix.diagonal e *ᵥ y) := by
        rw [Matrix.mulVec_mulVec, hBQ, ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hDy, Matrix.mulVec_zero]
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hv_ne
  have h0 := congrFun (hBu.symm.trans hBu_eq_zero) (k₁, p₀)
  exact hp₀ (by simpa using h0)

end Theorem2Diagonalizability

/-! ### Corollary 1 (`cor:extremeevals`) and Section 5.2 scaling in $\ell$ -/

section Corollary1AndScaling

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exists_eigenvalue_eq_minEigenvalue [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.PosDef) :
    ∃ j₀ : n, hA.isHermitian.eigenvalues j₀ = hA.isHermitian.isSymm.minEigenvalue := by
  obtain ⟨v, hv1, heig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hker : (hA.isHermitian.isSymm.minEigenvalue • (1 : Matrix n n ℝ) - A) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
  have hdet0 : (hA.isHermitian.isSymm.minEigenvalue • (1 : Matrix n n ℝ) - A).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hker⟩
  have hmem : hA.isHermitian.isSymm.minEigenvalue ∈ spectrum ℝ A := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
    exact hdet0
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
  exact hmem

/-- **Corollary 1 (Part 1, `cor:extremeevals`)**: if $\ell \ge 2$ and
$0 < \alpha < \mu_{\min}(A)^\ell$, then the smallest eigenvalue of
$\mathcal{P}_\alpha^{-1} \mathcal{A}$ is $1$. -/
theorem isLeast_spectrum_precond_mul_allAtOnce [Nonempty n] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {α : ℝ} (hα0 : 0 < α) {A : Matrix n n ℝ} (hA : A.PosDef)
    (hα_lt : α < hA.isHermitian.isSymm.minEigenvalue ^ ℓ) :
    IsLeast (spectrum ℝ ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A)) 1 := by
  have hℓpos : 0 < ℓ := by omega
  have hμmin_pos : 0 < hA.isHermitian.isSymm.minEigenvalue := hA.isSymm_minEigenvalue_pos
  have hpow_le : ∀ j : n,
      hA.isHermitian.isSymm.minEigenvalue ^ ℓ ≤ (hA.isHermitian.eigenvalues j) ^ ℓ := fun j ↦
    pow_le_pow_left₀ hμmin_pos.le (minEigenvalue_le_eigenvalues hA j) ℓ
  have hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ := fun j ↦
    ne_of_lt (lt_of_lt_of_le hα_lt (hpow_le j))
  refine ⟨(spectrum_precond_mul_allAtOnce hℓpos hα0 hA hα_ne 1).mpr (Or.inl ⟨hℓ, rfl⟩), ?_⟩
  intro lam hlam
  rcases (spectrum_precond_mul_allAtOnce hℓpos hα0 hA hα_ne lam).mp hlam with
    ⟨_, rfl⟩ | ⟨j, rfl⟩
  · exact le_rfl
  · have hden : 0 < (hA.isHermitian.eigenvalues j) ^ ℓ - α :=
      sub_pos.mpr (lt_of_lt_of_le hα_lt (hpow_le j))
    exact (one_le_div hden).mpr (by linarith)

/-- **Corollary 1 (Part 2, `cor:extremeevals`)**: if $\ell \ge 2$ and
$0 < \alpha < \mu_{\min}(A)^\ell$, then the largest eigenvalue of
$\mathcal{P}_\alpha^{-1} \mathcal{A}$ is $\mu_{\min}^\ell / (\mu_{\min}^\ell - \alpha)$. -/
theorem isGreatest_spectrum_precond_mul_allAtOnce [Nonempty n] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {α : ℝ} (hα0 : 0 < α) {A : Matrix n n ℝ} (hA : A.PosDef)
    (hα_lt : α < hA.isHermitian.isSymm.minEigenvalue ^ ℓ) :
    IsGreatest (spectrum ℝ ((blockAlphaPrecond ℓ α A)⁻¹ * allAtOnceMatrix ℓ A))
      (hA.isHermitian.isSymm.minEigenvalue ^ ℓ /
        (hA.isHermitian.isSymm.minEigenvalue ^ ℓ - α)) := by
  have hℓpos : 0 < ℓ := by omega
  have hμmin_pos : 0 < hA.isHermitian.isSymm.minEigenvalue := hA.isSymm_minEigenvalue_pos
  have hpow_le : ∀ j : n,
      hA.isHermitian.isSymm.minEigenvalue ^ ℓ ≤ (hA.isHermitian.eigenvalues j) ^ ℓ := fun j ↦
    pow_le_pow_left₀ hμmin_pos.le (minEigenvalue_le_eigenvalues hA j) ℓ
  have hα_ne : ∀ j : n, α ≠ (hA.isHermitian.eigenvalues j) ^ ℓ := fun j ↦
    ne_of_lt (lt_of_lt_of_le hα_lt (hpow_le j))
  have hden_min : 0 < hA.isHermitian.isSymm.minEigenvalue ^ ℓ - α := sub_pos.mpr hα_lt
  obtain ⟨j₀, hj₀⟩ := exists_eigenvalue_eq_minEigenvalue hA
  refine ⟨(spectrum_precond_mul_allAtOnce hℓpos hα0 hA hα_ne _).mpr
    (Or.inr ⟨j₀, by rw [hj₀]⟩), ?_⟩
  intro lam hlam
  rcases (spectrum_precond_mul_allAtOnce hℓpos hα0 hA hα_ne lam).mp hlam with
    ⟨_, rfl⟩ | ⟨j, rfl⟩
  · exact (one_le_div hden_min).mpr (by linarith)
  · have hden_j : 0 < (hA.isHermitian.eigenvalues j) ^ ℓ - α :=
      sub_pos.mpr (lt_of_lt_of_le hα_lt (hpow_le j))
    rw [div_le_div_iff₀ hden_j hden_min]
    have hle := hpow_le j
    nlinarith

/-- **Section 5.2 scaling in $\ell$ (monotonicity)**: for $\mu > 1$ and $0 < \alpha \le 1$,
$\ell \mapsto \mu^\ell / (\mu^\ell - \alpha)$ is strictly decreasing on $\ell \ge 1$. -/
theorem strictAntiOn_maxEigenvalue_precond {μ α : ℝ} (hμ : 1 < μ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    StrictAntiOn (fun ℓ : ℕ ↦ μ ^ ℓ / (μ ^ ℓ - α)) (Set.Ici 1) := by
  intro ℓ₁ hℓ₁ ℓ₂ _ hlt
  have hℓ₁' : 1 ≤ ℓ₁ := hℓ₁
  have hμ1 : 1 < μ ^ ℓ₁ := one_lt_pow₀ hμ (by omega)
  have hpow : μ ^ ℓ₁ < μ ^ ℓ₂ := pow_lt_pow_right₀ hμ hlt
  have hd₁ : 0 < μ ^ ℓ₁ - α := by linarith
  have hd₂ : 0 < μ ^ ℓ₂ - α := by linarith
  rw [div_lt_div_iff₀ hd₂ hd₁]
  nlinarith

/-- **Section 5.2 scaling in $\ell$ (limit)**: for $\mu > 1$,
$\mu^\ell / (\mu^\ell - \alpha) \to 1$ as $\ell \to \infty$. -/
theorem tendsto_maxEigenvalue_precond_atTop {μ : ℝ} (hμ : 1 < μ) (α : ℝ) :
    Tendsto (fun ℓ : ℕ ↦ μ ^ ℓ / (μ ^ ℓ - α)) atTop (𝓝 1) := by
  have hpow : Tendsto (fun ℓ : ℕ ↦ μ ^ ℓ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hμ
  have hsub : Tendsto (fun ℓ : ℕ ↦ μ ^ ℓ - α) atTop atTop := by
    simpa only [sub_eq_add_neg] using hpow.atTop_add tendsto_const_nhds
  have hlim : Tendsto (fun ℓ : ℕ ↦ 1 + α / (μ ^ ℓ - α)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsub)
  refine hlim.congr' ?_
  filter_upwards [hsub.eventually_gt_atTop 0] with ℓ hpos
  have hne : μ ^ ℓ - α ≠ 0 := hpos.ne'
  field_simp [hne]
  ring

end Corollary1AndScaling

end

end Papers.arxiv_2506_03947
