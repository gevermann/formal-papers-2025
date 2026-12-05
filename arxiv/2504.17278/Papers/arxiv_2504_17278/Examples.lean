module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Raza, Obaid Ullah Ahmad, Mudassir
   Shabbir, Xenofon Koutsoukos, Waseem Abbas, "An upper bound on generalized cospectral mates of
   oriented graphs using skew-walk matrices", arXiv:2504.17278,
   https://arxiv.org/abs/2504.17278, DOI: https://doi.org/10.1016/j.laa.2026.06.009. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17278.Defs
public import Papers.arxiv_2504_17278.RationalOrthogonal
public import Papers.arxiv_2504_17278.WalkParitySNF
public import Papers.arxiv_2504_17278.PrimeLevelMates
public import Papers.arxiv_2504_17278.MainBounds

import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.NormNum.Prime

/-!
# Worked Examples and Tightness Witnesses

This module formalizes Section `\label{section:examples}` of Raza, Ahmad, Shabbir, Koutsoukos,
and Abbas (*An upper bound on generalized cospectral mates of oriented graphs using skew-walk
matrices*, `arXiv:2504.17278`, `root.tex:699-816`), together with concrete witnesses for the
statement discrepancies documented in `README.md#formalization-notes`:

* **Example 1 (`root.tex:723-766`, Figures 1a and 1b, `n = 7`)**: Oriented graphs `ex1D` and `ex1C`
  with `det W(ex1D) = -14392 = -1 * 2 ^ 3 * 7 * 257`, proving `ex1D ∈ ℱ_7`, `k = 2`, and exact
  tightness of `\label{theorem:main}` with three pairwise non-isomorphic generalized cospectral
  mates `ex1C`, `ex1D.reverse`, and `ex1C.reverse` realized at levels `7`, `1799`, and `257`.
* **Example 2 (`root.tex:768-816`, Figures 2a and 2b, `n = 6`)**: Oriented graph `ex2D` with
  `det W(ex2D) = 1528 = 2 ^ 3 * 191`, proving `¬ IsSelfTranspose ex2D`, `level ex2Q = 191` for the
  transformation to `ex2D.reverse`, and `IsWDGSS ex2D` via `\label{corollary:wdgss}`.
* **Errata counterexamples**: Compiling witnesses on genuine carriers for the literal statements of
  `\label{lemma:level-mod}`, and signed/`n = 1` conventions in
  `\label{lemma:snf-structure}`.

## Main declarations

* `ex1D`, `ex1C`, `ex1D_isOriented`, `ex1C_isOriented`, `det_finSkewWalkMatrix_ex1D`,
  `ex1D_inFamilyF`, `oddPrimeFactorCount_ex1D`, `ex1Q1`, `ex1Q2`, `ex1Q3`,
  `ex1_mates_pairwise_nonIso`, `ex1_tight_card`
* `ex2D`, `ex2D_isOriented`, `det_finSkewWalkMatrix_ex2D`, `ex2Q`, `ex2D_not_isSelfTranspose`,
  `ex2D_isWDGSS`
* `errata_lemma_level_mod_counterexample`, `errata_theorem_q_existential_counterexample`,
  `errata_lemma_snf_structure_sign_and_small_n`

## Source correspondence

Corresponds to `root.tex` (`arXiv:2504.17278`), lines 699-816
(and Figures `figures/Fig1a.pdf`, `figures/Fig1b.pdf`, `figures/Fig2a.pdf`, `figures/Fig2b.pdf`),
plus statement-discrepancy witnesses documented in `README.md#formalization-notes`.

## Formalization Notes

See `README.md#formalization-notes` for the statement-level counterexamples verified in
Section 4 below.
-/

public section

namespace Papers.arxiv_2504_17278

open Matrix

/-! ### 1. Matrix Helpers for Fast Verification -/

section MatrixHelpers

private def vec6 (a₀ a₁ a₂ a₃ a₄ a₅ : ℤ) : Fin 6 → ℤ
  | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃ | 4 => a₄ | 5 => a₅

private def mat6 (r₀ r₁ r₂ r₃ r₄ r₅ : Fin 6 → ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i ↦ match i with
    | 0 => r₀ | 1 => r₁ | 2 => r₂ | 3 => r₃ | 4 => r₄ | 5 => r₅

private def vec7 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℤ) : Fin 7 → ℤ
  | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃ | 4 => a₄ | 5 => a₅ | 6 => a₆

private def mat7 (r₀ r₁ r₂ r₃ r₄ r₅ r₆ : Fin 7 → ℤ) : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i ↦ match i with
    | 0 => r₀ | 1 => r₁ | 2 => r₂ | 3 => r₃ | 4 => r₄ | 5 => r₅ | 6 => r₆

private lemma skewAdjMatrix_of_skewMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hSkew : Mᵀ = -M)
    (hEntry : (Matrix.of fun i j ↦
      if M i j = 1 ∨ M i j = -1 ∨ M i j = 0 then (0 : ℤ) else 1) = 0) :
    skewAdjMatrix ℤ ⟨fun i j ↦ M i j = 1⟩ = M := by
  let D : Digraph (Fin n) := ⟨fun i j ↦ M i j = 1⟩
  have hSkew' (i j : Fin n) : M j i = -M i j := congrFun (congrFun hSkew i) j
  have hEntry' (i j : Fin n) : M i j = 1 ∨ M i j = -1 ∨ M i j = 0 := by
    by_cases hc : M i j = 1 ∨ M i j = -1 ∨ M i j = 0
    · exact hc
    · have h := congrFun (congrFun hEntry i) j
      simp [hc] at h
  have hOri : D.IsOriented := fun {i j} hij hji ↦ by
    have h1 := hSkew' i j
    dsimp [D] at hij hji
    omega
  ext i j
  rw [skewAdjMatrix_apply, Int.cast_id]
  rcases hEntry' i j with h | h | h
  · rw [h]; exact orientationSign_of_adj h
  · rw [h]
    have hji : D.Adj j i := by dsimp [D]; rw [hSkew' i j, h]; norm_num
    exact orientationSign_of_rev hOri hji
  · rw [h]
    have h1 : ¬ D.Adj i j := by dsimp [D]; omega
    have h2 : ¬ D.Adj j i := by dsimp [D]; rw [hSkew' i j]; omega
    exact orientationSign_of_not_adj h1 h2

private lemma finSkewWalkMatrix_eq_of_step {n : ℕ} (hn : 0 < n) (D : Digraph (Fin n))
    (W : Matrix (Fin n) (Fin n) ℤ)
    (h0 : ∀ i : Fin n, W i ⟨0, hn⟩ = 1)
    (hstep : ∀ (j : Fin (n - 1)) (i : Fin n),
      W i ⟨j.1 + 1, by omega⟩ = ∑ k : Fin n, skewAdjMatrix ℤ D i k * W k ⟨j.1, by omega⟩) :
    finSkewWalkMatrix ℤ D = W := by
  ext i j
  rcases j with ⟨j, hj⟩
  induction j generalizing i with
  | zero =>
    rw [finSkewWalkMatrix_apply, pow_zero, Matrix.one_mulVec, allOnesVec_apply, h0 i]
  | succ j ih =>
    rw [finSkewWalkMatrix_apply, pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
      hstep ⟨j, by omega⟩ i]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    simpa [finSkewWalkMatrix_apply] using ih k (by omega)

private lemma det_mul_prod_diag_of_lower_mul_swap_eq_upper {n : ℕ}
    {W L U : Matrix (Fin n) (Fin n) ℤ} {a b : Fin n} (hab : a ≠ b)
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (hLU : L * W.submatrix (Equiv.swap a b) id = U) :
    (∏ i : Fin n, L i i) * (-W.det) = ∏ i : Fin n, U i i := by
  have hdet := congrArg Matrix.det hLU
  have hsub : (W.submatrix (Equiv.swap a b) id).det = -W.det := by
    rw [Matrix.det_permute, Equiv.Perm.sign_swap hab]
    simp
  rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL,
    Matrix.det_of_isUpperTriangular hU, hsub] at hdet
  exact hdet

private lemma gammaSet_of_scaled_int {n : ℕ} {D C : Digraph (Fin n)} (hC : C.IsOriented)
    {m : ℕ} (hm : 0 < m) {M : Matrix (Fin n) (Fin n) ℤ}
    (hOrth : M * Mᵀ = ((m : ℤ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hOnes : ∀ i : Fin n, (∑ j : Fin n, M i j) = (m : ℤ))
    (hConj : Mᵀ * skewAdjMatrix ℤ D * M = ((m : ℤ) ^ 2) • skewAdjMatrix ℤ C) :
    let Q : Matrix (Fin n) (Fin n) ℚ := ((m : ℚ)⁻¹) • M.map (Int.castRingHom ℚ)
    Q ∈ gammaSet D ∧ Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C ∧
      (m : ℚ) • Q = M.map (Int.castRingHom ℚ) := by
  have haux : ∀ Q : Matrix (Fin n) (Fin n) ℚ,
      (m : ℚ) • Q = M.map (Int.castRingHom ℚ) →
      Q ∈ gammaSet D ∧ Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C ∧
        (m : ℚ) • Q = M.map (Int.castRingHom ℚ) := by
    intro Q hMQ
    have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hmQ2 : (m : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hmQ
    have hO : Q ∈ Matrix.orthogonalGroup (Fin n) ℚ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      apply smul_right_injective (Matrix (Fin n) (Fin n) ℚ) hmQ2
      calc
        ((m : ℚ) ^ 2) • (Q * Qᵀ) = ((m : ℚ) • Q) * ((m : ℚ) • Q)ᵀ := by
          rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
        _ = (M * Mᵀ).map (Int.castRingHom ℚ) := by
          rw [hMQ, Matrix.map_mul, Matrix.transpose_map]
        _ = (((m : ℤ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℤ)).map (Int.castRingHom ℚ) := by
          rw [hOrth]
        _ = ((m : ℚ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
          ext i j
          simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, eq_intCast, Matrix.one_apply]
          split_ifs <;> simp
    have he : Q *ᵥ allOnesVec (Fin n) ℚ = allOnesVec (Fin n) ℚ := by
      apply smul_right_injective (Fin n → ℚ) hmQ
      ext i
      have hQi : ((m : ℚ) • (Q *ᵥ allOnesVec (Fin n) ℚ)) i =
          (M.map (Int.castRingHom ℚ) *ᵥ allOnesVec (Fin n) ℚ) i := by
        rw [← Matrix.smul_mulVec, hMQ]
      have hi : ((M.map (Int.castRingHom ℚ) *ᵥ allOnesVec (Fin n) ℚ) i) = (m : ℚ) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, allOnesVec_apply,
          mul_one, ← Int.cast_sum, hOnes i, Int.cast_natCast]
      change (m : ℚ) * (Q *ᵥ allOnesVec (Fin n) ℚ) i = (m : ℚ) * allOnesVec (Fin n) ℚ i
      rw [← smul_eq_mul, ← Pi.smul_apply, hQi, hi, allOnesVec_apply, mul_one]
    have hS : Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C := by
      apply smul_right_injective (Matrix (Fin n) (Fin n) ℚ) hmQ2
      calc
        ((m : ℚ) ^ 2) • (Qᵀ * skewAdjMatrix ℚ D * Q) =
            ((m : ℚ) • Q)ᵀ * skewAdjMatrix ℚ D * ((m : ℚ) • Q) := by
          rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
            sq]
        _ = (Mᵀ * skewAdjMatrix ℤ D * M).map (Int.castRingHom ℚ) := by
          rw [hMQ, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, skewAdjMatrix_map]
        _ = (((m : ℤ) ^ 2) • skewAdjMatrix ℤ C).map (Int.castRingHom ℚ) := by rw [hConj]
        _ = ((m : ℚ) ^ 2) • skewAdjMatrix ℚ C := by
          ext i j
          simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, skewAdjMatrix_apply,
            eq_intCast]
          push_cast
          rfl
    exact ⟨(mem_gammaSet_iff).mpr ⟨hO, he, C, hC, hS⟩, hS, hMQ⟩
  refine haux _ ?_
  rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]

private lemma level_eq_of_smul_and_primes {n m : ℕ} (hm : 0 < m)
    {Q : Matrix (Fin n) (Fin n) ℚ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hMQ : (m : ℚ) • Q = M.map (Int.castRingHom ℚ))
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ m → ∃ i j : Fin n, ¬ (p : ℤ) ∣ M i j) :
    level Q = m := by
  have hdvd : level Q ∣ m :=
    (level_dvd_iff Q m).mpr (hMQ ▸ isIntegralMatrix_map_int M)
  rcases hdvd with ⟨k, hk⟩
  by_cases hk1 : k = 1
  · rw [hk, hk1, mul_one]
  · have hk0 : k ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hk; omega
    let p := k.minFac
    have hp : p.Prime := Nat.minFac_prime hk1
    have hpk : p ∣ k := Nat.minFac_dvd k
    have hpm : p ∣ m := hk ▸ dvd_mul_of_dvd_right hpk _
    have hlev_dvd : level Q ∣ m / p := by
      rcases hpk with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hmul : m = p * (level Q * t) := by rw [hk, ht]; ring
      rw [hmul, Nat.mul_div_cancel_left _ hp.pos]
    obtain ⟨N, hN⟩ := (isIntegralMatrix_iff_exists_matrix _).mp
      ((level_dvd_iff Q (m / p)).mp hlev_dvd)
    have hMN : M = (p : ℤ) • N := by
      apply Matrix.map_injective (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
      dsimp only
      have hpN : ((p : ℤ) • N).map (Int.castRingHom ℚ) =
          (p : ℚ) • N.map (Int.castRingHom ℚ) := by
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, eq_intCast, Int.cast_mul,
          Int.cast_natCast]
      rw [hpN, ← hN, smul_smul, ← Nat.cast_mul, Nat.mul_div_cancel' hpm, hMQ]
    obtain ⟨i, j, hnot⟩ := hprimes p hp hpm
    exact False.elim (hnot (hMN ▸ ⟨N i j, by simp⟩))

private lemma level_mul_permMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℚ) (σ : Equiv.Perm V) :
    level (Q * σ.permMatrix ℚ) = level Q := by
  have heqv (m : ℕ) :
      IsIntegralMatrix ((m : ℚ) • (Q * σ.permMatrix ℚ)) ↔ IsIntegralMatrix ((m : ℚ) • Q) := by
    have hmul (A : Matrix V V ℚ) (i j : V) :
        (A * σ.permMatrix ℚ) i j = A i (σ.symm j) := by
      rw [Matrix.mul_apply]
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (σ.symm j) (fun k _ hkj ↦ by
          simp [show σ k ≠ j from fun h ↦ hkj (by rw [← h, Equiv.symm_apply_apply])])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp
    simp only [isIntegralMatrix_def, Matrix.smul_apply, smul_eq_mul]
    refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
    · simpa [hmul Q i (σ j), Matrix.smul_apply] using h i (σ j)
    · simpa [hmul Q i j, Matrix.smul_apply] using h i (σ.symm j)
  exact Nat.dvd_antisymm
    ((level_dvd_iff _ _).mpr ((heqv _).mpr (isIntegralMatrix_level_smul Q)))
    ((level_dvd_iff _ _).mpr ((heqv _).mp (isIntegralMatrix_level_smul _)))

private lemma not_iso_of_gammaSet_ne_level {V : Type*} [Fintype V] [DecidableEq V]
    {D B C : Digraph V} (hD_ori : D.IsOriented) (hD_ctrl : IsControllable D)
    (hC : C.IsOriented)
    {Q₁ Q₂ : Matrix V V ℚ} (hQ₁ : Q₁ ∈ gammaSet D) (hQ₂ : Q₂ ∈ gammaSet D)
    (hSB : Q₁ᵀ * skewAdjMatrix ℚ D * Q₁ = skewAdjMatrix ℚ B)
    (hSC : Q₂ᵀ * skewAdjMatrix ℚ D * Q₂ = skewAdjMatrix ℚ C)
    (hne : level Q₁ ≠ level Q₂) :
    ¬ Nonempty (B.Iso C) := by
  intro ⟨φ⟩
  let σ : Equiv.Perm V := φ.toEquiv
  let Q₃ : Matrix V V ℚ := Q₁ * σ.permMatrix ℚ
  have hQ₃_mem : Q₃ ∈ gammaSet D := mul_permMatrix_mem_gammaSet hQ₁ σ
  have hP_conj :
      σ⁻¹.permMatrix ℚ * skewAdjMatrix ℚ B * (σ⁻¹.permMatrix ℚ)ᵀ = skewAdjMatrix ℚ C := by
    rw [permMatrix_mul_skewAdjMatrix_mul_transpose ℚ B σ⁻¹]
    exact skewAdjMatrix_reindex ℚ φ
  have hS₃ : Q₃ᵀ * skewAdjMatrix ℚ D * Q₃ = skewAdjMatrix ℚ C := by
    calc
      Q₃ᵀ * skewAdjMatrix ℚ D * Q₃ =
          (σ.permMatrix ℚ)ᵀ * (Q₁ᵀ * skewAdjMatrix ℚ D * Q₁) * σ.permMatrix ℚ := by
        simp only [Q₃, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = σ⁻¹.permMatrix ℚ * skewAdjMatrix ℚ B * (σ⁻¹.permMatrix ℚ)ᵀ := by
        rw [hSB, Matrix.transpose_permMatrix, Matrix.transpose_permMatrix, inv_inv]
      _ = skewAdjMatrix ℚ C := hP_conj
  have hcos : AreGeneralizedSkewCospectral D C :=
    areGeneralizedSkewCospectral_of_orthogonal_conj (mem_orthogonalGroup_of_mem_gammaSet hQ₂)
      hSC (mulVec_allOnes_of_mem_gammaSet hQ₂)
  obtain ⟨Q₀, _, huniq⟩ := theorem_q_mem_gammaSet hD_ori hC hD_ctrl hcos
  have hQ₂_eq : Q₂ = Q₀ := huniq Q₂ ⟨hQ₂, hSC⟩
  have hQ₃_eq : Q₃ = Q₀ := huniq Q₃ ⟨hQ₃_mem, hS₃⟩
  have hlev_eq : level Q₂ = level Q₁ := by
    rw [hQ₂_eq, ← hQ₃_eq]
    exact level_mul_permMatrix Q₁ σ
  exact hne hlev_eq.symm

end MatrixHelpers

/-! ### 2. Example 1 (`n = 7`, Tightness of `theorem:main`) -/

section ExampleOne

private def ex1SD : Matrix (Fin 7) (Fin 7) ℤ :=
  mat7
    (vec7   0   1   1 (-1)   0   0   0)
    (vec7 (-1)  0   0   0    0   0   0)
    (vec7 (-1)  0   0   1    1   1   0)
    (vec7   1   0 (-1)  0    1   0   1)
    (vec7   0   0 (-1) (-1)  0   1 (-1))
    (vec7   0   0 (-1)  0  (-1)  0   0)
    (vec7   0   0   0  (-1)  1   0   0)

private def ex1SC : Matrix (Fin 7) (Fin 7) ℤ :=
  mat7
    (vec7   0   1   1 (-1)   0   0   0)
    (vec7 (-1)  0   1   0    0   0 (-1))
    (vec7 (-1) (-1) 0   0    0   0   0)
    (vec7   1   0   0   0  (-1) (-1) 0)
    (vec7   0   0   0   1    0   1   1)
    (vec7   0   0   0   1  (-1)  0 (-1))
    (vec7   0   1   0   0  (-1)  1   0)

/-- The `7`-vertex oriented graph `D` of Example 1 (`root.tex:723-736`, Figure 1a). -/
def ex1D : Digraph (Fin 7) := ⟨fun i j ↦ ex1SD i j = 1⟩

/-- The `7`-vertex oriented graph `C` of Example 1 (`root.tex:747-756`, Figure 1b). -/
def ex1C : Digraph (Fin 7) := ⟨fun i j ↦ ex1SC i j = 1⟩

private instance instDecidableEx1D : DecidableRel ex1D.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (ex1SD i j = 1))

private instance instDecidableEx1C : DecidableRel ex1C.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (ex1SC i j = 1))

/-- `ex1D` is an oriented graph. -/
theorem ex1D_isOriented : ex1D.IsOriented := by
  intro i j hij hji
  revert i j hij hji
  decide

/-- `ex1C` is an oriented graph. -/
theorem ex1C_isOriented : ex1C.IsOriented := by
  intro i j hij hji
  revert i j hij hji
  decide

private theorem skewAdjMatrix_ex1D : skewAdjMatrix ℤ ex1D = ex1SD :=
  skewAdjMatrix_of_skewMat ex1SD (by decide) (by decide)

private theorem skewAdjMatrix_ex1C : skewAdjMatrix ℤ ex1C = ex1SC :=
  skewAdjMatrix_of_skewMat ex1SC (by decide) (by decide)

private def ex1WD : Matrix (Fin 7) (Fin 7) ℤ :=
  mat7
    (vec7 1   1  (-1) (-1)  1  (-1)    3)
    (vec7 1 (-1) (-1)   1   1  (-1)    1)
    (vec7 1   2  (-3) (-8) 12   39  (-50))
    (vec7 1   2  (-3) (-8) 14   35  (-72))
    (vec7 1 (-2) (-6)  10  28 (-46) (-128))
    (vec7 1 (-2)   0    9 (-2) (-40)   7)
    (vec7 1   0  (-4) (-3) 18   14  (-81))

private def ex1L : Matrix (Fin 7) (Fin 7) ℤ :=
  mat7
    (vec7   1     0    0     0     0    0   0)
    (vec7 (-1)    1    0     0     0    0   0)
    (vec7 (-3)    1    2     0     0    0   0)
    (vec7  17  (-11) (-10)   4     0    0   0)
    (vec7   0     0  (-1)    0     1    0   0)
    (vec7 (-91) (-71) 205 (-16) (-119) 92   0)
    (vec7  67 (-489) 327 (-184) (-517) 272 524)

private def ex1U : Matrix (Fin 7) (Fin 7) ℤ :=
  mat7
    (vec7 1   1  (-1) (-1)  1  (-1)    3)
    (vec7 0 (-2)   0    2   0    0   (-2))
    (vec7 0   0  (-4) (-12) 22   80 (-108))
    (vec7 0   0    0   92 (-2) (-580) 28)
    (vec7 0   0    0    0   2  (-4)  (-22))
    (vec7 0   0    0    0   0 1048   666)
    (vec7 0   0    0    0   0    0  3598)

private theorem finSkewWalkMatrix_ex1D : finSkewWalkMatrix ℤ ex1D = ex1WD := by
  refine finSkewWalkMatrix_eq_of_step (by omega) ex1D ex1WD (by decide) ?_
  rw [skewAdjMatrix_ex1D]
  intro j i
  revert j i
  decide

/-- The determinant of the skew-walk matrix of `ex1D` is `-14392 = -1 * 2^3 * 7 * 257`
(`root.tex:741`). -/
theorem det_finSkewWalkMatrix_ex1D : (finSkewWalkMatrix ℤ ex1D).det = -14392 := by
  rw [finSkewWalkMatrix_ex1D]
  have hL0 : (Matrix.of fun i j : Fin 7 ↦ if (i : ℕ) < (j : ℕ) then ex1L i j else 0) = 0 := by
    decide
  have hL : ex1L.IsLowerTriangular := fun i j hij ↦ by
    have h : (if (i : ℕ) < (j : ℕ) then ex1L i j else 0) = 0 := congrFun (congrFun hL0 i) j
    split_ifs at h with hlt
    · exact h
    · exact absurd (show (i : ℕ) < (j : ℕ) from hij) hlt
  have hU0 : (Matrix.of fun i j : Fin 7 ↦ if (j : ℕ) < (i : ℕ) then ex1U i j else 0) = 0 := by
    decide
  have hU : ex1U.IsUpperTriangular := fun i j hij ↦ by
    have h : (if (j : ℕ) < (i : ℕ) then ex1U i j else 0) = 0 := congrFun (congrFun hU0 i) j
    split_ifs at h with hlt
    · exact h
    · exact absurd (show (j : ℕ) < (i : ℕ) from hij) hlt
  have hLU : ex1L * ex1WD.submatrix (Equiv.swap (3 : Fin 7) 4) id = ex1U := by
    have heq : ex1L * Matrix.of (fun i j : Fin 7 ↦
        ex1WD (if i = 3 then 4 else if i = 4 then 3 else i) j) = ex1U := by decide
    convert heq using 2
    ext i j
    simp [Matrix.submatrix_apply, Equiv.swap_apply_def]
  have hdet := det_mul_prod_diag_of_lower_mul_swap_eq_upper (by decide : (3 : Fin 7) ≠ 4)
    hL hU hLU
  have hLprod : (∏ i : Fin 7, ex1L i i) = 385664 := by decide
  have hUprod : (∏ i : Fin 7, ex1U i i) = 5550476288 := by decide
  rw [hLprod, hUprod] at hdet
  omega

/-- `ex1D ∈ ℱ_7` with `b = -1799` and `k = 2` distinct odd prime factors (`7` and `257`). -/
theorem ex1D_inFamilyF : InFamilyF ex1D := by
  rw [inFamilyF_fin_iff]
  refine ⟨ex1D_isOriented, -1799, ?_, ⟨-900, by norm_num⟩, ?_⟩
  · rw [det_finSkewWalkMatrix_ex1D]; norm_num
  · rw [← Int.squarefree_natAbs]
    have h7 : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
    have h257 : Prime (257 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
    have hcop : IsCoprime (7 : ℤ) 257 := ⟨-110, 3, by norm_num⟩
    have hpos : Squarefree ((7 : ℤ) * 257) :=
      squarefree_mul_iff.mpr ⟨hcop.isRelPrime, h7.squarefree, h257.squarefree⟩
    rw [show (-1799 : ℤ).natAbs = ((7 : ℤ) * 257).natAbs by norm_num]
    exact Int.squarefree_natAbs.mpr hpos

/-- `ex1D` has `k = 2` distinct odd prime factors dividing `det W(ex1D)`. -/
theorem oddPrimeFactorCount_ex1D : skewWalkOddPrimeFactorCount ex1D = 2 := by
  rw [skewWalkOddPrimeFactorCount_fin, det_finSkewWalkMatrix_ex1D, oddPrimeFactorCount_def]
  have hset : oddPrimeFactors (-14392 : ℤ) = ({7, 257} : Finset ℕ) := by
    have hodd_eq := oddPrimeFactors_of_det_eq_two_pow_mul (n := 7) (z := -14392) (b := -1799)
      (by norm_num) ⟨-900, by norm_num⟩ (by norm_num)
    rw [hodd_eq]
    have h7 : Nat.Prime 7 := by norm_num
    have h257 : Nat.Prime 257 := by norm_num
    rw [show (-1799 : ℤ).natAbs = 7 * 257 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num), h7.primeFactors, h257.primeFactors]
    rfl
  rw [hset]
  decide

private def ex1M1 : Matrix (Fin 7) (Fin 7) ℤ :=
  mat7
    (vec7   2    4    2 (-2)   4 (-1) (-2))
    (vec7 (-3)   1    4   3    1 (-2)   3)
    (vec7 (-1) (-2) (-1)  1    5   4    1)
    (vec7   4    1  (-3)  3    1 (-2)   3)
    (vec7 (-1)   5  (-1)  1  (-2)  4    1)
    (vec7   3  (-1)   3   4  (-1)  2 (-3))
    (vec7   3  (-1)   3 (-3) (-1)  2    4)

private def ex1M2 : Matrix (Fin 7) (Fin 7) ℤ :=
  mat7
    (vec7 (-288) 1377  823 (-597) (-122)   415  191)
    (vec7  1377   556  169   437    246  (-129) (-857))
    (vec7   823   169 (-709) (-524) 586    307 1147)
    (vec7 (-597)  437 (-524) 955    834    879 (-185))
    (vec7 (-122)  246  586   834    523 (-1086) 818)
    (vec7   415 (-129) 307   879 (-1086)   745  668)
    (vec7   191 (-857) 1147 (-185)  818    668   17)

private def ex1M3 : Matrix (Fin 7) (Fin 7) ℤ :=
  mat7
    (vec7 (-122) (-66)  160   96    69   56   64)
    (vec7  (-11)  171     6   55   160 (-75) (-49))
    (vec7    72   119   171 (-103) (-66) 47   17)
    (vec7    63    72  (-11) 199 (-122)   9   47)
    (vec7     9    47  (-75) (-45)  56   38  227)
    (vec7   199 (-103)   55   33    96 (-45)  22)
    (vec7    47    17  (-49)  22    64  227 (-71))

/-- Explicit rational orthogonal matrix `Q₁ ∈ Γ(ex1D)` transforming `ex1D` to `ex1C` with
`level Q₁ = 7`. -/
noncomputable def ex1Q1 : Matrix (Fin 7) (Fin 7) ℚ :=
  ((7 : ℚ)⁻¹) • ex1M1.map (Int.castRingHom ℚ)

/-- Explicit rational orthogonal matrix `Q₂ ∈ Γ(ex1D)` transforming `ex1D` to `ex1D.reverse` with
`level Q₂ = 1799`. -/
noncomputable def ex1Q2 : Matrix (Fin 7) (Fin 7) ℚ :=
  ((1799 : ℚ)⁻¹) • ex1M2.map (Int.castRingHom ℚ)

/-- Explicit rational orthogonal matrix `Q₃ ∈ Γ(ex1D)` transforming `ex1D` to `ex1C.reverse` with
`level Q₃ = 257`. -/
noncomputable def ex1Q3 : Matrix (Fin 7) (Fin 7) ℚ :=
  ((257 : ℚ)⁻¹) • ex1M3.map (Int.castRingHom ℚ)

/-- Properties of `ex1Q1`: membership in `Γ(ex1D)`, conjugation to `ex1C`, and `level = 7`. -/
theorem ex1Q1_spec :
    ex1Q1 ∈ gammaSet ex1D ∧
      ex1Q1ᵀ * skewAdjMatrix ℚ ex1D * ex1Q1 = skewAdjMatrix ℚ ex1C ∧
      level ex1Q1 = 7 := by
  have hOnes : ∀ i : Fin 7, (∑ j : Fin 7, ex1M1 i j) = (7 : ℤ) :=
    fun i ↦ congrFun (by decide : (fun i : Fin 7 ↦ ∑ j : Fin 7, ex1M1 i j) = fun _ ↦ 7) i
  have h := gammaSet_of_scaled_int ex1C_isOriented (m := 7) (by omega)
    (D := ex1D) (C := ex1C) (M := ex1M1)
    (by decide) hOnes
    (by rw [skewAdjMatrix_ex1D, skewAdjMatrix_ex1C]; decide)
  refine ⟨h.1, h.2.1, ?_⟩
  refine level_eq_of_smul_and_primes (by omega) h.2.2 fun p hp hpm ↦ ?_
  have hp7 : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hpm).resolve_left hp.ne_one
  subst hp7
  exact ⟨0, 0, by decide⟩

/-- Properties of `ex1Q2`: membership in `Γ(ex1D)`, conjugation to `ex1D.reverse`, and
`level = 1799`. -/
theorem ex1Q2_spec :
    ex1Q2 ∈ gammaSet ex1D ∧
      ex1Q2ᵀ * skewAdjMatrix ℚ ex1D * ex1Q2 = skewAdjMatrix ℚ ex1D.reverse ∧
      level ex1Q2 = 1799 := by
  have hOriRev : ex1D.reverse.IsOriented := Digraph.isOriented_reverse_iff.mpr ex1D_isOriented
  have hOnes : ∀ i : Fin 7, (∑ j : Fin 7, ex1M2 i j) = (1799 : ℤ) :=
    fun i ↦ congrFun (by decide : (fun i : Fin 7 ↦ ∑ j : Fin 7, ex1M2 i j) = fun _ ↦ 1799) i
  have h := gammaSet_of_scaled_int hOriRev (m := 1799) (by omega)
    (D := ex1D) (C := ex1D.reverse) (M := ex1M2)
    (by decide) hOnes
    (by rw [skewAdjMatrix_reverse, skewAdjMatrix_ex1D]; decide)
  refine ⟨h.1, h.2.1, ?_⟩
  refine level_eq_of_smul_and_primes (by omega) h.2.2 fun p hp hpm ↦ ?_
  rw [show (1799 : ℕ) = 7 * 257 by norm_num] at hpm
  rcases hp.dvd_mul.mp hpm with hp7 | hp257
  · have : p = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hp7).resolve_left hp.ne_one
    subst this
    exact ⟨0, 0, by decide⟩
  · have : p = 257 :=
      ((Nat.dvd_prime (by norm_num : Nat.Prime 257)).mp hp257).resolve_left hp.ne_one
    subst this
    exact ⟨0, 0, by decide⟩

/-- Properties of `ex1Q3`: membership in `Γ(ex1D)`, conjugation to `ex1C.reverse`, and
`level = 257`. -/
theorem ex1Q3_spec :
    ex1Q3 ∈ gammaSet ex1D ∧
      ex1Q3ᵀ * skewAdjMatrix ℚ ex1D * ex1Q3 = skewAdjMatrix ℚ ex1C.reverse ∧
      level ex1Q3 = 257 := by
  have hOriRev : ex1C.reverse.IsOriented := Digraph.isOriented_reverse_iff.mpr ex1C_isOriented
  have hOnes : ∀ i : Fin 7, (∑ j : Fin 7, ex1M3 i j) = (257 : ℤ) :=
    fun i ↦ congrFun (by decide : (fun i : Fin 7 ↦ ∑ j : Fin 7, ex1M3 i j) = fun _ ↦ 257) i
  have h := gammaSet_of_scaled_int hOriRev (m := 257) (by omega)
    (D := ex1D) (C := ex1C.reverse) (M := ex1M3)
    (by decide) hOnes
    (by rw [skewAdjMatrix_reverse, skewAdjMatrix_ex1D, skewAdjMatrix_ex1C]; decide)
  refine ⟨h.1, h.2.1, ?_⟩
  refine level_eq_of_smul_and_primes (by omega) h.2.2 fun p hp hpm ↦ ?_
  have hp257 : p = 257 :=
    ((Nat.dvd_prime (by norm_num : Nat.Prime 257)).mp hpm).resolve_left hp.ne_one
  subst hp257
  exact ⟨0, 0, by decide⟩

/-- The three graphs `ex1C`, `ex1D.reverse`, and `ex1C.reverse` are pairwise non-isomorphic
generalized cospectral mates of `ex1D`, witnessing sharpness of the upper bound `2 ^ 2 - 1 = 3` in
Example 1 (`root.tex:723-766`). -/
theorem ex1_mates_pairwise_nonIso :
    let mates : Fin 3 → Digraph (Fin 7) := ![ex1C, ex1D.reverse, ex1C.reverse]
    (∀ i, IsGeneralizedSkewCospectralMate ex1D (mates i)) ∧
      (∀ i j, i ≠ j → ¬ Nonempty ((mates i).Iso (mates j))) := by
  intro mates
  have hctrl : IsControllable ex1D := ex1D_inFamilyF.isControllable
  have h1 := ex1Q1_spec
  have h2 := ex1Q2_spec
  have h3 := ex1Q3_spec
  have hOri1 : ex1C.IsOriented := ex1C_isOriented
  have hOri2 : ex1D.reverse.IsOriented := Digraph.isOriented_reverse_iff.mpr ex1D_isOriented
  have hOri3 : ex1C.reverse.IsOriented := Digraph.isOriented_reverse_iff.mpr ex1C_isOriented
  have h1S : (1 : Matrix (Fin 7) (Fin 7) ℚ)ᵀ * skewAdjMatrix ℚ ex1D * 1 =
      skewAdjMatrix ℚ ex1D := by simp
  have hnonD1 : ¬ Nonempty (ex1D.Iso ex1C) :=
    not_iso_of_gammaSet_ne_level ex1D_isOriented hctrl hOri1
      (one_mem_gammaSet ex1D_isOriented) h1.1 h1S h1.2.1 (by rw [level_one, h1.2.2]; omega)
  have hnonD2 : ¬ Nonempty (ex1D.Iso ex1D.reverse) :=
    not_iso_of_gammaSet_ne_level ex1D_isOriented hctrl hOri2
      (one_mem_gammaSet ex1D_isOriented) h2.1 h1S h2.2.1 (by rw [level_one, h2.2.2]; omega)
  have hnonD3 : ¬ Nonempty (ex1D.Iso ex1C.reverse) :=
    not_iso_of_gammaSet_ne_level ex1D_isOriented hctrl hOri3
      (one_mem_gammaSet ex1D_isOriented) h3.1 h1S h3.2.1 (by rw [level_one, h3.2.2]; omega)
  have hcos1 : AreGeneralizedSkewCospectral ex1D ex1C :=
    areGeneralizedSkewCospectral_of_orthogonal_conj (mem_orthogonalGroup_of_mem_gammaSet h1.1)
      h1.2.1 (mulVec_allOnes_of_mem_gammaSet h1.1)
  have hcos2 : AreGeneralizedSkewCospectral ex1D ex1D.reverse :=
    areGeneralizedSkewCospectral_reverse ex1D
  have hcos3 : AreGeneralizedSkewCospectral ex1D ex1C.reverse :=
    areGeneralizedSkewCospectral_of_orthogonal_conj (mem_orthogonalGroup_of_mem_gammaSet h3.1)
      h3.2.1 (mulVec_allOnes_of_mem_gammaSet h3.1)
  have hmates : ∀ i, IsGeneralizedSkewCospectralMate ex1D (mates i) := fun i ↦ by
    fin_cases i
    · exact (isGeneralizedSkewCospectralMate_iff _ _).mpr ⟨hOri1, hcos1, hnonD1⟩
    · exact (isGeneralizedSkewCospectralMate_iff _ _).mpr ⟨hOri2, hcos2, hnonD2⟩
    · exact (isGeneralizedSkewCospectralMate_iff _ _).mpr ⟨hOri3, hcos3, hnonD3⟩
  have h12 : ¬ Nonempty (ex1C.Iso ex1D.reverse) :=
    not_iso_of_gammaSet_ne_level ex1D_isOriented hctrl hOri2 h1.1 h2.1 h1.2.1 h2.2.1
      (by rw [h1.2.2, h2.2.2]; omega)
  have h13 : ¬ Nonempty (ex1C.Iso ex1C.reverse) :=
    not_iso_of_gammaSet_ne_level ex1D_isOriented hctrl hOri3 h1.1 h3.1 h1.2.1 h3.2.1
      (by rw [h1.2.2, h3.2.2]; omega)
  have h23 : ¬ Nonempty (ex1D.reverse.Iso ex1C.reverse) :=
    not_iso_of_gammaSet_ne_level ex1D_isOriented hctrl hOri3 h2.1 h3.1 h2.2.1 h3.2.1
      (by rw [h2.2.2, h3.2.2]; omega)
  refine ⟨hmates, fun i j hij ⟨φ⟩ ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact h12 ⟨φ⟩
  · exact h13 ⟨φ⟩
  · exact h12 ⟨φ.symm⟩
  · exact hij rfl
  · exact h23 ⟨φ⟩
  · exact h13 ⟨φ.symm⟩
  · exact h23 ⟨φ.symm⟩
  · exact hij rfl

/-- Exact equality `Nat.card (Quotient (mateSetoid ex1D)) = 3` in Example 1, matching the upper
bound `2 ^ 2 - 1 = 3` of `\label{theorem:main}`. -/
theorem ex1_tight_card : Nat.card (Quotient (mateSetoid ex1D)) = 3 := by
  have hle : Nat.card (Quotient (mateSetoid ex1D)) ≤ 3 := by
    have h := theorem_main ex1D_inFamilyF
    rw [oddPrimeFactorCount_ex1D] at h
    exact h
  have hge : 3 ≤ Nat.card (Quotient (mateSetoid ex1D)) := by
    have hfin : Finite (Quotient (mateSetoid ex1D)) := finite_quotient_mateSetoid ex1D
    let _ : Fintype (Quotient (mateSetoid ex1D)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    let mates : Fin 3 → Digraph (Fin 7) := ![ex1C, ex1D.reverse, ex1C.reverse]
    obtain ⟨hmates, hnoniso⟩ := ex1_mates_pairwise_nonIso
    let g : Fin 3 → Quotient (mateSetoid ex1D) :=
      fun i ↦ Quotient.mk (mateSetoid ex1D) ⟨mates i, hmates i⟩
    have hinj : Function.Injective g := by
      intro i j hij
      by_contra hne
      exact hnoniso i j hne ((mateSetoid_iff ex1D _ _).mp (Quotient.exact hij))
    simpa using Fintype.card_le_of_injective g hinj
  omega

end ExampleOne

/-! ### 3. Example 2 (`n = 6`, WDGSS Criterion) -/

section ExampleTwo

private def ex2SD : Matrix (Fin 6) (Fin 6) ℤ :=
  mat6
    (vec6   0   1 (-1) (-1)  0    0)
    (vec6 (-1)  0   0   0    0    0)
    (vec6   1   0   0 (-1) (-1)   0)
    (vec6   1   0   1   0  (-1) (-1))
    (vec6   0   0   1   1    0    0)
    (vec6   0   0   0   1    0    0)

/-- The `6`-vertex oriented graph `D` of Example 2 (`root.tex:768-808`, Figure 2a). -/
def ex2D : Digraph (Fin 6) := ⟨fun i j ↦ ex2SD i j = 1⟩

private instance instDecidableEx2D : DecidableRel ex2D.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (ex2SD i j = 1))

/-- `ex2D` is an oriented graph. -/
theorem ex2D_isOriented : ex2D.IsOriented := by
  intro i j hij hji
  revert i j hij hji
  decide

private theorem skewAdjMatrix_ex2D : skewAdjMatrix ℤ ex2D = ex2SD :=
  skewAdjMatrix_of_skewMat ex2SD (by decide) (by decide)

private def ex2WD : Matrix (Fin 6) (Fin 6) ℤ :=
  mat6
    (vec6 1 (-1)   0    9 (-4) (-56))
    (vec6 1 (-1)   1    0 (-9)    4)
    (vec6 1 (-1) (-3)   6  19  (-36))
    (vec6 1   0  (-5) (-2) 28    13)
    (vec6 1   2  (-1) (-8)  4    47)
    (vec6 1   1    0  (-5) (-2)  28)

private def ex2L : Matrix (Fin 6) (Fin 6) ℤ :=
  mat6
    (vec6   1    0    0    0     0   0)
    (vec6 (-1)   1    0    0     0   0)
    (vec6 (-1)   0    1    0     0   0)
    (vec6 (-4)   0    1    3     0   0)
    (vec6 (-44) (-45) 71   3    15   0)
    (vec6   3   20  (-15) (-51) (-106) 149)

private def ex2U : Matrix (Fin 6) (Fin 6) ℤ :=
  mat6
    (vec6 1 (-1)   0    9  (-4) (-56))
    (vec6 0   1  (-5) (-11) 32    69)
    (vec6 0   0  (-3)  (-3) 23    20)
    (vec6 0   0    0  (-30)  8   200)
    (vec6 0   0    0    0  298    40)
    (vec6 0   0    0    0    0 (-382))

private theorem finSkewWalkMatrix_ex2D : finSkewWalkMatrix ℤ ex2D = ex2WD := by
  refine finSkewWalkMatrix_eq_of_step (by omega) ex2D ex2WD (by decide) ?_
  rw [skewAdjMatrix_ex2D]
  intro j i
  revert j i
  decide

/-- The determinant of the skew-walk matrix of `ex2D` is `1528 = 2 ^ 3 * 191` (`root.tex:812`).
-/
theorem det_finSkewWalkMatrix_ex2D : (finSkewWalkMatrix ℤ ex2D).det = 1528 := by
  rw [finSkewWalkMatrix_ex2D]
  have hL0 : (Matrix.of fun i j : Fin 6 ↦ if (i : ℕ) < (j : ℕ) then ex2L i j else 0) = 0 := by
    decide
  have hL : ex2L.IsLowerTriangular := fun i j hij ↦ by
    have h : (if (i : ℕ) < (j : ℕ) then ex2L i j else 0) = 0 := congrFun (congrFun hL0 i) j
    split_ifs at h with hlt
    · exact h
    · exact absurd (show (i : ℕ) < (j : ℕ) from hij) hlt
  have hU0 : (Matrix.of fun i j : Fin 6 ↦ if (j : ℕ) < (i : ℕ) then ex2U i j else 0) = 0 := by
    decide
  have hU : ex2U.IsUpperTriangular := fun i j hij ↦ by
    have h : (if (j : ℕ) < (i : ℕ) then ex2U i j else 0) = 0 := congrFun (congrFun hU0 i) j
    split_ifs at h with hlt
    · exact h
    · exact absurd (show (j : ℕ) < (i : ℕ) from hij) hlt
  have hLU : ex2L * ex2WD.submatrix (Equiv.swap (1 : Fin 6) 3) id = ex2U := by
    have heq : ex2L * Matrix.of (fun i j : Fin 6 ↦
        ex2WD (if i = 1 then 3 else if i = 3 then 1 else i) j) = ex2U := by decide
    convert heq using 2
    ext i j
    simp [Matrix.submatrix_apply, Equiv.swap_apply_def]
  have hdet := det_mul_prod_diag_of_lower_mul_swap_eq_upper (by decide : (1 : Fin 6) ≠ 3)
    hL hU hLU
  have hLprod : (∏ i : Fin 6, ex2L i i) = 6705 := by decide
  have hUprod : (∏ i : Fin 6, ex2U i i) = -10245240 := by decide
  rw [hLprod, hUprod] at hdet
  omega

private def ex2M : Matrix (Fin 6) (Fin 6) ℤ :=
  mat6
    (vec6 (-18)  115 (-101)  71   63   61)
    (vec6  115  (-45)  (-2) (-61) 75  109)
    (vec6 (-101) (-2)  123   27   67   77)
    (vec6   71  (-61)   27  155   38 (-39))
    (vec6   63    75    67   38 (-125) 73)
    (vec6   61   109    77 (-39)  73 (-90))

/-- Explicit rational orthogonal matrix `Q ∈ Γ(ex2D)` transforming `ex2D` to `ex2D.reverse` with
`level Q = 191`. -/
noncomputable def ex2Q : Matrix (Fin 6) (Fin 6) ℚ :=
  ((191 : ℚ)⁻¹) • ex2M.map (Int.castRingHom ℚ)

/-- Properties of `ex2Q`: membership in `Γ(ex2D)`, conjugation to `ex2D.reverse`, and
`level = 191` (`root.tex:815`). -/
theorem ex2Q_spec :
    ex2Q ∈ gammaSet ex2D ∧
      ex2Qᵀ * skewAdjMatrix ℚ ex2D * ex2Q = skewAdjMatrix ℚ ex2D.reverse ∧
      level ex2Q = 191 := by
  have hOriRev : ex2D.reverse.IsOriented := Digraph.isOriented_reverse_iff.mpr ex2D_isOriented
  have hOnes : ∀ i : Fin 6, (∑ j : Fin 6, ex2M i j) = (191 : ℤ) :=
    fun i ↦ congrFun (by decide : (fun i : Fin 6 ↦ ∑ j : Fin 6, ex2M i j) = fun _ ↦ 191) i
  have h := gammaSet_of_scaled_int hOriRev (m := 191) (by omega)
    (D := ex2D) (C := ex2D.reverse) (M := ex2M)
    (by decide) hOnes
    (by rw [skewAdjMatrix_reverse, skewAdjMatrix_ex2D]; decide)
  refine ⟨h.1, h.2.1, ?_⟩
  refine level_eq_of_smul_and_primes (by omega) h.2.2 fun p hp hpm ↦ ?_
  have hp191 : p = 191 :=
    ((Nat.dvd_prime (by norm_num : Nat.Prime 191)).mp hpm).resolve_left hp.ne_one
  subst hp191
  exact ⟨0, 0, by decide⟩

/-- `ex2D` is not self-transpose (`root.tex:815`). -/
theorem ex2D_not_isSelfTranspose : ¬ IsSelfTranspose ex2D := by
  rw [isSelfTranspose_iff]
  have hctrl : IsControllable ex2D :=
    (isControllable_fin_iff_det_int_ne_zero ex2D).mpr (by rw [det_finSkewWalkMatrix_ex2D]; omega)
  have h1S : (1 : Matrix (Fin 6) (Fin 6) ℚ)ᵀ * skewAdjMatrix ℚ ex2D * 1 =
      skewAdjMatrix ℚ ex2D := by simp
  have hQ := ex2Q_spec
  exact not_iso_of_gammaSet_ne_level ex2D_isOriented hctrl
    (Digraph.isOriented_reverse_iff.mpr ex2D_isOriented)
    (one_mem_gammaSet ex2D_isOriented) hQ.1 h1S hQ.2.1 (by rw [level_one, hQ.2.2]; omega)

/-- `ex2D` is weakly determined by its generalized skew spectrum (`IsWDGSS ex2D`,
`root.tex:815`). -/
theorem ex2D_isWDGSS : IsWDGSS ex2D := by
  refine corollary_wdgss_fin ex2D_isOriented ex2D_not_isSelfTranspose (q := 191) ?_
    (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 191)) ⟨95, by norm_num⟩
  rw [det_finSkewWalkMatrix_ex2D]
  norm_num

end ExampleTwo

/-! ### 4. Counterexamples Documented in `README.md#formalization-notes` -/

section ErrataWitnesses

/-- Counterexample to the literal unguarded phrasing of `\label{lemma:level-mod}`
(`root.tex:474-477`): for a general rational matrix `Q` (without assuming `Q ∈ O_n(ℚ)` or `k ∣ x`),
`x • Q` can be integral with all entries divisible by `k` even though `x / k` is not an integer
(here `Q = (2)`, `x = 1`, `k = 2`). -/
theorem errata_lemma_level_mod_counterexample :
    ∃ (Q : Matrix (Fin 1) (Fin 1) ℚ) (x k : ℕ) (M : Matrix (Fin 1) (Fin 1) ℤ),
      0 < x ∧ 0 < k ∧ (x : ℚ) • Q = M.map (Int.castRingHom ℚ) ∧
        (∀ i j, (k : ℤ) ∣ M i j) ∧
        ¬ ∃ m : ℤ, (m : ℚ) = (x : ℚ) / (k : ℚ) ∧ (level Q : ℤ) ∣ m := by
  refine ⟨Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℚ)), 1, 2,
    Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℤ)), by omega, by omega, ?_, ?_, ?_⟩
  · ext i j; simp
  · intro i j; exact ⟨1, by simp⟩
  · rintro ⟨m, hm, _⟩
    have h2 : (2 : ℚ) * (m : ℚ) = 1 := by rw [hm]; norm_num
    have h2Z : (2 : ℤ) * m = 1 := Int.cast_injective (α := ℚ) (by simpa using h2)
    omega

/-- Counterexample to a literal existential reading of `\label{theorem:q}` (`root.tex:369-377`):
on the controllable oriented graph `ex2D`, `∃ C, C.IsOriented ∧ AreGeneralizedSkewCospectral
ex2D C` holds (`C = ex2D`), yet there is no unique `Q ∈ Γ(ex2D)` (both `1` and `ex2Q` belong to
`Γ(ex2D)` and `ex2Q ≠ 1`), confirming that `C` must be fixed across both sides of `theorem_q`. -/
theorem errata_theorem_q_existential_counterexample :
    IsControllable ex2D ∧
      (∃ C : Digraph (Fin 6), C.IsOriented ∧ AreGeneralizedSkewCospectral ex2D C) ∧
      ¬ (∃! Q : Matrix (Fin 6) (Fin 6) ℚ, Q ∈ gammaSet ex2D) := by
  have hctrl : IsControllable ex2D :=
    (isControllable_fin_iff_det_int_ne_zero ex2D).mpr (by rw [det_finSkewWalkMatrix_ex2D]; omega)
  refine ⟨hctrl, ⟨ex2D, ex2D_isOriented, areGeneralizedSkewCospectral_refl ex2D⟩, ?_⟩
  rintro ⟨Q, _, huniq⟩
  have h1 : (1 : Matrix (Fin 6) (Fin 6) ℚ) = Q := huniq 1 (one_mem_gammaSet ex2D_isOriented)
  have h2 : ex2Q = Q := huniq ex2Q ex2Q_spec.1
  have hlev : level ex2Q = level (1 : Matrix (Fin 6) (Fin 6) ℚ) := by rw [h2, h1]
  rw [ex2Q_spec.2.2, level_one] at hlev
  omega

/-- Witness for the sign and `n = 1` conventions in `\label{lemma:snf-structure}`
(`root.tex:456-460`): on the `2`-vertex oriented graph `0 → 1`, `b = 2 ^ (-1) * det W(D) = -1 < 0`
gives `2 * b = -2 ≠ 2 = invFactor 1`, while on `Fin 1`, `⊥ ∈ ℱ_1` has `⌊1 / 2⌋ = 0` and
`invFactor 0 = 1`. -/
theorem errata_lemma_snf_structure_sign_and_small_n :
    (∃ D₂ : Digraph (Fin 2), InFamilyF D₂ ∧
      (finSkewWalkMatrix ℤ D₂).det = (2 : ℤ) ^ (2 / 2) * (-1) ∧
      (finSkewWalkMatrix ℤ D₂).invFactor 1 = 2 ∧
      (finSkewWalkMatrix ℤ D₂).invFactor 1 ≠ 2 * (-1)) ∧
    (∃ D₁ : Digraph (Fin 1), InFamilyF D₁ ∧
      (finSkewWalkMatrix ℤ D₁).det = (2 : ℤ) ^ (1 / 2) * 1 ∧
      (finSkewWalkMatrix ℤ D₁).invFactor 0 = 1) := by
  let D₂ : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  have hD₂_ori : D₂.IsOriented := by
    intro u v ⟨_, hv⟩ ⟨hu, _⟩
    exact Fin.zero_ne_one (hu.symm.trans hv)
  have hD₂_det : (finSkewWalkMatrix ℤ D₂).det = (2 : ℤ) ^ (2 / 2) * (-1) := by
    have hS00 : orientationSign D₂ 0 0 = 0 :=
      orientationSign_of_not_adj (by simp [D₂]) (by simp [D₂])
    have hS01 : orientationSign D₂ 0 1 = 1 :=
      orientationSign_of_adj (by simp [D₂])
    have hS10 : orientationSign D₂ 1 0 = -1 :=
      orientationSign_of_rev hD₂_ori (by simp [D₂])
    have hS11 : orientationSign D₂ 1 1 = 0 :=
      orientationSign_of_not_adj (by simp [D₂]) (by simp [D₂])
    have hW : finSkewWalkMatrix ℤ D₂ =
        Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℤ) else if i = 0 ∧ j = 1 then 1
          else if i = 1 ∧ j = 0 then 1 else -1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [finSkewWalkMatrix_apply, pow_zero, pow_one, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, hS00, hS01, hS10, hS11]
    rw [hW, Matrix.det_fin_two]
    norm_num
  have hD₂_F : InFamilyF D₂ := (inFamilyF_fin_iff D₂).mpr ⟨hD₂_ori, -1, hD₂_det, ⟨-1, by norm_num⟩,
    isUnit_neg_one.squarefree⟩
  have hD₂_inv : (finSkewWalkMatrix ℤ D₂).invFactor 1 = 2 := by
    rw [invFactor_finSkewWalkMatrix_eq hD₂_F hD₂_det 1]
    norm_num
  let D₁ : Digraph (Fin 1) := ⊥
  have hD₁_det : (finSkewWalkMatrix ℤ D₁).det = (2 : ℤ) ^ (1 / 2) * 1 := by
    have hW : finSkewWalkMatrix ℤ D₁ = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [finSkewWalkMatrix_apply]
    rw [hW, Matrix.det_one]
    norm_num
  have hD₁_F : InFamilyF D₁ := (inFamilyF_fin_iff D₁).mpr ⟨Digraph.isOriented_bot, 1, hD₁_det,
    odd_one, squarefree_one⟩
  have hD₁_inv : (finSkewWalkMatrix ℤ D₁).invFactor 0 = 1 := by
    rw [invFactor_finSkewWalkMatrix_eq hD₁_F hD₁_det 0]
    norm_num
  exact ⟨⟨D₂, hD₂_F, hD₂_det, hD₂_inv, by omega⟩, ⟨D₁, hD₁_F, hD₁_det, hD₁_inv⟩⟩

end ErrataWitnesses

end Papers.arxiv_2504_17278
