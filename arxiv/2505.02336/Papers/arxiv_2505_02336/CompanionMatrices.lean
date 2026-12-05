module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Beibei Sun, Zhiqiang Wang,
   "Open dynamical systems with a moving hole", arXiv:2505.02336,
   https://arxiv.org/abs/2505.02336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Papers.arxiv_2505_02336.PisotRoots

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Companion Matrices and Perron Roots for Moving-Hole Shifts

This module defines the ascending-order companion matrices `poMatrix b m`, `tdMatrix b m`, and
`mixMatrix b m` on `Fin m → ℝ` associated with the characteristic polynomials `poPoly b m`,
`tdPoly b m`, and `mixPoly b m` (`arXiv:2505.02336`), establishes their left (`vecMul`) and right
(`mulVec`) coordinate actions, computes their characteristic polynomials, and identifies their
Perron roots (`Matrix.perronRoot`) with `poRoot b m`, `tdRoot b m`, and `mixRoot b m`.

## Main declarations

* `MovingHole.poMatrix`, `MovingHole.tdMatrix`, `MovingHole.mixMatrix`: ascending-order companion
  matrices on `Fin m → ℝ`.
* `MovingHole.vecMul_poMatrix_lt`, `MovingHole.vecMul_poMatrix_last`,
  `MovingHole.vecMul_tdMatrix_lt`, `MovingHole.vecMul_tdMatrix_last`,
  `MovingHole.vecMul_mixMatrix_lt`, `MovingHole.vecMul_mixMatrix_last`: left vector-matrix shift
  and final-coordinate actions.
* `MovingHole.mulVec_poMatrix_zero`, `MovingHole.mulVec_poMatrix_succ`,
  `MovingHole.mulVec_tdMatrix_zero`, `MovingHole.mulVec_tdMatrix_succ`,
  `MovingHole.mulVec_mixMatrix_zero`, `MovingHole.mulVec_mixMatrix_succ`: right matrix-vector
  actions.
* `MovingHole.charpoly_poMatrix`, `MovingHole.charpoly_tdMatrix`,
  `MovingHole.charpoly_mixMatrix`: characteristic polynomial identifications.
* `MovingHole.perronRoot_poMatrix`, `MovingHole.perronRoot_tdMatrix`,
  `MovingHole.perronRoot_mixMatrix`: Perron-root identifications.

## Source correspondence

- `Revision-Kong-Sun-Wang-2025.tex`:
  - Equation `\label{eq:A-B}`: `MovingHole.poMatrix`, `MovingHole.tdMatrix`,
    `MovingHole.perronRoot_poMatrix`, `MovingHole.perronRoot_tdMatrix`.
  - Equation `\label{eq:mix}` (companion matrix): `MovingHole.mixMatrix`,
    `MovingHole.perronRoot_mixMatrix`.

## Implementation notes

- For the companion matrices `poMatrix` and `tdMatrix`, coordinates are ordered in ascending shift
  order `u_k = (#Σ_{k+1}, ..., #Σ_{k+m})`, which is the order-reversal conjugate of the matrices
  in `\label{eq:A-B}`. This preserves all spectra, characteristic polynomials, Perron roots,
  primitivity, and `ℓ¹` norms, while aligning the cone ratio condition
  `(b - 1) v_i ≤ v_{i+1} ≤ b v_i` with the natural `Fin m` index order.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix BigOperators
open Polynomial

namespace MovingHole

section CompanionMatrices

private def companionMatrix {m : ℕ} (c : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if (j : ℕ) + 1 < m then if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 else c i

private lemma vecMul_companionMatrix_lt {m : ℕ} (c : Fin m → ℝ) (v : Fin m → ℝ)
    (j : Fin m) (hj : (j : ℕ) + 1 < m) :
    (v ᵥ* companionMatrix c) j = v ⟨(j : ℕ) + 1, hj⟩ := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hj⟩]
  · simp [companionMatrix, hj]
  · intro i _ hi
    have hne : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hi (Fin.ext h)
    simp [companionMatrix, hj, hne]
  · simp

private lemma vecMul_companionMatrix_last {m : ℕ} (hm : 1 ≤ m) (c : Fin m → ℝ) (v : Fin m → ℝ) :
    (v ᵥ* companionMatrix c) ⟨m - 1, by omega⟩ = ∑ i : Fin m, v i * c i := by
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnot : ¬ (m - 1 + 1 < m) := by omega
  simp [companionMatrix, hnot]

private lemma mulVec_companionMatrix_zero {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ℝ) (y : Fin m → ℝ) :
    (companionMatrix c *ᵥ y) ⟨0, by omega⟩ = c ⟨0, by omega⟩ * y ⟨m - 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
  · have hnot : ¬ (m - 1 + 1 < m) := by omega
    simp [companionMatrix, hnot]
  · intro j _ hj
    have hj_lt := j.isLt
    have hjlt : (j : ℕ) + 1 < m := by
      by_contra h
      exact hj (Fin.ext (by dsimp; omega))
    simp [companionMatrix, hjlt]
  · simp

private lemma mulVec_companionMatrix_succ {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ℝ) (y : Fin m → ℝ)
    {i : ℕ} (hi0 : 0 < i) (him : i < m) :
    (companionMatrix c *ᵥ y) ⟨i, him⟩ =
      y ⟨i - 1, by omega⟩ + c ⟨i, him⟩ * y ⟨m - 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  have hne_pair : (⟨i - 1, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨i - 1, by omega⟩ : Fin m))]
  have hmem2 : (⟨m - 1, by omega⟩ : Fin m) ∈ Finset.univ.erase ⟨i - 1, by omega⟩ :=
    Finset.mem_erase.mpr ⟨hne_pair.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem2]
  have hzero : ∑ x ∈ (Finset.univ.erase ⟨i - 1, by omega⟩).erase ⟨m - 1, by omega⟩,
      companionMatrix c ⟨i, him⟩ x * y x = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
    have hj1 : (j : ℕ) ≠ m - 1 := fun h ↦ hj.1 (Fin.ext h)
    have hj2 : (j : ℕ) ≠ i - 1 := fun h ↦ hj.2 (Fin.ext h)
    have hj_lt := j.isLt
    have hjlt : (j : ℕ) + 1 < m := by omega
    have hne : i ≠ (j : ℕ) + 1 := by omega
    simp [companionMatrix, hjlt, hne]
  rw [hzero, add_zero]
  have h1 : companionMatrix c ⟨i, him⟩ ⟨i - 1, by omega⟩ * y ⟨i - 1, by omega⟩ =
      y ⟨i - 1, by omega⟩ := by
    have heq : i - 1 + 1 = i := by omega
    rw [companionMatrix, Matrix.of_apply]
    dsimp only
    simp [heq, him]
  have h2 : companionMatrix c ⟨i, him⟩ ⟨m - 1, by omega⟩ * y ⟨m - 1, by omega⟩ =
      c ⟨i, him⟩ * y ⟨m - 1, by omega⟩ := by
    have hnot : ¬ (m - 1 + 1 < m) := by omega
    rw [companionMatrix, Matrix.of_apply]
    dsimp only
    simp [hnot]
  rw [h1, h2]

private lemma charpoly_companionMatrix {n : ℕ} (c : Fin (n + 1) → ℝ) :
    (companionMatrix c).charpoly =
      X ^ (n + 1) - ∑ i : Fin (n + 1), C (c i) * X ^ (i : ℕ) := by
  let E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X] :=
    Matrix.of fun i j ↦ if (i : ℕ) = 0 then X ^ (j : ℕ) else if i = j then 1 else 0
  have hE_tri : E.IsUpperTriangular := by
    intro i j hij
    have hjlt : (j : ℕ) < (i : ℕ) := hij
    have hi0 : i ≠ 0 := by intro h; subst h; exact Nat.not_lt_zero _ hjlt
    have hne : i ≠ j := fun h ↦ hjlt.ne' (congrArg Fin.val h)
    simp [E, hi0, hne]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hE_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi0 : i = 0 <;> simp [E, hi0]
  have hM_eq : (companionMatrix c).charpoly = (E * (companionMatrix c).charmatrix).det := by
    rw [Matrix.charpoly, Matrix.det_mul, hE_det, one_mul]
  have hN_row0_lt : ∀ k : Fin (n + 1), (k : ℕ) + 1 < n + 1 →
      (E * (companionMatrix c).charmatrix) 0 k = 0 := by
    intro k hk
    have hN0 : (E * (companionMatrix c).charmatrix) 0 k =
        ∑ i : Fin (n + 1), X ^ (i : ℕ) * (companionMatrix c).charmatrix i k := by
      simp [E, Matrix.mul_apply]
    rw [hN0]
    have hMik : ∀ i : Fin (n + 1), (companionMatrix c).charmatrix i k =
        (if i = k then X else 0) - if (i : ℕ) = (k : ℕ) + 1 then (1 : ℝ[X]) else 0 := by
      intro i
      rw [Matrix.charmatrix_apply]
      simp only [Matrix.diagonal_apply, companionMatrix, Matrix.of_apply, hk, ↓reduceIte]
      by_cases h1 : i = k <;> by_cases h2 : (i : ℕ) = (k : ℕ) + 1
      · exfalso; subst h1; omega
      · simp [h1]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hMik, mul_sub, Finset.sum_sub_distrib]
    have hs1 : ∑ i : Fin (n + 1), (X : ℝ[X]) ^ (i : ℕ) * (if i = k then X else 0) =
        X ^ ((k : ℕ) + 1) := by
      rw [Finset.sum_eq_single k]
      · simp [pow_succ]
      · intro i _ hi; simp [hi]
      · simp
    have hs2 : ∑ i : Fin (n + 1), (X : ℝ[X]) ^ (i : ℕ) *
        (if (i : ℕ) = (k : ℕ) + 1 then (1 : ℝ[X]) else 0) = X ^ ((k : ℕ) + 1) := by
      rw [Finset.sum_eq_single (⟨(k : ℕ) + 1, hk⟩ : Fin (n + 1))]
      · simp
      · intro i _ hi; simp [show (i : ℕ) ≠ (k : ℕ) + 1 from fun h ↦ hi (Fin.ext h)]
      · simp
    rw [hs1, hs2, sub_self]
  have hN_row0_last : (E * (companionMatrix c).charmatrix) 0 (Fin.last n) =
      X ^ (n + 1) - ∑ i : Fin (n + 1), C (c i) * X ^ (i : ℕ) := by
    have hN0 : (E * (companionMatrix c).charmatrix) 0 (Fin.last n) =
        ∑ i : Fin (n + 1), X ^ (i : ℕ) * (companionMatrix c).charmatrix i (Fin.last n) := by
      simp [E, Matrix.mul_apply]
    rw [hN0]
    have hMil : ∀ i : Fin (n + 1), (companionMatrix c).charmatrix i (Fin.last n) =
        (if i = Fin.last n then X else 0) - C (c i) := by
      intro i
      rw [Matrix.charmatrix_apply]
      simp [Matrix.diagonal_apply, companionMatrix, Matrix.of_apply, Fin.val_last]
    simp_rw [hMil, mul_sub, Finset.sum_sub_distrib]
    have hs1 : ∑ i : Fin (n + 1), (X : ℝ[X]) ^ (i : ℕ) * (if i = Fin.last n then X else 0) =
        X ^ (n + 1) := by
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp [pow_succ]
      · intro i _ hi; simp [hi]
      · simp
    rw [hs1]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hN_succ : ∀ i k : Fin n,
      (E * (companionMatrix c).charmatrix) (Fin.succ i) (Fin.castSucc k) =
        (companionMatrix c).charmatrix (Fin.succ i) (Fin.castSucc k) := by
    intro i k
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single (Fin.succ i)]
    · simp [E]
    · intro l _ hl; simp [E, hl.symm]
    · simp
  let S : Matrix (Fin n) (Fin n) ℝ[X] :=
    (E * (companionMatrix c).charmatrix).submatrix Fin.succ Fin.castSucc
  have hS_tri : S.IsUpperTriangular := by
    intro i k hki
    dsimp [S]
    rw [hN_succ i k, Matrix.charmatrix_apply]
    simp only [Matrix.diagonal_apply, companionMatrix, Matrix.of_apply]
    have hki_nat : (k : ℕ) < (i : ℕ) := hki
    have hne1 : Fin.succ i ≠ Fin.castSucc k := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne1, hki_nat.ne']
  have hS_diag : ∀ i : Fin n, S i i = -1 := by
    intro i
    dsimp [S]
    rw [hN_succ i i, Matrix.charmatrix_apply]
    simp only [Matrix.diagonal_apply, companionMatrix, Matrix.of_apply]
    have hne1 : Fin.succ i ≠ Fin.castSucc i := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [hne1]
  have hS_det : S.det = (-1 : ℝ[X]) ^ n := by
    rw [Matrix.det_of_isUpperTriangular hS_tri]; simp [hS_diag]
  rw [hM_eq, Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last n)]
  · rw [Fin.val_last, Fin.succAbove_last]
    change (-1 : ℝ[X]) ^ n * (E * (companionMatrix c).charmatrix) 0 (Fin.last n) * S.det = _
    rw [hN_row0_last, hS_det]
    calc (-1 : ℝ[X]) ^ n * (X ^ (n + 1) - ∑ i : Fin (n + 1), C (c i) * X ^ (i : ℕ)) *
          (-1 : ℝ[X]) ^ n
        = ((-1 : ℝ[X]) * (-1 : ℝ[X])) ^ n *
            (X ^ (n + 1) - ∑ i : Fin (n + 1), C (c i) * X ^ (i : ℕ)) := by rw [mul_pow]; ring
      _ = X ^ (n + 1) - ∑ i : Fin (n + 1), C (c i) * X ^ (i : ℕ) := by simp
  · intro j _ hj
    have hjlt : (j : ℕ) + 1 < n + 1 := by
      rcases Fin.lt_or_eq_of_le (Fin.le_last j) with h | h
      · exact Nat.succ_lt_succ (Fin.lt_def.mp h)
      · exact (hj h).elim
    rw [hN_row0_lt j hjlt, mul_zero, zero_mul]
  · simp

private lemma perronRoot_eq_of_charpoly_eq {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} {P : ℤ[X]} {θ : ℝ} (hθ1 : 1 < θ)
    (hchar : A.charpoly = P.map (Int.castRingHom ℝ)) (hθ0 : aeval θ P = 0)
    (hroots : ∀ z ∈ P.aroots ℂ, z ≠ θ → ‖z‖ < 1) : Matrix.perronRoot A = θ := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hPne : P ≠ 0 := by
    intro h0
    have hdeg := A.charpoly_natDegree_eq_dim
    rw [hchar, h0, Polynomial.map_zero, natDegree_zero] at hdeg
    simp only [Fintype.card_fin] at hdeg
    omega
  have hmapC : (A.map Complex.ofReal).charpoly = P.map (Int.castRingHom ℂ) := by
    change (A.map Complex.ofRealHom).charpoly = P.map (Int.castRingHom ℂ)
    rw [Matrix.charpoly_map A Complex.ofRealHom, hchar, Polynomial.map_map]; rfl
  have hmem_spec : (θ : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, IsRoot.def, hmapC]
    rw [aeval_def] at hθ0
    have h0 := congrArg Complex.ofRealHom hθ0
    rw [map_zero, Polynomial.hom_eval₂,
      show Complex.ofRealHom.comp (algebraMap ℤ ℝ) = Int.castRingHom ℂ from
        RingHom.ext fun k ↦ by simp, ← eval_map] at h0
    exact h0
  have hspec_eq : spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal θ := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun z hz ↦ ?_
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, IsRoot.def, hmapC] at hz
      have hz_aroots : z ∈ P.aroots ℂ := by
        refine mem_aroots.mpr ⟨hPne, ?_⟩
        rwa [aeval_def, show algebraMap ℤ ℂ = Int.castRingHom ℂ from Subsingleton.elim _ _,
          ← eval_map]
      have hznorm : ‖z‖ ≤ θ := by
        by_cases hze : z = θ
        · rw [hze, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hθ1.le)]
        · exact (hroots z hz_aroots hze).le.trans hθ1.le
      rw [← coe_nnNorm] at hznorm
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hznorm
    · refine le_trans ?_ (le_iSup₂ (θ : ℂ) hmem_spec)
      have hnn : (‖(θ : ℂ)‖₊ : ℝ) = θ := by
        rw [coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hθ1.le)]
      rw [← ENNReal.ofReal_coe_nnreal, hnn]
  rw [Matrix.perronRoot_def, hspec_eq, ENNReal.toReal_ofReal (zero_le_one.trans hθ1.le)]

/-- Companion matrix `poMatrix b m` in ascending shift order, corresponding to the
progressively overlapping polynomial `poPoly b m`. -/
def poMatrix (b m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (i j : Fin m) ↦
    if (j : ℕ) + 1 < m then if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 else (b : ℝ) - 1

theorem poMatrix_def (b m : ℕ) :
    poMatrix b m = Matrix.of (fun (i j : Fin m) ↦
      if (j : ℕ) + 1 < m then if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 else (b : ℝ) - 1) := rfl

@[simp, grind =]
theorem poMatrix_apply (b m : ℕ) (i j : Fin m) :
    poMatrix b m i j =
      if (j : ℕ) + 1 < m then if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 else (b : ℝ) - 1 := rfl

private lemma poMatrix_eq_companionMatrix (b m : ℕ) :
    poMatrix b m = companionMatrix fun _ ↦ (b : ℝ) - 1 := rfl

/-- `poMatrix b m` is entrywise nonnegative whenever `1 ≤ b`. -/
theorem poMatrix_nonneg {b m : ℕ} (hb : 1 ≤ b) (i j : Fin m) : 0 ≤ poMatrix b m i j := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  rw [poMatrix_apply]
  split_ifs <;> linarith

/-- Companion matrix `tdMatrix b m` in ascending shift order, corresponding to the totally
distinct polynomial `tdPoly b m`. -/
def tdMatrix (b m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (i j : Fin m) ↦
    if (j : ℕ) + 1 < m then if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
    else if (i : ℕ) = 0 then -1 else if (i : ℕ) + 1 = m then (b : ℝ) else 0

theorem tdMatrix_def (b m : ℕ) :
    tdMatrix b m = Matrix.of (fun (i j : Fin m) ↦
      if (j : ℕ) + 1 < m then if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
      else if (i : ℕ) = 0 then -1 else if (i : ℕ) + 1 = m then (b : ℝ) else 0) := rfl

@[simp, grind =]
theorem tdMatrix_apply (b m : ℕ) (i j : Fin m) :
    tdMatrix b m i j =
      if (j : ℕ) + 1 < m then if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
      else if (i : ℕ) = 0 then -1 else if (i : ℕ) + 1 = m then (b : ℝ) else 0 := rfl

private lemma tdMatrix_eq_companionMatrix (b m : ℕ) :
    tdMatrix b m = companionMatrix fun i ↦
      if (i : ℕ) = 0 then -1 else if (i : ℕ) + 1 = m then (b : ℝ) else 0 := rfl

/-- Companion matrix `mixMatrix b m` in ascending shift order, corresponding to the mixed-pattern
polynomial `mixPoly b m`. -/
def mixMatrix (b m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (i j : Fin m) ↦
    if (j : ℕ) + 1 < m then if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
    else if (i : ℕ) = 0 then (b : ℝ) - 1
    else if (i : ℕ) = 1 then -1
    else if (i : ℕ) + 1 = m then (b : ℝ) else 0

theorem mixMatrix_def (b m : ℕ) :
    mixMatrix b m = Matrix.of (fun (i j : Fin m) ↦
      if (j : ℕ) + 1 < m then if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
      else if (i : ℕ) = 0 then (b : ℝ) - 1
      else if (i : ℕ) = 1 then -1
      else if (i : ℕ) + 1 = m then (b : ℝ) else 0) := rfl

@[simp, grind =]
theorem mixMatrix_apply (b m : ℕ) (i j : Fin m) :
    mixMatrix b m i j =
      if (j : ℕ) + 1 < m then if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
      else if (i : ℕ) = 0 then (b : ℝ) - 1
      else if (i : ℕ) = 1 then -1
      else if (i : ℕ) + 1 = m then (b : ℝ) else 0 := rfl

private lemma mixMatrix_eq_companionMatrix (b m : ℕ) :
    mixMatrix b m = companionMatrix fun i ↦
      if (i : ℕ) = 0 then (b : ℝ) - 1
      else if (i : ℕ) = 1 then -1
      else if (i : ℕ) + 1 = m then (b : ℝ) else 0 := rfl

/-- Shift coordinate action `(v ᵥ* poMatrix b m) j = v ⟨j + 1, _⟩` for `j + 1 < m`. -/
theorem vecMul_poMatrix_lt {b m : ℕ} (v : Fin m → ℝ) (j : Fin m) (hj : (j : ℕ) + 1 < m) :
    (v ᵥ* poMatrix b m) j = v ⟨(j : ℕ) + 1, hj⟩ := by
  rw [poMatrix_eq_companionMatrix]
  exact vecMul_companionMatrix_lt _ v j hj

/-- Final coordinate action of `poMatrix b m` on `v`. -/
theorem vecMul_poMatrix_last {b m : ℕ} (hm : 1 ≤ m) (v : Fin m → ℝ) :
    (v ᵥ* poMatrix b m) ⟨m - 1, by omega⟩ = ((b : ℝ) - 1) * ∑ i : Fin m, v i := by
  rw [poMatrix_eq_companionMatrix, vecMul_companionMatrix_last hm, ← Finset.sum_mul, mul_comm]

/-- Initial coordinate of `poMatrix b m *ᵥ y` when `2 ≤ m`. -/
theorem mulVec_poMatrix_zero {b m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) :
    (poMatrix b m *ᵥ y) ⟨0, by omega⟩ = ((b : ℝ) - 1) * y ⟨m - 1, by omega⟩ := by
  rw [poMatrix_eq_companionMatrix, mulVec_companionMatrix_zero hm]

/-- Positive-index coordinate of `poMatrix b m *ᵥ y` when `2 ≤ m`. -/
theorem mulVec_poMatrix_succ {b m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) {i : ℕ}
    (hi0 : 0 < i) (him : i < m) :
    (poMatrix b m *ᵥ y) ⟨i, him⟩ =
      y ⟨i - 1, by omega⟩ + ((b : ℝ) - 1) * y ⟨m - 1, by omega⟩ := by
  rw [poMatrix_eq_companionMatrix, mulVec_companionMatrix_succ hm _ y hi0 him]

/-- Shift coordinate action `(v ᵥ* tdMatrix b m) j = v ⟨j + 1, _⟩` for `j + 1 < m`. -/
theorem vecMul_tdMatrix_lt {b m : ℕ} (v : Fin m → ℝ) (j : Fin m) (hj : (j : ℕ) + 1 < m) :
    (v ᵥ* tdMatrix b m) j = v ⟨(j : ℕ) + 1, hj⟩ := by
  rw [tdMatrix_eq_companionMatrix]
  exact vecMul_companionMatrix_lt _ v j hj

/-- Final coordinate action of `tdMatrix b m` on `v` when `2 ≤ m`. -/
theorem vecMul_tdMatrix_last {b m : ℕ} (hm : 2 ≤ m) (v : Fin m → ℝ) :
    (v ᵥ* tdMatrix b m) ⟨m - 1, by omega⟩ =
      (b : ℝ) * v ⟨m - 1, by omega⟩ - v ⟨0, by omega⟩ := by
  rw [tdMatrix_eq_companionMatrix, vecMul_companionMatrix_last (by omega)]
  have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))]
  have hmem : (⟨m - 1, by omega⟩ : Fin m) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have hz : ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨m - 1, by omega⟩,
      v i * (if (i : ℕ) = 0 then (-1 : ℝ) else if (i : ℕ) + 1 = m then b else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
    have h1 : (i : ℕ) ≠ m - 1 := fun h ↦ hi.1 (Fin.ext h)
    have h2 : (i : ℕ) ≠ 0 := fun h ↦ hi.2 (Fin.ext h)
    simp [h2, show (i : ℕ) + 1 ≠ m by omega]
  rw [hz, add_zero]
  simp [show m - 1 ≠ 0 by omega, show m - 1 + 1 = m by omega]; ring

/-- Initial coordinate of `tdMatrix b m *ᵥ y` when `2 ≤ m`. -/
theorem mulVec_tdMatrix_zero {b m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) :
    (tdMatrix b m *ᵥ y) ⟨0, by omega⟩ = -y ⟨m - 1, by omega⟩ := by
  rw [tdMatrix_eq_companionMatrix, mulVec_companionMatrix_zero hm]
  simp

/-- Positive-index coordinate of `tdMatrix b m *ᵥ y` when `2 ≤ m`. -/
theorem mulVec_tdMatrix_succ {b m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) {i : ℕ}
    (hi0 : 0 < i) (him : i < m) :
    (tdMatrix b m *ᵥ y) ⟨i, him⟩ =
      y ⟨i - 1, by omega⟩ + (if i + 1 = m then (b : ℝ) else 0) * y ⟨m - 1, by omega⟩ := by
  rw [tdMatrix_eq_companionMatrix, mulVec_companionMatrix_succ hm _ y hi0 him]
  simp [hi0.ne']

/-- Shift coordinate action `(v ᵥ* mixMatrix b m) j = v ⟨j + 1, _⟩` for `j + 1 < m`. -/
theorem vecMul_mixMatrix_lt {b m : ℕ} (v : Fin m → ℝ) (j : Fin m) (hj : (j : ℕ) + 1 < m) :
    (v ᵥ* mixMatrix b m) j = v ⟨(j : ℕ) + 1, hj⟩ := by
  rw [mixMatrix_eq_companionMatrix]
  exact vecMul_companionMatrix_lt _ v j hj

/-- Final coordinate action of `mixMatrix b m` on `v` when `3 ≤ m`. -/
theorem vecMul_mixMatrix_last {b m : ℕ} (hm : 3 ≤ m) (v : Fin m → ℝ) :
    (v ᵥ* mixMatrix b m) ⟨m - 1, by omega⟩ =
      (b : ℝ) * v ⟨m - 1, by omega⟩ + ((b : ℝ) - 1) * v ⟨0, by omega⟩ - v ⟨1, by omega⟩ := by
  rw [mixMatrix_eq_companionMatrix, vecMul_companionMatrix_last (by omega)]
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h0m : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h1m : (⟨1, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))]
  have hmem1 : (⟨1, by omega⟩ : Fin m) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem1]
  have hmem2 : (⟨m - 1, by omega⟩ : Fin m) ∈
      (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ :=
    Finset.mem_erase.mpr ⟨h1m.symm, Finset.mem_erase.mpr ⟨h0m.symm, Finset.mem_univ _⟩⟩
  rw [← Finset.add_sum_erase _ _ hmem2]
  have hz : ∑ i ∈ ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩).erase ⟨m - 1, by omega⟩,
      v i * (if (i : ℕ) = 0 then (b : ℝ) - 1
        else if (i : ℕ) = 1 then -1
        else if (i : ℕ) + 1 = m then b else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
    have hm' : (i : ℕ) ≠ m - 1 := fun h ↦ hi.1 (Fin.ext h)
    have h1' : (i : ℕ) ≠ 1 := fun h ↦ hi.2.1 (Fin.ext h)
    have h2' : (i : ℕ) ≠ 0 := fun h ↦ hi.2.2 (Fin.ext h)
    simp [h2', h1', show (i : ℕ) + 1 ≠ m by omega]
  rw [hz, add_zero]
  simp [show (1 : ℕ) ≠ 0 by omega, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega,
    show m - 1 + 1 = m by omega]
  ring

/-- Initial coordinate of `mixMatrix b m *ᵥ y` when `2 ≤ m`. -/
theorem mulVec_mixMatrix_zero {b m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) :
    (mixMatrix b m *ᵥ y) ⟨0, by omega⟩ = ((b : ℝ) - 1) * y ⟨m - 1, by omega⟩ := by
  rw [mixMatrix_eq_companionMatrix, mulVec_companionMatrix_zero hm]
  simp

/-- Positive-index coordinate of `mixMatrix b m *ᵥ y` when `2 ≤ m`. -/
theorem mulVec_mixMatrix_succ {b m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) {i : ℕ}
    (hi0 : 0 < i) (him : i < m) :
    (mixMatrix b m *ᵥ y) ⟨i, him⟩ =
      y ⟨i - 1, by omega⟩ +
        (if i = 1 then -1 else if i + 1 = m then (b : ℝ) else 0) * y ⟨m - 1, by omega⟩ := by
  rw [mixMatrix_eq_companionMatrix, mulVec_companionMatrix_succ hm _ y hi0 him]
  simp [hi0.ne']

/-- Characteristic polynomial of `poMatrix b m` for `1 ≤ m`. -/
theorem charpoly_poMatrix (b : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (poMatrix b m).charpoly = (poPoly b m).map (Int.castRingHom ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [poMatrix_eq_companionMatrix, charpoly_companionMatrix, poPoly_def]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ C ((b : ℝ) - 1) * X ^ i) n.succ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Characteristic polynomial of `tdMatrix b m` for `2 ≤ m`. -/
theorem charpoly_tdMatrix (b : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    (tdMatrix b m).charpoly = (tdPoly b m).map (Int.castRingHom ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [tdMatrix_eq_companionMatrix, charpoly_companionMatrix, tdPoly_def]
  have h0n : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨n, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (n + 1)))]
  have hmem : (⟨n, by omega⟩ : Fin (n + 1)) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨h0n.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have hz : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (n + 1))).erase ⟨n, by omega⟩,
      C (if (i : ℕ) = 0 then (-1 : ℝ) else if (i : ℕ) + 1 = n + 1 then b else 0) * X ^ (i : ℕ) =
      0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
    simp [show (i : ℕ) ≠ n from fun h ↦ hi.1 (Fin.ext h),
      show (i : ℕ) ≠ 0 from fun h ↦ hi.2 (Fin.ext h)]
  rw [hz, add_zero]
  simp [show n ≠ 0 by omega, show n.succ - 1 = n by omega]; ring

/-- Characteristic polynomial of `mixMatrix b m` for `3 ≤ m`. -/
theorem charpoly_mixMatrix (b : ℕ) {m : ℕ} (hm : 3 ≤ m) :
    (mixMatrix b m).charpoly = (mixPoly b m).map (Int.castRingHom ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [mixMatrix_eq_companionMatrix, charpoly_companionMatrix, mixPoly_def]
  have h01 : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h0n : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨n, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h1n : (⟨1, by omega⟩ : Fin (n + 1)) ≠ ⟨n, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (n + 1)))]
  have hmem1 : (⟨1, by omega⟩ : Fin (n + 1)) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem1]
  have hmem2 : (⟨n, by omega⟩ : Fin (n + 1)) ∈
      (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ :=
    Finset.mem_erase.mpr ⟨h1n.symm, Finset.mem_erase.mpr ⟨h0n.symm, Finset.mem_univ _⟩⟩
  rw [← Finset.add_sum_erase _ _ hmem2]
  have hz : ∑ i ∈
      ((Finset.univ.erase (⟨0, by omega⟩ : Fin (n + 1))).erase ⟨1, by omega⟩).erase ⟨n, by omega⟩,
      C (if (i : ℕ) = 0 then (b : ℝ) - 1 else if (i : ℕ) = 1 then -1
        else if (i : ℕ) + 1 = n + 1 then b else 0) * X ^ (i : ℕ) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
    simp [show (i : ℕ) ≠ 0 from fun h ↦ hi.2.2 (Fin.ext h),
      show (i : ℕ) ≠ 1 from fun h ↦ hi.2.1 (Fin.ext h),
      show (i : ℕ) ≠ n from fun h ↦ hi.1 (Fin.ext h)]
  rw [hz, add_zero]
  simp [show (1 : ℕ) ≠ 0 by omega, show n ≠ 0 by omega, show n ≠ 1 by omega,
    show n.succ - 1 = n by omega]
  ring

/-- Perron root identification for `poMatrix b m`. -/
theorem perronRoot_poMatrix {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    Matrix.perronRoot (poMatrix b m) = poRoot b m :=
  perronRoot_eq_of_charpoly_eq (by omega) (one_lt_poRoot hb hm) (charpoly_poMatrix b (by omega))
    (poRoot_aeval hb hm) (fun z hz hne ↦ poRoot_aroots_norm_lt_one hb hm hz hne)

/-- Perron root identification for `tdMatrix b m`. -/
theorem perronRoot_tdMatrix {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    Matrix.perronRoot (tdMatrix b m) = tdRoot b m :=
  perronRoot_eq_of_charpoly_eq (by omega) (one_lt_tdRoot hb hm) (charpoly_tdMatrix b hm)
    (tdRoot_aeval hb hm) (fun z hz hne ↦ tdRoot_aroots_norm_lt_one hb hm hz hne)

/-- Perron root identification for `mixMatrix b m`. -/
theorem perronRoot_mixMatrix {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) :
    Matrix.perronRoot (mixMatrix b m) = mixRoot b m :=
  perronRoot_eq_of_charpoly_eq (by omega) (one_lt_mixRoot hb hm) (charpoly_mixMatrix b hm)
    (mixRoot_aeval hb hm) (fun z hz hne ↦ mixRoot_aroots_norm_lt_one hb hm hz hne)

end CompanionMatrices

end MovingHole
