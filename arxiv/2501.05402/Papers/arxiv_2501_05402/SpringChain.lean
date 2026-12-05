module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglai Wang, Bryn Davies, Marc
   Martí-Sabaté, "Edge modes in modulated metamaterials based on the three-gap theorem",
   arXiv:2501.05402 (v1), https://arxiv.org/abs/2501.05402. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Spring Chains and Finite Dirichlet Stiffness Matrices

Definitions and spectral properties of the periodic spacing extensions and Dirichlet finite-chain
tridiagonal stiffness matrices `K` (`unitCellMatrix`) and `K_n` (`multiCellMatrix`) from
`arXiv:2501.05402v1`, Section 2.2.

## Main declarations

- `periodicDist`, `periodicDistZ`: `N`-periodic extension of unit-cell spacings `d : Fin N → ℝ`
  to `ℕ` and `ℤ`.
- `springMatrix`, `unitCellMatrix`, `multiCellMatrix`: finite Dirichlet tridiagonal matrices built
  on `Matrix.tridiagonalMatrix`.
- `springMatrix_isTridiagonal`, `springMatrix_isSymm`, `springMatrix_isHermitian`: symmetry and
  structural API.
- `springMatrix_mulVec_apply`, `springMatrix_dotProduct_mulVec`, `springMatrix_posDef`,
  `unitCellMatrix_posDef`, `multiCellMatrix_posDef`: row-wise matrix-vector action, discrete
  Dirichlet energy identity, and positive-definiteness (`0 < ω²` for all eigenvalues).
- `mem_spectrum_real_iff_isRoot_charpoly`, `mem_spectrum_real_iff_exists_mulVec`: spectral
  equivalences for real finite matrices.

## Source correspondence

- `main.tex`, Section 2.2 (`\label{single unit cell}`,
  `\label{multiple unit cell}`).
-/

public section

namespace Papers.arxiv_2501_05402

open scoped BigOperators Matrix

section SpringMatrices

/-- `N`-periodic extension of unit-cell distances `d : Fin N → ℝ` to `ℕ`. -/
def periodicDist {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (j : ℕ) : ℝ :=
  d ⟨j % N, Nat.mod_lt j (by omega)⟩

/-- Definitional equation for `periodicDist`. -/
theorem periodicDist_def {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (j : ℕ) :
    periodicDist hN d j = d ⟨j % N, Nat.mod_lt j (by omega)⟩ := by
  rw [periodicDist]

/-- Evaluation of `periodicDist` on `Fin N`. -/
@[simp, grind =]
theorem periodicDist_coe {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (i : Fin N) :
    periodicDist hN d i = d i := by
  simp [periodicDist_def, Nat.mod_eq_of_lt i.isLt]

/-- Periodicity of `periodicDist` under shifting by `N`. -/
@[simp, grind =]
theorem periodicDist_add {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (j : ℕ) :
    periodicDist hN d (j + N) = periodicDist hN d j := by
  simp [periodicDist_def, Nat.add_mod_right]

/-- Positivity of `periodicDist`. -/
theorem periodicDist_pos {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) (j : ℕ) :
    0 < periodicDist hN d j :=
  hd _

/-- `N`-periodic extension of unit-cell distances `d : Fin N → ℝ` to `ℤ`. -/
def periodicDistZ {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (j : ℤ) : ℝ :=
  d ⟨(j % (N : ℤ)).toNat, by
    have h0 : 0 ≤ j % (N : ℤ) := Int.emod_nonneg j (by omega)
    have hlt : j % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos j (by omega)
    omega⟩

/-- Definitional equation for `periodicDistZ`. -/
theorem periodicDistZ_def {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (j : ℤ) :
    periodicDistZ hN d j = d ⟨(j % (N : ℤ)).toNat, by
      have h0 : 0 ≤ j % (N : ℤ) := Int.emod_nonneg j (by omega)
      have hlt : j % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos j (by omega)
      omega⟩ := by
  rw [periodicDistZ]

/-- Agreement of `periodicDistZ` with `periodicDist` on natural indices. -/
@[simp, grind =]
theorem periodicDistZ_ofNat {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (j : ℕ) :
    periodicDistZ hN d (j : ℤ) = periodicDist hN d j := by
  simp only [periodicDistZ_def, periodicDist_def]
  exact congrArg d (Fin.ext (by dsimp only; rw [← Int.natCast_emod, Int.toNat_natCast]))

/-- Periodicity of `periodicDistZ` under shifting by `N`. -/
@[simp, grind =]
theorem periodicDistZ_add {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (j : ℤ) :
    periodicDistZ hN d (j + N) = periodicDistZ hN d j := by
  simp [periodicDistZ_def]

/-- Periodicity of `periodicDistZ` under shifting by `-N`. -/
@[simp, grind =]
theorem periodicDistZ_sub {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (j : ℤ) :
    periodicDistZ hN d (j - N) = periodicDistZ hN d j := by
  have := periodicDistZ_add hN d (j - N)
  simpa using this.symm

/-- Positivity of `periodicDistZ`. -/
theorem periodicDistZ_pos {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) (j : ℤ) :
    0 < periodicDistZ hN d j :=
  hd _

/-- The `m × m` Dirichlet tridiagonal stiffness matrix with periodic spring constants `1 / d_j`. -/
noncomputable def springMatrix {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.tridiagonalMatrix
    (fun j ↦ -(1 / periodicDist hN d (j + 1)))
    (fun i ↦ 1 / periodicDist hN d i + 1 / periodicDist hN d (i + 1))
    (fun i ↦ -(1 / periodicDist hN d (i + 1))) m

/-- Definitional equation for `springMatrix`. -/
theorem springMatrix_def {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (m : ℕ) :
    springMatrix hN d m =
      Matrix.tridiagonalMatrix
        (fun j ↦ -(1 / periodicDist hN d (j + 1)))
        (fun i ↦ 1 / periodicDist hN d i + 1 / periodicDist hN d (i + 1))
        (fun i ↦ -(1 / periodicDist hN d (i + 1))) m := by
  rw [springMatrix]

/-- Entrywise evaluation of `springMatrix`. -/
@[simp, grind =]
theorem springMatrix_apply {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) {m : ℕ} (i j : Fin m) :
    springMatrix hN d m i j =
      if (i : ℕ) = j then 1 / periodicDist hN d i + 1 / periodicDist hN d (i + 1)
      else if (i : ℕ) + 1 = j then -(1 / periodicDist hN d (i + 1))
      else if (i : ℕ) = (j : ℕ) + 1 then -(1 / periodicDist hN d (j + 1))
      else 0 := by
  rw [springMatrix_def, Matrix.tridiagonalMatrix_apply]

/-- Single unit cell `(N - 1) × (N - 1)` stiffness matrix `K`. -/
noncomputable def unitCellMatrix {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  springMatrix hN d (N - 1)

/-- Definitional equation for `unitCellMatrix`. -/
theorem unitCellMatrix_def {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    unitCellMatrix hN d = springMatrix hN d (N - 1) := by
  rw [unitCellMatrix]

/-- Multi-cell `(nN - 1) × (nN - 1)` stiffness matrix `K_n`. -/
noncomputable def multiCellMatrix {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (n : ℕ) :
    Matrix (Fin (n * N - 1)) (Fin (n * N - 1)) ℝ :=
  springMatrix hN d (n * N - 1)

/-- Definitional equation for `multiCellMatrix`. -/
theorem multiCellMatrix_def {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (n : ℕ) :
    multiCellMatrix hN d n = springMatrix hN d (n * N - 1) := by
  rw [multiCellMatrix]

/-- `springMatrix hN d m` is tridiagonal. -/
@[simp]
theorem springMatrix_isTridiagonal {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (m : ℕ) :
    (springMatrix hN d m).IsTridiagonal :=
  Matrix.isTridiagonal_tridiagonalMatrix _ _ _ m

/-- `springMatrix hN d m` is symmetric. -/
@[simp]
theorem springMatrix_isSymm {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (m : ℕ) :
    (springMatrix hN d m).IsSymm := by
  rw [Matrix.IsSymm, springMatrix_def, Matrix.tridiagonalMatrix_transpose]

/-- `springMatrix hN d m` is Hermitian over `ℝ`. -/
theorem springMatrix_isHermitian {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (m : ℕ) :
    (springMatrix hN d m).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (springMatrix_isSymm hN d m)

/-- Leading `k × k` principal submatrix of `springMatrix hN d m` is `springMatrix hN d k`. -/
@[simp]
theorem submatrix_castLE_springMatrix {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) {k m : ℕ}
    (h : k ≤ m) :
    (springMatrix hN d m).submatrix (Fin.castLE h) (Fin.castLE h) = springMatrix hN d k :=
  Matrix.submatrix_castLE_tridiagonalMatrix _ _ _ h

/-- Row-wise action of `springMatrix hN d m` on a vector `v : Fin m → ℝ`. -/
theorem springMatrix_mulVec_apply {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) {m : ℕ}
    (v : Fin m → ℝ) (i : Fin m) :
    (springMatrix hN d m *ᵥ v) i =
      (if hi0 : 0 < (i : ℕ) then -(1 / periodicDist hN d i) * v ⟨i.1 - 1, by omega⟩ else 0) +
      (1 / periodicDist hN d i + 1 / periodicDist hN d (i + 1)) * v i +
      (if hi1 : (i : ℕ) + 1 < m then
        -(1 / periodicDist hN d (i + 1)) * v ⟨i.1 + 1, hi1⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ k : Fin m, springMatrix hN d m i k * v k =
      (if (k : ℕ) + 1 = (i : ℕ) then -(1 / periodicDist hN d i) * v k else 0) +
      (if k = i then (1 / periodicDist hN d i + 1 / periodicDist hN d (i + 1)) * v k else 0) +
      (if (i : ℕ) + 1 = (k : ℕ) then
        -(1 / periodicDist hN d (i + 1)) * v k else 0) := by
    intro k
    rw [springMatrix_apply]
    by_cases hki : (i : ℕ) = (k : ℕ)
    · have hik : k = i := Fin.ext hki.symm
      subst hik
      simp
    · have hk_ne_i : k ≠ i := fun h ↦ hki (congrArg Fin.val h).symm
      by_cases hsup : (i : ℕ) + 1 = (k : ℕ)
      · have hnot : ¬ ((k : ℕ) + 1 = (i : ℕ)) := by omega
        simp [hki, hsup, hk_ne_i, hnot]
      · by_cases hsub : (i : ℕ) = (k : ℕ) + 1
        · have hsub' : (k : ℕ) + 1 = (i : ℕ) := hsub.symm
          rw [ite_eq_right hki, ite_eq_right hsup, ite_eq_left hsub, ite_eq_left hsub',
            ite_eq_right hk_ne_i, ite_eq_right hsup, hsub']
          ring
        · have hnot : ¬ ((k : ℕ) + 1 = (i : ℕ)) := fun h ↦ hsub h.symm
          simp [hki, hsup, hsub, hk_ne_i, hnot]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 2
  · by_cases hi0 : 0 < (i : ℕ)
    · rw [dite_eq_left hi0, Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · rw [ite_eq_left (by dsimp; omega)]
      · intro k _ hne
        rw [ite_eq_right_iff]
        intro hk
        exact absurd (Fin.ext (by dsimp; omega)) hne
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right hi0, Finset.sum_eq_zero]
      intro k _
      rw [ite_eq_right_iff]
      intro hk
      omega
  · simp
  · by_cases hi1 : (i : ℕ) + 1 < m
    · rw [dite_eq_left hi1, Finset.sum_eq_single ⟨i.1 + 1, hi1⟩]
      · simp
      · intro k _ hne
        rw [ite_eq_right_iff]
        intro hk
        exact absurd (Fin.ext hk.symm) hne
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right hi1, Finset.sum_eq_zero]
      intro k _
      rw [ite_eq_right_iff]
      intro hk
      have := k.isLt
      omega

/-- Sum-of-squares quadratic form identity for `springMatrix hN d (m + 1)`. -/
theorem springMatrix_dotProduct_mulVec {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (m : ℕ)
    (v : Fin (m + 1) → ℝ) :
    v ⬝ᵥ (springMatrix hN d (m + 1) *ᵥ v) =
      (1 / periodicDist hN d 0) * v 0 ^ 2 +
        (∑ j : Fin m, (1 / periodicDist hN d (j + 1)) * (v j.succ - v j.castSucc) ^ 2) +
        (1 / periodicDist hN d (m + 1)) * v (Fin.last m) ^ 2 := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_zero, add_zero, dotProduct, Fin.sum_univ_one]
    rw [springMatrix_mulVec_apply]
    simp [Fin.last]
    ring
  | succ m ih =>
    let v' : Fin (m + 1) → ℝ := fun i ↦ v i.castSucc
    have hsplit : v ⬝ᵥ (springMatrix hN d (m + 2) *ᵥ v) =
        v' ⬝ᵥ (springMatrix hN d (m + 1) *ᵥ v') -
          (1 / periodicDist hN d (m + 1)) * v (Fin.last m).castSucc ^ 2 +
          (1 / periodicDist hN d (m + 1)) *
            (v (Fin.last (m + 1)) - v (Fin.last m).castSucc) ^ 2 +
          (1 / periodicDist hN d (m + 2)) * v (Fin.last (m + 1)) ^ 2 := by
      rw [dotProduct, Fin.sum_univ_castSucc, dotProduct]
      have hcast : ∀ i : Fin (m + 1),
          v i.castSucc * (springMatrix hN d (m + 2) *ᵥ v) i.castSucc =
            v' i * (springMatrix hN d (m + 1) *ᵥ v') i -
            (if i = Fin.last m then
              (1 / periodicDist hN d (m + 1)) * v (Fin.last m).castSucc * v (Fin.last (m + 1))
            else 0) := by
        intro i
        rw [springMatrix_mulVec_apply, springMatrix_mulVec_apply]
        by_cases hi_last : i = Fin.last m
        · subst hi_last
          have hi1a : ((Fin.last m).castSucc : Fin (m + 2)).1 + 1 < m + 2 := by
            simp [Fin.last]
          have hi1b : ¬ ((Fin.last m : Fin (m + 1)).1 + 1 < m + 1) := by
            simp [Fin.last]
          rw [dite_eq_left hi1a, dite_eq_right hi1b]
          by_cases hi0 : 0 < m
          · have hi0a : 0 < ((Fin.last m).castSucc : Fin (m + 2)).1 := by simp [Fin.last, hi0]
            have hi0b : 0 < (Fin.last m : Fin (m + 1)).1 := by simp [Fin.last, hi0]
            rw [dite_eq_left hi0a, dite_eq_left hi0b]
            simp only [Fin.val_castSucc, Fin.last]
            change v ⟨m, by omega⟩ *
                (-(1 / periodicDist hN d m) * v ⟨m - 1, by omega⟩ +
                  (1 / periodicDist hN d m + 1 / periodicDist hN d (m + 1)) * v ⟨m, by omega⟩ +
                  -(1 / periodicDist hN d (m + 1)) * v ⟨m + 1, by omega⟩) =
              v ⟨m, by omega⟩ *
                (-(1 / periodicDist hN d m) * v ⟨m - 1, by omega⟩ +
                  (1 / periodicDist hN d m + 1 / periodicDist hN d (m + 1)) * v ⟨m, by omega⟩ +
                  0) -
                1 / periodicDist hN d (m + 1) * v ⟨m, by omega⟩ * v ⟨m + 1, by omega⟩
            ring
          · have hm0 : m = 0 := by omega
            subst hm0
            simp [v', Fin.last]
            ring
        · have hi_lt : i.1 < m := by
            have := i.isLt
            have hne : i.1 ≠ m := fun h ↦ hi_last (Fin.ext h)
            omega
          have hi1a : (i.castSucc : Fin (m + 2)).1 + 1 < m + 2 := by simp; omega
          have hi1b : i.1 + 1 < m + 1 := by omega
          rw [dite_eq_left hi1a, dite_eq_left hi1b, ite_eq_right hi_last, sub_zero]
          by_cases hi0 : 0 < i.1
          · rw [dite_eq_left (by simpa using hi0), dite_eq_left hi0]
            simp only [v', Fin.val_castSucc]
            rfl
          · rw [dite_eq_right (by simpa using hi0), dite_eq_right hi0]
            simp only [v', Fin.val_castSucc]
            rfl
      simp_rw [hcast, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hlast_mul :
          v (Fin.last (m + 1)) * (springMatrix hN d (m + 2) *ᵥ v) (Fin.last (m + 1)) =
            -(1 / periodicDist hN d (m + 1)) * v (Fin.last m).castSucc * v (Fin.last (m + 1)) +
            (1 / periodicDist hN d (m + 1) + 1 / periodicDist hN d (m + 2)) *
              v (Fin.last (m + 1)) ^ 2 := by
        rw [springMatrix_mulVec_apply]
        have hi0 : 0 < (Fin.last (m + 1) : Fin (m + 2)).1 := by simp [Fin.last]
        have hi1 : ¬ ((Fin.last (m + 1) : Fin (m + 2)).1 + 1 < m + 2) := by simp [Fin.last]
        rw [dite_eq_left hi0, dite_eq_right hi1]
        simp only [Fin.last]
        change v ⟨m + 1, by omega⟩ *
            (-(1 / periodicDist hN d (m + 1)) * v ⟨m, by omega⟩ +
              (1 / periodicDist hN d (m + 1) + 1 / periodicDist hN d (m + 1 + 1)) *
                v ⟨m + 1, by omega⟩ + 0) =
          -(1 / periodicDist hN d (m + 1)) * v ⟨m, by omega⟩ * v ⟨m + 1, by omega⟩ +
            (1 / periodicDist hN d (m + 1) + 1 / periodicDist hN d (m + 2)) *
              v ⟨m + 1, by omega⟩ ^ 2
        ring
      rw [hlast_mul]
      ring
    rw [hsplit, ih v', Fin.sum_univ_castSucc]
    have hv0 : v' 0 = v 0 := rfl
    have hvlast : v' (Fin.last m) = v (Fin.last m).castSucc := rfl
    have hlast_term :
        (1 / periodicDist hN d ((Fin.last m : Fin (m + 1)).1 + 1)) *
            (v (Fin.last m).succ - v (Fin.last m).castSucc) ^ 2 =
          (1 / periodicDist hN d (m + 1)) *
            (v (Fin.last (m + 1)) - v (Fin.last m).castSucc) ^ 2 := by
      simp [Fin.last]
    have hcast_terms : ∀ j : Fin m,
        (1 / periodicDist hN d (j.castSucc.1 + 1)) *
            (v j.castSucc.succ - v j.castSucc.castSucc) ^ 2 =
          (1 / periodicDist hN d (j.1 + 1)) * (v' j.succ - v' j.castSucc) ^ 2 := fun j ↦ rfl
    simp_rw [hcast_terms]
    rw [hv0, hvlast, hlast_term]
    ring

/-- Positive definiteness of `springMatrix hN d m` whenever `1 ≤ m` and `∀ i, 0 < d i`. -/
theorem springMatrix_posDef {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i)
    {m : ℕ} (hm : 1 ≤ m) :
    (springMatrix hN d m).PosDef := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (springMatrix_isHermitian hN d (k + 1)) fun v hv ↦ ?_
  simp only [star_trivial]
  rw [springMatrix_dotProduct_mulVec]
  have h1 : 0 ≤ (1 / periodicDist hN d 0) * v 0 ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr (periodicDist_pos hN hd 0).le) (sq_nonneg _)
  have h2 : 0 ≤ ∑ j : Fin k, (1 / periodicDist hN d (j + 1)) * (v j.succ - v j.castSucc) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (one_div_nonneg.mpr (periodicDist_pos hN hd (j.1 + 1)).le) (sq_nonneg _)
  have h3 : 0 ≤ (1 / periodicDist hN d (k + 1)) * v (Fin.last k) ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr (periodicDist_pos hN hd (k + 1)).le) (sq_nonneg _)
  by_cases hv0 : v 0 ≠ 0
  · have h1p : 0 < (1 / periodicDist hN d 0) * v 0 ^ 2 :=
      mul_pos (one_div_pos.mpr (periodicDist_pos hN hd 0)) (sq_pos_of_ne_zero hv0)
    linarith
  · push Not at hv0
    have hex : ∃ j : Fin k, v j.succ ≠ v j.castSucc := by
      by_contra hcon
      push Not at hcon
      have hconst : ∀ i : Fin (k + 1), v i = 0 := by
        intro i
        induction i using Fin.induction with
        | zero => exact hv0
        | succ j ih => rw [hcon j, ih]
      exact hv (funext hconst)
    obtain ⟨j₀, hj₀⟩ := hex
    have hterm_pos : 0 < (1 / periodicDist hN d (j₀.1 + 1)) *
        (v j₀.succ - v j₀.castSucc) ^ 2 :=
      mul_pos (one_div_pos.mpr (periodicDist_pos hN hd (j₀.1 + 1)))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀))
    have hle := Finset.single_le_sum
      (f := fun j : Fin k ↦ (1 / periodicDist hN d (j + 1)) * (v j.succ - v j.castSucc) ^ 2)
      (fun j _ ↦
        mul_nonneg (one_div_nonneg.mpr (periodicDist_pos hN hd (j.1 + 1)).le) (sq_nonneg _))
      (Finset.mem_univ j₀)
    have h2p : 0 < ∑ j : Fin k, (1 / periodicDist hN d (j + 1)) *
        (v j.succ - v j.castSucc) ^ 2 :=
      lt_of_lt_of_le hterm_pos hle
    linarith

/-- Positive definiteness of `unitCellMatrix` when `∀ i, 0 < d i`. -/
theorem unitCellMatrix_posDef {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) :
    (unitCellMatrix hN d).PosDef :=
  springMatrix_posDef hN hd (by omega)

/-- Positive definiteness of `multiCellMatrix` when `1 ≤ n` and `∀ i, 0 < d i`. -/
theorem multiCellMatrix_posDef {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i)
    {n : ℕ} (hn : 1 ≤ n) :
    (multiCellMatrix hN d n).PosDef := by
  have h2 : 2 ≤ n * N := by nlinarith
  exact springMatrix_posDef hN hd (by omega)

/-- Spectrum of a real matrix `A` coincides with the roots of `A.charpoly`. -/
theorem mem_spectrum_real_iff_isRoot_charpoly {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ A ↔ A.charpoly.IsRoot μ := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  have halg : algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) μ = Matrix.scalar (Fin m) μ := by
    ext i j
    simp [Algebra.algebraMap_eq_smul_one, Matrix.scalar_apply, Matrix.one_apply,
      Matrix.diagonal_apply]
  rw [halg]

/-- Spectrum of a real matrix `A` coincides with existence of a nonzero `μ`-eigenvector. -/
theorem mem_spectrum_real_iff_exists_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ A ↔ ∃ v : Fin m → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [mem_spectrum_real_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  have hsm : ∀ w : Fin m → ℝ, Matrix.scalar (Fin m) μ *ᵥ w = μ • w := fun w ↦ by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
  constructor <;> rintro ⟨v, hv, hmul⟩ <;> refine ⟨v, hv, ?_⟩
  · ext i
    have hi := congrFun hmul i
    simp only [Matrix.sub_mulVec, hsm, Pi.sub_apply, Pi.zero_apply,
      Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  · ext i
    have hi := congrFun hmul i
    simp only [Matrix.sub_mulVec, hsm, Pi.sub_apply, Pi.zero_apply,
      Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith

/-- Every eigenvalue of `springMatrix hN d m` (`1 ≤ m`) is strictly positive. -/
theorem pos_of_mem_spectrum_springMatrix {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {m : ℕ} (hm : 1 ≤ m) {ωSq : ℝ}
    (hω : ωSq ∈ spectrum ℝ (springMatrix hN d m)) :
    0 < ωSq := by
  obtain ⟨v, hv, hmul⟩ := (mem_spectrum_real_iff_exists_mulVec _ _).mp hω
  have hpos := (springMatrix_posDef hN hd hm).dotProduct_mulVec_pos hv
  simp only [star_trivial] at hpos
  rw [hmul, dotProduct_smul, smul_eq_mul] at hpos
  have hvv : 0 < v ⬝ᵥ v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact lt_of_lt_of_le (mul_self_pos.mpr hi)
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i))
  exact pos_of_mul_pos_left hpos hvv.le

end SpringMatrices

end Papers.arxiv_2501_05402
