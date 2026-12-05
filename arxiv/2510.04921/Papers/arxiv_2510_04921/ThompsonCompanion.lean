module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Cleve, Zhiqian Ding, Luke
   Schaeffer, "Improved Clifford operations in constant commutative depth", arXiv:2510.04921,
   https://arxiv.org/abs/2510.04921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04921.ThompsonKrylov
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Commutator Decomposition of Degree-`≥ 3` Companion Matrices over `𝔽₂`

This module proves that every monic polynomial `p : (ZMod 2)[X]` of degree `d ≥ 3` with
`p.coeff 0 = 1` has companion matrix `companionMat d p` expressible as a commutator
`P * Q * P⁻¹ * Q⁻¹` in `GL (Fin d) (ZMod 2)`, via the `2^{d-1}`-element upper-Hessenberg
commutator family `M(t, u) = U₀(t, u) * L₀` whose characteristic polynomials are pairwise distinct.

## Main results

* `Papers.arxiv_2510_04921.matIsCommutator_companion_of_three_le`: every invertible companion
  matrix over `ZMod 2` of dimension `d ≥ 3` is a commutator in `GL (Fin d) (ZMod 2)`.
-/

public section

namespace Papers.arxiv_2510_04921

open Matrix Polynomial Finset

/-! ### The `2 + (k + 1)` commutator family `M(k, t, u) = U₀(k, t, u) * L₀(k)` -/

/-- The `2 × 2` companion matrix `C(X² + X + 1) = !![0, 1; 1, 1]`. -/
private def cbMat : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]

private def cbGL : GL (Fin 2) (ZMod 2) :=
  ⟨cbMat, !![1, 1; 1, 0], by decide, by decide⟩

private def topRightW (k : ℕ) (t : ZMod 2) (u : Fin (k + 1) → ZMod 2) :
    Matrix (Fin 2) (Fin (k + 1)) (ZMod 2) :=
  fun i j => if i = 0 then u j else if j.val = 0 then t else 0

/-- Block upper-triangular matrix `U₀(k, t, u)` on `Fin (2 + (k + 1))`. -/
private def matU0 (k : ℕ) (t : ZMod 2) (u : Fin (k + 1) → ZMod 2) :
    Matrix (Fin (2 + (k + 1))) (Fin (2 + (k + 1))) (ZMod 2) :=
  fromBlocksFin' cbMat (topRightW k t u) 0 (jordanOne (k + 1))

/-- Block diagonal reference matrix `D₀(k) = C_b ⊕ J_{k+1}(1)` on `Fin (2 + (k + 1))`. -/
private def matD0 (k : ℕ) : Matrix (Fin (2 + (k + 1))) (Fin (2 + (k + 1))) (ZMod 2) :=
  fromBlocksFin' cbMat 0 0 (jordanOne (k + 1))

private noncomputable def matD0GL (k : ℕ) : GL (Fin (2 + (k + 1))) (ZMod 2) :=
  blockDiagGL' cbGL (jordanOneGL (k + 1))

private theorem matD0GL_val (k : ℕ) : (matD0GL k).val = matD0 k := by
  simp only [matD0GL, blockDiagGL'_val, jordanOneGL_val, matD0]; rfl

/-- Lower block matrix `L₀(k) := U₀(k, 1, 0)ᵀ` on `Fin (2 + (k + 1))`. -/
private def matL0 (k : ℕ) : Matrix (Fin (2 + (k + 1))) (Fin (2 + (k + 1))) (ZMod 2) :=
  (matU0 k 1 0)ᵀ

/-- Product `M(k, t, u) = U₀(k, t, u) * L₀(k)` on `Fin (2 + (k + 1))`. -/
private def matM (k : ℕ) (t : ZMod 2) (u : Fin (k + 1) → ZMod 2) :
    Matrix (Fin (2 + (k + 1))) (Fin (2 + (k + 1))) (ZMod 2) :=
  matU0 k t u * matL0 k

/-- Column-by-column solver for `cbMat * X + X * jordanOne (k + 1) = W`. -/
private def solveSylvCol {k : ℕ} (W : Matrix (Fin 2) (Fin (k + 1)) (ZMod 2)) :
    ℕ → (Fin 2 → ZMod 2)
  | 0 => cbMat *ᵥ (fun i => W i ⟨0, Nat.succ_pos k⟩)
  | r + 1 =>
    if h : r + 1 < k + 1 then
      cbMat *ᵥ ((fun i => W i ⟨r + 1, h⟩) + solveSylvCol W r)
    else 0

private def solveSylv {k : ℕ} (W : Matrix (Fin 2) (Fin (k + 1)) (ZMod 2)) :
    Matrix (Fin 2) (Fin (k + 1)) (ZMod 2) :=
  fun i j => solveSylvCol W j.val i

private theorem solveSylv_eq {k : ℕ} (W : Matrix (Fin 2) (Fin (k + 1)) (ZMod 2)) :
    cbMat * solveSylv W + solveSylv W * jordanOne (k + 1) = W := by
  have hcb : (cbMat + 1) * cbMat = 1 := by decide
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply]
  have hJcol : (∑ r : Fin (k + 1), solveSylv W i r * jordanOne (k + 1) r j) =
      solveSylv W i j +
        if hj : 0 < j.val then solveSylv W i ⟨j.val - 1, by omega⟩ else 0 := by
    by_cases hj : 0 < j.val
    · rw [dite_eq_left hj]
      let p : Fin (k + 1) := ⟨j.val - 1, by omega⟩
      have hpne : p ≠ j := by intro h; have := congrArg Fin.val h; simp only [p] at this; omega
      have hpair : ∑ r : Fin (k + 1), solveSylv W i r * jordanOne (k + 1) r j =
          ∑ r ∈ ({j, p} : Finset (Fin (k + 1))), solveSylv W i r * jordanOne (k + 1) r j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
        have hrj : r ≠ j := fun h => hr (by simp [h])
        have hrp : r ≠ p := fun h => hr (by simp [h])
        have hns : ¬(j.val = r.val + 1) := by
          intro h; apply hrp; apply Fin.ext; dsimp [p]; omega
        simp [jordanOne_apply, hrj, hns]
      rw [hpair, Finset.sum_pair hpne.symm]
      have h1 : jordanOne (k + 1) j j = 1 := by simp [jordanOne_apply]
      have h2 : jordanOne (k + 1) p j = 1 := by simp [jordanOne_apply, p]; omega
      rw [h1, h2, mul_one, mul_one]
    · rw [dite_eq_right hj, add_zero]
      rw [Finset.sum_eq_single j]
      · simp [jordanOne_apply]
      · intro r _ hr
        have hns : ¬(j.val = r.val + 1) := by omega
        simp [jordanOne_apply, hr, hns]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hJcol]
  have hlhs : (∑ x : Fin 2, cbMat i x * solveSylv W x j) + solveSylv W i j =
      ((cbMat + 1) *ᵥ (fun x => solveSylv W x j)) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
      Matrix.one_apply]
    simp [Finset.sum_ite_eq]
  rw [← add_assoc, hlhs]
  by_cases hj0 : j.val = 0
  · have hjeq : j = ⟨0, Nat.succ_pos k⟩ := Fin.ext hj0
    subst hjeq
    have hnot : ¬(0 < (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)).val) := Nat.lt_irrefl 0
    rw [dite_eq_right hnot, add_zero]
    have hcol : (fun x => solveSylv W x ⟨0, Nat.succ_pos k⟩) =
        cbMat *ᵥ (fun x => W x ⟨0, Nat.succ_pos k⟩) := rfl
    rw [hcol, Matrix.mulVec_mulVec, hcb, Matrix.one_mulVec]
  · have hpos : 0 < j.val := Nat.pos_of_ne_zero hj0
    rw [dite_eq_left hpos]
    let r := j.val - 1
    have hjv : j.val = r + 1 := by dsimp [r]; omega
    have hjr : r + 1 < k + 1 := by omega
    have hcol : (fun x => solveSylv W x j) =
        cbMat *ᵥ ((fun x => W x ⟨r + 1, hjr⟩) + solveSylvCol W r) := by
      ext x
      simp only [solveSylv, hjv, solveSylvCol, dite_eq_left hjr]
    rw [hcol, Matrix.mulVec_mulVec, hcb, Matrix.one_mulVec, Pi.add_apply]
    have hprev : solveSylv W i ⟨j.val - 1, by omega⟩ = solveSylvCol W r i := rfl
    have hj_eq : (⟨r + 1, hjr⟩ : Fin (k + 1)) = j := Fin.ext hjv.symm
    rw [hprev, hj_eq, add_assoc, zmod2_add_self, add_zero]

/-- `matU0 k t u` is conjugate to `matD0 k` by an upper block-unitriangular involution. -/
private theorem matU0_conj_matD0 (k : ℕ) (t : ZMod 2) (u : Fin (k + 1) → ZMod 2) :
    ∃ P : GL (Fin (2 + (k + 1))) (ZMod 2),
      P.val * matU0 k t u * (P⁻¹ : GL _ _).val = matD0 k := by
  let X := solveSylv (topRightW k t u)
  have hsq : fromBlocksFin' (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) X 0 1 *
      fromBlocksFin' 1 X 0 1 = 1 := by
    rw [fromBlocksFin'_mul]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have hXX : X + X = 0 := by ext i j; exact zmod2_add_self _
    rw [hXX]
    exact fromBlocksFin'_one 2 (k + 1)
  let P : GL (Fin (2 + (k + 1))) (ZMod 2) :=
    ⟨fromBlocksFin' 1 X 0 1, fromBlocksFin' 1 X 0 1, hsq, hsq⟩
  refine ⟨P, ?_⟩
  have hPinv : (P⁻¹ : GL _ _).val = fromBlocksFin' 1 X 0 1 := rfl
  rw [hPinv]
  change fromBlocksFin' 1 X 0 1 * matU0 k t u * fromBlocksFin' 1 X 0 1 = matD0 k
  simp only [matU0, matD0, fromBlocksFin'_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add]
  congr 1
  have hEq := solveSylv_eq (topRightW k t u)
  ext i j
  have h1 := congrFun (congrFun hEq i) j
  simp only [Matrix.add_apply] at h1 ⊢
  calc (cbMat * X) i j + (topRightW k t u i j + (X * jordanOne (k + 1)) i j)
      = ((cbMat * X) i j + (X * jordanOne (k + 1)) i j) + topRightW k t u i j := by ring
    _ = topRightW k t u i j + topRightW k t u i j := by rw [h1]
    _ = 0 := zmod2_add_self _

/-- `matD0 k` is conjugate to its own transpose. -/
private theorem matD0_transpose_conj (k : ℕ) :
    ∃ R : GL (Fin (2 + (k + 1))) (ZMod 2),
      R.val * (matD0 k)ᵀ * (R⁻¹ : GL _ _).val = matD0 k := by
  let R : GL (Fin (2 + (k + 1))) (ZMod 2) := blockDiagGL' 1 (revGL (k + 1))
  refine ⟨R, ?_⟩
  have hRinv : (R⁻¹ : GL _ _).val = R.val := by
    rw [blockDiagGL'_inv, inv_one, revGL_inv]
  rw [hRinv]
  have htr : (matD0 k)ᵀ = fromBlocksFin' cbMat 0 0 (jordanOne (k + 1))ᵀ := by
    have hcbT : ∀ a b : Fin 2, cbMat b a = cbMat a b := by
      intro a b; fin_cases a <;> fin_cases b <;> simp [cbMat]
    ext i j
    rw [Matrix.transpose_apply, matD0, fromBlocksFin'_apply, fromBlocksFin'_apply]
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
      simp [hcbT]
  rw [htr]
  simp only [R, blockDiagGL'_val, Units.val_one, revGL_val, matD0, fromBlocksFin'_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  rw [jordanOne_transpose_eq_rev_conj, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    revMatrix_mul_self, Matrix.one_mul, Matrix.mul_assoc, revMatrix_mul_self, Matrix.mul_one]

/-- `matD0GL k` is conjugate to its own inverse. -/
private theorem matD0GL_inv_conj (k : ℕ) :
    ∃ P : GL (Fin (2 + (k + 1))) (ZMod 2), P * (matD0GL k)⁻¹ * P⁻¹ = matD0GL k := by
  have hcb_inv : ∃ P₁ : GL (Fin 2) (ZMod 2), P₁ * cbGL⁻¹ * P₁⁻¹ = cbGL := by
    refine ⟨⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩, ?_⟩
    apply Units.ext; decide
  rcases hcb_inv with ⟨P₁, hP₁⟩
  rcases jordanOne_inv_conj k with ⟨P₂, hP₂⟩
  refine ⟨blockDiagGL' P₁ P₂, ?_⟩
  simp only [matD0GL, blockDiagGL'_inv, blockDiagGL'_mul, hP₁, hP₂]

/-- Every `matM k t u = matU0 k t u * matL0 k` is a commutator in `GL` with `det = 1`. -/
private theorem matM_commutator_and_det (k : ℕ) (t : ZMod 2) (u : Fin (k + 1) → ZMod 2) :
    MatIsCommutator (matM k t u) ∧ (matM k t u).det = 1 := by
  rcases matU0_conj_matD0 k t u with ⟨PU, hPU⟩
  rcases matU0_conj_matD0 k 1 0 with ⟨PL, hPL⟩
  rcases matD0_transpose_conj k with ⟨RT, hRT⟩
  rcases matD0GL_inv_conj k with ⟨PI, hPI⟩
  rw [← matD0GL_val] at hPU
  let Ugl : GL (Fin (2 + (k + 1))) (ZMod 2) := PU⁻¹ * matD0GL k * PU
  have hUval : Ugl.val = matU0 k t u := gl_conj_cancel PU hPU
  let PLT : GL (Fin (2 + (k + 1))) (ZMod 2) :=
    ⟨PL.valᵀ, PL.invᵀ,
      by rw [← Matrix.transpose_mul, PL.inv_val, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, PL.val_inv, Matrix.transpose_one]⟩
  have hPL_conj : (PLT⁻¹ : GL _ _).val * matL0 k * PLT.val = (matD0 k)ᵀ := by
    have hT := congrArg Matrix.transpose hPL
    simp only [Matrix.transpose_mul, Matrix.mul_assoc] at hT
    change PL.invᵀ * (matU0 k 1 0)ᵀ * PL.valᵀ = (matD0 k)ᵀ
    rw [← hT, Matrix.mul_assoc]; rfl
  let Q_L : GL (Fin (2 + (k + 1))) (ZMod 2) := RT * PLT⁻¹
  have hQL_conj : Q_L.val * matL0 k * (Q_L⁻¹ : GL _ _).val = (matD0GL k).val := by
    rw [matD0GL_val]
    simp only [Q_L, _root_.mul_inv_rev, inv_inv, Units.val_mul]
    calc RT.val * (PLT⁻¹ : GL _ _).val * matL0 k * (PLT.val * (RT⁻¹ : GL _ _).val)
        = RT.val * ((PLT⁻¹ : GL _ _).val * matL0 k * PLT.val) * (RT⁻¹ : GL _ _).val := by
          simp only [Matrix.mul_assoc]
      _ = matD0 k := by rw [hPL_conj, hRT]
  let Lgl : GL (Fin (2 + (k + 1))) (ZMod 2) := Q_L⁻¹ * matD0GL k * Q_L
  have hLval : Lgl.val = matL0 k := gl_conj_cancel Q_L hQL_conj
  have hconj_inv : (PU⁻¹ * PI * Q_L) * Lgl⁻¹ * (PU⁻¹ * PI * Q_L)⁻¹ = Ugl := by
    have hLinv : Lgl⁻¹ = Q_L⁻¹ * (matD0GL k)⁻¹ * Q_L := by
      simp only [Lgl, _root_.mul_inv_rev, inv_inv, mul_assoc]
    rw [hLinv]
    calc (PU⁻¹ * PI * Q_L) * (Q_L⁻¹ * (matD0GL k)⁻¹ * Q_L) * (PU⁻¹ * PI * Q_L)⁻¹
        = PU⁻¹ * (PI * (matD0GL k)⁻¹ * PI⁻¹) * PU := by group
      _ = Ugl := by rw [hPI]
  have hcomm : IsCommutator (Ugl * Lgl) := isCommutator_of_mul_conj_inv Ugl Lgl _ hconj_inv
  have hdet : (Ugl * Lgl).val.det = 1 := by
    have hu : IsUnit (Ugl * Lgl).val.det := (Matrix.isUnit_iff_isUnit_det _).mp (Ugl * Lgl).isUnit
    rcases zmod2_eq_zero_or_one (Ugl * Lgl).val.det with h0 | h1
    · rw [h0] at hu; exact absurd hu not_isUnit_zero
    · exact h1
  rw [Units.val_mul, hUval, hLval] at hdet
  rw [isCommutator_iff_mat, Units.val_mul, hUval, hLval] at hcomm
  exact ⟨hcomm, hdet⟩

/-! ### Explicit entries of `matU0`, `matL0`, and `matM = matU0 * matL0` -/

private theorem matU0_apply_val (k : ℕ) (t : ZMod 2) (u : Fin (k + 1) → ZMod 2)
    (i j : Fin (2 + (k + 1))) :
    matU0 k t u i j =
      if i.val = 0 then
        if j.val = 1 then 1 else if hj : 2 ≤ j.val then u ⟨j.val - 2, by omega⟩ else 0
      else if i.val = 1 then
        if j.val = 0 ∨ j.val = 1 then 1 else if j.val = 2 then t else 0
      else
        if j.val = i.val ∨ j.val = i.val + 1 then 1 else 0 := by
  rw [matU0, fromBlocksFin'_apply]
  cases hi : finSumFinEquiv.symm i with
  | inl a =>
    have hia : i.val = a.val := by
      have := congrArg Fin.val (Equiv.symm_apply_eq finSumFinEquiv |>.mp hi)
      simpa using this
    cases hj : finSumFinEquiv.symm j with
    | inl b =>
      have hjb : j.val = b.val := by
        have := congrArg Fin.val (Equiv.symm_apply_eq finSumFinEquiv |>.mp hj)
        simpa using this
      simp only [Matrix.fromBlocks_apply₁₁, cbMat, hia, hjb]
      fin_cases a <;> fin_cases b <;> simp
    | inr b =>
      have hjb : j.val = 2 + b.val := by
        have := congrArg Fin.val (Equiv.symm_apply_eq finSumFinEquiv |>.mp hj)
        simpa using this
      simp only [Matrix.fromBlocks_apply₁₂, topRightW, hia, hjb]
      fin_cases a
      · have hne1 : 2 + b.val ≠ 1 := by omega
        have hge2 : 2 ≤ 2 + b.val := by omega
        simp [hne1, hge2]
      · have hne01 : ¬(2 + b.val = 0 ∨ 2 + b.val = 1) := by omega
        have hiff : 2 + b.val = 2 ↔ b.val = 0 := by omega
        have h1ne0 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
        have hn10 : (1 : ℕ) ≠ 0 := by decide
        rw [ite_eq_right h1ne0, ite_eq_right hn10, ite_eq_left rfl, ite_eq_right hne01]
        simp only [hiff]
  | inr a =>
    have hia : i.val = 2 + a.val := by
      have := congrArg Fin.val (Equiv.symm_apply_eq finSumFinEquiv |>.mp hi)
      simpa using this
    have hi0 : i.val ≠ 0 := by omega
    have hi1 : i.val ≠ 1 := by omega
    cases hj : finSumFinEquiv.symm j with
    | inl b =>
      have hjb : j.val = b.val := by
        have := congrArg Fin.val (Equiv.symm_apply_eq finSumFinEquiv |>.mp hj)
        simpa using this
      have hne : ¬(j.val = i.val ∨ j.val = i.val + 1) := by omega
      simp [hi0, hi1, hne]
    | inr b =>
      have hjb : j.val = 2 + b.val := by
        have := congrArg Fin.val (Equiv.symm_apply_eq finSumFinEquiv |>.mp hj)
        simpa using this
      simp only [Matrix.fromBlocks_apply₂₂, jordanOne_apply, hi0, hi1, ↓reduceIte]
      have hiff : (a = b ∨ b.val = a.val + 1) ↔ (j.val = i.val ∨ j.val = i.val + 1) := by
        constructor
        · rintro (rfl | h) <;> omega
        · rintro (h | h)
          · exact Or.inl (Fin.ext (by omega))
          · exact Or.inr (by omega)
      simp only [hiff]

private theorem matL0_apply_val (k : ℕ) (i j : Fin (2 + (k + 1))) :
    matL0 k i j =
      if j.val = 0 then if i.val = 1 then 1 else 0
      else if j.val = 1 then if i.val = 0 ∨ i.val = 1 ∨ i.val = 2 then 1 else 0
      else if i.val = j.val ∨ i.val = j.val + 1 then 1 else 0 := by
  rw [matL0, Matrix.transpose_apply, matU0_apply_val]
  by_cases hj0 : j.val = 0
  · rw [ite_eq_left hj0, ite_eq_left hj0]
    by_cases hi1 : i.val = 1
    · rw [ite_eq_left hi1, ite_eq_left hi1]
    · rw [ite_eq_right hi1, ite_eq_right hi1]
      by_cases hi2 : 2 ≤ i.val
      · rw [dite_eq_left hi2]; rfl
      · rw [dite_eq_right hi2]
  · rw [ite_eq_right hj0, ite_eq_right hj0]
    by_cases hj1 : j.val = 1
    · rw [ite_eq_left hj1, ite_eq_left hj1]
      by_cases hi01 : i.val = 0 ∨ i.val = 1
      · have h012 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        rw [ite_eq_left hi01, ite_eq_left h012]
      · rw [ite_eq_right hi01]
        by_cases hi2 : i.val = 2
        · have h012 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := Or.inr (Or.inr hi2)
          rw [ite_eq_left hi2, ite_eq_left h012]
        · have hnot : ¬(i.val = 0 ∨ i.val = 1 ∨ i.val = 2) := by omega
          rw [ite_eq_right hi2, ite_eq_right hnot]
    · rw [ite_eq_right hj1, ite_eq_right hj1]

/-- Entry evaluation of `matM k t u = matU0 k t u * matL0 k` on rows `≥ 2`. -/
private theorem matM_row_ge_two (k : ℕ) (t : ZMod 2) (u : Fin (k + 1) → ZMod 2)
    (i j : Fin (2 + (k + 1))) (hi : 2 ≤ i.val) :
    matM k t u i j =
      if i.val < k + 2 then
        if j.val + 1 = i.val ∨ j.val = i.val + 1 then 1 else 0
      else
        if j.val + 1 = i.val ∨ j.val = i.val then 1 else 0 := by
  rw [matM, Matrix.mul_apply]
  have hi0 : i.val ≠ 0 := by omega
  have hi1 : i.val ≠ 1 := by omega
  by_cases hilt : i.val < k + 2
  · rw [ite_eq_left hilt]
    let p : Fin (2 + (k + 1)) := ⟨i.val + 1, by omega⟩
    have hip : i ≠ p := by intro h; have := congrArg Fin.val h; simp only [p] at this; omega
    have hsum : ∑ r : Fin (2 + (k + 1)), matU0 k t u i r * matL0 k r j =
        matL0 k i j + matL0 k p j := by
      have hsub : ∑ r : Fin (2 + (k + 1)), matU0 k t u i r * matL0 k r j =
          ∑ r ∈ ({i, p} : Finset _), matU0 k t u i r * matL0 k r j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
        have hri : r ≠ i := fun h => hr (by simp [h])
        have hrp : r ≠ p := fun h => hr (by simp [h])
        have hne : ¬(r.val = i.val ∨ r.val = i.val + 1) := by
          rintro (h | h)
          · exact hri (Fin.ext h)
          · exact hrp (Fin.ext (by dsimp [p]; omega))
        rw [matU0_apply_val, ite_eq_right hi0, ite_eq_right hi1, ite_eq_right hne, zero_mul]
      rw [hsub, Finset.sum_pair hip]
      have hUi : matU0 k t u i i = 1 := by
        rw [matU0_apply_val, ite_eq_right hi0, ite_eq_right hi1, ite_eq_left (Or.inl rfl)]
      have hUp : matU0 k t u i p = 1 := by
        rw [matU0_apply_val, ite_eq_right hi0, ite_eq_right hi1, ite_eq_left (Or.inr rfl)]
      rw [hUi, hUp, one_mul, one_mul]
    rw [hsum, matL0_apply_val, matL0_apply_val]
    have hpv : p.val = i.val + 1 := rfl
    by_cases hj0 : j.val = 0
    · have hp1 : p.val ≠ 1 := by omega
      have h3 : ¬(j.val + 1 = i.val ∨ j.val = i.val + 1) := by omega
      rw [ite_eq_left hj0, ite_eq_left hj0, ite_eq_right hi1, ite_eq_right hp1,
        ite_eq_right h3, add_zero]
    · rw [ite_eq_right hj0, ite_eq_right hj0]
      by_cases hj1 : j.val = 1
      · rw [ite_eq_left hj1, ite_eq_left hj1]
        by_cases hi2 : i.val = 2
        · have hc1 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := Or.inr (Or.inr hi2)
          have hc2 : ¬(p.val = 0 ∨ p.val = 1 ∨ p.val = 2) := by omega
          have h3 : j.val + 1 = i.val ∨ j.val = i.val + 1 := Or.inl (by omega)
          rw [ite_eq_left hc1, ite_eq_right hc2, ite_eq_left h3, add_zero]
        · have hc1 : ¬(i.val = 0 ∨ i.val = 1 ∨ i.val = 2) := by omega
          have hc2 : ¬(p.val = 0 ∨ p.val = 1 ∨ p.val = 2) := by omega
          have h3 : ¬(j.val + 1 = i.val ∨ j.val = i.val + 1) := by omega
          rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right h3, add_zero]
      · rw [ite_eq_right hj1, ite_eq_right hj1, hpv]
        by_cases hjm1 : j.val + 1 = i.val
        · have hc1 : i.val = j.val ∨ i.val = j.val + 1 := Or.inr hjm1.symm
          have hc2 : ¬(i.val + 1 = j.val ∨ i.val + 1 = j.val + 1) := by omega
          rw [ite_eq_left hc1, ite_eq_right hc2, ite_eq_left (Or.inl hjm1), add_zero]
        · by_cases hjeq : j.val = i.val
          · have hc1 : i.val = j.val ∨ i.val = j.val + 1 := Or.inl hjeq.symm
            have hc2 : i.val + 1 = j.val ∨ i.val + 1 = j.val + 1 := Or.inr (by omega)
            have h3 : ¬(j.val + 1 = i.val ∨ j.val = i.val + 1) := by omega
            rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_right h3, zmod2_add_self]
          · by_cases hjp1 : j.val = i.val + 1
            · have hc1 : ¬(i.val = j.val ∨ i.val = j.val + 1) := by omega
              have hc2 : i.val + 1 = j.val ∨ i.val + 1 = j.val + 1 := Or.inl hjp1.symm
              rw [ite_eq_right hc1, ite_eq_left hc2, ite_eq_left (Or.inr hjp1), zero_add]
            · have hc1 : ¬(i.val = j.val ∨ i.val = j.val + 1) := by omega
              have hc2 : ¬(i.val + 1 = j.val ∨ i.val + 1 = j.val + 1) := by omega
              have h3 : ¬(j.val + 1 = i.val ∨ j.val = i.val + 1) := by omega
              rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right h3, add_zero]
  · rw [ite_eq_right hilt]
    have hieq : i.val = k + 2 := by omega
    rw [Finset.sum_eq_single i]
    · have hUi : matU0 k t u i i = 1 := by
        rw [matU0_apply_val, ite_eq_right hi0, ite_eq_right hi1, ite_eq_left (Or.inl rfl)]
      rw [hUi, one_mul, matL0_apply_val]
      by_cases hj0 : j.val = 0
      · have h3 : ¬(j.val + 1 = i.val ∨ j.val = i.val) := by omega
        rw [ite_eq_left hj0, ite_eq_right hi1, ite_eq_right h3]
      · rw [ite_eq_right hj0]
        by_cases hj1 : j.val = 1
        · rw [ite_eq_left hj1]
          by_cases hk0 : k = 0
          · have hc1 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := Or.inr (Or.inr (by omega))
            have h3 : j.val + 1 = i.val ∨ j.val = i.val := Or.inl (by omega)
            rw [ite_eq_left hc1, ite_eq_left h3]
          · have hc1 : ¬(i.val = 0 ∨ i.val = 1 ∨ i.val = 2) := by omega
            have h3 : ¬(j.val + 1 = i.val ∨ j.val = i.val) := by omega
            rw [ite_eq_right hc1, ite_eq_right h3]
        · rw [ite_eq_right hj1]
          have hiff : (i.val = j.val ∨ i.val = j.val + 1) ↔
              (j.val + 1 = i.val ∨ j.val = i.val) := by omega
          simp only [hiff]
    · intro r _ hr
      have hne : ¬(r.val = i.val ∨ r.val = i.val + 1) := by
        rintro (h | h)
        · exact hr (Fin.ext h)
        · omega
      rw [matU0_apply_val, ite_eq_right hi0, ite_eq_right hi1, ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem matM_row_one (k : ℕ) (t : ZMod 2) (u : Fin (k + 1) → ZMod 2)
    (j : Fin (2 + (k + 1))) :
    matM k t u ⟨1, by omega⟩ j =
      if j.val = 0 then 1
      else if j.val = 1 then t
      else if j.val = 2 then t
      else 0 := by
  rw [matM, Matrix.mul_apply]
  let r0 : Fin (2 + (k + 1)) := ⟨0, by omega⟩
  let r1 : Fin (2 + (k + 1)) := ⟨1, by omega⟩
  let r2 : Fin (2 + (k + 1)) := ⟨2, by omega⟩
  have hsub : ∑ r : Fin (2 + (k + 1)), matU0 k t u r1 r * matL0 k r j =
      ∑ r ∈ ({r0, r1, r2} : Finset _), matU0 k t u r1 r * matL0 k r j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
    have h0 : r.val ≠ 0 := fun h => hr (by simp [show r = r0 from Fin.ext h])
    have h1 : r.val ≠ 1 := fun h => hr (by simp [show r = r1 from Fin.ext h])
    have h2 : r.val ≠ 2 := fun h => hr (by simp [show r = r2 from Fin.ext h])
    rw [matU0_apply_val]
    have hr10 : r1.val ≠ 0 := by dsimp [r1]; omega
    have hr11 : r1.val = 1 := rfl
    have h01 : ¬(r.val = 0 ∨ r.val = 1) := by omega
    rw [ite_eq_right hr10, ite_eq_left hr11, ite_eq_right h01, ite_eq_right h2, zero_mul]
  rw [hsub]
  have h01 : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r0, r1] at this
  have h02 : r0 ≠ r2 := by intro h; have := congrArg Fin.val h; simp [r0, r2] at this
  have h12 : r1 ≠ r2 := by intro h; have := congrArg Fin.val h; simp [r1, r2] at this
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
  have hu0 : matU0 k t u r1 r0 = 1 := by rw [matU0_apply_val]; simp [r0, r1]
  have hu1 : matU0 k t u r1 r1 = 1 := by rw [matU0_apply_val]; simp [r1]
  have hu2 : matU0 k t u r1 r2 = t := by rw [matU0_apply_val]; simp [r1, r2]
  rw [hu0, hu1, hu2, one_mul, one_mul, matL0_apply_val, matL0_apply_val, matL0_apply_val]
  by_cases hj0 : j.val = 0
  · simp [hj0, r0, r1, r2]
  · by_cases hj1 : j.val = 1
    · simp only [hj1, ↓reduceIte, r0, r1, r2, true_or, or_true]
      calc (1 : ZMod 2) + (1 + t * 1) = (1 + 1) + t := by ring
        _ = t := by rw [zmod2_add_self, zero_add]
    · by_cases hj2 : j.val = 2
      · simp [hj2, r0, r1, r2]
      · have hgt : 3 ≤ j.val := by omega
        have ha : ¬(r0.val = j.val ∨ r0.val = j.val + 1) := by dsimp [r0]; omega
        have hb : ¬(r1.val = j.val ∨ r1.val = j.val + 1) := by dsimp [r1]; omega
        have hc : ¬(r2.val = j.val ∨ r2.val = j.val + 1) := by dsimp [r2]; omega
        simp only [hj0, hj1, hj2, ↓reduceIte, ha, hb, hc, mul_zero, add_zero]

private theorem matM_row_zero (k : ℕ) (t : ZMod 2) (u : Fin (k + 1) → ZMod 2)
    (j : Fin (2 + (k + 1))) :
    matM k t u ⟨0, by omega⟩ j =
      if j.val = 0 then 1
      else if j.val = 1 then 1 + u ⟨0, Nat.succ_pos k⟩
      else if hj : j.val < k + 2 then
        u ⟨j.val - 2, by omega⟩ + u ⟨j.val - 1, by omega⟩
      else
        u ⟨k, Nat.lt_succ_self k⟩ := by
  rw [matM, Matrix.mul_apply]
  by_cases hj0 : j.val = 0
  · rw [ite_eq_left hj0]
    rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (2 + (k + 1)))]
    · rw [matU0_apply_val, matL0_apply_val]; simp [hj0]
    · intro r _ hr
      rw [matL0_apply_val, ite_eq_left hj0]
      have hr1 : r.val ≠ 1 := fun h => hr (Fin.ext h)
      rw [ite_eq_right hr1, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hj0]
    by_cases hj1 : j.val = 1
    · rw [ite_eq_left hj1]
      let r1 : Fin (2 + (k + 1)) := ⟨1, by omega⟩
      let r2 : Fin (2 + (k + 1)) := ⟨2, by omega⟩
      have h12 : r1 ≠ r2 := by intro h; have := congrArg Fin.val h; simp [r1, r2] at this
      have hsub : ∑ r : Fin (2 + (k + 1)), matU0 k t u ⟨0, by omega⟩ r * matL0 k r j =
          ∑ r ∈ ({r1, r2} : Finset _), matU0 k t u ⟨0, by omega⟩ r * matL0 k r j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
        by_cases hr0 : r.val = 0
        · rw [matU0_apply_val]; simp [hr0]
        · have hr1 : r.val ≠ 1 := fun h => hr (by simp [show r = r1 from Fin.ext h])
          have hr2 : r.val ≠ 2 := fun h => hr (by simp [show r = r2 from Fin.ext h])
          have hnot : ¬(r.val = 0 ∨ r.val = 1 ∨ r.val = 2) := by omega
          rw [matL0_apply_val, ite_eq_right hj0, ite_eq_left hj1, ite_eq_right hnot, mul_zero]
      rw [hsub, Finset.sum_pair h12]
      rw [matU0_apply_val, matU0_apply_val, matL0_apply_val, matL0_apply_val]
      simp [hj1, r1, r2]
    · rw [ite_eq_right hj1]
      by_cases hjlt : j.val < k + 2
      · rw [dite_eq_left hjlt]
        let p : Fin (2 + (k + 1)) := ⟨j.val + 1, by omega⟩
        have hjp : j ≠ p := by intro h; have := congrArg Fin.val h; simp [p] at this
        have hsub : ∑ r : Fin (2 + (k + 1)), matU0 k t u ⟨0, by omega⟩ r * matL0 k r j =
            ∑ r ∈ ({j, p} : Finset _), matU0 k t u ⟨0, by omega⟩ r * matL0 k r j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
          have hrj : r.val ≠ j.val := fun h => hr (by simp [show r = j from Fin.ext h])
          have hrp : r.val ≠ j.val + 1 := fun h => hr (by simp [show r = p from Fin.ext h])
          have hnot : ¬(r.val = j.val ∨ r.val = j.val + 1) := by omega
          rw [matL0_apply_val, ite_eq_right hj0, ite_eq_right hj1, ite_eq_right hnot, mul_zero]
        rw [hsub, Finset.sum_pair hjp]
        rw [matU0_apply_val, matU0_apply_val, matL0_apply_val, matL0_apply_val]
        have hjge2 : 2 ≤ j.val := by omega
        have hpge2 : 2 ≤ p.val := by dsimp [p]; omega
        simp [hj0, hj1, hjge2, hpge2, p]
      · rw [dite_eq_right hjlt]
        have hjeq : j.val = k + 2 := by omega
        rw [Finset.sum_eq_single j]
        · rw [matU0_apply_val, matL0_apply_val]
          have hjge2 : 2 ≤ j.val := by omega
          have hjeq' : (⟨j.val - 2, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
            Fin.ext (by change j.val - 2 = k; omega)
          simp [hj0, hj1, hjge2, hjeq']
        · intro r _ hr
          have hrj : r.val ≠ j.val := fun h => hr (Fin.ext h)
          have hrp : r.val ≠ j.val + 1 := by omega
          have hnot : ¬(r.val = j.val ∨ r.val = j.val + 1) := by omega
          rw [matL0_apply_val, ite_eq_right hj0, ite_eq_right hj1, ite_eq_right hnot, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- `matM k t u` is upper Hessenberg with all `1`s on the subdiagonal. -/
private theorem matM_upperHessenberg (k : ℕ) (t : ZMod 2) (u : Fin (k + 1) → ZMod 2) :
    (∀ i j : Fin (2 + (k + 1)), i.val = j.val + 1 → matM k t u i j = 1) ∧
    (∀ i j : Fin (2 + (k + 1)), j.val + 1 < i.val → matM k t u i j = 0) := by
  constructor
  · intro i j hij
    by_cases hi1 : i.val = 1
    · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
      rw [hi_eq, matM_row_one]; simp [show j.val = 0 by omega]
    · have hi2 : 2 ≤ i.val := by omega
      rw [matM_row_ge_two k t u i j hi2]
      by_cases hilt : i.val < k + 2
      · rw [ite_eq_left hilt, ite_eq_left (Or.inl hij.symm)]
      · rw [ite_eq_right hilt, ite_eq_left (Or.inl hij.symm)]
  · intro i j hij
    have hi2 : 2 ≤ i.val := by omega
    rw [matM_row_ge_two k t u i j hi2]
    have h1 : ¬(j.val + 1 = i.val ∨ j.val = i.val + 1) := by omega
    have h2 : ¬(j.val + 1 = i.val ∨ j.val = i.val) := by omega
    by_cases hilt : i.val < k + 2
    · rw [ite_eq_left hilt, ite_eq_right h1]
    · rw [ite_eq_right hilt, ite_eq_right h2]

/-- Trace of `matM k t u` equals `t`, so `t` is determined by `(matM k t u).charpoly`. -/
private theorem trace_matM (k : ℕ) (t : ZMod 2) (u : Fin (k + 1) → ZMod 2) :
    Matrix.trace (matM k t u) = t := by
  change ∑ i : Fin (2 + (k + 1)), matM k t u i i = t
  let i0 : Fin (2 + (k + 1)) := ⟨0, by omega⟩
  let i1 : Fin (2 + (k + 1)) := ⟨1, by omega⟩
  let ilast : Fin (2 + (k + 1)) := ⟨k + 2, by omega⟩
  have hsub : ∑ i : Fin (2 + (k + 1)), matM k t u i i =
      ∑ i ∈ ({i0, i1, ilast} : Finset _), matM k t u i i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have h0 : i.val ≠ 0 := fun h => hi (by simp [show i = i0 from Fin.ext h])
    have h1 : i.val ≠ 1 := fun h => hi (by simp [show i = i1 from Fin.ext h])
    have hl : i.val ≠ k + 2 := fun h => hi (by simp [show i = ilast from Fin.ext h])
    rw [matM_row_ge_two k t u i i (by omega), ite_eq_left (by omega)]
    exact ite_eq_right (by omega)
  rw [hsub]
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have h0l : i0 ≠ ilast := by intro h; have := congrArg Fin.val h; simp [i0, ilast] at this
  have h1l : i1 ≠ ilast := by intro h; have := congrArg Fin.val h; simp [i1, ilast] at this
  rw [Finset.sum_insert (by simp [h01, h0l]), Finset.sum_pair h1l]
  have hd0 : matM k t u i0 i0 = 1 := by rw [matM_row_zero]; simp [i0]
  have hd1 : matM k t u i1 i1 = t := by rw [matM_row_one]; simp [i1]
  have hdl : matM k t u ilast ilast = 1 := by
    rw [matM_row_ge_two k t u ilast ilast (by dsimp [ilast]; omega)]
    simp [ilast]
  rw [hd0, hd1, hdl]
  calc (1 : ZMod 2) + (t + 1) = (1 + 1) + t := by ring
    _ = t := by rw [zmod2_add_self, zero_add]

/-! ### Tridiagonal minor degrees and injectivity of `(t, u) ↦ charpoly (matM k t u)` -/

/-- `(m × m)` tridiagonal polynomial matrix over `(ZMod 2)[X]`: diagonal `X` (except bottom-right
entry `X + 1`), superdiagonal and subdiagonal `1`. -/
private noncomputable def tridiagPoly (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2)[X] :=
  fun i j =>
    if i = j then
      if i.val + 1 = m then X + 1 else X
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
    else 0

private theorem det_tridiagPoly_zero : (tridiagPoly 0).det = 1 := by
  simp [Matrix.det_isEmpty]

private theorem det_tridiagPoly_one : (tridiagPoly 1).det = X + 1 := by
  rw [Matrix.det_fin_one]
  simp [tridiagPoly]

private theorem det_tridiagPoly_succ_succ (m : ℕ) :
    (tridiagPoly (m + 2)).det = X * (tridiagPoly (m + 1)).det + (tridiagPoly m).det := by
  rw [Matrix.det_succ_column_zero]
  have hrest : ∀ i : Fin (m + 2), i ≠ 0 → i ≠ 1 → tridiagPoly (m + 2) i 0 = 0 := by
    intro i hi0 hi1
    have h0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
    have h1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
    have hns : ¬(i.val + 1 = (0 : Fin (m + 2)).val ∨ (0 : Fin (m + 2)).val + 1 = i.val) := by
      simp; omega
    simp only [tridiagPoly, ite_eq_right hi0, ite_eq_right hns]
  have hsum : ∑ i : Fin (m + 2), (-1 : (ZMod 2)[X]) ^ (i : ℕ) * tridiagPoly (m + 2) i 0 *
      ((tridiagPoly (m + 2)).submatrix i.succAbove Fin.succ).det =
      ∑ i ∈ ({0, 1} : Finset (Fin (m + 2))),
        (-1 : (ZMod 2)[X]) ^ (i : ℕ) * tridiagPoly (m + 2) i 0 *
          ((tridiagPoly (m + 2)).submatrix i.succAbove Fin.succ).det := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hi0 : i ≠ 0 := fun h => hi (by simp [h])
    have hi1 : i ≠ 1 := fun h => hi (by simp [h])
    rw [hrest i hi0 hi1, mul_zero, zero_mul]
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  rw [hsum, Finset.sum_pair h01]
  simp only [poly_zmod2_neg_one_pow, one_mul]
  have h00 : tridiagPoly (m + 2) 0 0 = X := by simp [tridiagPoly]
  have h10 : tridiagPoly (m + 2) 1 0 = 1 := by simp [tridiagPoly]
  rw [h00, h10, one_mul]
  congr 1
  · congr 1
    apply congrArg Matrix.det
    ext a b
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, tridiagPoly, Fin.succ_inj,
      Fin.val_succ]
    have h1 : (a.val + 1 + 1 = m + 2) ↔ (a.val + 1 = m + 1) := by omega
    have h2 : (a.val + 1 + 1 = b.val + 1 ∨ b.val + 1 + 1 = a.val + 1) ↔
        (a.val + 1 = b.val ∨ b.val + 1 = a.val) := by omega
    simp only [h1, h2]
  · let S := (tridiagPoly (m + 2)).submatrix (1 : Fin (m + 2)).succAbove Fin.succ
    rw [Matrix.det_succ_row_zero S]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [poly_zmod2_neg_one_pow, one_mul]
      have hS00 : S 0 0 = 1 := by
        simp [S, Matrix.submatrix_apply, Fin.succAbove, tridiagPoly]
      rw [hS00, one_mul]
      apply congrArg Matrix.det
      ext a b
      simp only [S, Matrix.submatrix_apply, Fin.succAbove_zero, tridiagPoly]
      have ha : (1 : Fin (m + 2)).succAbove a.succ = a.succ.succ := by
        apply Fin.ext; simp [Fin.succAbove]
      rw [ha]
      simp only [Fin.succ_inj, Fin.val_succ]
      have h1 : (a.val + 1 + 1 + 1 = m + 2) ↔ (a.val + 1 = m) := by omega
      have h2 : (a.val + 1 + 1 + 1 = b.val + 1 + 1 ∨ b.val + 1 + 1 + 1 = a.val + 1 + 1) ↔
          (a.val + 1 = b.val ∨ b.val + 1 = a.val) := by omega
      simp only [h1, h2]
    · intro j _ hj
      have hS0j : S 0 j = 0 := by
        simp only [S, Matrix.submatrix_apply, tridiagPoly]
        have h0 : (1 : Fin (m + 2)).succAbove 0 = 0 := by apply Fin.ext; simp [Fin.succAbove]
        rw [h0]
        have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
        have hne : (0 : Fin (m + 2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        have hns : ¬((0 : Fin (m + 2)).val + 1 = j.succ.val ∨
            j.succ.val + 1 = (0 : Fin (m + 2)).val) := by
          simp; omega
        rw [ite_eq_right hne, ite_eq_right hns]
      rw [hS0j, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `det (tridiagPoly m)` is monic of exact degree `m`. -/
private theorem det_tridiagPoly_monic_deg (m : ℕ) :
    (tridiagPoly m).det.Monic ∧ (tridiagPoly m).det.natDegree = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => rw [det_tridiagPoly_zero]; exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
    | 1 =>
      rw [det_tridiagPoly_one]
      exact ⟨Polynomial.monic_X_add_C 1, Polynomial.natDegree_X_add_C 1⟩
    | m + 2 =>
      rw [det_tridiagPoly_succ_succ]
      rcases ih (m + 1) (by omega) with ⟨hm1, hd1⟩
      rcases ih m (by omega) with ⟨hm0, hd0⟩
      have hXm : (X * (tridiagPoly (m + 1)).det).Monic := Polynomial.monic_X.mul hm1
      have hXd : (X * (tridiagPoly (m + 1)).det).natDegree = m + 2 := by
        rw [Polynomial.monic_X.natDegree_mul hm1, Polynomial.natDegree_X, hd1]
        omega
      have hlt : (tridiagPoly m).det.natDegree < (X * (tridiagPoly (m + 1)).det).natDegree := by
        omega
      constructor
      · exact hXm.add_of_left (Polynomial.degree_lt_degree hlt)
      · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hXd]

/-- The map `(t, u) ↦ (matM k t u).charpoly` is injective on `ZMod 2 × (Fin (k + 1) → ZMod 2)`. -/
private theorem charpoly_matM_injective (k : ℕ) :
    Function.Injective (fun p : ZMod 2 × (Fin (k + 1) → ZMod 2) => (matM k p.1 p.2).charpoly) := by
  rintro ⟨t₁, u₁⟩ ⟨t₂, u₂⟩ hcp
  dsimp only at hcp
  have ht : t₁ = t₂ := by
    have htr1 := Matrix.trace_eq_neg_charpoly_coeff (matM k t₁ u₁)
    have htr2 := Matrix.trace_eq_neg_charpoly_coeff (matM k t₂ u₂)
    rw [trace_matM, zmod2_neg] at htr1 htr2
    rw [htr1, htr2, hcp]
  subst ht
  congr 1
  let A₁ : Matrix (Fin (2 + (k + 1))) (Fin (2 + (k + 1))) (ZMod 2)[X] :=
    Matrix.charmatrix (matM k t₁ u₁)
  let A₂ : Matrix (Fin (2 + (k + 1))) (Fin (2 + (k + 1))) (ZMod 2)[X] :=
    Matrix.charmatrix (matM k t₁ u₂)
  let w : Fin (k + 1) → ZMod 2 := fun r => u₁ r + u₂ r
  let v : Fin (2 + k) → ZMod 2 := fun j =>
    if j.val = 0 then w ⟨0, Nat.succ_pos k⟩
    else if hj : j.val < k + 1 then w ⟨j.val - 1, by omega⟩ + w ⟨j.val, hj⟩
    else w ⟨k, Nat.lt_succ_self k⟩
  have hrows : ∀ i : Fin (2 + (k + 1)), i ≠ 0 → A₁ i = A₂ i := by
    intro i hi
    funext j
    have hi_ne0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    by_cases hi1 : i.val = 1
    · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
      rw [hi_eq]
      simp only [A₁, A₂, Matrix.charmatrix_apply, matM_row_one]
    · simp only [A₁, A₂, Matrix.charmatrix_apply, matM_row_ge_two k t₁ _ i j (by omega)]
  let dRow : Fin (2 + (k + 1)) → (ZMod 2)[X] := A₁ 0 + A₂ 0
  have hB_det : (A₁.updateRow 0 dRow).det = 0 := by
    have hA₂_eq : A₂ = A₁.updateRow 0 (A₂ 0) := by
      ext i j
      by_cases hi : i = 0
      · subst hi; simp
      · simp [Matrix.updateRow_ne hi, congrFun (hrows i hi) j]
    have h1 : (A₁.updateRow 0 dRow).det = A₁.det + A₂.det := by
      dsimp only [dRow]
      rw [Matrix.det_updateRow_add]
      congr 1
      · simp
      · rw [← hA₂_eq]
    rw [h1]
    change (matM k t₁ u₁).charpoly + (matM k t₁ u₂).charpoly = 0
    rw [hcp, poly_zmod2_add_self]
  have hdRow_zero : dRow 0 = 0 := by
    simp only [dRow, Pi.add_apply, A₁, A₂, Matrix.charmatrix_apply_eq]
    have h00 : matM k t₁ u₁ 0 0 = matM k t₁ u₂ 0 0 := by
      change matM k t₁ u₁ ⟨0, by omega⟩ 0 = matM k t₁ u₂ ⟨0, by omega⟩ 0
      rw [matM_row_zero, matM_row_zero]; simp
    rw [h00, poly_zmod2_add_self]
  have hdRow_succ : ∀ j : Fin (2 + k), dRow j.succ = C (v j) := by
    intro j
    have hne : (0 : Fin (2 + (k + 1))) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp only [dRow, Pi.add_apply, A₁, A₂, Matrix.charmatrix_apply_ne _ _ _ hne,
      poly_zmod2_neg, ← map_add]
    congr 1
    change matM k t₁ u₁ ⟨0, by omega⟩ j.succ + matM k t₁ u₂ ⟨0, by omega⟩ j.succ = v j
    rw [matM_row_zero, matM_row_zero]
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, v, w]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte]
      calc (1 + u₁ ⟨0, Nat.succ_pos k⟩) + (1 + u₂ ⟨0, Nat.succ_pos k⟩)
          = (1 + 1) + (u₁ ⟨0, Nat.succ_pos k⟩ + u₂ ⟨0, Nat.succ_pos k⟩) := by ring
        _ = u₁ ⟨0, Nat.succ_pos k⟩ + u₂ ⟨0, Nat.succ_pos k⟩ := by rw [zmod2_add_self, zero_add]
    · have hj1 : j.val + 1 ≠ 1 := by omega
      simp only [hj0, hj1, ↓reduceIte]
      by_cases hjlt : j.val < k + 1
      · have hjlt' : j.val + 1 < k + 2 := by omega
        rw [dite_eq_left hjlt', dite_eq_left hjlt', dite_eq_left hjlt]
        have h1 : (⟨j.val + 1 - 2, by omega⟩ : Fin (k + 1)) = ⟨j.val - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h2 : (⟨j.val + 1 - 1, by omega⟩ : Fin (k + 1)) = ⟨j.val, hjlt⟩ := rfl
        rw [h1, h2]; ring
      · have hjlt' : ¬(j.val + 1 < k + 2) := by omega
        rw [dite_eq_right hjlt', dite_eq_right hjlt', dite_eq_right hjlt]
  have h1val : ((1 : Fin (2 + (k + 1))) : ℕ) = 1 :=
    show 1 % (2 + (k + 1)) = 1 from Nat.mod_eq_of_lt (by omega)
  have h1eq : (1 : Fin (2 + (k + 1))) = ⟨1, by omega⟩ := Fin.ext h1val
  let B : Matrix (Fin (2 + (k + 1))) (Fin (2 + (k + 1))) (ZMod 2)[X] := A₁.updateRow 0 dRow
  let N : Matrix (Fin (2 + k)) (Fin (2 + k)) (ZMod 2)[X] :=
    B.submatrix (1 : Fin (2 + (k + 1))).succAbove Fin.succ
  have hN_det : N.det = 0 := by
    have hcol0 : B.det = N.det := by
      refine Eq.trans (Matrix.det_succ_column_zero B) ?_
      refine Eq.trans (Finset.sum_eq_single (1 : Fin (2 + (k + 1))) ?_ ?_) ?_
      · intro i _ hi1
        by_cases hi0 : i = 0
        · subst hi0; simp [B, hdRow_zero]
        · have hi2 : 2 ≤ i.val := by
            have h0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            have h1 : i.val ≠ 1 := fun h => hi1 (Fin.ext (h.trans h1val.symm))
            omega
          have hBi0 : B i 0 = 0 := by
            dsimp only [B]
            rw [Matrix.updateRow_ne hi0]
            simp only [A₁, Matrix.charmatrix_apply_ne _ _ _ hi0, poly_zmod2_neg]
            rw [matM_row_ge_two k t₁ u₁ i 0 hi2]
            have ha : ¬((0 : Fin (2 + (k + 1))).val + 1 = i.val ∨
                (0 : Fin (2 + (k + 1))).val = i.val + 1) := by simp; omega
            have hb : ¬((0 : Fin (2 + (k + 1))).val + 1 = i.val ∨
                (0 : Fin (2 + (k + 1))).val = i.val) := by simp; omega
            by_cases hilt : i.val < k + 2
            · rw [ite_eq_left hilt, ite_eq_right ha, map_zero]
            · rw [ite_eq_right hilt, ite_eq_right hb, map_zero]
          rw [hBi0, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [poly_zmod2_neg_one_pow, one_mul]
        have hB10 : B 1 0 = 1 := by
          have h10 : (1 : Fin (2 + (k + 1))) ≠ 0 := by
            intro h; have := congrArg Fin.val h; rw [h1val] at this; simp at this
          dsimp only [B]
          rw [Matrix.updateRow_ne h10]
          simp only [A₁, Matrix.charmatrix_apply_ne _ _ _ h10, poly_zmod2_neg]
          rw [h1eq, matM_row_one]; simp
        rw [hB10, one_mul]
    rw [← hcol0]
    exact hB_det
  have hN_row0 : ∀ j : Fin (2 + k), N ⟨0, by omega⟩ j = C (v j) := by
    intro j
    simp only [N, Matrix.submatrix_apply]
    have h0 : (1 : Fin (2 + (k + 1))).succAbove ⟨0, Nat.add_pos_left (by decide) k⟩ = 0 := by
      apply Fin.ext
      have hlt : (⟨0, Nat.add_pos_left (by decide) k⟩ : Fin (2 + k)).castSucc <
          (1 : Fin (2 + (k + 1))) := by
        rw [Fin.lt_def, h1val]; simp
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
    rw [h0]
    dsimp only [B]
    rw [Matrix.updateRow_self, hdRow_succ]
  -- Reindex `N` to `Fin (k + 2)` via `finCongr (Nat.add_comm 2 k)`.
  let σk : Fin (2 + k) ≃ Fin (k + 2) := finCongr (Nat.add_comm 2 k)
  let N' : Matrix (Fin (k + 2)) (Fin (k + 2)) (ZMod 2)[X] := Matrix.reindex σk σk N
  let v' : Fin (k + 2) → ZMod 2 := fun j => v (σk.symm j)
  have hN'_det : N'.det = 0 := by
    rw [Matrix.det_reindex_self]; exact hN_det
  have hN'_row0 : ∀ j : Fin (k + 2), N' 0 j = C (v' j) := by
    intro j
    simp only [N', Matrix.reindex_apply, Matrix.submatrix_apply, v']
    have h0 : σk.symm 0 = ⟨0, by omega⟩ := Fin.ext rfl
    rw [h0, hN_row0]
  have hN'_succ : ∀ (a : Fin (k + 1)) (c : Fin (k + 2)),
      N' a.succ c =
        if c.val = a.val then 1
        else if c.val = a.val + 1 then
          if a.val = k then X + 1 else X
        else if c.val = a.val + 2 then 1
        else 0 := by
    intro a c
    simp only [N', Matrix.reindex_apply, Matrix.submatrix_apply, N]
    let iRow : Fin (2 + (k + 1)) := ⟨a.val + 2, by omega⟩
    let jCol : Fin (2 + (k + 1)) := ⟨c.val + 1, by omega⟩
    have ha : (1 : Fin (2 + (k + 1))).succAbove (σk.symm a.succ) = iRow := by
      apply Fin.ext
      have hge : (1 : Fin (2 + (k + 1))) ≤ (σk.symm a.succ).castSucc := by
        rw [Fin.le_iff_val_le_val, h1val]; simp [σk]
      rw [Fin.succAbove_of_le_castSucc _ _ hge]
      simp [σk, iRow]
    have hc : (σk.symm c).succ = jCol := by
      apply Fin.ext; simp [σk, jCol]
    rw [ha, hc]
    have hne0 : iRow ≠ 0 := by intro h; have := congrArg Fin.val h; simp [iRow] at this
    dsimp only [B]
    rw [Matrix.updateRow_ne hne0]
    by_cases hca : c.val = a.val + 1
    · have heq : iRow = jCol := Fin.ext (by simp [iRow, jCol]; omega)
      dsimp only [A₁]
      rw [heq, Matrix.charmatrix_apply_eq, ← heq]
      rw [matM_row_ge_two k t₁ u₁ iRow iRow (by simp [iRow])]
      have hne1 : c.val ≠ a.val := by omega
      rw [ite_eq_right hne1, ite_eq_left hca]
      by_cases hak : a.val = k
      · rw [ite_eq_left hak, ite_eq_right (by simp [iRow]; omega)]
        have htr : iRow.val + 1 = iRow.val ∨ iRow.val = iRow.val := Or.inr rfl
        rw [ite_eq_left htr, map_one, poly_zmod2_sub]
      · rw [ite_eq_right hak, ite_eq_left (by simp [iRow]; omega)]
        have hfa : ¬(iRow.val + 1 = iRow.val ∨ iRow.val = iRow.val + 1) := by omega
        rw [ite_eq_right hfa, map_zero, sub_zero]
    · have hne : iRow ≠ jCol := by
        intro h; apply hca; have := congrArg Fin.val h; simp [iRow, jCol] at this; omega
      dsimp only [A₁]
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, poly_zmod2_neg]
      rw [matM_row_ge_two k t₁ u₁ iRow jCol (by simp [iRow])]
      by_cases hca0 : c.val = a.val
      · rw [ite_eq_left hca0]
        have h1 : jCol.val + 1 = iRow.val := by simp [iRow, jCol]; omega
        by_cases hilt : iRow.val < k + 2
        · rw [ite_eq_left hilt, ite_eq_left (Or.inl h1), map_one]
        · rw [ite_eq_right hilt, ite_eq_left (Or.inl h1), map_one]
      · rw [ite_eq_right hca0, ite_eq_right hca]
        by_cases hca2 : c.val = a.val + 2
        · rw [ite_eq_left hca2]
          have hlt : iRow.val < k + 2 := by simp [iRow]; omega
          have h2 : jCol.val = iRow.val + 1 := by simp [iRow, jCol]; omega
          rw [ite_eq_left hlt, ite_eq_left (Or.inr h2), map_one]
        · rw [ite_eq_right hca2]
          have h1 : ¬(jCol.val + 1 = iRow.val ∨ jCol.val = iRow.val + 1) := by
            simp [iRow, jCol]; omega
          have h2 : ¬(jCol.val + 1 = iRow.val ∨ jCol.val = iRow.val) := by
            simp [iRow, jCol]; omega
          by_cases hilt : iRow.val < k + 2
          · rw [ite_eq_left hilt, ite_eq_right h1, map_zero]
          · rw [ite_eq_right hilt, ite_eq_right h2, map_zero]
  have hminor : ∀ j : Fin (k + 2),
      (N'.submatrix Fin.succ j.succAbove).det = (tridiagPoly (k + 1 - j.val)).det := by
    intro j
    let m1 : ℕ := j.val
    let m2 : ℕ := k + 1 - j.val
    have hm : m1 + m2 = k + 1 := by dsimp [m1, m2]; omega
    let e : Fin m1 ⊕ Fin m2 ≃ Fin (k + 1) := finSumFinEquiv.trans (finCongr hm)
    rw [← Matrix.det_reindex_self e.symm]
    let M := Matrix.reindex e.symm e.symm (N'.submatrix Fin.succ j.succAbove)
    have hM_blocks : M = Matrix.fromBlocks
        (M.submatrix Sum.inl Sum.inl)
        (M.submatrix Sum.inl Sum.inr)
        0
        (tridiagPoly m2) := by
      ext x y
      cases x with
      | inl a => cases y with | inl b => rfl | inr b => rfl
      | inr a =>
        cases y with
        | inl b =>
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, M, Matrix.reindex_apply,
            Equiv.symm_symm, Matrix.submatrix_apply, hN'_succ]
          have hea : (e (Sum.inr a)).val = j.val + a.val := by simp [e, m1]
          have heb : (j.succAbove (e (Sum.inl b))).val = b.val := by
            have hlt : (e (Sum.inl b)).castSucc < j := by
              change (e (Sum.inl b)).val < j.val; simp [e, m1]
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp [e]
          rw [hea, heb]
          have h1 : b.val ≠ j.val + a.val := by omega
          have h2 : b.val ≠ j.val + a.val + 1 := by omega
          have h3 : b.val ≠ j.val + a.val + 2 := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        | inr b =>
          simp only [Matrix.fromBlocks_apply₂₂, M, Matrix.reindex_apply, Equiv.symm_symm,
            Matrix.submatrix_apply, hN'_succ, tridiagPoly]
          have hea : (e (Sum.inr a)).val = j.val + a.val := by simp [e, m1]
          have heb : (j.succAbove (e (Sum.inr b))).val = j.val + b.val + 1 := by
            have hle : j ≤ (e (Sum.inr b)).castSucc := by
              rw [Fin.le_iff_val_le_val]; simp [e, m1]
            rw [Fin.succAbove_of_le_castSucc _ _ hle]; simp [e, m1]
          rw [hea, heb]
          by_cases hab : a = b
          · subst hab
            have hiff : j.val + a.val = k ↔ a.val + 1 = m2 := by dsimp [m2]; omega
            simp [hiff]
          · have h1 : (j.val + b.val + 1 = j.val + a.val) ↔ (b.val + 1 = a.val) := by omega
            have h2 : j.val + b.val + 1 ≠ j.val + a.val + 1 := by
              intro h; apply hab; apply Fin.ext; omega
            have h3 : (j.val + b.val + 1 = j.val + a.val + 2) ↔ (a.val + 1 = b.val) := by omega
            rw [ite_eq_right hab]
            by_cases ha1 : b.val + 1 = a.val
            · rw [ite_eq_left (h1.mpr ha1), ite_eq_left (Or.inr ha1)]
            · rw [ite_eq_right (fun h => ha1 (h1.mp h)), ite_eq_right h2]
              by_cases ha2 : a.val + 1 = b.val
              · rw [ite_eq_left (h3.mpr ha2), ite_eq_left (Or.inl ha2)]
              · rw [ite_eq_right (fun h => ha2 (h3.mp h)), ite_eq_right (by omega)]
    rw [show Matrix.reindex e.symm e.symm (N'.submatrix Fin.succ j.succAbove) = M from rfl,
      hM_blocks, Matrix.det_fromBlocks_zero₂₁]
    have hTL_ut : (M.submatrix Sum.inl Sum.inl).IsUpperTriangular := by
      intro a b hab
      simp only [M, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, hN'_succ]
      have hea : (e (Sum.inl a)).val = a.val := by simp [e]
      have heb : (j.succAbove (e (Sum.inl b))).val = b.val := by
        have hlt : (e (Sum.inl b)).castSucc < j := by
          change (e (Sum.inl b)).val < j.val; simp [e, m1]
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp [e]
      rw [hea, heb]
      have hlt : b.val < a.val := hab
      have h1 : b.val ≠ a.val := by omega
      have h2 : b.val ≠ a.val + 1 := by omega
      have h3 : b.val ≠ a.val + 2 := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    have hTL_det : (M.submatrix Sum.inl Sum.inl).det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hTL_ut]
      apply Finset.prod_eq_one; intro a _
      simp only [M, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, hN'_succ]
      have hea : (e (Sum.inl a)).val = a.val := by simp [e]
      have heb : (j.succAbove (e (Sum.inl a))).val = a.val := by
        have hlt : (e (Sum.inl a)).castSucc < j := by
          change (e (Sum.inl a)).val < j.val; simp [e, m1]
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp [e]
      rw [hea, heb, ite_eq_left rfl]
    rw [hTL_det, one_mul]
  have hv'_apply : ∀ j : Fin (k + 2), v' j =
      if j.val = 0 then w ⟨0, Nat.succ_pos k⟩
      else if hj : j.val < k + 1 then w ⟨j.val - 1, by omega⟩ + w ⟨j.val, hj⟩
      else w ⟨k, Nat.lt_succ_self k⟩ := by
    intro j; simp [v', v, σk]
  have hv_sum : ∑ j : Fin (k + 2), v' j = 0 := by
    have hpart : ∀ r : ℕ, r ≤ k + 1 →
        (∑ j : Fin (k + 2), if j.val < r then v' j else 0) =
          if h : r = 0 then 0
          else if hr : r ≤ k then w ⟨r - 1, by omega⟩
          else w ⟨k, Nat.lt_succ_self k⟩ := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hsplit : (∑ j : Fin (k + 2), if j.val < r + 1 then v' j else 0) =
            (∑ j : Fin (k + 2), if j.val < r then v' j else 0) + v' ⟨r, by omega⟩ := by
          have hterm : ∀ j : Fin (k + 2),
              (if j.val < r + 1 then v' j else 0) =
                (if j.val < r then v' j else 0) +
                (if j = ⟨r, by omega⟩ then v' ⟨r, by omega⟩ else 0) := by
            intro j
            by_cases hj : j = ⟨r, by omega⟩
            · subst hj; simp
            · have hne : j.val ≠ r := fun h => hj (Fin.ext h)
              have hiff : j.val < r + 1 ↔ j.val < r := by omega
              simp [hj, hiff]
          simp_rw [hterm, Finset.sum_add_distrib]
          rw [Finset.sum_ite_eq' Finset.univ (⟨r, by omega⟩ : Fin (k + 2)),
            ite_eq_left (Finset.mem_univ _)]
        rw [hsplit, ih (by omega)]
        cases r with
        | zero =>
          simp only [↓reduceDIte, zero_add, one_ne_zero, hv'_apply]
          by_cases hk0 : 1 ≤ k
          · simp [hk0]
          · have hk : k = 0 := by omega
            subst hk; simp
        | succ r =>
          have hne0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
          have hle_k : r + 1 ≤ k := by omega
          rw [dite_eq_right hne0, dite_eq_left hle_k, hv'_apply]
          have hne0' : r + 1 + 1 ≠ 0 := by omega
          rw [dite_eq_right hne0', ite_eq_right hne0]
          by_cases hrk : r + 1 < k + 1
          · rw [dite_eq_left hrk]
            have h1 : (⟨r + 1 - 1, by omega⟩ : Fin (k + 1)) = ⟨r, by omega⟩ := rfl
            rw [h1, ← add_assoc, zmod2_add_self, zero_add]
            by_cases hle2 : r + 1 + 1 ≤ k
            · rw [dite_eq_left hle2]
              rfl
            · rw [dite_eq_right hle2]
              congr 1; apply Fin.ext; dsimp; omega
          · omega
    have hfull := hpart (k + 1) le_rfl
    have hsum_all : ∑ j : Fin (k + 2), v' j =
        (∑ j : Fin (k + 2), if j.val < k + 1 then v' j else 0) + v' ⟨k + 1, by omega⟩ := by
      have hterm : ∀ j : Fin (k + 2), v' j =
          (if j.val < k + 1 then v' j else 0) +
          (if j = ⟨k + 1, by omega⟩ then v' ⟨k + 1, by omega⟩ else 0) := by
        intro j
        by_cases hj : j = ⟨k + 1, by omega⟩
        · subst hj; simp
        · have hlt : j.val < k + 1 := by
            have hne : j.val ≠ k + 1 := fun h => hj (Fin.ext h); omega
          simp [hj, hlt]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq' Finset.univ (⟨k + 1, by omega⟩ : Fin (k + 2)),
        ite_eq_left (Finset.mem_univ _)]
    rw [hsum_all, hfull]
    have hlast : v' ⟨k + 1, by omega⟩ = w ⟨k, Nat.lt_succ_self k⟩ := by
      rw [hv'_apply]; simp
    have hne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have hnot : ¬(k + 1 ≤ k) := by omega
    rw [dite_eq_right hne0, dite_eq_right hnot, hlast, zmod2_add_self]
  have hv_last : v' (Fin.last (k + 1)) = ∑ j : Fin (k + 1), v' j.castSucc := by
    have h := hv_sum
    rw [Fin.sum_univ_castSucc] at h
    calc v' (Fin.last (k + 1))
        = (∑ j : Fin (k + 1), v' j.castSucc) + v' (Fin.last (k + 1)) +
            (∑ j : Fin (k + 1), v' j.castSucc) := by
          rw [add_comm _ (v' (Fin.last (k + 1))), add_assoc, zmod2_add_self, add_zero]
      _ = ∑ j : Fin (k + 1), v' j.castSucc := by rw [h, zero_add]
  have hpoly_zero :
      (∑ j : Fin (k + 1), C (v' j.castSucc) * ((tridiagPoly (k + 1 - j.val)).det + 1)) = 0 := by
    have hexp : N'.det = ∑ j : Fin (k + 2), C (v' j) * (tridiagPoly (k + 1 - j.val)).det := by
      rw [Matrix.det_succ_row_zero N']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [poly_zmod2_neg_one_pow, one_mul, hN'_row0, hminor]
    rw [Fin.sum_univ_castSucc] at hexp
    have hlast_det : (tridiagPoly (k + 1 - (Fin.last (k + 1)).val)).det = 1 := by
      simp
    rw [hlast_det, mul_one, hv_last, map_sum, ← Finset.sum_add_distrib] at hexp
    rw [← hN'_det, hexp]
    refine Finset.sum_congr rfl fun j _ => by simp [mul_add]
  have hv_zero_prefix :
      ∀ r : ℕ, r ≤ k + 1 → ∀ j : Fin (k + 1), j.val < r → v' j.castSucc = 0 := by
    intro r
    induction r with
    | zero => intro _ j hj; omega
    | succ r ih =>
      intro hr j hj
      by_cases hjr : j.val < r
      · exact ih (by omega) j hjr
      · have hrlt : r < k + 1 := by omega
        have hjeq : j = ⟨r, hrlt⟩ := Fin.ext (by dsimp; omega)
        subst hjeq
        have hcoeff := congrArg (fun p : (ZMod 2)[X] => p.coeff (k + 1 - r)) hpoly_zero
        rw [Polynomial.coeff_zero, coeff_finset_sum] at hcoeff
        rw [Finset.sum_eq_single (⟨r, hrlt⟩ : Fin (k + 1))] at hcoeff
        · rcases det_tridiagPoly_monic_deg (k + 1 - r) with ⟨hm, hd⟩
          have hne0 : k + 1 - r ≠ 0 := by omega
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_one,
            ite_eq_right hne0, add_zero] at hcoeff
          have hlead : (tridiagPoly (k + 1 - r)).det.coeff (k + 1 - r) = 1 := by
            simpa [Polynomial.leadingCoeff, hd] using hm.leadingCoeff
          rw [hlead, mul_one] at hcoeff
          exact hcoeff
        · intro j' _ hj'
          by_cases hlt : j'.val < r
          · rw [ih (by omega) j' hlt, map_zero, zero_mul, Polynomial.coeff_zero]
          · have hgt : r < j'.val := by
              have hne : j'.val ≠ r := fun h => hj' (Fin.ext h)
              omega
            have hne0 : k + 1 - r ≠ 0 := by omega
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_one,
              ite_eq_right hne0, add_zero]
            have hdeg_lt : (tridiagPoly (k + 1 - j'.val)).det.natDegree < k + 1 - r := by
              rw [(det_tridiagPoly_monic_deg _).2]; omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hw_zero : ∀ r : ℕ, (hr : r < k + 1) → w ⟨r, hr⟩ = 0 := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hv0 := hv_zero_prefix (k + 1) le_rfl ⟨0, hr⟩ hr
      rw [hv'_apply] at hv0
      simpa using hv0
    | succ r ih =>
      intro hr
      have hv_r := hv_zero_prefix (k + 1) le_rfl ⟨r + 1, hr⟩ hr
      have hprev := ih (by omega)
      rw [hv'_apply] at hv_r
      simp only [Fin.val_castSucc, Nat.succ_ne_zero, ↓reduceIte, dite_eq_left hr] at hv_r
      have h1 : (⟨r + 1 - 1, by omega⟩ : Fin (k + 1)) = ⟨r, by omega⟩ := rfl
      rw [h1, hprev, zero_add] at hv_r
      exact hv_r
  funext r
  have hwr := hw_zero r.val r.isLt
  dsimp only [w] at hwr
  calc u₁ r = u₁ r + u₂ r + u₂ r := by rw [add_assoc, zmod2_add_self, add_zero]
    _ = u₂ r := by rw [hwr, zero_add]

/-! ### Counting monic invertible polynomials and main degree `≥ 3` theorem -/

/-- Set of monic degree-`d` polynomials over `ZMod 2` with constant term `1`. -/
private noncomputable def invMonicPolys (d : ℕ) : Finset (ZMod 2)[X] :=
  (Finset.univ : Finset (Fin (d - 1) → ZMod 2)).image fun c =>
    (X : (ZMod 2)[X]) ^ d + 1 + ∑ i : Fin (d - 1), C (c i) * X ^ (i.val + 1)

private theorem mem_invMonicPolys_iff {d : ℕ} (hd : 2 ≤ d) (p : (ZMod 2)[X]) :
    p ∈ invMonicPolys d ↔ p.Monic ∧ p.natDegree = d ∧ p.coeff 0 = 1 := by
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨c, _, rfl⟩
    have hsum_deg :
        (∑ i : Fin (d - 1), C (c i) * (X : (ZMod 2)[X]) ^ (i.val + 1)).natDegree < d := by
      by_cases h0 : (∑ i : Fin (d - 1), C (c i) * (X : (ZMod 2)[X]) ^ (i.val + 1)) = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨by omega, fun i _ => ?_⟩
        dsimp only [Function.comp_apply]
        by_cases hci : c i = 0
        · simp [hci]; omega
        · rw [Polynomial.natDegree_C_mul_X_pow _ _ hci]; omega
    have hrest_deg :
        (1 + ∑ i : Fin (d - 1), C (c i) * (X : (ZMod 2)[X]) ^ (i.val + 1)).natDegree < d := by
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ hsum_deg)
      rw [Polynomial.natDegree_one]; omega
    have hX_deg : ((X : (ZMod 2)[X]) ^ d).natDegree = d := Polynomial.natDegree_X_pow d
    have hrew : (X : (ZMod 2)[X]) ^ d + 1 +
          ∑ i : Fin (d - 1), C (c i) * X ^ (i.val + 1) =
        X ^ d + (1 + ∑ i : Fin (d - 1), C (c i) * X ^ (i.val + 1)) := by ring
    rw [hrew]
    refine ⟨?_, ?_, ?_⟩
    · exact (Polynomial.monic_X_pow d).add_of_left
        (Polynomial.degree_lt_degree (by rw [hX_deg]; exact hrest_deg))
    · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hX_deg]; exact hrest_deg),
        hX_deg]
    · rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one,
        coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul_X_pow]
      have hd0 : ¬(0 = d) := by omega
      simp [hd0]
  · rintro ⟨hm, hdeg, hc0⟩
    rw [invMonicPolys, Finset.mem_image]
    refine ⟨fun i => p.coeff (i.val + 1), Finset.mem_univ _, ?_⟩
    ext m
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one,
      coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hm0 : m = 0
    · subst hm0
      have hd0 : ¬(0 = d) := by omega
      simp [hd0, hc0]
    · by_cases hmd : m = d
      · rw [hmd]
        have h1 : p.coeff d = 1 := by rw [← hdeg, Polynomial.coeff_natDegree, hm.leadingCoeff]
        have hsum : (∑ x : Fin (d - 1), if d = x.val + 1 then p.coeff (x.val + 1) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro x _; exact ite_eq_right (by omega)
        have hd0 : d ≠ 0 := by omega
        simp [hd0, hsum, h1]
      · by_cases hmlt : m < d
        · rw [ite_eq_right hmd, ite_eq_right hm0, zero_add, zero_add]
          rw [Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin (d - 1))]
          · have hmeq : m = m - 1 + 1 := by omega
            simp [hmeq.symm]
          · intro x _ hx
            have hxne : x.val ≠ m - 1 := fun h => hx (Fin.ext h)
            exact ite_eq_right (by omega)
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hmgt : p.natDegree < m := by omega
          have hsum :
              (∑ x : Fin (d - 1), if m = x.val + 1 then p.coeff (x.val + 1) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro x _; exact ite_eq_right (by omega)
          rw [ite_eq_right hmd, ite_eq_right hm0, hsum, add_zero, zero_add,
            Polynomial.coeff_eq_zero_of_natDegree_lt hmgt]

private theorem card_invMonicPolys_le (d : ℕ) : (invMonicPolys d).card ≤ 2 ^ (d - 1) := by
  calc (invMonicPolys d).card
      ≤ (Finset.univ : Finset (Fin (d - 1) → ZMod 2)).card := Finset.card_image_le
    _ = 2 ^ (d - 1) := by simp

private theorem charpoly_coeff_zero_zmod2 {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    M.charpoly.coeff 0 = M.det := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.charpoly]
  change (Polynomial.evalRingHom (0 : ZMod 2)) M.charmatrix.det = M.det
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.charmatrix_apply_eq, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub, zmod2_neg]
  · rw [Matrix.charmatrix_apply_ne _ _ _ hij, Polynomial.eval_neg, Polynomial.eval_C, zmod2_neg]

/-- **Main companion-block commutator theorem**: for every monic polynomial `p : (ZMod 2)[X]` with
`3 ≤ p.natDegree` and `p.coeff 0 = 1`, `companionMat p.natDegree p` is a commutator in
`GL (Fin p.natDegree) (ZMod 2)`. -/
theorem matIsCommutator_companion_of_three_le {p : (ZMod 2)[X]} (hp : p.Monic)
    (hdeg : 3 ≤ p.natDegree) (hc0 : p.coeff 0 = 1) :
    MatIsCommutator (companionMat p.natDegree p) := by
  let k := p.natDegree - 3
  have hdim : 2 + (k + 1) = p.natDegree := by dsimp [k]; omega
  let f : ZMod 2 × (Fin (k + 1) → ZMod 2) → (ZMod 2)[X] := fun x => (matM k x.1 x.2).charpoly
  have hf_mem : ∀ x, f x ∈ invMonicPolys (2 + (k + 1)) := by
    intro ⟨t, u⟩
    rw [mem_invMonicPolys_iff (by omega)]
    refine ⟨Matrix.charpoly_monic _, by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin], ?_⟩
    rw [show f (t, u) = (matM k t u).charpoly from rfl, charpoly_coeff_zero_zmod2,
      (matM_commutator_and_det k t u).2]
  have hsub : Finset.univ.image f ⊆ invMonicPolys (2 + (k + 1)) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩
    exact hf_mem x
  have hcard_im : (Finset.univ.image f).card = 2 ^ (k + 2) := by
    rw [Finset.card_image_of_injective _ (charpoly_matM_injective k)]
    simp [pow_succ']
  have hcard_le : (invMonicPolys (2 + (k + 1))).card ≤ (Finset.univ.image f).card := by
    have h1 := card_invMonicPolys_le (2 + (k + 1))
    rw [hcard_im]
    have heq : 2 + (k + 1) - 1 = k + 2 := by omega
    rw [heq] at h1
    exact h1
  have him_eq : Finset.univ.image f = invMonicPolys (2 + (k + 1)) :=
    Finset.eq_of_subset_of_card_le hsub hcard_le
  have hp_mem : p ∈ invMonicPolys (2 + (k + 1)) := by
    rw [mem_invMonicPolys_iff (by omega)]
    exact ⟨hp, hdim.symm, hc0⟩
  rw [← him_eq, Finset.mem_image] at hp_mem
  rcases hp_mem with ⟨⟨t, u⟩, _, hcp⟩
  dsimp only [f] at hcp
  have hH := matM_upperHessenberg k t u
  rcases exists_conj_companion_of_upperHessenberg (matM k t u) hH.1 hH.2 with ⟨P, hP⟩
  rw [hcp] at hP
  have hcomm_M : MatIsCommutator (matM k t u) := (matM_commutator_and_det k t u).1
  have hcomm_comp : MatIsCommutator (companionMat (2 + (k + 1)) p) :=
    matIsCommutator_of_conj P⁻¹ (by rw [inv_inv]; exact gl_conj_cancel P hP) hcomm_M
  have hre : Matrix.reindex (finCongr hdim) (finCongr hdim) (companionMat (2 + (k + 1)) p) =
      companionMat p.natDegree p := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, companionMat_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, hdim]
  rw [← hre]
  exact matIsCommutator_reindex (finCongr hdim) hcomm_comp

end Papers.arxiv_2510_04921
