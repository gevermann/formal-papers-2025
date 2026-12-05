module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajeet Kumar, Rakesh Kumar, Subhamoy Maitra,
   Uddipto Mandal, "On Construction of Approximate Real Mutually Unbiased Bases for an infinite
   class of dimensions $d \not\equiv 0 \bmod 4$", arXiv:2507.07028,
   https://arxiv.org/abs/2507.07028. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07028.SmallCases

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Hadamard
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Explicit `t = 3` Construction and Theorem `ch6:epsathm` (`arXiv:2507.07028`, Section 3.2.3)

This module formalizes Section 3.2.3 (`t = 3`) and Theorem `ch6:epsathm` of Ajeet Kumar,
Rakesh Kumar, Subhamoy Maitra, and Uddipto Mandal, *On Construction of Approximate Real Mutually
Unbiased Bases for an infinite class of dimensions $d \not\equiv 0 \bmod 4$* (`arXiv:2507.07028`).

## Main definitions

- `u3NegMatrices`, `u3PosMatrices`: the `12` and `8` explicit `3 × 3` blocks of Section 3.2.3
  satisfying `U ^ 3 = -U ^ 2 + 4 • U + 4 • 1` and `U ^ 3 = U ^ 2 + 4 • U - 4 • 1`.
- `rhoCoeff`: the Theorem `ch6:epsathm` constants `ρ₁ = 1/2`, `ρ₂ = 2`, `ρ₃ = 4`.

## Main results

- `exists_hadamard_topLeft_three`: every `4n × 4n` (`n ≥ 1`) real Hadamard matrix can be
  transformed to expose `u3NegMatrices 0` as its top-left `3 × 3` block.
- `u3NegMatrices_cube`, `u3PosMatrices_cube`: cubic identities for all 20 listed `3 × 3` blocks.
- `case3_neg_formulas`, `case3_pos_formulas`: explicit `Y₁, Y₂` formulas (L687–700, L766–779).
- `case3_triangle_bound_lt`: verification of the paper's `n ≥ 4` triangle bound (L786–790).
- `case3_neg_Y₁_epsHadamard`: `hadamardDeviation Y₁ < 4 / √n` for all `n ≥ 2` (`< 1` for `n ≥ 6`).
- `case3_n4_deviation_gt_one_witness`: witness on Sylvester `H₁₆` (`n = 4`) showing
  `1 < hadamardDeviation Y₁`.
- `exists_epsHadamard_four_mul_sub` (Theorem `ch6:epsathm`): unified construction of real
  `ε`-Hadamard matrices of dimension `4n - t` (`t = 1, 2, 3`) with `ε < ρ_t / √n`.
-/

public section

namespace Papers.arxiv_2507_07028

open scoped Matrix

/-! ### Explicit `3 × 3` Blocks and Normalization -/

section Case3Defs

/-- Helper building a `3 × 3` matrix from its 9 entries without nested `!![...]` notation. -/
private def mat3 {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) :
    Matrix (Fin 3) (Fin 3) α :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | _, 0 => a20 | _, 1 => a21 | _, _ => a22

private def u3NegInt (m : Fin 12) : Matrix (Fin 3) (Fin 3) ℤ :=
  match m with
  | 0 => mat3 1 1 1 1 (-1) 1 1 1 (-1)
  | 1 => mat3 (-1) 1 1 1 1 1 1 1 (-1)
  | 2 => mat3 (-1) 1 1 1 (-1) 1 1 1 1
  | 3 => mat3 (-1) (-1) 1 (-1) 1 (-1) 1 (-1) (-1)
  | 4 => mat3 1 (-1) 1 (-1) (-1) (-1) 1 (-1) (-1)
  | 5 => mat3 (-1) (-1) 1 (-1) (-1) (-1) 1 (-1) 1
  | 6 => mat3 1 1 (-1) 1 (-1) (-1) (-1) (-1) (-1)
  | 7 => mat3 (-1) 1 (-1) 1 (-1) (-1) (-1) (-1) 1
  | 8 => mat3 (-1) 1 (-1) 1 1 (-1) (-1) (-1) (-1)
  | 9 => mat3 (-1) (-1) (-1) (-1) (-1) 1 (-1) 1 1
  | 10 => mat3 (-1) (-1) (-1) (-1) 1 1 (-1) 1 (-1)
  | 11 => mat3 1 (-1) (-1) (-1) (-1) 1 (-1) 1 (-1)

private def u3PosInt (m : Fin 8) : Matrix (Fin 3) (Fin 3) ℤ :=
  match m with
  | 0 => mat3 1 (-1) 1 (-1) 1 1 1 1 (-1)
  | 1 => mat3 1 1 1 1 1 (-1) 1 (-1) (-1)
  | 2 => mat3 1 1 (-1) 1 1 1 (-1) 1 (-1)
  | 3 => mat3 1 (-1) (-1) (-1) 1 (-1) (-1) (-1) (-1)
  | 4 => mat3 1 (-1) 1 (-1) (-1) 1 1 1 1
  | 5 => mat3 1 1 1 1 (-1) (-1) 1 (-1) 1
  | 6 => mat3 1 1 (-1) 1 (-1) 1 (-1) 1 1
  | 7 => mat3 1 (-1) (-1) (-1) (-1) (-1) (-1) (-1) 1

/-- The 12 explicit `3 × 3` blocks of Section 3.2.3 (L608–670) satisfying
`U ^ 3 = -U ^ 2 + 4U + 4I`. -/
def u3NegMatrices (m : Fin 12) : Matrix (Fin 3) (Fin 3) ℝ :=
  (u3NegInt m).map (Int.cast : ℤ → ℝ)

/-- The 8 explicit `3 × 3` blocks of Section 3.2.3 (L708–750) satisfying
`U ^ 3 = U ^ 2 + 4U - 4I`. -/
def u3PosMatrices (m : Fin 8) : Matrix (Fin 3) (Fin 3) ℝ :=
  (u3PosInt m).map (Int.cast : ℤ → ℝ)

private theorem u3NegInt_cube (m : Fin 12) :
    u3NegInt m ^ 3 = (4 : ℤ) • 1 + (4 : ℤ) • u3NegInt m + (-1 : ℤ) • u3NegInt m ^ 2 := by
  fin_cases m <;> decide

private theorem u3PosInt_cube (m : Fin 8) :
    u3PosInt m ^ 3 = (-4 : ℤ) • 1 + (4 : ℤ) • u3PosInt m + (1 : ℤ) • u3PosInt m ^ 2 := by
  fin_cases m <;> decide

private theorem map_intCast_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.map_apply]

/-- All 12 explicit `3 × 3` matrices of Section 3.2.3 (L608–670) satisfy
`U ^ 3 = 4 • 1 + 4 • U + (-1) • U ^ 2` (i.e. `U ^ 3 = -U ^ 2 + 4U + 4I`). -/
theorem u3NegMatrices_cube (m : Fin 12) :
    u3NegMatrices m ^ 3 =
      (4 : ℝ) • 1 + (4 : ℝ) • u3NegMatrices m + (-1 : ℝ) • u3NegMatrices m ^ 2 := by
  have h := congrArg (Matrix.map · (Int.cast : ℤ → ℝ)) (u3NegInt_cube m)
  have h2 : (u3NegInt m ^ 2).map (Int.cast : ℤ → ℝ) = u3NegMatrices m ^ 2 := by
    rw [pow_two, pow_two, map_intCast_mul]; rfl
  have h3 : (u3NegInt m ^ 3).map (Int.cast : ℤ → ℝ) = u3NegMatrices m ^ 3 := by
    rw [pow_succ (u3NegInt m) 2, map_intCast_mul, h2, pow_succ]; rfl
  rw [h3] at h
  ext i j
  have hij := congr_fun (congr_fun h i) j
  have h2ij := congr_fun (congr_fun h2 i) j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero,
    Int.cast_neg, Int.cast_ofNat] at hij h2ij ⊢
  rw [← h2ij]
  exact hij

/-- All 8 explicit `3 × 3` matrices of Section 3.2.3 (L708–750) satisfy
`U ^ 3 = (-4) • 1 + 4 • U + 1 • U ^ 2` (i.e. `U ^ 3 = U ^ 2 + 4U - 4I`). -/
theorem u3PosMatrices_cube (m : Fin 8) :
    u3PosMatrices m ^ 3 =
      (-4 : ℝ) • 1 + (4 : ℝ) • u3PosMatrices m + (1 : ℝ) • u3PosMatrices m ^ 2 := by
  have h := congrArg (Matrix.map · (Int.cast : ℤ → ℝ)) (u3PosInt_cube m)
  have h2 : (u3PosInt m ^ 2).map (Int.cast : ℤ → ℝ) = u3PosMatrices m ^ 2 := by
    rw [pow_two, pow_two, map_intCast_mul]; rfl
  have h3 : (u3PosInt m ^ 3).map (Int.cast : ℤ → ℝ) = u3PosMatrices m ^ 3 := by
    rw [pow_succ (u3PosInt m) 2, map_intCast_mul, h2, pow_succ]; rfl
  rw [h3] at h
  ext i j
  have hij := congr_fun (congr_fun h i) j
  have h2ij := congr_fun (congr_fun h2 i) j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero,
    Int.cast_neg, Int.cast_ofNat] at hij h2ij ⊢
  rw [← h2ij]
  exact hij

/-- **Case `t = 3` normalization**: every `4n × 4n` (`n ≥ 1`) Hadamard matrix can be transformed
(via sign flips and column permutations) to have top-left `3 × 3` block equal to
`u3NegMatrices 0 = [[1, 1, 1], [1, -1, 1], [1, 1, -1]]`. -/
theorem exists_hadamard_topLeft_three {n : ℕ} (hn : 0 < n)
    {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ} (hH : H.IsHadamard) :
    ∃ H' : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ,
      H'.IsHadamard ∧ blockU (by omega : 3 ≤ 4 * n) H' = u3NegMatrices 0 := by
  obtain ⟨H₁, hH₁, hrow0, hcol0⟩ := exists_normalized_hadamard hn hH
  let z0 : Fin (4 * n) := ⟨0, by omega⟩
  let z1 : Fin (4 * n) := ⟨1, by omega⟩
  let z2 : Fin (4 * n) := ⟨2, by omega⟩
  have h01 : z0 ≠ z1 := Fin.ne_of_val_ne (by dsimp [z0, z1]; omega)
  have h02 : z0 ≠ z2 := Fin.ne_of_val_ne (by dsimp [z0, z2]; omega)
  have h12 : z1 ≠ z2 := Fin.ne_of_val_ne (by dsimp [z1, z2]; omega)
  have hpm : ∀ i j, H₁ i j = 1 ∨ H₁ i j = -1 := fun i j ↦
    Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH₁.apply_mem i j)
  have horth : ∀ i k : Fin (4 * n), i ≠ k → ∑ j : Fin (4 * n), H₁ i j * H₁ k j = 0 := by
    intro i k hik
    have hmul := congr_fun (congr_fun hH₁.mul_conjTranspose i) k
    simpa [Matrix.mul_apply, hik] using hmul
  have hs1 : ∑ j : Fin (4 * n), H₁ z1 j = 0 := by
    have h := horth z0 z1 h01
    convert h using 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hrow0 j, one_mul]
  have hs2 : ∑ j : Fin (4 * n), H₁ z2 j = 0 := by
    have h := horth z0 z2 h02
    convert h using 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hrow0 j, one_mul]
  have hs12 : ∑ j : Fin (4 * n), H₁ z1 j * H₁ z2 j = 0 := horth z1 z2 h12
  have hsum_neg_pos :
      ∑ j : Fin (4 * n), (1 - H₁ z1 j) * (1 + H₁ z2 j) = (4 * n : ℤ) := by
    have hexp : ∀ j : Fin (4 * n),
        (1 - H₁ z1 j) * (1 + H₁ z2 j) = 1 - H₁ z1 j + H₁ z2 j - H₁ z1 j * H₁ z2 j := fun j ↦ by
      ring
    simp_rw [hexp]
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs1, hs2, hs12]
  have hsum_pos_neg :
      ∑ j : Fin (4 * n), (1 + H₁ z1 j) * (1 - H₁ z2 j) = (4 * n : ℤ) := by
    have hexp : ∀ j : Fin (4 * n),
        (1 + H₁ z1 j) * (1 - H₁ z2 j) = 1 + H₁ z1 j - H₁ z2 j - H₁ z1 j * H₁ z2 j := fun j ↦ by
      ring
    simp_rw [hexp]
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs1, hs2, hs12]
  have hex1 : ∃ j₁ : Fin (4 * n), H₁ z1 j₁ = -1 ∧ H₁ z2 j₁ = 1 := by
    by_contra hno
    push Not at hno
    have hzero : ∀ j : Fin (4 * n), (1 - H₁ z1 j) * (1 + H₁ z2 j) = 0 := fun j ↦ by
      rcases hpm z1 j with h1 | h1 <;> rcases hpm z2 j with h2 | h2
      · simp [h1]
      · simp [h1]
      · exact absurd h2 (hno j h1)
      · simp [h2]
    simp [hzero] at hsum_neg_pos
    omega
  have hex2 : ∃ j₂ : Fin (4 * n), H₁ z1 j₂ = 1 ∧ H₁ z2 j₂ = -1 := by
    by_contra hno
    push Not at hno
    have hzero : ∀ j : Fin (4 * n), (1 + H₁ z1 j) * (1 - H₁ z2 j) = 0 := fun j ↦ by
      rcases hpm z1 j with h1 | h1 <;> rcases hpm z2 j with h2 | h2
      · simp [h2]
      · exact absurd h2 (hno j h1)
      · simp [h1]
      · simp [h1]
    simp [hzero] at hsum_pos_neg
    omega
  obtain ⟨j₁, hj₁1, hj₁2⟩ := hex1
  obtain ⟨j₂, hj₂1, hj₂2⟩ := hex2
  have hj₁0 : j₁ ≠ z0 := by intro h; rw [h, hcol0 z1] at hj₁1; omega
  have hj₂0 : j₂ ≠ z0 := by intro h; rw [h, hcol0 z2] at hj₂2; omega
  have hj₁₂ : j₁ ≠ j₂ := by intro h; rw [h, hj₂1] at hj₁1; omega
  let τ₁ : Equiv.Perm (Fin (4 * n)) := Equiv.swap z1 j₁
  let τ₂ : Equiv.Perm (Fin (4 * n)) := Equiv.swap z2 (τ₁.symm j₂)
  let τ : Equiv.Perm (Fin (4 * n)) := τ₂.trans τ₁
  have hτ₁0 : τ₁ z0 = z0 := Equiv.swap_apply_of_ne_of_ne h01 hj₁0.symm
  have hτ₁1 : τ₁ z1 = j₁ := Equiv.swap_apply_left z1 j₁
  have hsymm_ne0 : τ₁.symm j₂ ≠ z0 := by
    intro h; have := congrArg τ₁ h; rw [Equiv.apply_symm_apply, hτ₁0] at this; exact hj₂0 this
  have hsymm_ne1 : τ₁.symm j₂ ≠ z1 := by
    intro h; have := congrArg τ₁ h; rw [Equiv.apply_symm_apply, hτ₁1] at this; exact hj₁₂ this.symm
  have hτ0 : τ z0 = z0 := by
    simp only [τ, Equiv.trans_apply, τ₂, Equiv.swap_apply_of_ne_of_ne h02 hsymm_ne0.symm, hτ₁0]
  have hτ1 : τ z1 = j₁ := by
    simp only [τ, Equiv.trans_apply, τ₂, Equiv.swap_apply_of_ne_of_ne h12 hsymm_ne1.symm, hτ₁1]
  have hτ2 : τ z2 = j₂ := by
    simp only [τ, Equiv.trans_apply, τ₂, Equiv.swap_apply_left, Equiv.apply_symm_apply]
  let H₂ : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ := H₁.submatrix id τ
  have hH₂ : H₂.IsHadamard :=
    (Matrix.isHadamard_submatrix_equiv_iff (Equiv.refl _) τ).mpr hH₁
  have hsp0 : splitBlockEquiv (by omega : 3 ≤ 4 * n) (.inl 0) = z0 :=
    Fin.ext (by rw [splitBlockEquiv_inl_val]; rfl)
  have hsp1 : splitBlockEquiv (by omega : 3 ≤ 4 * n) (.inl 1) = z1 :=
    Fin.ext (by rw [splitBlockEquiv_inl_val]; rfl)
  have hsp2 : splitBlockEquiv (by omega : 3 ≤ 4 * n) (.inl 2) = z2 :=
    Fin.ext (by rw [splitBlockEquiv_inl_val]; rfl)
  have hrow0' : ∀ j, H₁ z0 j = 1 := hrow0
  have hcol0' : ∀ i, H₁ i z0 = 1 := hcol0
  refine ⟨H₂, hH₂, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockU_apply, u3NegMatrices, u3NegInt, mat3, hsp0, hsp1, hsp2, H₂, hτ0, hτ1, hτ2,
      hrow0', hcol0', hj₁1, hj₁2, hj₂1, hj₂2]

end Case3Defs

/-! ### Explicit `t = 3` Formulas and Bounds -/

section Case3Bounds

private theorem sq_sqrt_four_mul (n : ℕ) : (Real.sqrt (4 * n : ℕ)) ^ 2 = 4 * (n : ℝ) := by
  rw [Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_ofNat]

/-- Explicit formulas for `Y₁` and `Y₂` when `t = 3`, `n ≥ 2`, and `U ^ 3 = -U ^ 2 + 4U + 4I`
(Section 3.2.3, L687–700). -/
theorem case3_neg_formulas {n : ℕ} (hn : 2 ≤ n) {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ}
    (hU3 : blockU (by omega : 3 ≤ 4 * n) H ^ 3 =
      (4 : ℝ) • 1 + (4 : ℝ) • blockU (by omega : 3 ≤ 4 * n) H +
        (-1 : ℝ) • blockU (by omega : 3 ≤ 4 * n) H ^ 2) :
    let ht : 3 ≤ 4 * n := by omega
    let s : ℝ := Real.sqrt (4 * n : ℕ)
    let U := blockU ht H
    let V := blockV ht H
    let W := blockW ht H
    let D := blockD ht H
    IsUnit (1 + s⁻¹ • U) ∧ IsUnit (1 - s⁻¹ • U) ∧
      hadamardReductionY₁ ht H =
        s⁻¹ • (D - ((4 * n - s - 4) / (4 * n * s - 4 * n - 4 * s + 4)) • (W * V) +
          ((s - 1) / (4 * n * s - 4 * n - 4 * s + 4)) • (W * U * V) -
          (1 / (4 * n * s - 4 * n - 4 * s + 4)) • (W * U ^ 2 * V)) ∧
      hadamardReductionY₂ ht H =
        s⁻¹ • (D + ((4 * n + s - 4) / (4 * n * s + 4 * n - 4 * s - 4)) • (W * V) +
          ((s + 1) / (4 * n * s + 4 * n - 4 * s - 4)) • (W * U * V) +
          (1 / (4 * n * s + 4 * n - 4 * s - 4)) • (W * U ^ 2 * V)) := by
  intro ht s U V W D
  have hs_sq : s ^ 2 = 4 * (n : ℝ) := sq_sqrt_four_mul n
  have h8 : (8 : ℝ) ≤ s ^ 2 := by rw [hs_sq]; exact_mod_cast (by omega : 8 ≤ 4 * n)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 4 * n))
  have hs_gt2 : 2 < s := by nlinarith
  have hd1_pos : 0 < s ^ 3 + (-1) * s ^ 2 - 4 * s + 4 := by
    have : s ^ 3 + (-1) * s ^ 2 - 4 * s + 4 = (s - 1) * (s ^ 2 - 4) := by ring
    rw [this]; nlinarith
  have hd2_neg : (-s) ^ 3 + (-1) * (-s) ^ 2 - 4 * (-s) + 4 < 0 := by
    have : (-s) ^ 3 + (-1) * (-s) ^ 2 - 4 * (-s) + 4 = -((s + 1) * (s ^ 2 - 4)) := by ring
    rw [this]; nlinarith
  have hu1 : IsUnit (1 + s⁻¹ • U) := isUnit_one_add_inv_smul_of_cube hU3 hs_pos.ne' hd1_pos.ne'
  have hu2 : IsUnit (1 - s⁻¹ • U) := by
    have h := isUnit_one_add_inv_smul_of_cube hU3 (neg_ne_zero.mpr hs_pos.ne') hd2_neg.ne
    simpa [inv_neg, neg_smul, sub_eq_add_neg] using h
  have hinv1 := inv_one_add_inv_smul_of_cube hU3 hs_pos.ne' hd1_pos.ne'
  have hinv2 : (1 - s⁻¹ • U)⁻¹ =
      ((-s) / ((-s) ^ 3 + (-1) * (-s) ^ 2 - 4 * (-s) + 4)) •
        (((-s) * ((-s) + (-1)) - 4) • 1 - ((-s) + (-1)) • U + U ^ 2) := by
    have h := inv_one_add_inv_smul_of_cube hU3 (neg_ne_zero.mpr hs_pos.ne') hd2_neg.ne
    simpa [inv_neg, neg_smul, sub_eq_add_neg] using h
  refine ⟨hu1, hu2, ?_, ?_⟩
  · rw [hadamardReductionY₁_eq, show Real.sqrt (4 * n : ℕ) = s from rfl, hinv1]
    have hden : s ^ 3 + (-1) * s ^ 2 - 4 * s + 4 = 4 * (n : ℝ) * s - 4 * n - 4 * s + 4 := by
      rw [← hs_sq]; ring
    rw [hden]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, smul_eq_mul, ← hs_sq]
    field_simp [hs_pos.ne', (show s ^ 2 * s - s ^ 2 - 4 * s + 4 ≠ 0 by linarith)]
    ring
  · rw [hadamardReductionY₂_eq, show Real.sqrt (4 * n : ℕ) = s from rfl, hinv2]
    have hden : (-s) ^ 3 + (-1) * (-s) ^ 2 - 4 * (-s) + 4 =
        -(4 * (n : ℝ) * s + 4 * n - 4 * s - 4) := by
      rw [← hs_sq]; ring
    rw [hden]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, smul_eq_mul, ← hs_sq]
    field_simp [hs_pos.ne', (show s ^ 2 * s + s ^ 2 - 4 * s - 4 ≠ 0 by linarith)]
    ring

/-- Explicit formulas for `Y₁` and `Y₂` when `t = 3`, `n ≥ 2`, and `U ^ 3 = U ^ 2 + 4U - 4I`
(Section 3.2.3, L766–779). -/
theorem case3_pos_formulas {n : ℕ} (hn : 2 ≤ n) {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ}
    (hU3 : blockU (by omega : 3 ≤ 4 * n) H ^ 3 =
      (-4 : ℝ) • 1 + (4 : ℝ) • blockU (by omega : 3 ≤ 4 * n) H +
        (1 : ℝ) • blockU (by omega : 3 ≤ 4 * n) H ^ 2) :
    let ht : 3 ≤ 4 * n := by omega
    let s : ℝ := Real.sqrt (4 * n : ℕ)
    let U := blockU ht H
    let V := blockV ht H
    let W := blockW ht H
    let D := blockD ht H
    IsUnit (1 + s⁻¹ • U) ∧ IsUnit (1 - s⁻¹ • U) ∧
      hadamardReductionY₁ ht H =
        s⁻¹ • (D - ((4 * n + s - 4) / (4 * n * s + 4 * n - 4 * s - 4)) • (W * V) +
          ((s + 1) / (4 * n * s + 4 * n - 4 * s - 4)) • (W * U * V) -
          (1 / (4 * n * s + 4 * n - 4 * s - 4)) • (W * U ^ 2 * V)) ∧
      hadamardReductionY₂ ht H =
        s⁻¹ • (D + ((4 * n - s - 4) / (4 * n * s - 4 * n - 4 * s + 4)) • (W * V) +
          ((s - 1) / (4 * n * s - 4 * n - 4 * s + 4)) • (W * U * V) +
          (1 / (4 * n * s - 4 * n - 4 * s + 4)) • (W * U ^ 2 * V)) := by
  intro ht s U V W D
  have hs_sq : s ^ 2 = 4 * (n : ℝ) := sq_sqrt_four_mul n
  have h8 : (8 : ℝ) ≤ s ^ 2 := by rw [hs_sq]; exact_mod_cast (by omega : 8 ≤ 4 * n)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 4 * n))
  have hs_gt2 : 2 < s := by nlinarith
  have hd1_pos : 0 < s ^ 3 + 1 * s ^ 2 - 4 * s + (-4) := by
    have : s ^ 3 + 1 * s ^ 2 - 4 * s + (-4) = (s + 1) * (s ^ 2 - 4) := by ring
    rw [this]; nlinarith
  have hd2_neg : (-s) ^ 3 + 1 * (-s) ^ 2 - 4 * (-s) + (-4) < 0 := by
    have : (-s) ^ 3 + 1 * (-s) ^ 2 - 4 * (-s) + (-4) = -((s - 1) * (s ^ 2 - 4)) := by ring
    rw [this]; nlinarith
  have hu1 : IsUnit (1 + s⁻¹ • U) := isUnit_one_add_inv_smul_of_cube hU3 hs_pos.ne' hd1_pos.ne'
  have hu2 : IsUnit (1 - s⁻¹ • U) := by
    have h := isUnit_one_add_inv_smul_of_cube hU3 (neg_ne_zero.mpr hs_pos.ne') hd2_neg.ne
    simpa [inv_neg, neg_smul, sub_eq_add_neg] using h
  have hinv1 := inv_one_add_inv_smul_of_cube hU3 hs_pos.ne' hd1_pos.ne'
  have hinv2 : (1 - s⁻¹ • U)⁻¹ =
      ((-s) / ((-s) ^ 3 + 1 * (-s) ^ 2 - 4 * (-s) + (-4))) •
        (((-s) * ((-s) + 1) - 4) • 1 - ((-s) + 1) • U + U ^ 2) := by
    have h := inv_one_add_inv_smul_of_cube hU3 (neg_ne_zero.mpr hs_pos.ne') hd2_neg.ne
    simpa [inv_neg, neg_smul, sub_eq_add_neg] using h
  refine ⟨hu1, hu2, ?_, ?_⟩
  · rw [hadamardReductionY₁_eq, show Real.sqrt (4 * n : ℕ) = s from rfl, hinv1]
    have hden : s ^ 3 + 1 * s ^ 2 - 4 * s + (-4) = 4 * (n : ℝ) * s + 4 * n - 4 * s - 4 := by
      rw [← hs_sq]; ring
    rw [hden]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, smul_eq_mul, ← hs_sq]
    field_simp [hs_pos.ne', (show s ^ 2 * s + s ^ 2 - 4 * s - 4 ≠ 0 by linarith)]
    ring
  · rw [hadamardReductionY₂_eq, show Real.sqrt (4 * n : ℕ) = s from rfl, hinv2]
    have hden : (-s) ^ 3 + 1 * (-s) ^ 2 - 4 * (-s) + (-4) =
        -(4 * (n : ℝ) * s - 4 * n - 4 * s + 4) := by
      rw [← hs_sq]; ring
    rw [hden]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, smul_eq_mul, ← hs_sq]
    field_simp [hs_pos.ne', (show s ^ 2 * s - s ^ 2 - 4 * s + 4 ≠ 0 by linarith)]
    ring

private theorem case3_pm_perturbation_bound {s : ℝ} (hs : 2 ≤ s)
    {w0 w1 w2 v0 v1 v2 : ℝ}
    (hw0 : w0 = 1 ∨ w0 = -1) (hw1 : w1 = 1 ∨ w1 = -1) (hw2 : w2 = 1 ∨ w2 = -1)
    (hv0 : v0 = 1 ∨ v0 = -1) (hv1 : v1 = 1 ∨ v1 = -1) (hv2 : v2 = 1 ∨ v2 = -1) :
    let a : ℝ := w0 * v0 + w1 * v1 + w2 * v2
    let b : ℝ := w0 * (v0 + v1 + v2) + w1 * (v0 - v1 + v2) + w2 * (v0 + v1 - v2)
    let c : ℝ := w0 * (3 * v0 + v1 + v2) + w1 * (v0 + 3 * v1 - v2) + w2 * (v0 - v1 + 3 * v2)
    |-(s ^ 2 - s - 4) * a + (s - 1) * b - c| ≤ 3 * s ^ 2 - 4 := by
  intro a b c
  have hs2 : 4 ≤ s ^ 2 := by nlinarith
  have hs_quad : 0 ≤ s ^ 2 - 2 * s := by nlinarith
  rcases hw0 with rfl | rfl <;> rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;>
  rcases hv0 with rfl | rfl <;> rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl <;>
  · simp only [a, b, c]
    rw [abs_le]
    constructor <;> linarith

/-- The paper's triangle-inequality upper bound for `t = 3` (Section 3.2.3, L786–790) holds for
all `n ≥ 4`. -/
theorem case3_triangle_bound_lt {n : ℕ} (hn : 4 ≤ n) :
    let s : ℝ := Real.sqrt (4 * n : ℕ)
    (Real.sqrt (4 * n - 3 : ℕ) / s) *
      ((4 * n * s + 8 * n + 2 * s + 10) / (4 * n * s - 4 * n - 4 * s + 4)) - 1 <
      4 / Real.sqrt n := by
  intro s
  have hs_eq : s = 2 * Real.sqrt n := sqrt_four_mul n
  have hs_sq : s ^ 2 = 4 * (n : ℝ) := sq_sqrt_four_mul n
  have h16 : (16 : ℝ) ≤ s ^ 2 := by rw [hs_sq]; exact_mod_cast (by omega : 16 ≤ 4 * n)
  have hs_ge4 : (4 : ℝ) ≤ s := by nlinarith [Real.sqrt_nonneg (4 * n : ℕ)]
  have hs_pos : 0 < s := by linarith
  have hden_pos : 0 < s ^ 3 - s ^ 2 - 4 * s + 4 := by
    have : s ^ 3 - s ^ 2 - 4 * s + 4 = (s - 1) * (s ^ 2 - 4) := by ring
    rw [this]; nlinarith
  have hnum_eq : 4 * (n : ℝ) * s + 8 * n + 2 * s + 10 = s ^ 3 + 2 * s ^ 2 + 2 * s + 10 := by
    have h8 : 8 * (n : ℝ) = 2 * s ^ 2 := by linarith
    have h4s : 4 * (n : ℝ) * s = s ^ 3 := by rw [← hs_sq]; ring
    linarith
  have hden_eq : 4 * (n : ℝ) * s - 4 * n - 4 * s + 4 = s ^ 3 - s ^ 2 - 4 * s + 4 := by
    have h4s : 4 * (n : ℝ) * s = s ^ 3 := by rw [← hs_sq]; ring
    linarith
  have h8s_eq : 4 / Real.sqrt n = 8 / s := by rw [hs_eq]; field_simp [hs_pos.ne']; ring
  rw [hnum_eq, hden_eq, h8s_eq]
  by_cases hn4 : n = 4
  · subst hn4
    have hs4 : s = 4 := by
      simp only [s, show (4 * 4 : ℕ) = 16 by norm_num, Nat.cast_ofNat]
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    rw [hs4]
    have hsqrt13 : Real.sqrt (4 * 4 - 3 : ℕ) < 72 / 19 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  · have hn5 : 5 ≤ n := by omega
    have h20 : (20 : ℝ) ≤ s ^ 2 := by rw [hs_sq]; exact_mod_cast (by omega : 20 ≤ 4 * n)
    have hs_ge44 : (4.4 : ℝ) < s := by nlinarith
    have hrat : Real.sqrt (4 * n - 3 : ℕ) / s < 1 := by
      rw [div_lt_one hs_pos]
      apply Real.sqrt_lt_sqrt (Nat.cast_nonneg _)
      exact_mod_cast (by omega : 4 * n - 3 < 4 * n)
    have hfrac_lt : (s ^ 3 + 2 * s ^ 2 + 2 * s + 10) / (s ^ 3 - s ^ 2 - 4 * s + 4) - 1 <
        8 / s := by
      have heq : (s ^ 3 + 2 * s ^ 2 + 2 * s + 10) / (s ^ 3 - s ^ 2 - 4 * s + 4) - 1 =
          (3 * s ^ 2 + 6 * s + 6) / (s ^ 3 - s ^ 2 - 4 * s + 4) := by
        rw [div_sub_one hden_pos.ne']; congr 1; ring
      rw [heq, div_lt_div_iff₀ hden_pos hs_pos]
      have hpoly : 5 * s ^ 3 - 14 * s ^ 2 - 38 * s + 32 =
          (s - 4.4) * (5 * s ^ 2 + 8 * s - 2.8) + 19.68 := by ring
      have hfac : 0 < (s - 4.4) * (5 * s ^ 2 + 8 * s - 2.8) := by
        apply mul_pos (by linarith)
        nlinarith
      nlinarith
    have hfrac_pos : 0 < (s ^ 3 + 2 * s ^ 2 + 2 * s + 10) / (s ^ 3 - s ^ 2 - 4 * s + 4) := by
      apply div_pos (by nlinarith) hden_pos
    nlinarith

private theorem case3_neg_real_bounds {n : ℕ} (hn : 2 ≤ n) {y : ℝ}
    (hY_hi : |y| ≤ (Real.sqrt (4 * n : ℕ))⁻¹ *
      (1 + (3 * (Real.sqrt (4 * n : ℕ)) ^ 2 - 4) /
        ((Real.sqrt (4 * n : ℕ)) ^ 3 - (Real.sqrt (4 * n : ℕ)) ^ 2 -
          4 * Real.sqrt (4 * n : ℕ) + 4)))
    (hY_lo : (Real.sqrt (4 * n : ℕ))⁻¹ *
      (1 - (3 * (Real.sqrt (4 * n : ℕ)) ^ 2 - 4) /
        ((Real.sqrt (4 * n : ℕ)) ^ 3 - (Real.sqrt (4 * n : ℕ)) ^ 2 -
          4 * Real.sqrt (4 * n : ℕ) + 4)) ≤ |y|) :
    |Real.sqrt (4 * n - 3 : ℕ) * |y| - 1| < 4 / Real.sqrt n ∧
    (6 ≤ n → |Real.sqrt (4 * n - 3 : ℕ) * |y| - 1| < 1) := by
  set s : ℝ := Real.sqrt (4 * n : ℕ)
  set sk : ℝ := Real.sqrt (4 * n - 3 : ℕ)
  have hs_eq : s = 2 * Real.sqrt n := sqrt_four_mul n
  have hs_sq : s ^ 2 = 4 * (n : ℝ) := sq_sqrt_four_mul n
  have h8 : (8 : ℝ) ≤ s ^ 2 := by rw [hs_sq]; exact_mod_cast (by omega : 8 ≤ 4 * n)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 4 * n))
  have hs_gt2 : 2 < s := by nlinarith
  have hsk_pos : 0 < sk := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 4 * n - 3))
  have hsk_lt_s : sk < s := by
    apply Real.sqrt_lt_sqrt (Nat.cast_nonneg _)
    exact_mod_cast (by omega : 4 * n - 3 < 4 * n)
  have hsk_sq : sk ^ 2 = s ^ 2 - 3 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
      Nat.cast_sub (by omega : 3 ≤ 4 * n), Nat.cast_ofNat]
  set den : ℝ := s ^ 3 - s ^ 2 - 4 * s + 4
  have hden_pos : 0 < den := by
    have : den = (s - 1) * (s ^ 2 - 4) := by ring
    rw [this]; nlinarith
  set frac : ℝ := (3 * s ^ 2 - 4) / den
  have hfrac_nn : 0 ≤ frac := div_nonneg (by nlinarith) hden_pos.le
  have hup_lt : sk * |y| - 1 < frac := by
    have hrat : sk * s⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hs_pos]; exact hsk_lt_s
    have h1' : sk * |y| ≤ (sk * s⁻¹) * (1 + frac) := by
      calc sk * |y| ≤ sk * (s⁻¹ * (1 + frac)) := mul_le_mul_of_nonneg_left hY_hi hsk_pos.le
        _ = (sk * s⁻¹) * (1 + frac) := by ring
    have hmul : (sk * s⁻¹) * (1 + frac) < 1 * (1 + frac) :=
      mul_lt_mul_of_pos_right hrat (by linarith)
    linarith
  have hfrac_lt_8s : frac < 8 / s := by
    rw [div_lt_div_iff₀ hden_pos hs_pos]
    have hs_ge : (2.8 : ℝ) < s := by nlinarith
    have hdiff : 8 * den - (3 * s ^ 2 - 4) * s =
        (s - 2.8) * (5 * s ^ 2 + 6 * s - 11.2) + 0.64 := by ring
    have hfac : 0 < (s - 2.8) * (5 * s ^ 2 + 6 * s - 11.2) :=
      mul_pos (by linarith) (by nlinarith)
    linarith
  have h8s_eq : 8 / s = 4 / Real.sqrt n := by
    rw [hs_eq]; field_simp [hs_pos.ne']; ring
  have hfrac_lt1_of_ge6 : 6 ≤ n → frac < 1 := by
    intro hn6
    have h24 : (24 : ℝ) ≤ s ^ 2 := by rw [hs_sq]; exact_mod_cast (by omega : 24 ≤ 4 * n)
    have hs_ge48 : (4.85 : ℝ) < s := by nlinarith
    rw [div_lt_one hden_pos]
    have hpoly : den - (3 * s ^ 2 - 4) = s * (s ^ 2 - 4 * s - 4) + 8 := by ring
    have hquad : 0 < s ^ 2 - 4 * s - 4 := by nlinarith
    have hprod : 0 < s * (s ^ 2 - 4 * s - 4) := mul_pos hs_pos hquad
    linarith
  have hlo_lt_8s : 1 - sk * |y| < 8 / s := by
    by_cases hn6 : n < 6
    · have h8s_gt1 : 1 < 8 / s := by
        rw [one_lt_div hs_pos]
        have h20 : s ^ 2 ≤ 20 := by rw [hs_sq]; exact_mod_cast (by omega : 4 * n ≤ 20)
        nlinarith
      have hnn : 0 ≤ sk * |y| := by positivity
      linarith
    · push Not at hn6
      have h24 : (24 : ℝ) ≤ s ^ 2 := by rw [hs_sq]; exact_mod_cast (by omega : 24 ≤ 4 * n)
      have hs_ge48 : (4.85 : ℝ) < s := by nlinarith
      have hfrac_lt1 : frac < 1 := hfrac_lt1_of_ge6 hn6
      have hsk_ge : s ^ 2 - 3 ≤ s * sk := by
        have : s ^ 2 - 3 = sk ^ 2 := hsk_sq.symm
        rw [this, sq]
        exact mul_le_mul_of_nonneg_right hsk_lt_s.le hsk_pos.le
      have hstep : 1 - 3 / s ^ 2 ≤ sk * s⁻¹ := by
        have heq : 1 - 3 / s ^ 2 = (s ^ 2 - 3) / s ^ 2 := by
          rw [one_sub_div (sq_pos_of_pos hs_pos).ne']
        rw [heq, div_le_iff₀ (sq_pos_of_pos hs_pos)]
        have : sk * s⁻¹ * s ^ 2 = s * sk := by field_simp [hs_pos.ne']
        linarith
      have hprod_ge : (1 - 3 / s ^ 2) * (1 - frac) ≤ sk * |y| := by
        calc (1 - 3 / s ^ 2) * (1 - frac)
            ≤ (sk * s⁻¹) * (1 - frac) := mul_le_mul_of_nonneg_right hstep (by linarith)
          _ = sk * (s⁻¹ * (1 - frac)) := by ring
          _ ≤ sk * |y| := mul_le_mul_of_nonneg_left hY_lo hsk_pos.le
      have hsum_lt : 3 / s ^ 2 + frac < 8 / s := by
        have hsub : 8 / s - 3 / s ^ 2 = (8 * s - 3) / s ^ 2 := by
          field_simp [hs_pos.ne']
        rw [← lt_sub_iff_add_lt', hsub, div_lt_div_iff₀ hden_pos (sq_pos_of_pos hs_pos)]
        have hpoly : (8 * s - 3) * den - (3 * s ^ 2 - 4) * s ^ 2 =
            s ^ 2 * (5 * s ^ 2 - 11 * s - 25) + (44 * s - 12) := by ring
        have hq : 0 < 5 * s ^ 2 - 11 * s - 25 := by nlinarith
        have hp : 0 < s ^ 2 * (5 * s ^ 2 - 11 * s - 25) := mul_pos (sq_pos_of_pos hs_pos) hq
        linarith
      have hprod_nonneg : 0 ≤ (3 / s ^ 2) * frac := mul_nonneg (by positivity) hfrac_nn
      nlinarith
  refine ⟨by rw [abs_lt, ← h8s_eq]; constructor <;> linarith, fun hn6 ↦ ?_⟩
  have hfrac_lt1 : frac < 1 := hfrac_lt1_of_ge6 hn6
  have hlo_pos : 0 < sk * |y| :=
    mul_pos hsk_pos (lt_of_lt_of_le (mul_pos (inv_pos.mpr hs_pos) (by linarith)) hY_lo)
  rw [abs_lt]
  constructor <;> linarith

/-- **Section 3.2.3 (`t = 3`, `Y₁` branch)**: for any `4n × 4n` (`n ≥ 2`) Hadamard matrix `H` with
`blockU = u3NegMatrices 0`, `Y₁ = hadamardReductionY₁` is orthogonal of order `4n - 3` and
satisfies `IsEpsHadamard Y₁ (hadamardDeviation Y₁)`, `hadamardDeviation Y₁ < 4 / √n`, and
`hadamardDeviation Y₁ < 1` for all `n ≥ 6`. -/
theorem case3_neg_Y₁_epsHadamard {n : ℕ} (hn : 2 ≤ n)
    {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ} (hH : H.IsHadamard)
    (hU : blockU (by omega : 3 ≤ 4 * n) H = u3NegMatrices 0) :
    let ht : 3 ≤ 4 * n := by omega
    let Y := hadamardReductionY₁ ht H
    Y ∈ Matrix.orthogonalGroup (Fin (4 * n - 3)) ℝ ∧
      IsEpsHadamard Y (hadamardDeviation Y) ∧
      hadamardDeviation Y < 4 / Real.sqrt n ∧
      (6 ≤ n → hadamardDeviation Y < 1) := by
  intro ht Y
  set s : ℝ := Real.sqrt (4 * n : ℕ)
  set U0 : Matrix (Fin 3) (Fin 3) ℝ := u3NegMatrices 0
  set U0sq : Matrix (Fin 3) (Fin 3) ℝ := U0 ^ 2
  have hs_sq : s ^ 2 = 4 * (n : ℝ) := sq_sqrt_four_mul n
  have h8 : (8 : ℝ) ≤ s ^ 2 := by rw [hs_sq]; exact_mod_cast (by omega : 8 ≤ 4 * n)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 4 * n))
  have hs_gt2 : 2 < s := by nlinarith
  have hU3 : blockU ht H ^ 3 =
      (4 : ℝ) • 1 + (4 : ℝ) • blockU ht H + (-1 : ℝ) • blockU ht H ^ 2 := by
    rw [hU]; exact u3NegMatrices_cube 0
  have hform := case3_neg_formulas hn hU3
  have horth : Y ∈ Matrix.orthogonalGroup (Fin (4 * n - 3)) ℝ := by
    rw [show Y = hadamardReductionY₁ ht H from rfl, hadamardReductionY₁_eq]
    exact orthogonal_schur_add_of_isUnit
      (scaled_fromBlocks_mem_orthogonalGroup (by omega) ht hH) hform.1
  have hpm : ∀ a b, (H a b : ℝ) = 1 ∨ (H a b : ℝ) = -1 := fun a b ↦ by
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem a b) with h | h <;> simp [h]
  have hWpm : ∀ i j, blockW ht H i j = 1 ∨ blockW ht H i j = -1 := fun i j ↦ by
    rw [blockW_apply]; exact hpm _ _
  have hVpm : ∀ i j, blockV ht H i j = 1 ∨ blockV ht H i j = -1 := fun i j ↦ by
    rw [blockV_apply]; exact hpm _ _
  have hk_pos : 0 < 4 * n - 3 := by omega
  have hden_pos : 0 < s ^ 3 - s ^ 2 - 4 * s + 4 := by
    have : s ^ 3 - s ^ 2 - 4 * s + 4 = (s - 1) * (s ^ 2 - 4) := by ring
    rw [this]; nlinarith
  have hentry_bound : ∀ i j : Fin (4 * n - 3),
      |Real.sqrt (4 * n - 3 : ℕ) * |Y i j| - 1| < 4 / Real.sqrt n ∧
      (6 ≤ n → |Real.sqrt (4 * n - 3 : ℕ) * |Y i j| - 1| < 1) := by
    intro i j
    have hYij : Y i j = s⁻¹ * (blockD ht H i j +
        ((-(s ^ 2 - s - 4) * (blockW ht H * blockV ht H) i j +
          (s - 1) * (blockW ht H * U0 * blockV ht H) i j -
          (blockW ht H * U0sq * blockV ht H) i j) /
            (s ^ 3 - s ^ 2 - 4 * s + 4))) := by
      have h1' := congr_fun (congr_fun hform.2.2.1 i) j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, hU,
        ← hs_sq] at h1'
      rw [show Real.sqrt (4 * n : ℕ) = s from rfl] at h1'
      rw [show Y i j = hadamardReductionY₁ ht H i j from rfl, h1']
      change s⁻¹ * (blockD ht H i j -
          (s ^ 2 - s - 4) / (s ^ 2 * s - s ^ 2 - 4 * s + 4) * (blockW ht H * blockV ht H) i j +
          (s - 1) / (s ^ 2 * s - s ^ 2 - 4 * s + 4) * (blockW ht H * U0 * blockV ht H) i j -
          1 / (s ^ 2 * s - s ^ 2 - 4 * s + 4) * (blockW ht H * U0sq * blockV ht H) i j) = _
      have hden_eq : s ^ 2 * s - s ^ 2 - 4 * s + 4 = s ^ 3 - s ^ 2 - 4 * s + 4 := by ring
      rw [hden_eq]
      field_simp [hs_pos.ne', hden_pos.ne']
      ring
    set w0 := blockW ht H i 0
    set w1 := blockW ht H i 1
    set w2 := blockW ht H i 2
    set v0 := blockV ht H 0 j
    set v1 := blockV ht H 1 j
    set v2 := blockV ht H 2 j
    have hWV : (blockW ht H * blockV ht H) i j = w0 * v0 + w1 * v1 + w2 * v2 := by
      simp [Matrix.mul_apply, Fin.sum_univ_three, w0, w1, w2, v0, v1, v2]
    have hWUV : (blockW ht H * U0 * blockV ht H) i j =
        w0 * (v0 + v1 + v2) + w1 * (v0 - v1 + v2) + w2 * (v0 + v1 - v2) := by
      simp [Matrix.mul_apply, Fin.sum_univ_three, U0, u3NegMatrices, u3NegInt, mat3,
        w0, w1, w2, v0, v1, v2]
      ring
    have hWU2V : (blockW ht H * U0sq * blockV ht H) i j =
        w0 * (3 * v0 + v1 + v2) + w1 * (v0 + 3 * v1 - v2) + w2 * (v0 - v1 + 3 * v2) := by
      simp [Matrix.mul_apply, U0sq, pow_two, Fin.sum_univ_three, U0, u3NegMatrices, u3NegInt,
        mat3, w0, w1, w2, v0, v1, v2]
      ring
    have hnum_le :
        |-(s ^ 2 - s - 4) * (blockW ht H * blockV ht H) i j +
          (s - 1) * (blockW ht H * U0 * blockV ht H) i j -
          (blockW ht H * U0sq * blockV ht H) i j| ≤ 3 * s ^ 2 - 4 := by
      rw [hWV, hWUV, hWU2V]
      exact case3_pm_perturbation_bound hs_gt2.le
        (hWpm i 0) (hWpm i 1) (hWpm i 2) (hVpm 0 j) (hVpm 1 j) (hVpm 2 j)
    set δ : ℝ :=
      (-(s ^ 2 - s - 4) * (blockW ht H * blockV ht H) i j +
        (s - 1) * (blockW ht H * U0 * blockV ht H) i j -
        (blockW ht H * U0sq * blockV ht H) i j) /
        (s ^ 3 - s ^ 2 - 4 * s + 4)
    have hδ_le : |δ| ≤ (3 * s ^ 2 - 4) / (s ^ 3 - s ^ 2 - 4 * s + 4) := by
      rw [abs_div, abs_of_pos hden_pos]
      exact div_le_div_of_nonneg_right hnum_le hden_pos.le
    have hD_abs : |blockD ht H i j| = 1 := by
      rcases hpm (splitBlockEquiv ht (.inr i)) (splitBlockEquiv ht (.inr j)) with h | h <;>
        simp [blockD_apply, h]
    have hY_hi : |Y i j| ≤ s⁻¹ * (1 + (3 * s ^ 2 - 4) / (s ^ 3 - s ^ 2 - 4 * s + 4)) := by
      rw [hYij, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
      exact mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (by rw [hD_abs]; linarith)) (inv_nonneg.mpr hs_pos.le)
    have hY_lo : s⁻¹ * (1 - (3 * s ^ 2 - 4) / (s ^ 3 - s ^ 2 - 4 * s + 4)) ≤ |Y i j| := by
      rw [hYij, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hs_pos.le)
      have htri := abs_sub_abs_le_abs_sub (blockD ht H i j) (-δ)
      rw [sub_neg_eq_add, abs_neg, hD_abs] at htri
      linarith
    exact case3_neg_real_bounds hn hY_hi hY_lo
  refine ⟨horth, isEpsHadamard_hadamardDeviation horth, ?_, fun hn6 ↦ ?_⟩
  · rw [hadamardDeviation_lt_iff hk_pos]; exact fun i j ↦ (hentry_bound i j).1
  · rw [hadamardDeviation_lt_iff hk_pos]; exact fun i j ↦ (hentry_bound i j).2 hn6

/-- Witness showing that for `t = 3` and `n = 4` (`4n = 16`, `k = 13`) on the Sylvester Hadamard
matrix `H₁₆` (whose top-left `3 × 3` block is `u3NegMatrices 0`), both reduced matrices `Y₁` and
`Y₂` violate the strict `ε < 1` condition of Definition `ch6:defH` (`1 < hadamardDeviation Y₁`
and `1 < hadamardDeviation Y₂`), clarifying why `ε < 1` is proved for `n ≥ 6`. -/
theorem case3_n4_deviation_gt_one_witness :
    ∃ H : Matrix (Fin 16) (Fin 16) ℤ,
      H.IsHadamard ∧
      blockU (by omega : 3 ≤ 4 * 4) H = u3NegMatrices 0 ∧
      1 < hadamardDeviation (hadamardReductionY₁ (by omega : 3 ≤ 4 * 4) H) ∧
      1 < hadamardDeviation (hadamardReductionY₂ (by omega : 3 ≤ 4 * 4) H) := by
  let H : Matrix (Fin 16) (Fin 16) ℤ := Matrix.sylvesterHadamard ℤ 4
  have hH : H.IsHadamard := Matrix.isHadamard_sylvesterHadamard ℤ 4
  have hspL0 : splitBlockEquiv (by omega : 3 ≤ 4 * 4) (.inl 0) = 0 :=
    Fin.ext (by rw [splitBlockEquiv_inl_val]; rfl)
  have hspL1 : splitBlockEquiv (by omega : 3 ≤ 4 * 4) (.inl 1) = 1 :=
    Fin.ext (by rw [splitBlockEquiv_inl_val]; rfl)
  have hspL2 : splitBlockEquiv (by omega : 3 ≤ 4 * 4) (.inl 2) = 2 :=
    Fin.ext (by rw [splitBlockEquiv_inl_val]; rfl)
  have hspR2 : splitBlockEquiv (by omega : 3 ≤ 4 * 4) (.inr 2) = 5 :=
    Fin.ext (by rw [splitBlockEquiv_inr_val]; rfl)
  have hspR6 : splitBlockEquiv (by omega : 3 ≤ 4 * 4) (.inr 6) = 9 :=
    Fin.ext (by rw [splitBlockEquiv_inr_val]; rfl)
  have hspR1 : splitBlockEquiv (by omega : 3 ≤ 4 * 4) (.inr 1) = 4 :=
    Fin.ext (by rw [splitBlockEquiv_inr_val]; rfl)
  have hspR5 : splitBlockEquiv (by omega : 3 ≤ 4 * 4) (.inr 5) = 8 :=
    Fin.ext (by rw [splitBlockEquiv_inr_val]; rfl)
  have hH_vals :
      H 0 0 = 1 ∧ H 0 1 = 1 ∧ H 0 2 = 1 ∧
      H 1 0 = 1 ∧ H 1 1 = -1 ∧ H 1 2 = 1 ∧
      H 2 0 = 1 ∧ H 2 1 = 1 ∧ H 2 2 = -1 ∧
      H 5 0 = 1 ∧ H 5 1 = -1 ∧ H 5 2 = 1 ∧
      H 0 9 = 1 ∧ H 1 9 = -1 ∧ H 2 9 = 1 ∧ H 5 9 = -1 ∧
      H 4 0 = 1 ∧ H 4 1 = 1 ∧ H 4 2 = 1 ∧
      H 0 8 = 1 ∧ H 1 8 = 1 ∧ H 2 8 = 1 ∧ H 4 8 = 1 := by
    simp only [H, Matrix.sylvesterHadamard_apply, Finset.prod_range_succ, Finset.prod_range_zero]
    decide
  have hU : blockU (by omega : 3 ≤ 4 * 4) H = u3NegMatrices 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blockU_apply, u3NegMatrices, u3NegInt, mat3, hspL0, hspL1, hspL2, hH_vals]
  have hforms := case3_neg_formulas (n := 4) (by omega) (by rw [hU]; exact u3NegMatrices_cube 0)
  have hs4 : Real.sqrt (4 * 4 : ℕ) = 4 := by
    rw [show (4 * 4 : ℕ) = 16 by norm_num, Nat.cast_ofNat,
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  have hsqrt13 : (18 / 5 : ℝ) < Real.sqrt (4 * 4 - 3 : ℕ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  refine ⟨H, hH, hU, ?_, ?_⟩
  · have h26 : hadamardReductionY₁ (by omega : 3 ≤ 4 * 4) H 2 6 = -5 / 9 := by
      have hval := congr_fun (congr_fun hforms.2.2.1 2) 6
      rw [hval, hs4]
      simp [blockD_apply, blockW_apply, blockV_apply, blockU_apply, hspL0, hspL1, hspL2,
        hspR2, hspR6, Matrix.mul_apply, pow_two, Fin.sum_univ_three, hH_vals]
      norm_num
    have hle := abs_sqrt_mul_abs_sub_one_le_hadamardDeviation
      (hadamardReductionY₁ (by omega : 3 ≤ 4 * 4) H) 2 6
    rw [h26, abs_of_neg (by norm_num : (-5 / 9 : ℝ) < 0)] at hle
    have hpos : 0 < Real.sqrt (4 * 4 - 3 : ℕ) * -(-5 / 9 : ℝ) - 1 := by linarith
    rw [abs_of_pos hpos] at hle
    linarith
  · have h15 : hadamardReductionY₂ (by omega : 3 ≤ 4 * 4) H 1 5 = 3 / 5 := by
      have hval := congr_fun (congr_fun hforms.2.2.2 1) 5
      rw [hval, hs4]
      simp [blockD_apply, blockW_apply, blockV_apply, blockU_apply, hspL0, hspL1, hspL2,
        hspR1, hspR5, Matrix.mul_apply, pow_two, Fin.sum_univ_three, hH_vals]
      norm_num
    have hle := abs_sqrt_mul_abs_sub_one_le_hadamardDeviation
      (hadamardReductionY₂ (by omega : 3 ≤ 4 * 4) H) 1 5
    rw [h15, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)] at hle
    have hpos : 0 < Real.sqrt (4 * 4 - 3 : ℕ) * (3 / 5 : ℝ) - 1 := by linarith
    rw [abs_of_pos hpos] at hle
    linarith

end Case3Bounds

/-! ### Theorem `ch6:epsathm`: Unified `t = 1, 2, 3` Construction -/

section TheoremEpsAthm

/-- The Theorem `ch6:epsathm` constant `ρ_t`: `1 / 2` for `t = 1`, `2` for `t = 2`,
and `4` for `t = 3`. -/
noncomputable def rhoCoeff (t : ℕ) : ℝ :=
  if t = 1 then 1 / 2 else if t = 2 then 2 else 4

@[simp] theorem rhoCoeff_one : rhoCoeff 1 = 1 / 2 := by simp [rhoCoeff]
@[simp] theorem rhoCoeff_two : rhoCoeff 2 = 2 := by simp [rhoCoeff]
@[simp] theorem rhoCoeff_three : rhoCoeff 3 = 4 := by simp [rhoCoeff]

/-- **Theorem `ch6:epsathm`**: for `t ∈ {1, 2, 3}`, `n ≥ 1`, and any real `4n × 4n` Hadamard
matrix `H`, there exists a real orthogonal `(4n - t) × (4n - t)` matrix `Y` satisfying
`IsEpsHadamard Y (hadamardDeviation Y)` with `hadamardDeviation Y < rhoCoeff t / √n`, and
moreover `hadamardDeviation Y < 1` whenever `t ∈ {1, 2}`, `n = 1`, or `6 ≤ n`. -/
theorem exists_epsHadamard_four_mul_sub {n t : ℕ} (hn : 0 < n)
    (ht : t = 1 ∨ t = 2 ∨ t = 3)
    {H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ} (hH : H.IsHadamard) :
    ∃ Y : Matrix (Fin (4 * n - t)) (Fin (4 * n - t)) ℝ,
      IsEpsHadamard Y (hadamardDeviation Y) ∧
      hadamardDeviation Y < rhoCoeff t / Real.sqrt n ∧
      ((t = 1 ∨ t = 2 ∨ n = 1 ∨ 6 ≤ n) → hadamardDeviation Y < 1) := by
  rcases ht with rfl | rfl | rfl
  · obtain ⟨H', hH', hU⟩ := exists_hadamard_topLeft_one hn hH
    have h1 := case1_Y₁_epsHadamard hn hH' hU
    refine ⟨hadamardReductionY₁ (by omega) H', h1.2.1, ?_, fun _ ↦ h1.2.2.2⟩
    rw [rhoCoeff_one, div_div]
    exact h1.2.2.1
  · obtain ⟨H', hH', hU⟩ := exists_hadamard_topLeft_two hn hH
    have h2 := case2_pos_Y₁_epsHadamard hn hH' hU
    refine ⟨hadamardReductionY₁ (by omega) H', h2.2.1, ?_, fun _ ↦ h2.2.2.2⟩
    simpa [rhoCoeff_two] using h2.2.2.1
  · by_cases hn1 : n = 1
    · subst hn1
      refine ⟨(1 : Matrix (Fin (4 * 1 - 3)) (Fin (4 * 1 - 3)) ℝ), ?_, ?_, fun _ ↦ ?_⟩
      · exact isEpsHadamard_hadamardDeviation (one_mem _)
      · have hdev : hadamardDeviation (1 : Matrix (Fin (4 * 1 - 3)) (Fin (4 * 1 - 3)) ℝ) = 0 := by
          have hle : hadamardDeviation (1 : Matrix (Fin (4 * 1 - 3)) (Fin (4 * 1 - 3)) ℝ) ≤ 0 := by
            rw [hadamardDeviation_le_iff (by omega)]
            intro i j; fin_cases i; fin_cases j; simp
          exact le_antisymm hle (hadamardDeviation_nonneg _)
        rw [hdev, rhoCoeff_three]
        norm_num
      · have hle : hadamardDeviation (1 : Matrix (Fin (4 * 1 - 3)) (Fin (4 * 1 - 3)) ℝ) ≤ 0 := by
          rw [hadamardDeviation_le_iff (by omega)]
          intro i j; fin_cases i; fin_cases j; simp
        linarith
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨H', hH', hU⟩ := exists_hadamard_topLeft_three hn hH
      have h3 := case3_neg_Y₁_epsHadamard hn2 hH' hU
      refine ⟨hadamardReductionY₁ (by omega) H', h3.2.1, ?_, fun hcond ↦ ?_⟩
      · simpa [rhoCoeff_three] using h3.2.2.1
      · rcases hcond with h | h | h | h
        · omega
        · omega
        · exact absurd h hn1
        · exact h3.2.2.2 h

end TheoremEpsAthm

end Papers.arxiv_2507_07028
