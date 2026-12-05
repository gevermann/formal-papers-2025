module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Daniela Cojocaru, Renaud
   Vilmart, "The decohered ZX-calculus", arXiv:2508.04296, https://arxiv.org/abs/2508.04296.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04296.DecZX.MatrixArrows

/-!
# Block Matrices, Scalable Bialgebra, and Matrix-Arrow Addition Rules

This module establishes the block-matrix combinators over `ZMod 2` and scalable structural laws
supporting Proposition 6 (`prop:matrules`, `main.tex:366-371`):
- Block matrix operations `stackRows`, `stackCols`, `blockDiag` over `ZMod 2`.
- Scalable block-splitting laws (`gDiscard_add`, `gStateOne_add`, `gUniform_add`,
  `rZeroState_add`, `rZeroEffect_add`, `rShift_add_block`).
- Coassociativity (`gCopy_assoc`), tensor decomposition (`gCopy_par`), scalable bialgebra
  (`rXor_gCopy`), discard absorption (`rXor_gDiscard`), and matrix-arrow XOR / addition rules
  (`matArrow_rXor`, `matArrow_add`).
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix NNReal

namespace DecZX

open scoped Papers.arxiv_2508_04296.DecZX

/-! ### Block matrix operations over `ZMod 2` -/

/-- Vertical concatenation (row stacking) of two `ZMod 2` matrices with the same column count. -/
@[expose] def stackRows {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (B : Matrix (Fin m₂) (Fin n) (ZMod 2)) : Matrix (Fin (m₁ + m₂)) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if hi : i.val < m₁ then A ⟨i.val, hi⟩ j else B ⟨i.val - m₁, by omega⟩ j

/-- Horizontal concatenation (column stacking) of two `ZMod 2` matrices with the same row count. -/
@[expose] def stackCols {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin m) (Fin n₂) (ZMod 2)) : Matrix (Fin m) (Fin (n₁ + n₂)) (ZMod 2) :=
  Matrix.of fun i j ↦ if hj : j.val < n₁ then A i ⟨j.val, hj⟩ else B i ⟨j.val - n₁, by omega⟩

/-- Block-diagonal matrix `diag(A, B)` over `ZMod 2`. -/
@[expose] def blockDiag {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin m₂) (Fin n₂) (ZMod 2)) : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) (ZMod 2) :=
  stackRows (stackCols A 0) (stackCols 0 B)

theorem stackRows_apply {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (B : Matrix (Fin m₂) (Fin n) (ZMod 2)) (i : Fin (m₁ + m₂)) (j : Fin n) :
    stackRows A B i j =
      if hi : i.val < m₁ then A ⟨i.val, hi⟩ j else B ⟨i.val - m₁, by omega⟩ j := by rfl

theorem stackCols_apply {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin m) (Fin n₂) (ZMod 2)) (i : Fin m) (j : Fin (n₁ + n₂)) :
    stackCols A B i j =
      if hj : j.val < n₁ then A i ⟨j.val, hj⟩ else B i ⟨j.val - n₁, by omega⟩ := by rfl

theorem blockDiag_apply {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin m₂) (Fin n₂) (ZMod 2)) (i : Fin (m₁ + m₂)) (j : Fin (n₁ + n₂)) :
    blockDiag A B i j =
      if hi : i.val < m₁ then
        if hj : j.val < n₁ then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < n₁ then 0 else B ⟨i.val - m₁, by omega⟩ ⟨j.val - n₁, by omega⟩ := by
  simp only [blockDiag, stackRows_apply, stackCols_apply, Matrix.zero_apply]

theorem stackRows_castAdd {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (B : Matrix (Fin m₂) (Fin n) (ZMod 2)) (i : Fin m₁) (j : Fin n) :
    stackRows A B (Fin.castAdd m₂ i) j = A i j := by
  simp [stackRows, i.isLt]

theorem stackRows_natAdd {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (B : Matrix (Fin m₂) (Fin n) (ZMod 2)) (i : Fin m₂) (j : Fin n) :
    stackRows A B (Fin.natAdd m₁ i) j = B i j := by
  simp [stackRows]

theorem stackCols_castAdd {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin m) (Fin n₂) (ZMod 2)) (i : Fin m) (j : Fin n₁) :
    stackCols A B i (Fin.castAdd n₂ j) = A i j := by
  simp [stackCols, j.isLt]

theorem stackCols_natAdd {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin m) (Fin n₂) (ZMod 2)) (i : Fin m) (j : Fin n₂) :
    stackCols A B i (Fin.natAdd n₁ j) = B i j := by
  simp [stackCols]

theorem stackRows_mul {m₁ m₂ k n : ℕ} (A : Matrix (Fin m₁) (Fin k) (ZMod 2))
    (B : Matrix (Fin m₂) (Fin k) (ZMod 2)) (C : Matrix (Fin k) (Fin n) (ZMod 2)) :
    stackRows A B * C = stackRows (A * C) (B * C) := by
  ext i j
  simp only [Matrix.mul_apply, stackRows, Matrix.of_apply]
  split_ifs <;> rfl

theorem mul_stackCols {m k n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin k) (ZMod 2))
    (B : Matrix (Fin k) (Fin n₁) (ZMod 2)) (C : Matrix (Fin k) (Fin n₂) (ZMod 2)) :
    A * stackCols B C = stackCols (A * B) (A * C) := by
  ext i j
  simp only [Matrix.mul_apply, stackCols, Matrix.of_apply]
  split_ifs <;> rfl

theorem stackCols_eq_mul_blockDiag {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin m) (Fin n₂) (ZMod 2)) :
    stackCols A B = stackCols (1 : Matrix (Fin m) (Fin m) (ZMod 2)) 1 * blockDiag A B := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_add, stackCols_castAdd, stackCols_natAdd, blockDiag,
    stackRows_castAdd, stackRows_natAdd, Matrix.one_apply]
  by_cases hj : j.val < n₁
  · have hj' : j = Fin.castAdd n₂ ⟨j.val, hj⟩ := Fin.ext rfl
    rw [hj']
    simp only [stackCols_castAdd, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hj' : j = Fin.natAdd n₁ ⟨j.val - n₁, by omega⟩ := Fin.ext (by simp; omega)
    rw [hj']
    simp only [stackCols_natAdd, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim

theorem blockDiag_one (m n : ℕ) :
    blockDiag (1 : Matrix (Fin m) (Fin m) (ZMod 2)) (1 : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
  ext i j
  simp only [blockDiag, stackRows, stackCols, Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply]
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · simp only [hi, hj, ↓reduceDIte, Fin.ext_iff]
  · simp only [hi, hj, ↓reduceDIte]
    have hne : i ≠ j := fun h ↦ hj (by rw [← h]; exact hi)
    simp [hne]
  · simp only [hi, hj, ↓reduceDIte]
    have hne : i ≠ j := fun h ↦ hi (by rw [h]; exact hj)
    simp [hne]
  · simp only [hi, hj, ↓reduceDIte]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.val - m, by omega⟩ : Fin n) ≠ ⟨j.val - m, by omega⟩ := by
        intro h; apply hij; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      simp [hij, hne]

theorem sumPerm_val {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b))
    (k : Fin (a + b)) :
    (sumPerm σ τ k).val =
      if hk : k.val < a then (σ ⟨k.val, hk⟩).val
      else a + (τ ⟨k.val - a, by omega⟩).val := by
  by_cases hk : k.val < a
  · have hk' : k = Fin.castAdd b ⟨k.val, hk⟩ := Fin.ext rfl
    conv_lhs => rw [hk', sumPerm_castAdd]
    simp [hk]
  · have hk' : k = Fin.natAdd a ⟨k.val - a, by omega⟩ := Fin.ext (by simp; omega)
    conv_lhs => rw [hk', sumPerm_natAdd]
    simp [hk]

namespace DiagramEq

/-! ### Scalable block-splitting rules -/

theorem gDiscard_add (a b : ℕ) :
    gDiscard (a + b) ≋ castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard a) (gDiscard b)) := by
  induction b with
  | zero => exact symm (par_empty_right (gDiscard a))
  | succ b ih =>
    have h1 := castDiag_cong (rfl : (a + b) + 1 = a + (b + 1)) (by omega : 0 + 0 = 0)
      (par_cong ih (refl (gSpider 1 0 1)))
    have hL : castDiag (rfl : (a + b) + 1 = a + (b + 1)) (by omega : 0 + 0 = 0)
          (par (castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard a) (gDiscard b)))
            (gSpider 1 0 1)) =
        castDiag (rfl : (a + b) + 1 = a + (b + 1)) (by omega : (0 + 0) + 0 = 0)
          (par (par (gDiscard a) (gDiscard b)) (gSpider 1 0 1)) := by
      have h := castDiag_par (rfl : a + b = a + b) (by omega : 0 + 0 = 0) (rfl : 1 = 1)
        (rfl : 0 = 0) (par (gDiscard a) (gDiscard b)) (gSpider 1 0 1)
      change castDiag rfl _ _ = par (castDiag rfl _ _) (gSpider 1 0 1) at h
      rw [← h, castDiag_comp]
    have hR : castDiag rfl (by omega : 0 + 0 = 0)
          (par (gDiscard a) (castDiag rfl (by omega : 0 + 0 = 0)
            (par (gDiscard b) (gSpider 1 0 1)))) =
        castDiag rfl (by omega : 0 + (0 + 0) = 0)
          (par (gDiscard a) (par (gDiscard b) (gSpider 1 0 1))) := by
      have h := castDiag_par (rfl : a = a) (rfl : 0 = 0) (rfl : b + 1 = b + 1)
        (by omega : 0 + 0 = 0) (gDiscard a) (par (gDiscard b) (gSpider 1 0 1))
      change castDiag rfl _ _ = par (gDiscard a) (castDiag rfl _ _) at h
      rw [← h, castDiag_comp]
    rw [hL] at h1
    have hass := castDiag_cong (rfl : (a + b) + 1 = a + (b + 1)) (by omega : (0 + 0) + 0 = 0)
      (par_assoc (gDiscard a) (gDiscard b) (gSpider 1 0 1))
    rw [castDiag_comp, ← hR] at hass
    exact trans h1 hass

theorem gStateOne_add (a b : ℕ) :
    gStateOne (a + b) ≋ castDiag (by omega : 0 + 0 = 0) rfl (par (gStateOne a) (gStateOne b)) := by
  induction b with
  | zero => exact symm (par_empty_right (gStateOne a))
  | succ b ih =>
    have h1 := castDiag_cong (by omega : 0 + 0 = 0) (rfl : (a + b) + 1 = a + (b + 1))
      (par_cong ih (refl (gSpider 0 1 1)))
    have hL : castDiag (by omega : 0 + 0 = 0) (rfl : (a + b) + 1 = a + (b + 1))
          (par (castDiag (by omega : 0 + 0 = 0) rfl (par (gStateOne a) (gStateOne b)))
            (gSpider 0 1 1)) =
        castDiag (by omega : (0 + 0) + 0 = 0) (rfl : (a + b) + 1 = a + (b + 1))
          (par (par (gStateOne a) (gStateOne b)) (gSpider 0 1 1)) := by
      have h := castDiag_par (by omega : 0 + 0 = 0) (rfl : a + b = a + b) (rfl : 0 = 0)
        (rfl : 1 = 1) (par (gStateOne a) (gStateOne b)) (gSpider 0 1 1)
      change castDiag _ rfl _ = par (castDiag _ rfl _) (gSpider 0 1 1) at h
      rw [← h, castDiag_comp]
    have hR : castDiag (by omega : 0 + 0 = 0) rfl
          (par (gStateOne a) (castDiag (by omega : 0 + 0 = 0) rfl
            (par (gStateOne b) (gSpider 0 1 1)))) =
        castDiag (by omega : 0 + (0 + 0) = 0) rfl
          (par (gStateOne a) (par (gStateOne b) (gSpider 0 1 1))) := by
      have h := castDiag_par (rfl : 0 = 0) (rfl : a = a) (by omega : 0 + 0 = 0)
        (rfl : b + 1 = b + 1) (gStateOne a) (par (gStateOne b) (gSpider 0 1 1))
      change castDiag _ rfl _ = par (gStateOne a) (castDiag _ rfl _) at h
      rw [← h, castDiag_comp]
    rw [hL] at h1
    have hass := castDiag_cong (by omega : (0 + 0) + 0 = 0) (rfl : (a + b) + 1 = a + (b + 1))
      (par_assoc (gStateOne a) (gStateOne b) (gSpider 0 1 1))
    rw [castDiag_comp, ← hR] at hass
    exact trans h1 hass

theorem gUniform_add (a b : ℕ) :
    gUniform (a + b) ≋ castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform a) (gUniform b)) := by
  rw [gUniform_eq_scaleDiag, gUniform_eq_scaleDiag, gUniform_eq_scaleDiag]
  calc scaleDiag ((2 : ℝ≥0) ^ (a + b)) (gStateOne (a + b))
      ≋ scaleDiag ((2 : ℝ≥0) ^ (a + b))
          (castDiag (by omega : 0 + 0 = 0) rfl (par (gStateOne a) (gStateOne b))) :=
        scaleDiag_cong _ (gStateOne_add a b)
    _ = castDiag (by omega : 0 + 0 = 0) rfl
          (scaleDiag ((2 : ℝ≥0) ^ a * (2 : ℝ≥0) ^ b) (par (gStateOne a) (gStateOne b))) := by
        rw [pow_add, scaleDiag_cast]
    _ ≋ castDiag (by omega : 0 + 0 = 0) rfl
          (scaleDiag ((2 : ℝ≥0) ^ a) (scaleDiag ((2 : ℝ≥0) ^ b)
            (par (gStateOne a) (gStateOne b)))) :=
        castDiag_cong _ rfl (symm (scaleDiag_mul _ _ _))
    _ ≋ castDiag (by omega : 0 + 0 = 0) rfl
          (scaleDiag ((2 : ℝ≥0) ^ a)
            (par (gStateOne a) (scaleDiag ((2 : ℝ≥0) ^ b) (gStateOne b)))) :=
        castDiag_cong _ rfl (scaleDiag_cong _ (symm (scaleDiag_par_right _ _ _)))
    _ ≋ castDiag (by omega : 0 + 0 = 0) rfl
          (par (scaleDiag ((2 : ℝ≥0) ^ a) (gStateOne a))
            (scaleDiag ((2 : ℝ≥0) ^ b) (gStateOne b))) :=
        castDiag_cong _ rfl (symm (scaleDiag_par_left _ _ _))

theorem rZeroState_add (a b : ℕ) :
    rZeroState (a + b) ≋
      castDiag (by omega : 0 + 0 = 0) rfl (par (rZeroState a) (rZeroState b)) := by
  induction b with
  | zero => exact symm (par_empty_right (rZeroState a))
  | succ b ih =>
    have h1 := castDiag_cong (by omega : 0 + 0 = 0) (rfl : (a + b) + 1 = a + (b + 1))
      (par_cong ih (refl (rSpider 0 1 Prob.zero)))
    have hL : castDiag (by omega : 0 + 0 = 0) (rfl : (a + b) + 1 = a + (b + 1))
          (par (castDiag (by omega : 0 + 0 = 0) rfl (par (rZeroState a) (rZeroState b)))
            (rSpider 0 1 Prob.zero)) =
        castDiag (by omega : (0 + 0) + 0 = 0) (rfl : (a + b) + 1 = a + (b + 1))
          (par (par (rZeroState a) (rZeroState b)) (rSpider 0 1 Prob.zero)) := by
      have h := castDiag_par (by omega : 0 + 0 = 0) (rfl : a + b = a + b) (rfl : 0 = 0)
        (rfl : 1 = 1) (par (rZeroState a) (rZeroState b)) (rSpider 0 1 Prob.zero)
      change castDiag _ rfl _ = par (castDiag _ rfl _) (rSpider 0 1 Prob.zero) at h
      rw [← h, castDiag_comp]
    have hR : castDiag (by omega : 0 + 0 = 0) rfl
          (par (rZeroState a) (castDiag (by omega : 0 + 0 = 0) rfl
            (par (rZeroState b) (rSpider 0 1 Prob.zero)))) =
        castDiag (by omega : 0 + (0 + 0) = 0) rfl
          (par (rZeroState a) (par (rZeroState b) (rSpider 0 1 Prob.zero))) := by
      have h := castDiag_par (rfl : 0 = 0) (rfl : a = a) (by omega : 0 + 0 = 0)
        (rfl : b + 1 = b + 1) (rZeroState a) (par (rZeroState b) (rSpider 0 1 Prob.zero))
      change castDiag _ rfl _ = par (rZeroState a) (castDiag _ rfl _) at h
      rw [← h, castDiag_comp]
    rw [hL] at h1
    have hass := castDiag_cong (by omega : (0 + 0) + 0 = 0) (rfl : (a + b) + 1 = a + (b + 1))
      (par_assoc (rZeroState a) (rZeroState b) (rSpider 0 1 Prob.zero))
    rw [castDiag_comp, ← hR] at hass
    exact trans h1 hass

theorem rZeroEffect_add (a b : ℕ) :
    rZeroEffect (a + b) ≋
      castDiag rfl (by omega : 0 + 0 = 0) (par (rZeroEffect a) (rZeroEffect b)) := by
  induction b with
  | zero => exact symm (par_empty_right (rZeroEffect a))
  | succ b ih =>
    have h1 := castDiag_cong (rfl : (a + b) + 1 = a + (b + 1)) (by omega : 0 + 0 = 0)
      (par_cong ih (refl (rSpider 1 0 Prob.zero)))
    have hL : castDiag (rfl : (a + b) + 1 = a + (b + 1)) (by omega : 0 + 0 = 0)
          (par (castDiag rfl (by omega : 0 + 0 = 0) (par (rZeroEffect a) (rZeroEffect b)))
            (rSpider 1 0 Prob.zero)) =
        castDiag (rfl : (a + b) + 1 = a + (b + 1)) (by omega : (0 + 0) + 0 = 0)
          (par (par (rZeroEffect a) (rZeroEffect b)) (rSpider 1 0 Prob.zero)) := by
      have h := castDiag_par (rfl : a + b = a + b) (by omega : 0 + 0 = 0) (rfl : 1 = 1)
        (rfl : 0 = 0) (par (rZeroEffect a) (rZeroEffect b)) (rSpider 1 0 Prob.zero)
      change castDiag rfl _ _ = par (castDiag rfl _ _) (rSpider 1 0 Prob.zero) at h
      rw [← h, castDiag_comp]
    have hR : castDiag rfl (by omega : 0 + 0 = 0)
          (par (rZeroEffect a) (castDiag rfl (by omega : 0 + 0 = 0)
            (par (rZeroEffect b) (rSpider 1 0 Prob.zero)))) =
        castDiag rfl (by omega : 0 + (0 + 0) = 0)
          (par (rZeroEffect a) (par (rZeroEffect b) (rSpider 1 0 Prob.zero))) := by
      have h := castDiag_par (rfl : a = a) (rfl : 0 = 0) (rfl : b + 1 = b + 1)
        (by omega : 0 + 0 = 0) (rZeroEffect a) (par (rZeroEffect b) (rSpider 1 0 Prob.zero))
      change castDiag rfl _ _ = par (rZeroEffect a) (castDiag rfl _ _) at h
      rw [← h, castDiag_comp]
    rw [hL] at h1
    have hass := castDiag_cong (rfl : (a + b) + 1 = a + (b + 1)) (by omega : (0 + 0) + 0 = 0)
      (par_assoc (rZeroEffect a) (rZeroEffect b) (rSpider 1 0 Prob.zero))
    rw [castDiag_comp, ← hR] at hass
    exact trans h1 hass

theorem rShift_add_block {a b : ℕ} (x : QubitBasis a) (y : QubitBasis b) :
    rShift ((splitBasis a b).symm (x, y)) ≋ par (rShift x) (rShift y) := by
  induction b with
  | zero =>
    have hx : (splitBasis a 0).symm (x, y) = x := by
      funext i; rw [splitBasis_symm_apply_lt _ _ _ i.isLt]; rfl
    rw [hx]
    exact symm (par_empty_right (rShift x))
  | succ b ih =>
    set y1 : QubitBasis b := (splitBasis b 1 y).1
    set y2 : QubitBasis 1 := (splitBasis b 1 y).2
    have hsp1 : (splitBasis (a + b) 1 ((splitBasis a (b + 1)).symm (x, y))).1 =
        (splitBasis a b).symm (x, y1) := by
      funext i
      rw [splitBasis_apply_fst]
      have hval : (Fin.castAdd 1 i).val = i.val := Fin.val_castAdd 1 i
      by_cases hi : i.val < a
      · rw [splitBasis_symm_apply_lt _ _ _ hi,
          splitBasis_symm_apply_lt _ _ _ (by omega)]
        congr 1
      · rw [splitBasis_symm_apply_ge _ _ _ (by omega),
          splitBasis_symm_apply_ge _ _ _ (by omega)]
        simp only [y1, splitBasis_apply_fst]
        congr 1
    have hsp2 : (splitBasis (a + b) 1 ((splitBasis a (b + 1)).symm (x, y))).2 0 = y2 0 := by
      rw [splitBasis_apply_snd]
      have hval : (Fin.natAdd (a + b) (0 : Fin 1)).val = a + b := by simp
      rw [splitBasis_symm_apply_ge _ _ _ (by omega)]
      simp only [y2, splitBasis_apply_snd]
      congr 1; exact Fin.ext (by simp)
    have h1 := trans (par_cong (ih y1) (refl (rSpider 1 1 (Prob.ofBit (y2 0)))))
      (par_assoc (rShift x) (rShift y1) (rSpider 1 1 (Prob.ofBit (y2 0))))
    change par (rShift (splitBasis (a + b) 1 ((splitBasis a (b + 1)).symm (x, y))).1)
        (rSpider 1 1 (Prob.ofBit
          ((splitBasis (a + b) 1 ((splitBasis a (b + 1)).symm (x, y))).2 0))) ≋
      castDiag (Nat.add_assoc a b 1).symm (Nat.add_assoc a b 1).symm
        (par (rShift x) (par (rShift y1) (rSpider 1 1 (Prob.ofBit (y2 0)))))
    rw [hsp1, hsp2]
    exact h1

/-- Discarding both outputs of `gCopy n` equals `gDiscard n`. -/
theorem gCopy_gDiscard_both (n : ℕ) :
    seq (gCopy n) (castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gDiscard n))) ≋
      gDiscard n := by
  have h1 : par (gDiscard n) (gDiscard n) ≋
      seq (par (gDiscard n) (idDiag n)) (par empty (gDiscard n)) :=
    trans (par_cong (symm (seq_id_right _)) (symm (seq_id_left _)))
      (symm (interchange _ _ _ _))
  have h1c := castDiag_cong rfl (by omega : 0 + 0 = 0) h1
  rw [castDiag_seq rfl (Nat.zero_add n) (by omega : 0 + 0 = 0)] at h1c
  have h2 : seq (castDiag rfl (Nat.zero_add n) (par (gDiscard n) (idDiag n)))
      (castDiag (Nat.zero_add n) (by omega : 0 + 0 = 0) (par empty (gDiscard n))) ≋
      seq (castDiag rfl (Nat.zero_add n) (par (gDiscard n) (idDiag n))) (gDiscard n) :=
    seq_cong (refl _) (par_empty_left (gDiscard n))
  calc seq (gCopy n) (castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gDiscard n)))
      ≋ seq (gCopy n) (seq (castDiag rfl (Nat.zero_add n) (par (gDiscard n) (idDiag n)))
          (gDiscard n)) := seq_cong (refl _) (trans h1c h2)
    _ ≋ seq (seq (gCopy n) (castDiag rfl (Nat.zero_add n) (par (gDiscard n) (idDiag n))))
          (gDiscard n) := symm (seq_assoc _ _ _)
    _ ≋ seq (idDiag n) (gDiscard n) := seq_cong (gCopy_gDiscard_left n) (refl _)
    _ ≋ gDiscard n := seq_id_left _

/-! ### Coassociativity, tensoring, and scalable bialgebra -/

/-- Coassociativity of `n`-qubit green copy. -/
theorem gCopy_assoc (n : ℕ) :
    seq (gCopy n) (par (gCopy n) (idDiag n)) ≋
      castDiag rfl (Nat.add_assoc n n n).symm (seq (gCopy n) (par (idDiag n) (gCopy n))) := by
  induction n with
  | zero => exact refl _
  | succ n ih =>
    let PL : DecZX (((n + n) + n) + (2 + 1)) (((n + 1) + (n + 1)) + (n + 1)) :=
      seq (midSwapBlock (n + n) n 2 1) (par (midSwapBlock n n 1 1) (idDiag (n + 1)))
    let PR : DecZX ((n + (n + n)) + (1 + 2)) ((n + 1) + ((n + 1) + (n + 1))) :=
      seq (midSwapBlock n (n + n) 1 2) (par (idDiag (n + 1)) (midSwapBlock n n 1 1))
    have hL_fact :
        seq (gCopy (n + 1)) (par (gCopy (n + 1)) (idDiag (n + 1))) ≋
        seq (par (seq (gCopy n) (par (gCopy n) (idDiag n)))
            (seq (gSpider 1 2 1) (par (gSpider 1 2 1) wire))) PL := by
      have hid : idDiag (n + 1) ≋ par (idDiag n) wire :=
        trans (symm (idDiag_add n 1)) (par_cong (refl (idDiag n)) idDiag_one)
      have hpar : par (gCopy (n + 1)) (idDiag (n + 1)) ≋
          seq (par (par (gCopy n) (gSpider 1 2 1)) (par (idDiag n) wire))
            (par (midSwapBlock n n 1 1) (idDiag (n + 1))) :=
        calc par (gCopy (n + 1)) (idDiag (n + 1))
            ≋ par (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1))
                (seq (par (idDiag n) wire) (idDiag (n + 1))) :=
              par_cong (gCopy_succ_eq n) (trans hid (symm (seq_id_right _)))
          _ ≋ seq (par (par (gCopy n) (gSpider 1 2 1)) (par (idDiag n) wire))
                (par (midSwapBlock n n 1 1) (idDiag (n + 1))) := symm (interchange _ _ _ _)
      calc seq (gCopy (n + 1)) (par (gCopy (n + 1)) (idDiag (n + 1)))
          ≋ seq (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1))
              (seq (par (par (gCopy n) (gSpider 1 2 1)) (par (idDiag n) wire))
                (par (midSwapBlock n n 1 1) (idDiag (n + 1)))) :=
            seq_cong (gCopy_succ_eq n) hpar
        _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
              (seq (seq (midSwapBlock n n 1 1)
                  (par (par (gCopy n) (gSpider 1 2 1)) (par (idDiag n) wire)))
                (par (midSwapBlock n n 1 1) (idDiag (n + 1)))) :=
            trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _)))
        _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
              (seq (seq (par (par (gCopy n) (idDiag n)) (par (gSpider 1 2 1) wire))
                  (midSwapBlock (n + n) n 2 1))
                (par (midSwapBlock n n 1 1) (idDiag (n + 1)))) :=
            seq_cong (refl _) (seq_cong
              (symm (midSwapBlock_nat (gCopy n) (idDiag n) (gSpider 1 2 1) wire)) (refl _))
        _ ≋ seq (seq (par (gCopy n) (gSpider 1 2 1))
                (par (par (gCopy n) (idDiag n)) (par (gSpider 1 2 1) wire))) PL :=
            trans (seq_cong (refl _) (seq_assoc _ _ _)) (symm (seq_assoc _ _ _))
        _ ≋ seq (par (seq (gCopy n) (par (gCopy n) (idDiag n)))
              (seq (gSpider 1 2 1) (par (gSpider 1 2 1) wire))) PL :=
            seq_cong (interchange _ _ _ _) (refl _)
    have hR_fact :
        seq (gCopy (n + 1)) (par (idDiag (n + 1)) (gCopy (n + 1))) ≋
        seq (par (seq (gCopy n) (par (idDiag n) (gCopy n)))
            (seq (gSpider 1 2 1) (par wire (gSpider 1 2 1)))) PR := by
      have hid : idDiag (n + 1) ≋ par (idDiag n) wire :=
        trans (symm (idDiag_add n 1)) (par_cong (refl (idDiag n)) idDiag_one)
      have hpar : par (idDiag (n + 1)) (gCopy (n + 1)) ≋
          seq (par (par (idDiag n) wire) (par (gCopy n) (gSpider 1 2 1)))
            (par (idDiag (n + 1)) (midSwapBlock n n 1 1)) :=
        calc par (idDiag (n + 1)) (gCopy (n + 1))
            ≋ par (seq (par (idDiag n) wire) (idDiag (n + 1)))
                (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1)) :=
              par_cong (trans hid (symm (seq_id_right _))) (gCopy_succ_eq n)
          _ ≋ seq (par (par (idDiag n) wire) (par (gCopy n) (gSpider 1 2 1)))
                (par (idDiag (n + 1)) (midSwapBlock n n 1 1)) := symm (interchange _ _ _ _)
      calc seq (gCopy (n + 1)) (par (idDiag (n + 1)) (gCopy (n + 1)))
          ≋ seq (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1))
              (seq (par (par (idDiag n) wire) (par (gCopy n) (gSpider 1 2 1)))
                (par (idDiag (n + 1)) (midSwapBlock n n 1 1))) :=
            seq_cong (gCopy_succ_eq n) hpar
        _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
              (seq (seq (midSwapBlock n n 1 1)
                  (par (par (idDiag n) wire) (par (gCopy n) (gSpider 1 2 1))))
                (par (idDiag (n + 1)) (midSwapBlock n n 1 1))) :=
            trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _)))
        _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
              (seq (seq (par (par (idDiag n) (gCopy n)) (par wire (gSpider 1 2 1)))
                  (midSwapBlock n (n + n) 1 2))
                (par (idDiag (n + 1)) (midSwapBlock n n 1 1))) :=
            seq_cong (refl _) (seq_cong
              (symm (midSwapBlock_nat (idDiag n) (gCopy n) wire (gSpider 1 2 1))) (refl _))
        _ ≋ seq (seq (par (gCopy n) (gSpider 1 2 1))
                (par (par (idDiag n) (gCopy n)) (par wire (gSpider 1 2 1)))) PR :=
            trans (seq_cong (refl _) (seq_assoc _ _ _)) (symm (seq_assoc _ _ _))
        _ ≋ seq (par (seq (gCopy n) (par (idDiag n) (gCopy n)))
              (seq (gSpider 1 2 1) (par wire (gSpider 1 2 1)))) PR :=
            seq_cong (interchange _ _ _ _) (refl _)
    have hperm : PL ≋
        castDiag (by omega : (n + (n + n)) + (1 + 2) = ((n + n) + n) + (2 + 1))
          (Nat.add_assoc (n + 1) (n + 1) (n + 1)).symm PR := by
      let h1 : ((n + n) + n) + (2 + 1) = ((n + n) + 2) + (n + 1) := by omega
      let h2 : ((n + n) + 2) + (n + 1) = ((n + 1) + (n + 1)) + (n + 1) := by omega
      let h3 : (n + (n + n)) + (1 + 2) = (n + 1) + ((n + n) + 2) := by omega
      let h4 : (n + 1) + ((n + n) + 2) = (n + 1) + ((n + 1) + (n + 1)) := by omega
      let h5 : (n + (n + n)) + (1 + 2) = ((n + n) + n) + (2 + 1) := by omega
      have hPL : PL ≋ castDiag rfl (h1.trans h2)
          (permDiag (((finCongr h1).trans
              ((sumPerm (midSwapPerm n n 1 1) (1 : Equiv.Perm (Fin (n + 1)))).trans
                (finCongr h1).symm)) * midSwapPerm (n + n) n 2 1)) :=
        trans (seq_cong (midSwapBlock_eq_permDiag (n + n) n 2 1)
            (trans (par_cong (midSwapBlock_eq_permDiag n n 1 1) (symm (perm_id (n + 1))))
              (permDiag_par_cast (by omega : (n + n) + (1 + 1) = (n + 1) + (n + 1)) rfl
                (midSwapPerm n n 1 1) (1 : Equiv.Perm (Fin (n + 1))))))
          (permDiag_seq_cast h1 h2 (midSwapPerm (n + n) n 2 1)
            (sumPerm (midSwapPerm n n 1 1) (1 : Equiv.Perm (Fin (n + 1)))))
      have hPR : PR ≋ castDiag rfl (h3.trans h4)
          (permDiag (((finCongr h3).trans
              ((sumPerm (1 : Equiv.Perm (Fin (n + 1))) (midSwapPerm n n 1 1)).trans
                (finCongr h3).symm)) * midSwapPerm n (n + n) 1 2)) :=
        trans (seq_cong (midSwapBlock_eq_permDiag n (n + n) 1 2)
            (trans (par_cong (symm (perm_id (n + 1))) (midSwapBlock_eq_permDiag n n 1 1))
              (permDiag_par_cast rfl (by omega : (n + n) + (1 + 1) = (n + 1) + (n + 1))
                (1 : Equiv.Perm (Fin (n + 1))) (midSwapPerm n n 1 1))))
          (permDiag_seq_cast h3 h4 (midSwapPerm n (n + n) 1 2)
            (sumPerm (1 : Equiv.Perm (Fin (n + 1))) (midSwapPerm n n 1 1)))
      have hPRc : castDiag h5 (Nat.add_assoc (n + 1) (n + 1) (n + 1)).symm PR ≋
          castDiag rfl (h1.trans h2)
            (permDiag ((finCongr h5).symm.trans
              ((((finCongr h3).trans
                ((sumPerm (1 : Equiv.Perm (Fin (n + 1))) (midSwapPerm n n 1 1)).trans
                  (finCongr h3).symm)) * midSwapPerm n (n + n) 1 2).trans
                (finCongr h5)))) := by
        have h := castDiag_cong h5 (Nat.add_assoc (n + 1) (n + 1) (n + 1)).symm hPR
        rw [castDiag_comp] at h
        refine trans h ?_
        have hcast : castDiag h5
              ((h3.trans h4).trans (Nat.add_assoc (n + 1) (n + 1) (n + 1)).symm)
              (permDiag (((finCongr h3).trans
                ((sumPerm (1 : Equiv.Perm (Fin (n + 1))) (midSwapPerm n n 1 1)).trans
                  (finCongr h3).symm)) * midSwapPerm n (n + n) 1 2)) =
            castDiag rfl (h1.trans h2) (castDiag h5 h5 (permDiag (((finCongr h3).trans
              ((sumPerm (1 : Equiv.Perm (Fin (n + 1))) (midSwapPerm n n 1 1)).trans
                (finCongr h3).symm)) * midSwapPerm n (n + n) 1 2))) := by
          rw [castDiag_comp]
        rw [hcast, castDiag_permDiag_eq]
        exact refl _
      have heq :
          ((finCongr h1).trans
              ((sumPerm (midSwapPerm n n 1 1) (1 : Equiv.Perm (Fin (n + 1)))).trans
                (finCongr h1).symm)) * midSwapPerm (n + n) n 2 1 =
          (finCongr h5).symm.trans
            ((((finCongr h3).trans
              ((sumPerm (1 : Equiv.Perm (Fin (n + 1))) (midSwapPerm n n 1 1)).trans
                (finCongr h3).symm)) * midSwapPerm n (n + n) 1 2).trans (finCongr h5)) := by
        ext i
        have hi : i.val < 3 * n + 3 := by have := i.isLt; omega
        change ((finCongr h1).symm (sumPerm (midSwapPerm n n 1 1) (1 : Equiv.Perm (Fin (n + 1)))
          (finCongr h1 (midSwapPerm (n + n) n 2 1 i)))).val =
          (finCongr h5 ((finCongr h3).symm
            (sumPerm (1 : Equiv.Perm (Fin (n + 1))) (midSwapPerm n n 1 1)
              (finCongr h3 (midSwapPerm n (n + n) 1 2 ((finCongr h5).symm i)))))).val
        conv_lhs => rw [finCongr_symm, finCongr_apply, Fin.val_cast, sumPerm_val]
        conv_rhs =>
          rw [finCongr_apply, Fin.val_cast, finCongr_symm, finCongr_apply, Fin.val_cast,
            sumPerm_val]
        have ha : (finCongr h1 (midSwapPerm (n + n) n 2 1 i)).val =
            (midSwapPerm (n + n) n 2 1 i).val := by rw [finCongr_apply, Fin.val_cast]
        have ha' := midSwapPerm_apply (n + n) n 2 1 i
        have hb : (finCongr h3 (midSwapPerm n (n + n) 1 2 ((finCongr h5).symm i))).val =
            (midSwapPerm n (n + n) 1 2 ((finCongr h5).symm i)).val := by
          rw [finCongr_apply, Fin.val_cast]
        have hb' := midSwapPerm_apply n (n + n) 1 2 ((finCongr h5).symm i)
        have hc : ((finCongr h5).symm i).val = i.val := by
          rw [finCongr_symm, finCongr_apply, Fin.val_cast]
        by_cases hlt1 : (finCongr h1 (midSwapPerm (n + n) n 2 1 i)).val < (n + n) + (1 + 1) <;>
          by_cases hlt2 : (finCongr h3 (midSwapPerm n (n + n) 1 2 ((finCongr h5).symm i))).val <
            n + 1 <;>
          simp only [hlt1, hlt2, ↓reduceDIte, midSwapPerm_apply, Equiv.Perm.one_apply] <;>
          grind (splits := 20)
      rw [heq] at hPL
      exact trans hPL (symm hPRc)
    have hpar_eq :
        par (seq (gCopy n) (par (gCopy n) (idDiag n)))
          (seq (gSpider 1 2 1) (par (gSpider 1 2 1) wire)) ≋
        castDiag rfl (by omega : (n + (n + n)) + (1 + 2) = ((n + n) + n) + (2 + 1))
          (par (seq (gCopy n) (par (idDiag n) (gCopy n)))
            (seq (gSpider 1 2 1) (par wire (gSpider 1 2 1)))) := by
      have hg1 : seq (gSpider 1 2 1) (par (gSpider 1 2 1) wire) ≋
          castDiag rfl (by omega : 1 + 2 = 2 + 1)
            (seq (gSpider 1 2 1) (par wire (gSpider 1 2 1))) := by
        have h := gSpider_copy_assoc
        have hcast : seq (gSpider 1 2 1) (castDiag rfl (by omega : 1 + 2 = 2 + 1)
            (par wire (gSpider 1 2 1))) =
          castDiag rfl (by omega : 1 + 2 = 2 + 1)
            (seq (gSpider 1 2 1) (par wire (gSpider 1 2 1))) :=
          (castDiag_seq rfl rfl (by omega : 1 + 2 = 2 + 1) _ _).symm
        rw [hcast] at h
        exact h
      have h := par_cong ih hg1
      have hc := castDiag_par (rfl : n = n) (Nat.add_assoc n n n).symm (rfl : 1 = 1)
        (by omega : 1 + 2 = 2 + 1)
        (seq (gCopy n) (par (idDiag n) (gCopy n))) (seq (gSpider 1 2 1) (par wire (gSpider 1 2 1)))
      rw [← hc] at h
      exact h
    calc seq (gCopy (n + 1)) (par (gCopy (n + 1)) (idDiag (n + 1)))
        ≋ seq (par (seq (gCopy n) (par (gCopy n) (idDiag n)))
            (seq (gSpider 1 2 1) (par (gSpider 1 2 1) wire))) PL := hL_fact
      _ ≋ seq (castDiag rfl (by omega : (n + (n + n)) + (1 + 2) = ((n + n) + n) + (2 + 1))
              (par (seq (gCopy n) (par (idDiag n) (gCopy n)))
                (seq (gSpider 1 2 1) (par wire (gSpider 1 2 1)))))
            (castDiag (by omega : (n + (n + n)) + (1 + 2) = ((n + n) + n) + (2 + 1))
              (Nat.add_assoc (n + 1) (n + 1) (n + 1)).symm PR) :=
          seq_cong hpar_eq hperm
      _ ≋ castDiag rfl (Nat.add_assoc (n + 1) (n + 1) (n + 1)).symm
            (seq (par (seq (gCopy n) (par (idDiag n) (gCopy n)))
              (seq (gSpider 1 2 1) (par wire (gSpider 1 2 1)))) PR) := by
          rw [← castDiag_seq rfl (by omega : (n + (n + n)) + (1 + 2) = ((n + n) + n) + (2 + 1))
            (Nat.add_assoc (n + 1) (n + 1) (n + 1)).symm]
          exact refl _
      _ ≋ castDiag rfl (Nat.add_assoc (n + 1) (n + 1) (n + 1)).symm
            (seq (gCopy (n + 1)) (par (idDiag (n + 1)) (gCopy (n + 1)))) :=
          castDiag_cong rfl _ (symm hR_fact)

/-- Block decomposition of `gCopy (a + b)` into `gCopy a ⊗ gCopy b` followed by a middle swap. -/
theorem gCopy_par (a b : ℕ) :
    gCopy (a + b) ≋ seq (par (gCopy a) (gCopy b)) (midSwapBlock a a b b) := by
  induction b with
  | zero =>
    have hms := symm (midSwapBlock_zero_c a a 0)
    have h := seq_cong (refl (par (gCopy a) empty)) hms
    rw [seq_castDiag_id_right] at h
    have heq : castDiag rfl (by omega : (a + a) + (0 + 0) = (a + 0) + (a + 0))
        (seq (par (gCopy a) empty) (idDiag ((a + a) + 0))) ≋ gCopy a :=
      trans (castDiag_cong rfl _ (seq_id_right _)) (par_empty_right (gCopy a))
    exact trans (symm heq) h
  | succ b ih =>
    have hL : gCopy ((a + b) + 1) ≋
        seq (par (par (gCopy a) (gCopy b)) (gSpider 1 2 1))
          (seq (par (midSwapBlock a a b b) (idDiag 2)) (midSwapBlock (a + b) (a + b) 1 1)) := by
      calc gCopy ((a + b) + 1)
          ≋ seq (par (gCopy (a + b)) (gSpider 1 2 1)) (midSwapBlock (a + b) (a + b) 1 1) :=
            gCopy_succ_eq (a + b)
        _ ≋ seq (par (seq (par (gCopy a) (gCopy b)) (midSwapBlock a a b b))
              (seq (gSpider 1 2 1) (idDiag 2))) (midSwapBlock (a + b) (a + b) 1 1) :=
            seq_cong (par_cong ih (symm (seq_id_right _))) (refl _)
        _ ≋ seq (seq (par (par (gCopy a) (gCopy b)) (gSpider 1 2 1))
              (par (midSwapBlock a a b b) (idDiag 2))) (midSwapBlock (a + b) (a + b) 1 1) :=
            seq_cong (symm (interchange _ _ _ _)) (refl _)
        _ ≋ seq (par (par (gCopy a) (gCopy b)) (gSpider 1 2 1))
              (seq (par (midSwapBlock a a b b) (idDiag 2)) (midSwapBlock (a + b) (a + b) 1 1)) :=
            seq_assoc _ _ _
    have hR : seq (par (gCopy a) (gCopy (b + 1))) (midSwapBlock a a (b + 1) (b + 1)) ≋
        seq (par (gCopy a) (par (gCopy b) (gSpider 1 2 1)))
          (seq (par (idDiag (a + a)) (midSwapBlock b b 1 1))
            (midSwapBlock a a (b + 1) (b + 1))) := by
      calc seq (par (gCopy a) (gCopy (b + 1))) (midSwapBlock a a (b + 1) (b + 1))
          ≋ seq (par (seq (gCopy a) (idDiag (a + a)))
              (seq (par (gCopy b) (gSpider 1 2 1)) (midSwapBlock b b 1 1)))
              (midSwapBlock a a (b + 1) (b + 1)) :=
            seq_cong (par_cong (symm (seq_id_right _)) (gCopy_succ_eq b)) (refl _)
        _ ≋ seq (seq (par (gCopy a) (par (gCopy b) (gSpider 1 2 1)))
              (par (idDiag (a + a)) (midSwapBlock b b 1 1)))
              (midSwapBlock a a (b + 1) (b + 1)) :=
            seq_cong (symm (interchange _ _ _ _)) (refl _)
        _ ≋ seq (par (gCopy a) (par (gCopy b) (gSpider 1 2 1)))
              (seq (par (idDiag (a + a)) (midSwapBlock b b 1 1))
                (midSwapBlock a a (b + 1) (b + 1))) :=
            seq_assoc _ _ _
    have hperm :
        seq (par (midSwapBlock a a b b) (idDiag 2)) (midSwapBlock (a + b) (a + b) 1 1) ≋
        castDiag (Nat.add_assoc (a + a) (b + b) 2).symm rfl
          (seq (par (idDiag (a + a)) (midSwapBlock b b 1 1))
            (midSwapBlock a a (b + 1) (b + 1))) := by
      let h1 : ((a + a) + (b + b)) + 2 = ((a + b) + (a + b)) + (1 + 1) := by omega
      let h2 : ((a + b) + (a + b)) + (1 + 1) = (a + (b + 1)) + (a + (b + 1)) := by omega
      let h3 : (a + a) + ((b + b) + 2) = (a + a) + ((b + 1) + (b + 1)) := by omega
      let h4 : (a + a) + ((b + 1) + (b + 1)) = (a + (b + 1)) + (a + (b + 1)) := by omega
      let h5 : (a + a) + ((b + b) + 2) = ((a + a) + (b + b)) + 2 := (Nat.add_assoc _ _ _).symm
      have hPL : seq (par (midSwapBlock a a b b) (idDiag 2)) (midSwapBlock (a + b) (a + b) 1 1) ≋
          castDiag rfl (h1.trans h2)
            (permDiag (((finCongr h1).trans
                ((midSwapPerm (a + b) (a + b) 1 1).trans (finCongr h1).symm)) *
              sumPerm (midSwapPerm a a b b) (1 : Equiv.Perm (Fin 2)))) :=
        trans (seq_cong
            (trans (par_cong (midSwapBlock_eq_permDiag a a b b) (symm (perm_id 2)))
              (permDiag_par_cast (by omega : (a + a) + (b + b) = (a + b) + (a + b)) rfl
                (midSwapPerm a a b b) (1 : Equiv.Perm (Fin 2))))
            (midSwapBlock_eq_permDiag (a + b) (a + b) 1 1))
          (permDiag_seq_cast h1 h2 (sumPerm (midSwapPerm a a b b) (1 : Equiv.Perm (Fin 2)))
            (midSwapPerm (a + b) (a + b) 1 1))
      have hPR : seq (par (idDiag (a + a)) (midSwapBlock b b 1 1))
            (midSwapBlock a a (b + 1) (b + 1)) ≋
          castDiag rfl (h3.trans h4)
            (permDiag (((finCongr h3).trans
                ((midSwapPerm a a (b + 1) (b + 1)).trans (finCongr h3).symm)) *
              sumPerm (1 : Equiv.Perm (Fin (a + a))) (midSwapPerm b b 1 1))) :=
        trans (seq_cong
            (trans (par_cong (symm (perm_id (a + a))) (midSwapBlock_eq_permDiag b b 1 1))
              (permDiag_par_cast rfl (by omega : (b + b) + (1 + 1) = (b + 1) + (b + 1))
                (1 : Equiv.Perm (Fin (a + a))) (midSwapPerm b b 1 1)))
            (midSwapBlock_eq_permDiag a a (b + 1) (b + 1)))
          (permDiag_seq_cast h3 h4 (sumPerm (1 : Equiv.Perm (Fin (a + a))) (midSwapPerm b b 1 1))
            (midSwapPerm a a (b + 1) (b + 1)))
      have hPRc : castDiag h5 rfl
            (seq (par (idDiag (a + a)) (midSwapBlock b b 1 1))
              (midSwapBlock a a (b + 1) (b + 1))) ≋
          castDiag rfl (h1.trans h2)
            (permDiag ((finCongr h5).symm.trans
              ((((finCongr h3).trans
                ((midSwapPerm a a (b + 1) (b + 1)).trans (finCongr h3).symm)) *
                sumPerm (1 : Equiv.Perm (Fin (a + a))) (midSwapPerm b b 1 1)).trans
                (finCongr h5)))) := by
        have h := castDiag_cong h5 rfl hPR
        rw [castDiag_comp] at h
        refine trans h ?_
        have hcast : castDiag h5 (h3.trans h4)
              (permDiag (((finCongr h3).trans
                ((midSwapPerm a a (b + 1) (b + 1)).trans (finCongr h3).symm)) *
                sumPerm (1 : Equiv.Perm (Fin (a + a))) (midSwapPerm b b 1 1))) =
            castDiag rfl (h1.trans h2) (castDiag h5 h5 (permDiag (((finCongr h3).trans
              ((midSwapPerm a a (b + 1) (b + 1)).trans (finCongr h3).symm)) *
              sumPerm (1 : Equiv.Perm (Fin (a + a))) (midSwapPerm b b 1 1)))) := by
          rw [castDiag_comp]
        rw [hcast, castDiag_permDiag_eq]
        exact refl _
      have heq :
          ((finCongr h1).trans
              ((midSwapPerm (a + b) (a + b) 1 1).trans (finCongr h1).symm)) *
            sumPerm (midSwapPerm a a b b) (1 : Equiv.Perm (Fin 2)) =
          (finCongr h5).symm.trans
            ((((finCongr h3).trans
              ((midSwapPerm a a (b + 1) (b + 1)).trans (finCongr h3).symm)) *
              sumPerm (1 : Equiv.Perm (Fin (a + a))) (midSwapPerm b b 1 1)).trans
              (finCongr h5)) := by
        ext i
        have hi : i.val < 2 * a + 2 * b + 2 := by have := i.isLt; omega
        change ((finCongr h1).symm (midSwapPerm (a + b) (a + b) 1 1
          (finCongr h1 (sumPerm (midSwapPerm a a b b) (1 : Equiv.Perm (Fin 2)) i)))).val =
          (finCongr h5 ((finCongr h3).symm (midSwapPerm a a (b + 1) (b + 1)
            (finCongr h3 (sumPerm (1 : Equiv.Perm (Fin (a + a))) (midSwapPerm b b 1 1)
              ((finCongr h5).symm i)))))).val
        conv_lhs =>
          rw [finCongr_symm, finCongr_apply, Fin.val_cast, midSwapPerm_apply,
            finCongr_apply, Fin.val_cast, sumPerm_val]
        conv_rhs =>
          rw [finCongr_apply, Fin.val_cast, finCongr_symm, finCongr_apply, Fin.val_cast,
            midSwapPerm_apply, finCongr_apply, Fin.val_cast, sumPerm_val]
        have hc : ((finCongr h5).symm i).val = i.val := by
          rw [finCongr_symm, finCongr_apply, Fin.val_cast]
        by_cases hlt1 : i.val < (a + a) + (b + b) <;>
          by_cases hlt2 : ((finCongr h5).symm i).val < a + a <;>
          simp only [hlt1, hlt2, ↓reduceDIte, midSwapPerm_apply, Equiv.Perm.one_apply] <;>
          grind (splits := 20)
      rw [heq] at hPL
      exact trans hPL (symm hPRc)
    have hstep :
        seq (castDiag (Nat.add_assoc a b 1).symm (Nat.add_assoc (a + a) (b + b) 2).symm
            (par (gCopy a) (par (gCopy b) (gSpider 1 2 1))))
          (castDiag (Nat.add_assoc (a + a) (b + b) 2).symm rfl
            (seq (par (idDiag (a + a)) (midSwapBlock b b 1 1))
              (midSwapBlock a a (b + 1) (b + 1)))) =
        castDiag (Nat.add_assoc a b 1).symm rfl
          (seq (par (gCopy a) (par (gCopy b) (gSpider 1 2 1)))
            (seq (par (idDiag (a + a)) (midSwapBlock b b 1 1))
              (midSwapBlock a a (b + 1) (b + 1)))) :=
      (castDiag_seq (Nat.add_assoc a b 1).symm (Nat.add_assoc (a + a) (b + b) 2).symm rfl _ _).symm
    calc gCopy ((a + b) + 1)
        ≋ seq (par (par (gCopy a) (gCopy b)) (gSpider 1 2 1))
            (seq (par (midSwapBlock a a b b) (idDiag 2)) (midSwapBlock (a + b) (a + b) 1 1)) := hL
      _ ≋ seq (castDiag (Nat.add_assoc a b 1).symm (Nat.add_assoc (a + a) (b + b) 2).symm
              (par (gCopy a) (par (gCopy b) (gSpider 1 2 1))))
            (castDiag (Nat.add_assoc (a + a) (b + b) 2).symm rfl
              (seq (par (idDiag (a + a)) (midSwapBlock b b 1 1))
                (midSwapBlock a a (b + 1) (b + 1)))) :=
          seq_cong (par_assoc (gCopy a) (gCopy b) (gSpider 1 2 1)) hperm
      _ = castDiag (Nat.add_assoc a b 1).symm rfl
            (seq (par (gCopy a) (par (gCopy b) (gSpider 1 2 1)))
              (seq (par (idDiag (a + a)) (midSwapBlock b b 1 1))
                (midSwapBlock a a (b + 1) (b + 1)))) := hstep
      _ ≋ castDiag (Nat.add_assoc a b 1).symm rfl
            (seq (par (gCopy a) (gCopy (b + 1))) (midSwapBlock a a (b + 1) (b + 1))) :=
          castDiag_cong _ rfl (symm hR)

/-- Scalable bialgebra law between `rXor n` and `gCopy n`. -/
theorem rXor_gCopy (n : ℕ) :
    seq (rXor n) (gCopy n) ≋
      seq (par (gCopy n) (gCopy n)) (seq (midSwapBlock n n n n) (par (rXor n) (rXor n))) := by
  induction n with
  | zero =>
    calc seq empty empty
        ≋ empty := seq_id_left empty
      _ ≋ seq empty (seq (idDiag 0) empty) :=
          symm (trans (seq_id_left _) (seq_id_left _))
      _ ≋ seq (par empty empty) (seq (midSwapBlock 0 0 0 0) (par empty empty)) :=
          seq_cong (symm (par_empty_left empty))
            (seq_cong (symm (midSwapBlock_zero_c 0 0 0)) (symm (par_empty_left empty)))
  | succ n ih =>
    have hb1 : seq (rSpider 2 1 Prob.zero) (gSpider 1 2 1) ≋
        seq (par (gSpider 1 2 1) (gSpider 1 2 1))
          (seq (midSwapBlock 1 1 1 1) (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))) := by
      have hmid1 : midSwapBlock 1 1 1 1 ≋
          castDiag (by omega : 1 + (2 + 1) = 2 + 2) (by omega : 1 + (2 + 1) = 2 + 2)
            (par wire (par swap wire)) := by
        rw [midSwapBlock_eq_par]
        have hsw : swapBlock 1 1 ≋ swap := by
          have heq : swapBlockPerm 1 1 = Equiv.swap (0 : Fin 2) 1 := by decide
          change permDiag (swapBlockPerm 1 1) ≋ swap
          rw [heq]; exact perm_swap
        exact castDiag_cong _ _ (par_cong idDiag_one (par_cong hsw idDiag_one))
      exact trans b1 (seq_cong (refl _) (seq_cong (symm hmid1) (refl _)))
    let P_L : DecZX (((n + n) + 2) + ((n + n) + 2)) (((n + n) + 2) + ((n + n) + 2)) :=
      seq (midSwapBlock (n + n) 2 (n + n) 2)
        (seq (par (midSwapBlock n n n n) (midSwapBlock 1 1 1 1))
          (midSwapBlock (n + n) (n + n) 2 2))
    let P_R : DecZX (((n + n) + 2) + ((n + n) + 2)) (((n + n) + 2) + ((n + n) + 2)) :=
      seq (par (midSwapBlock n n 1 1) (midSwapBlock n n 1 1))
        (seq (midSwapBlock (n + 1) (n + 1) (n + 1) (n + 1))
          (par (midSwapBlock n 1 n 1) (midSwapBlock n 1 n 1)))
    have hperm : P_L ≋ P_R := by
      let h1 : ((n + n) + 2) + ((n + n) + 2) = ((n + n) + (n + n)) + (2 + 2) := by omega
      let h2 : ((n + n) + 2) + ((n + n) + 2) = ((n + 1) + (n + 1)) + ((n + 1) + (n + 1)) := by omega
      have hPL : P_L ≋
          permDiag (((finCongr h1).trans ((midSwapPerm (n + n) (n + n) 2 2).trans
            (finCongr h1).symm)) *
            (((finCongr h1).trans ((sumPerm (midSwapPerm n n n n) (midSwapPerm 1 1 1 1)).trans
              (finCongr h1).symm)) * midSwapPerm (n + n) 2 (n + n) 2)) := by
        have h12 := trans (seq_cong (midSwapBlock_eq_permDiag (n + n) 2 (n + n) 2)
            (trans (par_cong (midSwapBlock_eq_permDiag n n n n) (midSwapBlock_eq_permDiag 1 1 1 1))
              (permDiag_par_cast rfl rfl (midSwapPerm n n n n) (midSwapPerm 1 1 1 1))))
          (permDiag_seq_cast h1 rfl (midSwapPerm (n + n) 2 (n + n) 2)
            (sumPerm (midSwapPerm n n n n) (midSwapPerm 1 1 1 1)))
        exact trans (symm (seq_assoc _ _ _))
          (trans (seq_cong h12 (midSwapBlock_eq_permDiag (n + n) (n + n) 2 2))
            (permDiag_seq_cast h1 h1.symm _ (midSwapPerm (n + n) (n + n) 2 2)))
      have hPR : P_R ≋
          permDiag (((finCongr h2).trans
              ((sumPerm (midSwapPerm n 1 n 1) (midSwapPerm n 1 n 1)).trans (finCongr h2).symm)) *
            (((finCongr h2).trans ((midSwapPerm (n + 1) (n + 1) (n + 1) (n + 1)).trans
              (finCongr h2).symm)) *
              sumPerm (midSwapPerm n n 1 1) (midSwapPerm n n 1 1))) := by
        have h12 := trans (seq_cong
            (trans (par_cong (midSwapBlock_eq_permDiag n n 1 1) (midSwapBlock_eq_permDiag n n 1 1))
              (permDiag_par_cast (by omega : (n + n) + (1 + 1) = (n + 1) + (n + 1))
                (by omega : (n + n) + (1 + 1) = (n + 1) + (n + 1))
                (midSwapPerm n n 1 1) (midSwapPerm n n 1 1)))
            (midSwapBlock_eq_permDiag (n + 1) (n + 1) (n + 1) (n + 1)))
          (permDiag_seq_cast h2 rfl (sumPerm (midSwapPerm n n 1 1) (midSwapPerm n n 1 1))
            (midSwapPerm (n + 1) (n + 1) (n + 1) (n + 1)))
        exact trans (symm (seq_assoc _ _ _))
          (trans (seq_cong h12
              (trans (par_cong (midSwapBlock_eq_permDiag n 1 n 1)
                  (midSwapBlock_eq_permDiag n 1 n 1))
                (permDiag_par_cast (by omega : (n + 1) + (n + 1) = (n + n) + (1 + 1))
                  (by omega : (n + 1) + (n + 1) = (n + n) + (1 + 1))
                  (midSwapPerm n 1 n 1) (midSwapPerm n 1 n 1))))
            (permDiag_seq_cast h2 h2.symm _ (sumPerm (midSwapPerm n 1 n 1) (midSwapPerm n 1 n 1))))
      have heq :
          ((finCongr h1).trans ((midSwapPerm (n + n) (n + n) 2 2).trans (finCongr h1).symm)) *
            (((finCongr h1).trans ((sumPerm (midSwapPerm n n n n) (midSwapPerm 1 1 1 1)).trans
              (finCongr h1).symm)) * midSwapPerm (n + n) 2 (n + n) 2) =
          ((finCongr h2).trans
              ((sumPerm (midSwapPerm n 1 n 1) (midSwapPerm n 1 n 1)).trans (finCongr h2).symm)) *
            (((finCongr h2).trans ((midSwapPerm (n + 1) (n + 1) (n + 1) (n + 1)).trans
              (finCongr h2).symm)) *
              sumPerm (midSwapPerm n n 1 1) (midSwapPerm n n 1 1)) := by
        have hLHS_val : ∀ k : Fin (((n + n) + 2) + ((n + n) + 2)),
            ((((finCongr h1).trans ((midSwapPerm (n + n) (n + n) 2 2).trans (finCongr h1).symm)) *
              (((finCongr h1).trans ((sumPerm (midSwapPerm n n n n) (midSwapPerm 1 1 1 1)).trans
                (finCongr h1).symm)) * midSwapPerm (n + n) 2 (n + n) 2)) k).val =
              if k.val < n then k.val
              else if k.val < 2 * n then k.val + n + 2
              else if k.val = 2 * n then 2 * n
              else if k.val = 2 * n + 1 then 4 * n + 2
              else if k.val < 3 * n + 2 then k.val - n - 2
              else if k.val < 4 * n + 2 then k.val
              else if k.val = 4 * n + 2 then 2 * n + 1
              else 4 * n + 3 := by
          intro k
          have hk : k.val < 4 * n + 4 := by have := k.isLt; omega
          change ((finCongr h1).symm (midSwapPerm (n + n) (n + n) 2 2
            (finCongr h1 ((finCongr h1).symm (sumPerm (midSwapPerm n n n n) (midSwapPerm 1 1 1 1)
              (finCongr h1 (midSwapPerm (n + n) 2 (n + n) 2 k))))))).val = _
          rw [Equiv.apply_symm_apply, finCongr_symm, finCongr_apply, Fin.val_cast,
            midSwapPerm_apply, sumPerm_val]
          have h1v : (finCongr h1 (midSwapPerm (n + n) 2 (n + n) 2 k)).val =
              (midSwapPerm (n + n) 2 (n + n) 2 k).val := by rw [finCongr_apply, Fin.val_cast]
          have h2v := midSwapPerm_apply (n + n) 2 (n + n) 2 k
          by_cases hlt : (finCongr h1 (midSwapPerm (n + n) 2 (n + n) 2 k)).val < (n + n) + (n + n)
          · simp only [hlt, ↓reduceDIte, midSwapPerm_apply]; grind (splits := 20)
          · simp only [hlt, ↓reduceDIte, midSwapPerm_apply]; grind (splits := 20)
        have hRHS_val : ∀ k : Fin (((n + n) + 2) + ((n + n) + 2)),
            ((((finCongr h2).trans
                ((sumPerm (midSwapPerm n 1 n 1) (midSwapPerm n 1 n 1)).trans (finCongr h2).symm)) *
              (((finCongr h2).trans ((midSwapPerm (n + 1) (n + 1) (n + 1) (n + 1)).trans
                (finCongr h2).symm)) *
                sumPerm (midSwapPerm n n 1 1) (midSwapPerm n n 1 1))) k).val =
              if k.val < n then k.val
              else if k.val < 2 * n then k.val + n + 2
              else if k.val = 2 * n then 2 * n
              else if k.val = 2 * n + 1 then 4 * n + 2
              else if k.val < 3 * n + 2 then k.val - n - 2
              else if k.val < 4 * n + 2 then k.val
              else if k.val = 4 * n + 2 then 2 * n + 1
              else 4 * n + 3 := by
          intro k
          have hk : k.val < 4 * n + 4 := by have := k.isLt; omega
          change ((finCongr h2).symm (sumPerm (midSwapPerm n 1 n 1) (midSwapPerm n 1 n 1)
            (finCongr h2 ((finCongr h2).symm (midSwapPerm (n + 1) (n + 1) (n + 1) (n + 1)
              (finCongr h2 (sumPerm (midSwapPerm n n 1 1) (midSwapPerm n n 1 1) k))))))).val = _
          rw [Equiv.apply_symm_apply, finCongr_symm, finCongr_apply, Fin.val_cast, sumPerm_val]
          set u := midSwapPerm (n + 1) (n + 1) (n + 1) (n + 1)
            (finCongr h2 (sumPerm (midSwapPerm n n 1 1) (midSwapPerm n n 1 1) k))
          have hu_val : u.val =
              if k.val < n then k.val
              else if k.val < 2 * n then k.val + n + 2
              else if k.val = 2 * n then n
              else if k.val = 2 * n + 1 then 3 * n + 2
              else if k.val < 3 * n + 2 then k.val - n - 1
              else if k.val < 4 * n + 2 then k.val + 1
              else if k.val = 4 * n + 2 then 2 * n + 1
              else 4 * n + 3 := by
            simp only [u, midSwapPerm_apply, finCongr_apply, Fin.val_cast, sumPerm_val]
            by_cases hlt : k.val < (n + n) + (1 + 1)
            · simp only [hlt, ↓reduceDIte]; grind (splits := 20)
            · simp only [hlt, ↓reduceDIte]; grind (splits := 20)
          by_cases hlt : u.val < (n + 1) + (n + 1)
          · simp only [hlt, ↓reduceDIte, midSwapPerm_apply]; grind (splits := 20)
          · simp only [hlt, ↓reduceDIte, midSwapPerm_apply]; grind (splits := 20)
        ext k
        rw [hLHS_val k, hRHS_val k]
      rw [heq] at hPL
      exact trans hPL (symm hPR)
    calc seq (rXor (n + 1)) (gCopy (n + 1))
        ≋ seq (seq (midSwapBlock n 1 n 1) (par (rXor n) (rSpider 2 1 Prob.zero)))
            (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1)) :=
          seq_cong (rXor_succ_eq n) (gCopy_succ_eq n)
      _ ≋ seq (midSwapBlock n 1 n 1)
            (seq (par (seq (rXor n) (gCopy n)) (seq (rSpider 2 1 Prob.zero) (gSpider 1 2 1)))
              (midSwapBlock n n 1 1)) := by
          calc seq (seq (midSwapBlock n 1 n 1) (par (rXor n) (rSpider 2 1 Prob.zero)))
                  (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1))
              ≋ seq (midSwapBlock n 1 n 1)
                  (seq (par (rXor n) (rSpider 2 1 Prob.zero))
                    (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1))) :=
                seq_assoc _ _ _
            _ ≋ seq (midSwapBlock n 1 n 1)
                  (seq (seq (par (rXor n) (rSpider 2 1 Prob.zero)) (par (gCopy n) (gSpider 1 2 1)))
                    (midSwapBlock n n 1 1)) :=
                seq_cong (refl _) (symm (seq_assoc _ _ _))
            _ ≋ seq (midSwapBlock n 1 n 1)
                  (seq (par (seq (rXor n) (gCopy n)) (seq (rSpider 2 1 Prob.zero) (gSpider 1 2 1)))
                    (midSwapBlock n n 1 1)) :=
                seq_cong (refl _) (seq_cong (interchange _ _ _ _) (refl _))
      _ ≋ seq (midSwapBlock n 1 n 1)
            (seq (par (seq (par (gCopy n) (gCopy n))
                  (seq (midSwapBlock n n n n) (par (rXor n) (rXor n))))
                (seq (par (gSpider 1 2 1) (gSpider 1 2 1))
                  (seq (midSwapBlock 1 1 1 1)
                    (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)))))
              (midSwapBlock n n 1 1)) :=
          seq_cong (refl _) (seq_cong (par_cong ih hb1) (refl _))
      _ ≋ seq (seq (midSwapBlock n 1 n 1)
              (par (par (gCopy n) (gCopy n)) (par (gSpider 1 2 1) (gSpider 1 2 1))))
            (seq (par (midSwapBlock n n n n) (midSwapBlock 1 1 1 1))
              (seq (par (par (rXor n) (rXor n))
                  (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)))
                (midSwapBlock n n 1 1))) := by
          have h1 : par (seq (par (gCopy n) (gCopy n))
                (seq (midSwapBlock n n n n) (par (rXor n) (rXor n))))
              (seq (par (gSpider 1 2 1) (gSpider 1 2 1))
                (seq (midSwapBlock 1 1 1 1)
                  (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)))) ≋
            seq (par (par (gCopy n) (gCopy n)) (par (gSpider 1 2 1) (gSpider 1 2 1)))
              (seq (par (midSwapBlock n n n n) (midSwapBlock 1 1 1 1))
                (par (par (rXor n) (rXor n))
                  (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)))) :=
            trans (symm (interchange _ _ _ _))
              (seq_cong (refl _) (symm (interchange _ _ _ _)))
          calc seq (midSwapBlock n 1 n 1)
                  (seq (par (seq (par (gCopy n) (gCopy n))
                        (seq (midSwapBlock n n n n) (par (rXor n) (rXor n))))
                      (seq (par (gSpider 1 2 1) (gSpider 1 2 1))
                        (seq (midSwapBlock 1 1 1 1)
                          (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)))))
                    (midSwapBlock n n 1 1))
              ≋ seq (midSwapBlock n 1 n 1)
                  (seq (seq (par (par (gCopy n) (gCopy n)) (par (gSpider 1 2 1) (gSpider 1 2 1)))
                      (seq (par (midSwapBlock n n n n) (midSwapBlock 1 1 1 1))
                        (par (par (rXor n) (rXor n))
                          (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)))))
                    (midSwapBlock n n 1 1)) := seq_cong (refl _) (seq_cong h1 (refl _))
            _ ≋ seq (seq (midSwapBlock n 1 n 1)
                    (par (par (gCopy n) (gCopy n)) (par (gSpider 1 2 1) (gSpider 1 2 1))))
                  (seq (par (midSwapBlock n n n n) (midSwapBlock 1 1 1 1))
                    (seq (par (par (rXor n) (rXor n))
                        (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)))
                      (midSwapBlock n n 1 1))) :=
                trans (seq_cong (refl _) (seq_assoc _ _ _))
                  (trans (symm (seq_assoc _ _ _)) (seq_cong (refl _) (seq_assoc _ _ _)))
      _ ≋ seq (par (par (gCopy n) (gSpider 1 2 1)) (par (gCopy n) (gSpider 1 2 1)))
            (seq P_L (par (par (rXor n) (rSpider 2 1 Prob.zero))
              (par (rXor n) (rSpider 2 1 Prob.zero)))) := by
          have hLnat := midSwapBlock_nat (gCopy n) (gSpider 1 2 1) (gCopy n) (gSpider 1 2 1)
          have hRnat := midSwapBlock_nat (rXor n) (rXor n) (rSpider 2 1 Prob.zero)
            (rSpider 2 1 Prob.zero)
          calc seq (seq (midSwapBlock n 1 n 1)
                  (par (par (gCopy n) (gCopy n)) (par (gSpider 1 2 1) (gSpider 1 2 1))))
                (seq (par (midSwapBlock n n n n) (midSwapBlock 1 1 1 1))
                  (seq (par (par (rXor n) (rXor n))
                      (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)))
                    (midSwapBlock n n 1 1)))
              ≋ seq (seq (par (par (gCopy n) (gSpider 1 2 1)) (par (gCopy n) (gSpider 1 2 1)))
                    (midSwapBlock (n + n) 2 (n + n) 2))
                  (seq (par (midSwapBlock n n n n) (midSwapBlock 1 1 1 1))
                    (seq (midSwapBlock (n + n) (n + n) 2 2)
                      (par (par (rXor n) (rSpider 2 1 Prob.zero))
                        (par (rXor n) (rSpider 2 1 Prob.zero))))) :=
                seq_cong (symm hLnat) (seq_cong (refl _) hRnat)
            _ ≋ seq (par (par (gCopy n) (gSpider 1 2 1)) (par (gCopy n) (gSpider 1 2 1)))
                  (seq P_L (par (par (rXor n) (rSpider 2 1 Prob.zero))
                    (par (rXor n) (rSpider 2 1 Prob.zero)))) :=
                trans (seq_assoc _ _ _) (seq_cong (refl _) (trans (seq_cong (refl _)
                  (symm (seq_assoc _ _ _))) (symm (seq_assoc _ _ _))))
      _ ≋ seq (par (par (gCopy n) (gSpider 1 2 1)) (par (gCopy n) (gSpider 1 2 1)))
            (seq P_R (par (par (rXor n) (rSpider 2 1 Prob.zero))
              (par (rXor n) (rSpider 2 1 Prob.zero)))) :=
          seq_cong (refl _) (seq_cong hperm (refl _))
      _ ≋ seq (par (gCopy (n + 1)) (gCopy (n + 1)))
            (seq (midSwapBlock (n + 1) (n + 1) (n + 1) (n + 1))
              (par (rXor (n + 1)) (rXor (n + 1)))) := by
          have h1 : par (gCopy (n + 1)) (gCopy (n + 1)) ≋
              seq (par (par (gCopy n) (gSpider 1 2 1)) (par (gCopy n) (gSpider 1 2 1)))
                (par (midSwapBlock n n 1 1) (midSwapBlock n n 1 1)) :=
            trans (par_cong (gCopy_succ_eq n) (gCopy_succ_eq n)) (symm (interchange _ _ _ _))
          have h2 : par (rXor (n + 1)) (rXor (n + 1)) ≋
              seq (par (midSwapBlock n 1 n 1) (midSwapBlock n 1 n 1))
                (par (par (rXor n) (rSpider 2 1 Prob.zero))
                  (par (rXor n) (rSpider 2 1 Prob.zero))) :=
            trans (par_cong (rXor_succ_eq n) (rXor_succ_eq n)) (symm (interchange _ _ _ _))
          calc seq (par (par (gCopy n) (gSpider 1 2 1)) (par (gCopy n) (gSpider 1 2 1)))
                  (seq P_R (par (par (rXor n) (rSpider 2 1 Prob.zero))
                    (par (rXor n) (rSpider 2 1 Prob.zero))))
              ≋ seq (seq (par (par (gCopy n) (gSpider 1 2 1)) (par (gCopy n) (gSpider 1 2 1)))
                    (par (midSwapBlock n n 1 1) (midSwapBlock n n 1 1)))
                  (seq (midSwapBlock (n + 1) (n + 1) (n + 1) (n + 1))
                    (seq (par (midSwapBlock n 1 n 1) (midSwapBlock n 1 n 1))
                      (par (par (rXor n) (rSpider 2 1 Prob.zero))
                        (par (rXor n) (rSpider 2 1 Prob.zero))))) :=
                trans (seq_cong (refl _) (seq_assoc _ _ _))
                  (trans (symm (seq_assoc _ _ _)) (seq_cong (refl _) (seq_assoc _ _ _)))
            _ ≋ seq (par (gCopy (n + 1)) (gCopy (n + 1)))
                  (seq (midSwapBlock (n + 1) (n + 1) (n + 1) (n + 1))
                    (par (rXor (n + 1)) (rXor (n + 1)))) :=
                seq_cong (symm h1) (seq_cong (refl _) (symm h2))

/-- Discarding the output of `rXor n` discards both input registers. -/
theorem rXor_gDiscard (n : ℕ) :
    seq (rXor n) (gDiscard n) ≋
      castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gDiscard n)) := by
  induction n with
  | zero => exact trans (seq_id_left empty) (symm (par_empty_right empty))
  | succ n ih =>
    have hstep : seq (par (rXor n) (rSpider 2 1 Prob.zero))
        (castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gSpider 1 0 1))) ≋
        castDiag rfl (by omega : 0 + 0 = 0)
          (par (seq (rXor n) (gDiscard n)) (seq (rSpider 2 1 Prob.zero) (gSpider 1 0 1))) := by
      have h := castDiag_cong rfl (by omega : 0 + 0 = 0)
        (interchange (rXor n) (rSpider 2 1 Prob.zero) (gDiscard n) (gSpider 1 0 1))
      rw [castDiag_seq rfl rfl (by omega : 0 + 0 = 0)] at h
      exact h
    have hpar : par (seq (rXor n) (gDiscard n)) (seq (rSpider 2 1 Prob.zero) (gSpider 1 0 1)) ≋
        castDiag rfl (by omega : (0 + 0) + (0 + 0) = 0 + 0)
          (par (par (gDiscard n) (gDiscard n)) (par (gSpider 1 0 1) (gSpider 1 0 1))) := by
      have h := par_cong ih rSpider_xor_discard
      have hc := castDiag_par (rfl : n + n = n + n) (by omega : 0 + 0 = 0) (rfl : 2 = 2)
        (by omega : 0 + 0 = 0) (par (gDiscard n) (gDiscard n)) (par (gSpider 1 0 1) (gSpider 1 0 1))
      rw [← hc] at h
      exact h
    have hmid : seq (midSwapBlock n 1 n 1)
          (par (par (gDiscard n) (gDiscard n)) (par (gSpider 1 0 1) (gSpider 1 0 1))) ≋
        par (par (gDiscard n) (gSpider 1 0 1)) (par (gDiscard n) (gSpider 1 0 1)) := by
      have hnat := symm (midSwapBlock_nat (gDiscard n) (gSpider 1 0 1) (gDiscard n) (gSpider 1 0 1))
      have hms := seq_cong (refl (par (par (gDiscard n) (gSpider 1 0 1))
        (par (gDiscard n) (gSpider 1 0 1)))) (midSwapBlock_zero_c 0 0 0)
      rw [seq_castDiag_id_right] at hms
      exact trans hnat (trans hms (castDiag_cong rfl _ (seq_id_right _)))
    have hR : castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard (n + 1)) (gDiscard (n + 1))) =
        castDiag rfl (by omega : (0 + 0) + (0 + 0) = 0)
          (par (par (gDiscard n) (gSpider 1 0 1)) (par (gDiscard n) (gSpider 1 0 1))) := by
      have h := castDiag_par (rfl : n + 1 = n + 1) (by omega : 0 + 0 = 0) (rfl : n + 1 = n + 1)
        (by omega : 0 + 0 = 0) (par (gDiscard n) (gSpider 1 0 1)) (par (gDiscard n) (gSpider 1 0 1))
      change castDiag rfl _ _ = par (gDiscard (n + 1)) (gDiscard (n + 1)) at h
      rw [← h, castDiag_comp]
    calc seq (rXor (n + 1)) (gDiscard (n + 1))
        ≋ seq (midSwapBlock n 1 n 1)
            (seq (par (rXor n) (rSpider 2 1 Prob.zero))
              (castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gSpider 1 0 1)))) :=
          trans (seq_cong (rXor_succ_eq n) (refl _)) (seq_assoc _ _ _)
      _ ≋ seq (midSwapBlock n 1 n 1)
            (castDiag rfl (by omega : (0 + 0) + (0 + 0) = 0)
              (par (par (gDiscard n) (gDiscard n)) (par (gSpider 1 0 1) (gSpider 1 0 1)))) := by
          have h := trans hstep (castDiag_cong rfl (by omega : 0 + 0 = 0) hpar)
          rw [castDiag_comp] at h
          exact seq_cong (refl _) h
      _ = castDiag rfl (by omega : (0 + 0) + (0 + 0) = 0)
            (seq (midSwapBlock n 1 n 1)
              (par (par (gDiscard n) (gDiscard n)) (par (gSpider 1 0 1) (gSpider 1 0 1)))) :=
          (castDiag_seq rfl rfl (by omega : (0 + 0) + (0 + 0) = 0) _ _).symm
      _ ≋ castDiag rfl (by omega : (0 + 0) + (0 + 0) = 0)
            (par (par (gDiscard n) (gSpider 1 0 1)) (par (gDiscard n) (gSpider 1 0 1))) :=
          castDiag_cong rfl _ hmid
      _ = castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard (n + 1)) (gDiscard (n + 1))) := hR.symm

/-! ### Matrix arrow XOR and addition rules -/

/-- Matrix arrow commutes with XOR: `rXor n ; matArrow A ≋ (matArrow A ⊗ matArrow A) ; rXor m`. -/
theorem matArrow_rXor {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    seq (rXor n) (matArrow A) ≋ seq (par (matArrow A) (matArrow A)) (rXor m) := by
  induction m with
  | zero =>
    calc seq (rXor n) (gDiscard n)
        ≋ castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gDiscard n)) := rXor_gDiscard n
      _ ≋ seq (par (gDiscard n) (gDiscard n)) empty := by
          have hs := seq_id_right (par (gDiscard n) (gDiscard n))
          have hsc := castDiag_cong rfl (by omega : 0 + 0 = 0) (symm hs)
          rw [castDiag_seq rfl (by omega : 0 + 0 = 0) (by omega : 0 + 0 = 0)] at hsc
          exact hsc
  | succ m ih =>
    set A' : Matrix (Fin m) (Fin n) (ZMod 2) := Matrix.of fun i j ↦ A (Fin.castAdd 1 i) j
    set r : QubitBasis n := fun j ↦ A (Fin.natAdd m 0) j
    calc seq (rXor n) (matArrow A)
        ≋ seq (seq (rXor n) (gCopy n)) (par (matArrow A') (matArrowRow r)) :=
          symm (seq_assoc _ _ _)
      _ ≋ seq (seq (par (gCopy n) (gCopy n))
              (seq (midSwapBlock n n n n) (par (rXor n) (rXor n))))
            (par (matArrow A') (matArrowRow r)) :=
          seq_cong (rXor_gCopy n) (refl _)
      _ ≋ seq (par (gCopy n) (gCopy n))
            (seq (midSwapBlock n n n n)
              (par (seq (rXor n) (matArrow A')) (seq (rXor n) (matArrowRow r)))) :=
          trans (seq_assoc _ _ _) (seq_cong (refl _)
            (trans (seq_assoc _ _ _) (seq_cong (refl _) (interchange _ _ _ _))))
      _ ≋ seq (par (gCopy n) (gCopy n))
            (seq (midSwapBlock n n n n)
              (par (seq (par (matArrow A') (matArrow A')) (rXor m))
                (seq (par (matArrowRow r) (matArrowRow r)) (rSpider 2 1 Prob.zero)))) :=
          seq_cong (refl _) (seq_cong (refl _) (par_cong (ih A') (matArrowRow_rXor r)))
      _ ≋ seq (par (gCopy n) (gCopy n))
            (seq (seq (midSwapBlock n n n n)
                (par (par (matArrow A') (matArrow A')) (par (matArrowRow r) (matArrowRow r))))
              (par (rXor m) (rSpider 2 1 Prob.zero))) :=
          seq_cong (refl _) (trans (seq_cong (refl _) (symm (interchange _ _ _ _)))
            (symm (seq_assoc _ _ _)))
      _ ≋ seq (par (gCopy n) (gCopy n))
            (seq (seq (par (par (matArrow A') (matArrowRow r)) (par (matArrow A') (matArrowRow r)))
                (midSwapBlock m 1 m 1))
              (par (rXor m) (rSpider 2 1 Prob.zero))) :=
          seq_cong (refl _) (seq_cong
            (symm (midSwapBlock_nat (matArrow A') (matArrowRow r) (matArrow A') (matArrowRow r)))
            (refl _))
      _ ≋ seq (par (seq (gCopy n) (par (matArrow A') (matArrowRow r)))
              (seq (gCopy n) (par (matArrow A') (matArrowRow r))))
            (seq (midSwapBlock m 1 m 1) (par (rXor m) (rSpider 2 1 Prob.zero))) :=
          trans (seq_cong (refl _) (seq_assoc _ _ _))
            (trans (symm (seq_assoc _ _ _)) (seq_cong (interchange _ _ _ _) (refl _)))
      _ ≋ seq (par (matArrow A) (matArrow A)) (rXor (m + 1)) :=
          seq_cong (refl _) (symm (rXor_succ_eq m))

/-- Matrix arrow addition: `gCopy n ; (matArrow A ⊗ matArrow B) ; rXor m ≋ matArrow (A + B)`. -/
theorem matArrow_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) (ZMod 2)) :
    seq (gCopy n) (seq (par (matArrow A) (matArrow B)) (rXor m)) ≋ matArrow (A + B) := by
  induction m with
  | zero =>
    calc seq (gCopy n) (seq (par (gDiscard n) (gDiscard n)) empty)
        ≋ seq (gCopy n) (castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gDiscard n))) := by
          have hs := seq_id_right (par (gDiscard n) (gDiscard n))
          have hsc := castDiag_cong rfl (by omega : 0 + 0 = 0) hs
          rw [castDiag_seq rfl (by omega : 0 + 0 = 0) (by omega : 0 + 0 = 0)] at hsc
          exact seq_cong (refl _) hsc
      _ ≋ gDiscard n := gCopy_gDiscard_both n
  | succ m ih =>
    set A' : Matrix (Fin m) (Fin n) (ZMod 2) := Matrix.of fun i j ↦ A (Fin.castAdd 1 i) j
    set B' : Matrix (Fin m) (Fin n) (ZMod 2) := Matrix.of fun i j ↦ B (Fin.castAdd 1 i) j
    set r₁ : QubitBasis n := fun j ↦ A (Fin.natAdd m 0) j
    set r₂ : QubitBasis n := fun j ↦ B (Fin.natAdd m 0) j
    have hAB' : (Matrix.of fun (i : Fin m) j ↦ (A + B) (Fin.castAdd 1 i) j) = A' + B' := by
      ext i j; rfl
    have hr : (fun j ↦ (A + B) (Fin.natAdd m 0) j) = r₁ + r₂ := by funext j; rfl
    calc seq (gCopy n) (seq (par (matArrow A) (matArrow B)) (rXor (m + 1)))
        ≋ seq (seq (gCopy n) (par (gCopy n) (gCopy n)))
            (seq (par (par (matArrow A') (matArrowRow r₁)) (par (matArrow B') (matArrowRow r₂)))
              (seq (midSwapBlock m 1 m 1) (par (rXor m) (rSpider 2 1 Prob.zero)))) := by
          have hpar : par (matArrow A) (matArrow B) ≋
              seq (par (gCopy n) (gCopy n))
                (par (par (matArrow A') (matArrowRow r₁)) (par (matArrow B') (matArrowRow r₂))) :=
            symm (interchange _ _ _ _)
          exact trans (seq_cong (refl _) (seq_cong hpar (rXor_succ_eq m)))
            (trans (seq_cong (refl _) (seq_assoc _ _ _)) (symm (seq_assoc _ _ _)))
      _ ≋ seq (seq (gCopy n) (seq (par (gCopy n) (gCopy n)) (midSwapBlock n n n n)))
            (seq (par (par (matArrow A') (matArrowRow r₁)) (par (matArrow B') (matArrowRow r₂)))
              (seq (midSwapBlock m 1 m 1) (par (rXor m) (rSpider 2 1 Prob.zero)))) :=
          seq_cong (symm (gCopy_four_midSwap n)) (refl _)
      _ ≋ seq (gCopy n)
            (seq (par (gCopy n) (gCopy n))
              (seq (seq (midSwapBlock n n n n)
                  (par (par (matArrow A') (matArrowRow r₁)) (par (matArrow B') (matArrowRow r₂))))
                (seq (midSwapBlock m 1 m 1) (par (rXor m) (rSpider 2 1 Prob.zero))))) :=
          trans (seq_assoc _ _ _) (seq_cong (refl _)
            (trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _)))))
      _ ≋ seq (gCopy n)
            (seq (par (gCopy n) (gCopy n))
              (seq (seq (par (par (matArrow A') (matArrow B'))
                    (par (matArrowRow r₁) (matArrowRow r₂)))
                  (seq (midSwapBlock m m 1 1) (midSwapBlock m 1 m 1)))
                (par (rXor m) (rSpider 2 1 Prob.zero)))) :=
          seq_cong (refl _) (seq_cong (refl _)
            (trans (seq_cong
                (symm (midSwapBlock_nat (matArrow A') (matArrow B')
                  (matArrowRow r₁) (matArrowRow r₂)))
                (refl _))
              (trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _)))
                |> fun h ↦ trans h (symm (seq_assoc _ _ _)))))
      _ ≋ seq (gCopy n)
            (seq (par (gCopy n) (gCopy n))
              (seq (par (par (matArrow A') (matArrow B')) (par (matArrowRow r₁) (matArrowRow r₂)))
                (par (rXor m) (rSpider 2 1 Prob.zero)))) := by
          have hself : seq (midSwapBlock m m 1 1) (midSwapBlock m 1 m 1) ≋
              idDiag ((m + m) + (1 + 1)) := midSwapBlock_self m m 1 1
          exact seq_cong (refl _) (seq_cong (refl _)
            (seq_cong (trans (seq_cong (refl _) hself) (seq_id_right _)) (refl _)))
      _ ≋ seq (gCopy n)
            (par (seq (gCopy n) (seq (par (matArrow A') (matArrow B')) (rXor m)))
              (seq (gCopy n) (seq (par (matArrowRow r₁) (matArrowRow r₂))
                (rSpider 2 1 Prob.zero)))) :=
          seq_cong (refl _) (trans (seq_cong (refl _) (interchange _ _ _ _)) (interchange _ _ _ _))
      _ ≋ seq (gCopy n) (par (matArrow (A' + B')) (matArrowRow (r₁ + r₂))) :=
          seq_cong (refl _) (par_cong (ih A' B') (matArrowRow_add r₁ r₂))
      _ ≋ matArrow (A + B) := by rw [matArrow_succ, hAB', hr]; exact refl _

end DiagramEq
end DecZX
end Papers.arxiv_2508_04296
