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

public import Papers.arxiv_2508_04296.DecZX.CapBend
import Mathlib.Algebra.Field.ZMod

/-!
# Rank Normal Form and Affine Bending Helpers

This module provides `𝔽₂` matrix algebra and rank normal form reduction (`rankNormalMat`,
`exists_isUnit_mul_mul_eq_rankNormalMat`), `unnameDiag` functoriality lemmas, and the two core
diagrammatic reductions (`unnameDiag_rankNormal_id` and `reduce_uniform_stackCols`) used to prove
Proposition 12 (`prop:banf`) in `DecZX.BlockAffine`.

## Main definitions

- `Papers.arxiv_2508_04296.DecZX.rankNormalMat`: rectangular rank-`r` normal form matrix over
  `ZMod 2`.

## Main results

- `Papers.arxiv_2508_04296.DecZX.DiagramEq.exists_isUnit_mul_mul_eq_rankNormalMat`: every
  `m × n` matrix over `ZMod 2` reduces to `rankNormalMat m n r` under invertible left/right
  multiplication.
- `Papers.arxiv_2508_04296.DecZX.DiagramEq.matArrow_rankNormalForm`: diagrammatic form of
  `matArrow (rankNormalMat m k r)`.
- `Papers.arxiv_2508_04296.DecZX.DiagramEq.unnameDiag_rankNormal_id`: unnaming the canonical
  rank normal form state.
- `Papers.arxiv_2508_04296.DecZX.DiagramEq.reduce_uniform_stackCols`: absorbing the uniform
  column block via rank normal form.
-/

public section

namespace Papers.arxiv_2508_04296

open scoped NNReal Matrix

namespace DecZX

/-- Rectangular rank-`r` normal form matrix over `ZMod 2` (`I_r` in top-left, `0` elsewhere). -/
@[expose] def rankNormalMat (m n r : ℕ) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.val = j.val ∧ i.val < r then 1 else 0

namespace DiagramEq

/-! ### Matrix algebra helpers over `𝔽₂` -/

theorem isUnit_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : IsUnit A) :
    IsUnit A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  exact ⟨⟨A⁻¹, A, Matrix.nonsing_inv_mul A hdet, Matrix.mul_nonsing_inv A hdet⟩, rfl⟩

theorem inv_inv_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : IsUnit A) :
    (A⁻¹)⁻¹ = A := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdet' : IsUnit A⁻¹.det := (Matrix.isUnit_iff_isUnit_det A⁻¹).mp (isUnit_inv hA)
  calc (A⁻¹)⁻¹ = (A⁻¹)⁻¹ * 1 := (mul_one _).symm
    _ = (A⁻¹)⁻¹ * (A⁻¹ * A) := by rw [Matrix.nonsing_inv_mul A hdet]
    _ = ((A⁻¹)⁻¹ * A⁻¹) * A := (mul_assoc _ _ _).symm
    _ = A := by rw [Matrix.nonsing_inv_mul A⁻¹ hdet', one_mul]

theorem blockDiag_mul {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin k₁) (ZMod 2)) (B₁ : Matrix (Fin m₂) (Fin k₂) (ZMod 2))
    (A₂ : Matrix (Fin k₁) (Fin n₁) (ZMod 2)) (B₂ : Matrix (Fin k₂) (Fin n₂) (ZMod 2)) :
    blockDiag A₁ B₁ * blockDiag A₂ B₂ = blockDiag (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_add, blockDiag_apply]
  by_cases hi : i.val < m₁ <;> by_cases hj : j.val < n₁
  · simp only [hi, hj, ↓reduceDIte, Fin.val_castAdd, Fin.is_lt, Fin.val_natAdd,
      Nat.not_lt_of_ge (Nat.le_add_right k₁ _), mul_zero, Finset.sum_const_zero, add_zero]
  · simp only [hi, hj, ↓reduceDIte, Fin.val_castAdd, Fin.is_lt, Fin.val_natAdd,
      Nat.not_lt_of_ge (Nat.le_add_right k₁ _), mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero]
  · simp only [hi, hj, ↓reduceDIte, Fin.val_castAdd, Fin.is_lt, Fin.val_natAdd,
      Nat.not_lt_of_ge (Nat.le_add_right k₁ _), mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero]
  · simp only [hi, hj, ↓reduceDIte, Fin.val_castAdd, Fin.is_lt, Fin.val_natAdd,
      Nat.not_lt_of_ge (Nat.le_add_right k₁ _), zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht : (k₁ + t.val) - k₁ = t.val := Nat.add_sub_cancel_left k₁ t.val
    simp [ht]

theorem isUnit_blockDiag {a b : ℕ}
    {A : Matrix (Fin a) (Fin a) (ZMod 2)} {B : Matrix (Fin b) (Fin b) (ZMod 2)}
    (hA : IsUnit A) (hB : IsUnit B) : IsUnit (blockDiag A B) := by
  have hdA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  refine ⟨⟨blockDiag A B, blockDiag A⁻¹ B⁻¹, ?_, ?_⟩, rfl⟩
  · rw [blockDiag_mul, Matrix.mul_nonsing_inv A hdA, Matrix.mul_nonsing_inv B hdB, blockDiag_one]
  · rw [blockDiag_mul, Matrix.nonsing_inv_mul A hdA, Matrix.nonsing_inv_mul B hdB, blockDiag_one]

theorem isUnit_reindex {a b : ℕ} (h : a = b)
    {A : Matrix (Fin a) (Fin a) (ZMod 2)} (hA : IsUnit A) :
    IsUnit (A.reindex (finCongr h) (finCongr h)) := by
  subst h
  simpa using hA

theorem isUnit_permMat {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsUnit (permMat σ) := by
  refine ⟨⟨permMat σ, permMat σ.symm, ?_, ?_⟩, rfl⟩
  · rw [← permMat_mul]
    have h : σ * σ.symm = 1 := mul_inv_cancel σ
    rw [h, permMat_one]
  · rw [← permMat_mul]
    have h : σ.symm * σ = 1 := inv_mul_cancel σ
    rw [h, permMat_one]

theorem mulVec_injective_of_isUnit_stackCols {n a b : ℕ}
    {Q : Matrix (Fin n) (Fin n) (ZMod 2)} (hQ : IsUnit Q)
    (hn : a + b = n)
    (Q₁ : Matrix (Fin n) (Fin a) (ZMod 2)) (Q₂ : Matrix (Fin n) (Fin b) (ZMod 2))
    (hsplit : Q.reindex (Equiv.refl _) (finCongr hn.symm) = stackCols Q₁ Q₂) :
    Function.Injective Q₁.mulVec := by
  intro u v huv
  have hd : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  let u' : QubitBasis n := castBasis hn ((splitBasis a b).symm (u, 0))
  let v' : QubitBasis n := castBasis hn ((splitBasis a b).symm (v, 0))
  have hmul : ∀ w : QubitBasis a,
      Q.mulVec (castBasis hn ((splitBasis a b).symm (w, 0))) = Q₁.mulVec w := by
    intro w
    funext i
    have hi : (Q.reindex (Equiv.refl _) (finCongr hn.symm)).mulVec
          ((splitBasis a b).symm (w, 0)) i =
        (stackCols Q₁ Q₂).mulVec ((splitBasis a b).symm (w, 0)) i := by
      rw [hsplit]
    have hL : (Q.reindex (Equiv.refl _) (finCongr hn.symm)).mulVec
          ((splitBasis a b).symm (w, 0)) i =
        Q.mulVec (castBasis hn ((splitBasis a b).symm (w, 0))) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply, finCongr_symm, finCongr_apply]
      refine Fintype.sum_equiv (finCongr hn) _ _ fun j ↦ ?_
      rw [castBasis_apply]
      simp [finCongr_apply]
    have hR : (stackCols Q₁ Q₂).mulVec ((splitBasis a b).symm (w, 0)) i = Q₁.mulVec w i := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, stackCols_castAdd, stackCols_natAdd,
        splitBasis_symm_castAdd, splitBasis_symm_natAdd, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero]
    rw [← hL, hi, hR]
  have hQeq : Q.mulVec u' = Q.mulVec v' := by rw [hmul u, hmul v, huv]
  have huv' : u' = v' := by
    calc u' = (1 : Matrix (Fin n) (Fin n) (ZMod 2)).mulVec u' := by rw [Matrix.one_mulVec]
      _ = (Q⁻¹ * Q).mulVec u' := by rw [Matrix.nonsing_inv_mul Q hd]
      _ = Q⁻¹.mulVec (Q.mulVec u') := by rw [Matrix.mulVec_mulVec]
      _ = Q⁻¹.mulVec (Q.mulVec v') := by rw [hQeq]
      _ = (Q⁻¹ * Q).mulVec v' := by rw [Matrix.mulVec_mulVec]
      _ = v' := by rw [Matrix.nonsing_inv_mul Q hd, Matrix.one_mulVec]
  funext j
  have h1 := congrFun huv' (finCongr hn (Fin.castAdd b j))
  have h2 : u' (finCongr hn (Fin.castAdd b j)) = u j := by
    dsimp only [u']; rw [castBasis_apply]; simp [splitBasis_symm_castAdd]
  have h3 : v' (finCongr hn (Fin.castAdd b j)) = v j := by
    dsimp only [v']; rw [castBasis_apply]; simp [splitBasis_symm_castAdd]
  rw [← h2, ← h3, h1]

/-! ### Rank normal form over `𝔽₂` -/

theorem exists_isUnit_mul_mul_eq_rankNormalMat {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ (r : ℕ) (X : Matrix (Fin m) (Fin m) (ZMod 2)) (Y : Matrix (Fin n) (Fin n) (ZMod 2)),
      r ≤ m ∧ r ≤ n ∧ IsUnit X ∧ IsUnit Y ∧ X * A * Y = rankNormalMat m n r := by
  induction m generalizing n with
  | zero =>
    refine ⟨0, 1, 1, le_rfl, Nat.zero_le n, isUnit_one, isUnit_one, ?_⟩
    ext i j; exact Fin.elim0 i
  | succ m ih =>
    by_cases hA : A = 0
    · refine ⟨0, 1, 1, Nat.zero_le _, Nat.zero_le _, isUnit_one, isUnit_one, ?_⟩
      subst hA
      ext i j; simp [rankNormalMat]
    · have hex : ∃ (i₀ : Fin (m + 1)) (j₀ : Fin n), A i₀ j₀ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hA (Matrix.ext fun i j ↦ hall i j)
      obtain ⟨i₀, j₀, hne⟩ := hex
      have hA0 : A i₀ j₀ = 1 := by
        rcases zmod2_eq_zero_or_one (A i₀ j₀) with h | h
        · exact (hne h).elim
        · exact h
      have hn_pos : 0 < n := Fin.pos j₀
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      let σr : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
      let σc : Equiv.Perm (Fin (n' + 1)) := Equiv.swap 0 j₀
      let P1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2) := permMat σr
      let Q1 : Matrix (Fin (n' + 1)) (Fin (n' + 1)) (ZMod 2) := permMat σc
      let A1 : Matrix (Fin (m + 1)) (Fin (n' + 1)) (ZMod 2) := P1 * A * Q1
      have hP1A : ∀ i j, (P1 * A) i j = A (σr.symm i) j := by
        intro i j
        simp only [P1, Matrix.mul_apply, permMat_apply]
        rw [Finset.sum_eq_single (σr.symm i)]
        · simp
        · intro k _ hk
          have : i ≠ σr k := fun h ↦ hk (by rw [h]; simp)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hA1 : ∀ i j, A1 i j = A (σr.symm i) (σc j) := by
        intro i j
        simp only [A1, Matrix.mul_apply, hP1A, Q1, permMat_apply]
        rw [Finset.sum_eq_single (σc j)]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hA1_00 : A1 0 0 = 1 := by
        rw [hA1]
        have hr0 : σr.symm 0 = i₀ := by simp [σr]
        have hc0 : σc 0 = j₀ := by simp [σc]
        rw [hr0, hc0, hA0]
      let EL : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2) :=
        Matrix.of fun i j ↦ (if i = j then 1 else 0) + (if i ≠ 0 ∧ j = 0 then A1 i 0 else 0)
      let ER : Matrix (Fin (n' + 1)) (Fin (n' + 1)) (ZMod 2) :=
        Matrix.of fun i j ↦ (if i = j then 1 else 0) + (if i = 0 ∧ j ≠ 0 then A1 0 j else 0)
      have hEL2 : EL * EL = 1 := by
        ext i j
        simp only [Matrix.mul_apply, EL, Matrix.of_apply, Matrix.one_apply]
        by_cases hi : i = 0
        · subst hi
          rw [Finset.sum_eq_single 0]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · by_cases hj : j = 0
          · subst hj
            have hsum : ∑ k : Fin (m + 1),
                  ((if i = k then (1 : ZMod 2) else 0) + if i ≠ 0 ∧ k = 0 then A1 i 0 else 0) *
                  ((if k = 0 then 1 else 0) + if k ≠ 0 ∧ (0 : Fin (m + 1)) = 0 then A1 k 0 else 0) =
                A1 i 0 + A1 i 0 := by
              rw [Finset.sum_eq_add 0 i (Ne.symm hi)]
              · simp [hi]
              · intro k _ ⟨hk0, hki⟩; simp [Ne.symm hki, hk0]
              · intro h; exact (h (Finset.mem_univ _)).elim
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hsum]; simp only [hi, ↓reduceIte]
            rcases zmod2_eq_zero_or_one (A1 i 0) with h | h <;> rw [h] <;> decide
          · rw [Finset.sum_eq_single i]
            · simp [hi, hj]
            · intro k _ hki
              by_cases hk0 : k = 0
              · subst hk0; simp [hj, Ne.symm hj]
              · simp [Ne.symm hki, hk0]
            · intro h; exact (h (Finset.mem_univ _)).elim
      have hER2 : ER * ER = 1 := by
        ext i j
        simp only [Matrix.mul_apply, ER, Matrix.of_apply, Matrix.one_apply]
        by_cases hj : j = 0
        · subst hj
          rw [Finset.sum_eq_single 0]
          · simp
          · intro k _ hk; simp [hk]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · by_cases hi : i = 0
          · subst hi
            have hsum : ∑ k : Fin (n' + 1),
                  ((if (0 : Fin (n' + 1)) = k then (1 : ZMod 2) else 0) +
                    if (0 : Fin (n' + 1)) = 0 ∧ k ≠ 0 then A1 0 k else 0) *
                  ((if k = j then 1 else 0) + if k = 0 ∧ j ≠ 0 then A1 0 j else 0) =
                A1 0 j + A1 0 j := by
              rw [Finset.sum_eq_add 0 j (Ne.symm hj)]
              · simp [hj, Ne.symm hj]
              · intro k _ ⟨hk0, hkj⟩; simp [hk0, hkj]
              · intro h; exact (h (Finset.mem_univ _)).elim
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hsum]; simp only [Ne.symm hj, ↓reduceIte]
            rcases zmod2_eq_zero_or_one (A1 0 j) with h | h <;> rw [h] <;> decide
          · rw [Finset.sum_eq_single i]
            · simp [hi, hj]
            · intro k _ hki; simp [hi, Ne.symm hki]
            · intro h; exact (h (Finset.mem_univ _)).elim
      have hEL_unit : IsUnit EL := ⟨⟨EL, EL, hEL2, hEL2⟩, rfl⟩
      have hER_unit : IsUnit ER := ⟨⟨ER, ER, hER2, hER2⟩, rfl⟩
      let A2 : Matrix (Fin (m + 1)) (Fin (n' + 1)) (ZMod 2) := EL * A1 * ER
      have hELA1 : ∀ i j, (EL * A1) i j = A1 i j + if i ≠ 0 then A1 i 0 * A1 0 j else 0 := by
        intro i j
        simp only [Matrix.mul_apply, EL, Matrix.of_apply]
        by_cases hi : i = 0
        · subst hi
          rw [Finset.sum_eq_single 0]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [Finset.sum_eq_add 0 i (Ne.symm hi)]
          · simp [hi, add_comm]
          · intro k _ ⟨hk0, hki⟩; simp [Ne.symm hki, hk0]
          · intro h; exact (h (Finset.mem_univ _)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
      have hA2_00 : A2 0 0 = 1 := by
        change ((EL * A1) * ER) 0 0 = 1
        rw [Matrix.mul_apply, Finset.sum_eq_single 0]
        · simp [hELA1, ER, hA1_00]
        · intro k _ hk; simp [ER, hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hA2_col0 : ∀ i : Fin (m + 1), i ≠ 0 → A2 i 0 = 0 := by
        intro i hi
        change ((EL * A1) * ER) i 0 = 0
        rw [Matrix.mul_apply, Finset.sum_eq_single 0]
        · simp only [hELA1, hi, ne_eq, not_false_eq_true, ↓reduceIte, hA1_00, mul_one, ER,
            Matrix.of_apply]
          rcases zmod2_eq_zero_or_one (A1 i 0) with h | h <;> rw [h] <;> decide
        · intro k _ hk; simp [ER, hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hA2_row0 : ∀ j : Fin (n' + 1), j ≠ 0 → A2 0 j = 0 := by
        intro j hj
        change ((EL * A1) * ER) 0 j = 0
        rw [Matrix.mul_apply, Finset.sum_eq_add 0 j (Ne.symm hj)]
        · simp only [hELA1, ne_eq, not_true_eq_false, ↓reduceIte, add_zero, hA1_00, one_mul, ER,
            Matrix.of_apply, hj, not_false_eq_true, and_self, Ne.symm hj, zero_add]
          rcases zmod2_eq_zero_or_one (A1 0 j) with h | h <;> rw [h] <;> decide
        · intro k _ ⟨hk0, hkj⟩; simp [ER, hk0, hkj]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      let B : Matrix (Fin m) (Fin n') (ZMod 2) := Matrix.of fun i j ↦ A2 i.succ j.succ
      obtain ⟨r', X', Y', hr'm, hr'n, hX', hY', hB⟩ := ih B
      let hm1 : 1 + m = m + 1 := Nat.add_comm 1 m
      let hn1 : 1 + n' = n' + 1 := Nat.add_comm 1 n'
      let X2 : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2) :=
        (blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) X').reindex (finCongr hm1) (finCongr hm1)
      let Y2 : Matrix (Fin (n' + 1)) (Fin (n' + 1)) (ZMod 2) :=
        (blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) Y').reindex (finCongr hn1) (finCongr hn1)
      have hA2_blk : A2 = (blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) B).reindex
          (finCongr hm1) (finCongr hn1) := by
        ext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
          blockDiag_apply, Matrix.one_apply, Fin.val_cast, B]
        by_cases hi : i.val < 1 <;> by_cases hj : j.val < 1
        · have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
          have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
          subst hi0; subst hj0; simp [hA2_00]
        · have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
          have hj0 : j ≠ 0 := fun h ↦ hj (by rw [h]; simp)
          subst hi0; simp [hj, hA2_row0 j hj0]
        · have hi0 : i ≠ 0 := fun h ↦ hi (by rw [h]; simp)
          have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
          subst hj0; simp [hi, hA2_col0 i hi0]
        · simp only [hi, hj, ↓reduceDIte]
          congr 1 <;> exact Fin.ext (by simp; omega)
      have hX2_unit : IsUnit X2 := isUnit_reindex hm1 (isUnit_blockDiag isUnit_one hX')
      have hY2_unit : IsUnit Y2 := isUnit_reindex hn1 (isUnit_blockDiag isUnit_one hY')
      refine ⟨r' + 1, X2 * (EL * P1), (Q1 * ER) * Y2, by omega, by omega,
        hX2_unit.mul (hEL_unit.mul (isUnit_permMat σr)),
        ((isUnit_permMat σc).mul hER_unit).mul hY2_unit, ?_⟩
      have hprod : X2 * (EL * P1) * A * ((Q1 * ER) * Y2) = X2 * A2 * Y2 := by
        simp only [A2, A1, Matrix.mul_assoc]
      rw [hprod, hA2_blk]
      have hre_mul : X2 * ((blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) B).reindex
            (finCongr hm1) (finCongr hn1)) * Y2 =
          (blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) (X' * B * Y')).reindex
            (finCongr hm1) (finCongr hn1) := by
        ext i j
        simp only [X2, Y2, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        have h1 : ∀ t : Fin (n' + 1),
            ∑ k : Fin (m + 1),
              (blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) X') ((finCongr hm1).symm i)
                ((finCongr hm1).symm k) *
              (blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) B) ((finCongr hm1).symm k)
                ((finCongr hn1).symm t) =
            (blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) (X' * B)) ((finCongr hm1).symm i)
              ((finCongr hn1).symm t) := by
          intro t
          have hm_eq : blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) (X' * B) =
              blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) X' *
                blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) B := by
            rw [blockDiag_mul, one_mul]
          rw [hm_eq, Matrix.mul_apply]
          exact Fintype.sum_equiv (finCongr hm1).symm _ _ fun k ↦ rfl
        have h2 : ∑ t : Fin (n' + 1),
              (blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) (X' * B)) ((finCongr hm1).symm i)
                ((finCongr hn1).symm t) *
              (blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) Y') ((finCongr hn1).symm t)
                ((finCongr hn1).symm j) =
            (blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) (X' * B * Y')) ((finCongr hm1).symm i)
              ((finCongr hn1).symm j) := by
          have hm_eq : blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) (X' * B * Y') =
              blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) (X' * B) *
                blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) Y' := by
            rw [blockDiag_mul, one_mul]
          rw [hm_eq, Matrix.mul_apply]
          exact Fintype.sum_equiv (finCongr hn1).symm _ _ fun t ↦ rfl
        calc ∑ t : Fin (n' + 1),
              (∑ k : Fin (m + 1),
                (blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) X') ((finCongr hm1).symm i)
                  ((finCongr hm1).symm k) *
                (blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) B) ((finCongr hm1).symm k)
                  ((finCongr hn1).symm t)) *
              (blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) Y') ((finCongr hn1).symm t)
                ((finCongr hn1).symm j)
            = ∑ t : Fin (n' + 1),
                (blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) (X' * B)) ((finCongr hm1).symm i)
                  ((finCongr hn1).symm t) *
                (blockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) Y') ((finCongr hn1).symm t)
                  ((finCongr hn1).symm j) :=
              Finset.sum_congr rfl fun t _ ↦ by rw [h1 t]
          _ = _ := h2
      rw [hre_mul, hB]
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
        blockDiag_apply, rankNormalMat, Matrix.of_apply, Matrix.one_apply, Fin.val_cast]
      by_cases hi : i.val < 1 <;> by_cases hj : j.val < 1
      · simp only [hi, hj, ↓reduceDIte]
        have hi0 : i.val = 0 := by omega
        have hj0 : j.val = 0 := by omega
        simp [hi0, hj0]
      · simp only [hi, hj, ↓reduceDIte]
        have : i.val ≠ j.val := by omega
        simp [this]
      · simp only [hi, hj, ↓reduceDIte]
        have : i.val ≠ j.val := by omega
        simp [this]
      · simp only [hi, hj, ↓reduceDIte]
        have hiff : (i.val - 1 = j.val - 1 ∧ i.val - 1 < r') ↔
            (i.val = j.val ∧ i.val < r' + 1) := by
          omega
        simp [hiff]

/-! ### Matrix arrow decompositions for zero and rank normal forms -/

theorem matArrow_zero (m n : ℕ) :
    matArrow (0 : Matrix (Fin m) (Fin n) (ZMod 2)) ≋ seq (gDiscard n) (rZeroState m) := by
  induction m with
  | zero => exact symm (seq_id_right (gDiscard n))
  | succ m ih =>
    rw [matArrow_succ]
    have hz1 : (Matrix.of fun (i : Fin m) (j : Fin n) ↦
          (0 : Matrix (Fin (m + 1)) (Fin n) (ZMod 2)) (Fin.castAdd 1 i) j) = 0 := rfl
    have hz2 : (fun j : Fin n ↦
          (0 : Matrix (Fin (m + 1)) (Fin n) (ZMod 2)) (Fin.natAdd m 0) j) = 0 := rfl
    rw [hz1, hz2]
    calc seq (gCopy n) (par (matArrow (0 : Matrix (Fin m) (Fin n) (ZMod 2))) (matArrowRow 0))
        ≋ seq (gCopy n)
            (par (seq (gDiscard n) (rZeroState m)) (seq (gDiscard n) (rSpider 0 1 Prob.zero))) :=
          seq_cong (refl _) (par_cong ih (matArrowRow_zero_vec n))
      _ ≋ seq (seq (gCopy n) (par (gDiscard n) (gDiscard n)))
            (par (rZeroState m) (rSpider 0 1 Prob.zero)) :=
          trans (seq_cong (refl _) (symm (interchange _ _ _ _))) (symm (seq_assoc _ _ _))
      _ ≋ seq (gDiscard n) (rZeroState (m + 1)) :=
          seq_cong (gCopy_gDiscard_both n) (refl _)

theorem rankNormalForm_eq_reindex_blockDiag {m k r c k' : ℕ}
    (hm : r + c = m) (hk : r + k' = k) :
    rankNormalMat m k r =
      (blockDiag (1 : Matrix (Fin r) (Fin r) (ZMod 2))
        (0 : Matrix (Fin c) (Fin k') (ZMod 2))).reindex (finCongr hm) (finCongr hk) := by
  ext i j
  simp only [rankNormalMat, Matrix.reindex_apply, Matrix.submatrix_apply,
    finCongr_symm, finCongr_apply, blockDiag_apply, Matrix.of_apply,
    Matrix.one_apply, Matrix.zero_apply, Fin.val_cast]
  by_cases hi : i.val < r <;> by_cases hj : j.val < r
  · simp only [hi, hj, ↓reduceDIte, Fin.ext_iff, and_true]
  · simp only [hi, hj, ↓reduceDIte]
    have hne : i.val ≠ j.val := by omega
    simp [hne]
  · simp only [hi, hj, ↓reduceDIte, and_false, ↓reduceIte]
  · simp only [hi, hj, ↓reduceDIte, and_false, ↓reduceIte]

theorem matArrow_rankNormalForm {m k r c k' : ℕ} (hm : r + c = m) (hk : r + k' = k) :
    matArrow (rankNormalMat m k r) ≋
      castDiag hk hm (par (idDiag r) (seq (gDiscard k') (rZeroState c))) := by
  rw [rankNormalForm_eq_reindex_blockDiag hm hk]
  exact trans (matArrow_reindex hm hk _)
    (castDiag_cong hk hm
      (trans (matArrow_par _ _) (par_cong (matArrow_one r) (matArrow_zero c k'))))

theorem matArrow_stackCols_zero_right {m n₁ : ℕ} (A : Matrix (Fin m) (Fin n₁) (ZMod 2)) (n₂ : ℕ) :
    matArrow (stackCols A (0 : Matrix (Fin m) (Fin n₂) (ZMod 2))) ≋
      castDiag rfl (Nat.add_zero m) (par (matArrow A) (gDiscard n₂)) := by
  calc matArrow (stackCols A (0 : Matrix (Fin m) (Fin n₂) (ZMod 2)))
      ≋ seq (par (matArrow A) (matArrow (0 : Matrix (Fin m) (Fin n₂) (ZMod 2)))) (rXor m) :=
        matArrow_colStack A 0
    _ ≋ seq (par (seq (matArrow A) (idDiag m)) (seq (gDiscard n₂) (rZeroState m))) (rXor m) :=
        seq_cong (par_cong (symm (seq_id_right _)) (matArrow_zero m n₂)) (refl _)
    _ ≋ seq (par (matArrow A) (gDiscard n₂)) (seq (par (idDiag m) (rZeroState m)) (rXor m)) :=
        trans (seq_cong (symm (interchange _ _ _ _)) (refl _)) (seq_assoc _ _ _)
    _ ≋ seq (castDiag rfl (Nat.add_zero m) (par (matArrow A) (gDiscard n₂))) (idDiag m) :=
        seq_cong (refl _) (rXor_rZeroState_right m)
    _ ≋ castDiag rfl (Nat.add_zero m) (par (matArrow A) (gDiscard n₂)) := seq_id_right _

/-! ### `unnameDiag` functoriality lemmas -/

theorem unnameDiag_cong {n p : ℕ} {S₁ S₂ : DecZX 0 (n + p)} (h : S₁ ≋ S₂) :
    unnameDiag S₁ ≋ unnameDiag S₂ :=
  seq_cong (castDiag_cong _ _ (par_cong h (refl _))) (refl _)

theorem unnameDiag_cast_right {n p p' : ℕ} (hp : p = p') (S : DecZX 0 (n + p)) :
    unnameDiag (castDiag rfl (congrArg (n + ·) hp) S) = castDiag hp rfl (unnameDiag S) := by
  subst hp; rfl

theorem unnameDiag_scale {n p : ℕ} (s : ℝ≥0) (S : DecZX 0 (n + p)) :
    unnameDiag (scaleDiag s S) ≋ scaleDiag s (unnameDiag S) := by
  rw [unnameDiag_eq_seq, unnameDiag_eq_seq]
  have h1 : castDiag (Nat.zero_add p) (Nat.add_assoc n p p) (par (scaleDiag s S) (idDiag p)) ≋
      scaleDiag s (castDiag (Nat.zero_add p) (Nat.add_assoc n p p) (par S (idDiag p))) := by
    refine trans (castDiag_cong _ _ (scaleDiag_par_left s S (idDiag p))) ?_
    rw [scaleDiag_cast]; exact refl _
  exact trans (seq_cong h1 (refl _)) (scaleDiag_seq_left s _ _)

theorem unnameDiag_par {n₁ p₁ n₂ p₂ : ℕ}
    (S₁ : DecZX 0 (n₁ + p₁)) (S₂ : DecZX 0 (n₂ + p₂)) :
    unnameDiag (seq (castDiag (by omega : 0 + 0 = 0) rfl (par S₁ S₂))
        (midSwapBlock n₁ p₁ n₂ p₂)) ≋
      par (unnameDiag S₁) (unnameDiag S₂) := by
  have h := nameDiag_par (unnameDiag S₁) (unnameDiag S₂)
  have h1 : nameDiag (par (unnameDiag S₁) (unnameDiag S₂)) ≋
      seq (castDiag (by omega : 0 + 0 = 0) rfl (par S₁ S₂)) (midSwapBlock n₁ p₁ n₂ p₂) :=
    trans h (seq_cong (castDiag_cong _ rfl
      (par_cong (nameDiag_unnameDiag S₁) (nameDiag_unnameDiag S₂))) (refl _))
  exact trans (unnameDiag_cong (symm h1)) (unnameDiag_nameDiag _)

/-- Pulling a parallel post-composition `A ⊗ B` out of `unnameDiag`, bending `B` across `capN p`
into `B'` on the input wires and leaving `A` on the output wires. -/
theorem unnameDiag_post_par {n₁ n₂ p : ℕ} (S : DecZX 0 (n₁ + p))
    (A : DecZX n₁ n₂) (B B' : DecZX p p)
    (hB : seq (par B (idDiag p)) (capN p) ≋ seq (par (idDiag p) B') (capN p)) :
    unnameDiag (seq S (par A B)) ≋ seq B' (seq (unnameDiag S) A) := by
  rw [unnameDiag_eq_seq, unnameDiag_eq_seq]
  have hstep1 :
      castDiag (Nat.zero_add p) (Nat.add_assoc n₂ p p) (par (seq S (par A B)) (idDiag p)) ≋
      seq (castDiag (Nat.zero_add p) (Nat.add_assoc n₁ p p) (par S (idDiag p)))
        (par A (par B (idDiag p))) := by
    have h1 : par (seq S (par A B)) (idDiag p) ≋
        seq (par S (idDiag p)) (par (par A B) (idDiag p)) :=
      trans (par_cong (refl _) (symm (seq_id_left (idDiag p)))) (symm (interchange _ _ _ _))
    have h2 := castDiag_cong (Nat.zero_add p) (Nat.add_assoc n₂ p p) h1
    rw [castDiag_seq (Nat.zero_add p) (Nat.add_assoc n₁ p p) (Nat.add_assoc n₂ p p)] at h2
    exact trans h2 (seq_cong (refl _) (par_assoc A B (idDiag p)))
  have hstep2 :
      seq (par A (par B (idDiag p))) (castDiag rfl (Nat.add_zero n₂) (par (idDiag n₂) (capN p))) ≋
      seq (par (idDiag n₁) (par (idDiag p) B'))
        (seq (castDiag rfl (Nat.add_zero n₁) (par (idDiag n₁) (capN p))) A) := by
    have hL : seq (par A (par B (idDiag p)))
          (castDiag rfl (Nat.add_zero n₂) (par (idDiag n₂) (capN p))) ≋
        castDiag rfl (Nat.add_zero n₂) (par A (seq (par B (idDiag p)) (capN p))) := by
      have hcs : seq (par A (par B (idDiag p)))
            (castDiag rfl (Nat.add_zero n₂) (par (idDiag n₂) (capN p))) =
          castDiag rfl (Nat.add_zero n₂)
            (seq (par A (par B (idDiag p))) (par (idDiag n₂) (capN p))) :=
        (castDiag_seq rfl rfl (Nat.add_zero n₂) _ _).symm
      rw [hcs]
      exact castDiag_cong rfl _
        (trans (interchange _ _ _ _) (par_cong (seq_id_right A) (refl _)))
    have hR : seq (par (idDiag n₁) (par (idDiag p) B'))
          (seq (castDiag rfl (Nat.add_zero n₁) (par (idDiag n₁) (capN p))) A) ≋
        castDiag rfl (Nat.add_zero n₂) (par A (seq (par (idDiag p) B') (capN p))) := by
      have h1 : seq (castDiag rfl (Nat.add_zero n₁) (par (idDiag n₁) (capN p))) A ≋
          castDiag rfl (Nat.add_zero n₂) (par A (capN p)) := by
        have hpe := symm (par_empty_right A)
        calc seq (castDiag rfl (Nat.add_zero n₁) (par (idDiag n₁) (capN p))) A
            ≋ seq (castDiag rfl (Nat.add_zero n₁) (par (idDiag n₁) (capN p)))
                (castDiag (Nat.add_zero n₁) (Nat.add_zero n₂) (par A empty)) :=
              seq_cong (refl _) hpe
          _ = castDiag rfl (Nat.add_zero n₂)
                (seq (par (idDiag n₁) (capN p)) (par A empty)) :=
              (castDiag_seq rfl (Nat.add_zero n₁) (Nat.add_zero n₂) _ _).symm
          _ ≋ castDiag rfl (Nat.add_zero n₂) (par A (capN p)) :=
              castDiag_cong rfl _ (trans (interchange _ _ _ _)
                (par_cong (seq_id_left A) (seq_id_right _)))
      have hcs : seq (par (idDiag n₁) (par (idDiag p) B'))
            (castDiag rfl (Nat.add_zero n₂) (par A (capN p))) =
          castDiag rfl (Nat.add_zero n₂)
            (seq (par (idDiag n₁) (par (idDiag p) B')) (par A (capN p))) :=
        (castDiag_seq rfl rfl (Nat.add_zero n₂) _ _).symm
      exact trans (seq_cong (refl _) h1) (by
        rw [hcs]
        exact castDiag_cong rfl _
          (trans (interchange _ _ _ _) (par_cong (seq_id_left A) (refl _))))
    exact trans hL (trans (castDiag_cong rfl _ (par_cong (refl A) hB)) (symm hR))
  have hstep3 :
      seq (castDiag (Nat.zero_add p) (Nat.add_assoc n₁ p p) (par S (idDiag p)))
        (par (idDiag n₁) (par (idDiag p) B')) ≋
      seq B' (castDiag (Nat.zero_add p) (Nat.add_assoc n₁ p p) (par S (idDiag p))) := by
    have hpa : par (idDiag n₁) (par (idDiag p) B') ≋
        castDiag (Nat.add_assoc n₁ p p) (Nat.add_assoc n₁ p p) (par (idDiag (n₁ + p)) B') := by
      have h := symm (par_assoc (idDiag n₁) (idDiag p) B')
      exact trans h (castDiag_cong _ _ (par_cong (idDiag_add n₁ p) (refl B')))
    have h1 := seq_cong (refl (castDiag (Nat.zero_add p) (Nat.add_assoc n₁ p p) (par S (idDiag p))))
      hpa
    rw [← castDiag_seq (Nat.zero_add p) (Nat.add_assoc n₁ p p) (Nat.add_assoc n₁ p p)] at h1
    have h2 : seq (par S (idDiag p)) (par (idDiag (n₁ + p)) B') ≋
        seq (par empty B') (par S (idDiag p)) :=
      trans (interchange _ _ _ _)
        (trans (par_cong (trans (seq_id_right S) (symm (seq_id_left S)))
            (trans (seq_id_left B') (symm (seq_id_right B'))))
          (symm (interchange _ _ _ _)))
    have h3 := trans h1 (castDiag_cong (Nat.zero_add p) (Nat.add_assoc n₁ p p) h2)
    rw [castDiag_seq (Nat.zero_add p) (Nat.zero_add p) (Nat.add_assoc n₁ p p)] at h3
    exact trans h3 (seq_cong (par_empty_left B') (refl _))
  calc seq (castDiag (Nat.zero_add p) (Nat.add_assoc n₂ p p) (par (seq S (par A B)) (idDiag p)))
          (castDiag rfl (Nat.add_zero n₂) (par (idDiag n₂) (capN p)))
      ≋ seq (castDiag (Nat.zero_add p) (Nat.add_assoc n₁ p p) (par S (idDiag p)))
          (seq (par A (par B (idDiag p)))
            (castDiag rfl (Nat.add_zero n₂) (par (idDiag n₂) (capN p)))) :=
        trans (seq_cong hstep1 (refl _)) (seq_assoc _ _ _)
    _ ≋ seq (seq (castDiag (Nat.zero_add p) (Nat.add_assoc n₁ p p) (par S (idDiag p)))
            (par (idDiag n₁) (par (idDiag p) B')))
          (seq (castDiag rfl (Nat.add_zero n₁) (par (idDiag n₁) (capN p))) A) :=
        trans (seq_cong (refl _) hstep2) (symm (seq_assoc _ _ _))
    _ ≋ seq B' (seq (seq (castDiag (Nat.zero_add p) (Nat.add_assoc n₁ p p) (par S (idDiag p)))
            (castDiag rfl (Nat.add_zero n₁) (par (idDiag n₁) (capN p)))) A) :=
        trans (seq_cong hstep3 (refl _)) (trans (seq_assoc _ _ _)
          (seq_cong (refl B') (symm (seq_assoc _ _ _))))

/-! ### Core reduction steps for Proposition 12 (`prop:banf`) -/

/-- Step 2 core: unnaming the canonical rank-normal-form state splits off
`(idDiag r ⊗ rZeroEffect c)` followed by `(idDiag r ⊗ gUniform k')` and scalar `2 ^ r`. -/
theorem unnameDiag_rankNormal_id (r k' c : ℕ) :
    unnameDiag
      (seq (gUniform (r + k'))
        (seq (gCopy (r + k'))
          (par (idDiag (r + k')) (par (idDiag r) (seq (gDiscard k') (rZeroState c)))))) ≋
    scaleDiag ((2 : ℝ≥0) ^ r)
      (seq (castDiag rfl (Nat.add_zero r) (par (idDiag r) (rZeroEffect c)))
        (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))) := by
  let S₁ : DecZX 0 (r + r) := seq (gUniform r) (gCopy r)
  let S₂ : DecZX 0 (k' + c) :=
    castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform k') (rZeroState c))
  have hS₂_copy :
      seq (gUniform k') (seq (gCopy k') (par (idDiag k') (seq (gDiscard k') (rZeroState c)))) ≋
      S₂ := by
    have h1 : seq (gCopy k') (par (idDiag k') (seq (gDiscard k') (rZeroState c))) ≋
        castDiag (Nat.add_zero k') rfl (par (idDiag k') (rZeroState c)) := by
      calc seq (gCopy k') (par (idDiag k') (seq (gDiscard k') (rZeroState c)))
          ≋ seq (gCopy k') (par (seq (idDiag k') (idDiag k')) (seq (gDiscard k') (rZeroState c))) :=
            seq_cong (refl _) (par_cong (symm (seq_id_left _)) (refl _))
        _ ≋ seq (seq (gCopy k') (par (idDiag k') (gDiscard k')))
              (par (idDiag k') (rZeroState c)) :=
            trans (seq_cong (refl _) (symm (interchange _ _ _ _))) (symm (seq_assoc _ _ _))
        _ ≋ seq (idDiag k') (castDiag (Nat.add_zero k') rfl (par (idDiag k') (rZeroState c))) :=
            seq_cong (gCopy_gDiscard_right k') (refl _)
        _ ≋ castDiag (Nat.add_zero k') rfl (par (idDiag k') (rZeroState c)) := seq_id_left _
    have h2 : seq (gUniform k') (castDiag (Nat.add_zero k') rfl (par (idDiag k') (rZeroState c))) ≋
        S₂ := by
      have hpe := symm (par_empty_right (gUniform k'))
      calc seq (gUniform k') (castDiag (Nat.add_zero k') rfl (par (idDiag k') (rZeroState c)))
          ≋ seq (castDiag (by omega : 0 + 0 = 0) (Nat.add_zero k') (par (gUniform k') empty))
              (castDiag (Nat.add_zero k') rfl (par (idDiag k') (rZeroState c))) :=
            seq_cong hpe (refl _)
        _ = castDiag (by omega : 0 + 0 = 0) rfl
              (seq (par (gUniform k') empty) (par (idDiag k') (rZeroState c))) :=
            (castDiag_seq (by omega : 0 + 0 = 0) (Nat.add_zero k') rfl _ _).symm
        _ ≋ S₂ := castDiag_cong _ rfl (trans (interchange _ _ _ _)
              (par_cong (seq_id_right _) (seq_id_left _)))
    exact trans (seq_cong (refl _) h1) h2
  have hstate :
      seq (gUniform (r + k'))
        (seq (gCopy (r + k'))
          (par (idDiag (r + k')) (par (idDiag r) (seq (gDiscard k') (rZeroState c))))) ≋
      seq (castDiag (by omega : 0 + 0 = 0) rfl (par S₁ S₂)) (midSwapBlock r r k' c) := by
    have hnat := symm (midSwapBlock_nat (idDiag r) (idDiag r) (idDiag k')
      (seq (gDiscard k') (rZeroState c)))
    have hpar_id :
        par (idDiag (r + k')) (par (idDiag r) (seq (gDiscard k') (rZeroState c))) ≋
        par (par (idDiag r) (idDiag k')) (par (idDiag r) (seq (gDiscard k') (rZeroState c))) :=
      par_cong (symm (idDiag_add r k')) (refl _)
    have hleft :
        seq (castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform r) (gUniform k')))
          (seq (par (gCopy r) (gCopy k'))
            (par (par (idDiag r) (idDiag r))
              (par (idDiag k') (seq (gDiscard k') (rZeroState c))))) ≋
        castDiag (by omega : 0 + 0 = 0) rfl (par S₁ S₂) := by
      have hi1 := interchange (gCopy r) (gCopy k') (par (idDiag r) (idDiag r))
        (par (idDiag k') (seq (gDiscard k') (rZeroState c)))
      have hi2 := interchange (gUniform r) (gUniform k')
        (seq (gCopy r) (par (idDiag r) (idDiag r)))
        (seq (gCopy k') (par (idDiag k') (seq (gDiscard k') (rZeroState c))))
      have hcs : seq (castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform r) (gUniform k')))
            (seq (par (gCopy r) (gCopy k'))
              (par (par (idDiag r) (idDiag r))
                (par (idDiag k') (seq (gDiscard k') (rZeroState c))))) =
          castDiag (by omega : 0 + 0 = 0) rfl
            (seq (par (gUniform r) (gUniform k'))
              (seq (par (gCopy r) (gCopy k'))
                (par (par (idDiag r) (idDiag r))
                  (par (idDiag k') (seq (gDiscard k') (rZeroState c)))))) :=
        (castDiag_seq (by omega : 0 + 0 = 0) rfl rfl _ _).symm
      rw [hcs]
      refine castDiag_cong _ rfl (trans (seq_cong (refl _) hi1) (trans hi2 (par_cong ?_ hS₂_copy)))
      exact seq_cong (refl _) (trans (seq_cong (refl _) (idDiag_add r r)) (seq_id_right _))
    calc seq (gUniform (r + k'))
            (seq (gCopy (r + k'))
              (par (idDiag (r + k')) (par (idDiag r) (seq (gDiscard k') (rZeroState c)))))
        ≋ seq (castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform r) (gUniform k')))
            (seq (seq (par (gCopy r) (gCopy k')) (midSwapBlock r r k' k'))
              (par (par (idDiag r) (idDiag k'))
                (par (idDiag r) (seq (gDiscard k') (rZeroState c))))) :=
          seq_cong (gUniform_add r k') (seq_cong (gCopy_par r k') hpar_id)
      _ ≋ seq (castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform r) (gUniform k')))
            (seq (par (gCopy r) (gCopy k'))
              (seq (par (par (idDiag r) (idDiag r))
                    (par (idDiag k') (seq (gDiscard k') (rZeroState c))))
                (midSwapBlock r r k' c))) :=
          seq_cong (refl _) (trans (seq_assoc _ _ _) (seq_cong (refl _) hnat))
      _ ≋ seq (seq (castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform r) (gUniform k')))
              (seq (par (gCopy r) (gCopy k'))
                (par (par (idDiag r) (idDiag r))
                  (par (idDiag k') (seq (gDiscard k') (rZeroState c))))))
            (midSwapBlock r r k' c) :=
          trans (seq_cong (refl _) (symm (seq_assoc _ _ _))) (symm (seq_assoc _ _ _))
      _ ≋ seq (castDiag (by omega : 0 + 0 = 0) rfl (par S₁ S₂)) (midSwapBlock r r k' c) :=
          seq_cong hleft (refl _)
  have hU₂ : unnameDiag S₂ ≋ seq (rZeroEffect c) (gUniform k') := by
    rw [unnameDiag_eq_seq]
    dsimp only [S₂]
    have hpa : castDiag (Nat.zero_add c) (Nat.add_assoc k' c c)
          (par (castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform k') (rZeroState c)))
            (idDiag c)) ≋
        castDiag (Nat.zero_add c) rfl
          (par (gUniform k') (castDiag (Nat.zero_add c) rfl (par (rZeroState c) (idDiag c)))) := by
      have h1 : par (castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform k') (rZeroState c)))
            (idDiag c) =
          castDiag (by omega : (0 + 0) + c = 0 + c) rfl
            (par (par (gUniform k') (rZeroState c)) (idDiag c)) :=
        (castDiag_par (by omega : 0 + 0 = 0) (rfl : k' + c = k' + c) (rfl : c = c) (rfl : c = c)
          _ _).symm
      rw [h1, castDiag_comp]
      have h2 := castDiag_cong (by omega : 0 + (0 + c) = c) rfl
        (par_assoc (gUniform k') (rZeroState c) (idDiag c))
      rw [castDiag_comp] at h2
      have h3 : castDiag (by omega : 0 + (0 + c) = c) rfl
            (par (gUniform k') (par (rZeroState c) (idDiag c))) =
          castDiag (Nat.zero_add c) rfl
            (par (gUniform k')
              (castDiag (Nat.zero_add c) rfl (par (rZeroState c) (idDiag c)))) := by
        have hp : castDiag (by omega : 0 + (0 + c) = 0 + c) rfl
              (par (gUniform k') (par (rZeroState c) (idDiag c))) =
            par (gUniform k') (castDiag (Nat.zero_add c) rfl (par (rZeroState c) (idDiag c))) :=
          castDiag_par (rfl : 0 = 0) (rfl : k' = k') (Nat.zero_add c) (rfl : c + c = c + c) _ _
        rw [← hp, castDiag_comp]
      rw [← h3]; exact h2
    have hcomp : seq (castDiag (Nat.zero_add c) rfl
            (par (gUniform k') (castDiag (Nat.zero_add c) rfl (par (rZeroState c) (idDiag c)))))
          (castDiag rfl (Nat.add_zero k') (par (idDiag k') (capN c))) ≋
        castDiag (Nat.zero_add c) (Nat.add_zero k') (par (gUniform k') (rZeroEffect c)) := by
      rw [← castDiag_seq (Nat.zero_add c) rfl (Nat.add_zero k')]
      exact castDiag_cong _ _ (trans (interchange _ _ _ _)
        (par_cong (seq_id_right _) (capN_rZeroState_eq_rZeroEffect c)))
    have hsplit : castDiag (Nat.zero_add c) (Nat.add_zero k') (par (gUniform k') (rZeroEffect c)) ≋
        seq (rZeroEffect c) (gUniform k') := by
      have h1 : par (gUniform k') (rZeroEffect c) ≋
          seq (par empty (rZeroEffect c)) (par (gUniform k') empty) :=
        trans (par_cong (symm (seq_id_left _)) (symm (seq_id_right _)))
          (symm (interchange _ _ _ _))
      have h2 := castDiag_cong (Nat.zero_add c) (Nat.add_zero k') h1
      rw [castDiag_seq (Nat.zero_add c) (by omega : 0 + 0 = 0) (Nat.add_zero k')] at h2
      exact trans h2 (seq_cong (par_empty_left _) (par_empty_right _))
    exact trans (seq_cong hpa (refl _)) (trans hcomp hsplit)
  calc unnameDiag
          (seq (gUniform (r + k'))
            (seq (gCopy (r + k'))
              (par (idDiag (r + k')) (par (idDiag r) (seq (gDiscard k') (rZeroState c))))))
      ≋ unnameDiag (seq (castDiag (by omega : 0 + 0 = 0) rfl (par S₁ S₂))
          (midSwapBlock r r k' c)) := unnameDiag_cong hstate
    _ ≋ par (unnameDiag S₁) (unnameDiag S₂) := unnameDiag_par S₁ S₂
    _ ≋ par (scaleDiag ((2 : ℝ≥0) ^ r) (idDiag r)) (seq (rZeroEffect c) (gUniform k')) :=
        par_cong (unnameDiag_gUniform_gCopy r) hU₂
    _ ≋ scaleDiag ((2 : ℝ≥0) ^ r) (par (idDiag r) (seq (rZeroEffect c) (gUniform k'))) :=
        scaleDiag_par_left _ _ _
    _ ≋ scaleDiag ((2 : ℝ≥0) ^ r)
          (seq (castDiag rfl (Nat.add_zero r) (par (idDiag r) (rZeroEffect c)))
            (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))) := by
        refine scaleDiag_cong _ ?_
        exact trans (par_cong (symm (seq_id_left (idDiag r))) (refl _))
          (symm (interchange _ _ _ _))

/-- Step 3 core: feeding `idDiag r ⊗ gUniform a` into `(D₁ | I_a ; D₂ | 0)` absorbs `D₁` and leaves
`gUniform a ⊗ matArrow D₂`. -/
private theorem uniform_absorb_upper_block {r a e : ℕ}
    (D₁ : Matrix (Fin a) (Fin r) (ZMod 2)) (D₂ : Matrix (Fin e) (Fin r) (ZMod 2)) :
    seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a)))
      (matArrow (stackRows (stackCols D₁ (1 : Matrix (Fin a) (Fin a) (ZMod 2)))
        (stackCols D₂ (0 : Matrix (Fin e) (Fin a) (ZMod 2))))) ≋
    castDiag (Nat.zero_add r) rfl (par (gUniform a) (matArrow D₂)) := by
  let M_left : Matrix (Fin (a + e)) (Fin ((a + a) + e)) (ZMod 2) :=
    blockDiag (stackCols (1 : Matrix (Fin a) (Fin a) (ZMod 2)) 1)
      (1 : Matrix (Fin e) (Fin e) (ZMod 2))
  let σ : Equiv.Perm (Fin ((a + e) + (a + 0))) := midSwapPerm a e a 0
  let h_in : (a + e) + (a + 0) = (a + e) + a := rfl
  let h_out : (a + e) + (a + 0) = (a + a) + e := by omega
  let M_mid : Matrix (Fin ((a + a) + e)) (Fin ((a + e) + a)) (ZMod 2) :=
    (permMat σ).reindex (finCongr h_out) (finCongr h_in)
  let M_right : Matrix (Fin ((a + e) + a)) (Fin (r + a)) (ZMod 2) :=
    blockDiag (stackRows D₁ D₂) (1 : Matrix (Fin a) (Fin a) (ZMod 2))
  have hfac : stackRows (stackCols D₁ (1 : Matrix (Fin a) (Fin a) (ZMod 2)))
        (stackCols D₂ (0 : Matrix (Fin e) (Fin a) (ZMod 2))) =
      M_left * (M_mid * M_right) := by
    have hMR : ∀ (u : Fin ((a + a) + e)) (j : Fin (r + a)),
        (M_mid * M_right) u j = M_right (Fin.cast h_in (σ.symm (Fin.cast h_out.symm u))) j := by
      intro u j
      simp only [Matrix.mul_apply, M_mid, Matrix.reindex_apply, Matrix.submatrix_apply,
        finCongr_symm, finCongr_apply, permMat_apply]
      rw [Finset.sum_eq_single (Fin.cast h_in (σ.symm (Fin.cast h_out.symm u)))]
      · simp
      · intro t _ ht
        have hne : Fin.cast h_out.symm u ≠ σ t := by
          intro heq
          apply ht
          have h1 := congrArg σ.symm heq
          simp only [Equiv.symm_apply_apply] at h1
          exact Fin.ext (by simpa using congrArg Fin.val h1.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hσ_symm : ∀ w : Fin ((a + e) + (a + 0)),
        (σ.symm w).val =
          if w.val < a then w.val
          else if w.val < a + a then w.val + e
          else w.val - a := by
      intro w
      have hw : w.val < a + e + a := by have := w.isLt; omega
      have hfwd := midSwapPerm_apply a e a 0 (σ.symm w)
      simp only [σ, Equiv.apply_symm_apply] at hfwd
      have hlt : (σ.symm w).val < a + e + a := by have := (σ.symm w).isLt; omega
      grind (splits := 20)
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    simp_rw [hMR]
    by_cases hi : i.val < a
    · have hML_right : ∀ t : Fin e, M_left i (Fin.natAdd (a + a) t) = 0 := by
        intro t
        simp [M_left, blockDiag_apply, hi]
      simp_rw [hML_right, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Fin.sum_univ_add]
      have hML1 : ∀ t : Fin a,
          M_left i (Fin.castAdd e (Fin.castAdd a t)) =
            if (⟨i.val, hi⟩ : Fin a) = t then 1 else 0 := by
        intro t
        have hlt : t.val < a + a := by omega
        simp [M_left, blockDiag_apply, stackCols_apply, hi, t.isLt, hlt, Matrix.one_apply,
          Fin.ext_iff]
      have hML2 : ∀ t : Fin a,
          M_left i (Fin.castAdd e (Fin.natAdd a t)) =
            if (⟨i.val, hi⟩ : Fin a) = t then 1 else 0 := by
        intro t
        simp [M_left, blockDiag_apply, stackCols_apply, hi, Matrix.one_apply, Fin.ext_iff]
      simp_rw [hML1, hML2]
      rw [Finset.sum_eq_single ⟨i.val, hi⟩, Finset.sum_eq_single ⟨i.val, hi⟩]
      · simp only [↓reduceIte, one_mul, M_right, blockDiag_apply, stackRows_apply,
          stackCols_apply, Matrix.one_apply, hi, ↓reduceDIte, Fin.val_cast]
        have hv1 : (σ.symm (Fin.cast h_out.symm
              (Fin.castAdd e (Fin.castAdd a ⟨i.val, hi⟩)))).val = i.val := by
          rw [hσ_symm]; simp [hi]
        have hv2 : (σ.symm (Fin.cast h_out.symm
              (Fin.castAdd e (Fin.natAdd a ⟨i.val, hi⟩)))).val = a + i.val + e := by
          rw [hσ_symm]
          simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
          have h1 : ¬ (a + i.val < a) := by omega
          have h2 : a + i.val < a + a := by omega
          simp [h1, h2]
        have hlt1 : i.val < a + e := by omega
        have hge2 : ¬ (a + i.val + e < a + e) := by omega
        have hsub : a + i.val + e - (a + e) = i.val := by omega
        simp only [hv1, hv2, hlt1, hge2, hi, ↓reduceDIte]
        by_cases hj : j.val < r
        · simp [hj]
        · simp [hj, Fin.ext_iff, hsub]
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hML_left : ∀ t : Fin (a + a), M_left i (Fin.castAdd e t) = 0 := by
        intro t
        simp [M_left, blockDiag_apply, hi, t.isLt]
      have hML_right : ∀ t : Fin e,
          M_left i (Fin.natAdd (a + a) t) =
            if (⟨i.val - a, by omega⟩ : Fin e) = t then 1 else 0 := by
        intro t
        simp [M_left, blockDiag_apply, hi, Matrix.one_apply, Fin.ext_iff]
      simp_rw [hML_left, hML_right, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single ⟨i.val - a, by omega⟩]
      · simp only [↓reduceIte, one_mul, M_right, blockDiag_apply, stackRows_apply,
          stackCols_apply, Matrix.zero_apply, hi, ↓reduceDIte, Fin.val_cast]
        have hv : (σ.symm (Fin.cast h_out.symm
              (Fin.natAdd (a + a) ⟨i.val - a, by omega⟩))).val = i.val := by
          rw [hσ_symm]
          simp only [Fin.val_cast, Fin.val_natAdd]
          have h1 : ¬ (a + a + (i.val - a) < a) := by omega
          have h2 : ¬ (a + a + (i.val - a) < a + a) := by omega
          simp [h1, h2]; omega
        have hlt1 : i.val < a + e := i.isLt
        simp only [hv, hlt1, hi, ↓reduceDIte]
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hfac]
  have hM_right : matArrow M_right ≋
      par (seq (gCopy r) (par (matArrow D₁) (matArrow D₂))) (idDiag a) :=
    trans (matArrow_par _ _) (par_cong (matArrow_fromRows D₁ D₂) (matArrow_one a))
  have hM_mid : matArrow M_mid ≋ midSwapBlock a e a 0 := by
    have h1 := trans (matArrow_reindex h_out h_in (permMat σ))
      (castDiag_cong h_in h_out (matArrow_perm σ))
    exact trans h1 (symm (midSwapBlock_eq_permDiag a e a 0))
  have hM_left : matArrow M_left ≋ par (rXor a) (idDiag e) :=
    trans (matArrow_par _ _) (par_cong (matArrow_stackCols_one a) (matArrow_one e))
  have hmid_nat :
      seq (castDiag (Nat.add_zero r) rfl (par (seq (gCopy r) (par (matArrow D₁) (matArrow D₂)))
            (gUniform a)))
        (midSwapBlock a e a 0) ≋
      seq (gCopy r)
        (par (castDiag (Nat.add_zero r) rfl (par (matArrow D₁) (gUniform a))) (matArrow D₂)) := by
    have h1 : par (seq (gCopy r) (par (matArrow D₁) (matArrow D₂))) (gUniform a) ≋
        seq (par (gCopy r) (idDiag 0))
          (par (par (matArrow D₁) (matArrow D₂)) (par (gUniform a) empty)) := by
      have hg : gUniform a ≋ seq (idDiag 0) (par (gUniform a) empty) :=
        trans (symm (par_empty_right (gUniform a))) (symm (seq_id_left _))
      exact trans (par_cong (refl _) hg) (symm (interchange _ _ _ _))
    have hnat := midSwapBlock_nat (matArrow D₁) (matArrow D₂) (gUniform a) empty
    have hms_in : midSwapBlock r r 0 0 ≋
        castDiag rfl (by omega : (r + r) + (0 + 0) = (r + 0) + (r + 0))
          (idDiag ((r + r) + (0 + 0))) := midSwapBlock_zero_c r r 0
    have hstepA :
        seq (castDiag (by omega : (r + r) + (0 + 0) = r + r) rfl
              (par (par (matArrow D₁) (matArrow D₂)) (par (gUniform a) empty)))
          (midSwapBlock a e a 0) ≋
        par (castDiag (Nat.add_zero r) rfl (par (matArrow D₁) (gUniform a))) (matArrow D₂) := by
      have hcs : castDiag (by omega : (r + r) + (0 + 0) = r + r) rfl
            (seq (par (par (matArrow D₁) (matArrow D₂)) (par (gUniform a) empty))
              (midSwapBlock a e a 0)) =
          seq (castDiag (by omega : (r + r) + (0 + 0) = r + r) rfl
              (par (par (matArrow D₁) (matArrow D₂)) (par (gUniform a) empty)))
            (midSwapBlock a e a 0) :=
        castDiag_seq (by omega : (r + r) + (0 + 0) = r + r) rfl rfl _ _
      rw [← hcs]
      have h2 := castDiag_cong (by omega : (r + r) + (0 + 0) = r + r) rfl hnat
      rw [castDiag_seq (by omega : (r + r) + (0 + 0) = r + r)
        (by omega : (r + 0) + (r + 0) = r + r) rfl] at h2
      have hms_id : castDiag (by omega : (r + r) + (0 + 0) = r + r)
            (by omega : (r + 0) + (r + 0) = r + r) (midSwapBlock r r 0 0) ≋ idDiag (r + r) := by
        have h := castDiag_cong (by omega : (r + r) + (0 + 0) = r + r)
          (by omega : (r + 0) + (r + 0) = r + r) hms_in
        rw [castDiag_comp] at h
        have hi : castDiag (by omega : (r + r) + (0 + 0) = r + r)
              (by omega : (r + r) + (0 + 0) = r + r) (idDiag ((r + r) + (0 + 0))) =
            idDiag (r + r) :=
          castDiag_idDiag (a := (r + r) + (0 + 0)) (d := r + r) (by omega) (by omega) (by omega)
        rw [hi] at h; exact h
      have hpc : castDiag (by omega : (r + 0) + (r + 0) = r + r) rfl
            (par (par (matArrow D₁) (gUniform a)) (par (matArrow D₂) empty)) =
          par (castDiag (Nat.add_zero r) rfl (par (matArrow D₁) (gUniform a)))
            (castDiag (Nat.add_zero r) (Nat.add_zero e) (par (matArrow D₂) empty)) :=
        castDiag_par (Nat.add_zero r) (rfl : a + a = a + a) (Nat.add_zero r) (Nat.add_zero e) _ _
      rw [hpc] at h2
      exact trans h2 (trans (seq_cong hms_id (refl _))
        (trans (seq_id_left _) (par_cong (refl _) (par_empty_right (matArrow D₂)))))
    have hpc1 := castDiag_cong (Nat.add_zero r) rfl h1
    rw [castDiag_seq (Nat.add_zero r) (by omega : (r + r) + (0 + 0) = r + r) rfl] at hpc1
    have hgc : castDiag (Nat.add_zero r) (by omega : (r + r) + (0 + 0) = r + r)
          (par (gCopy r) (idDiag 0)) ≋ gCopy r := par_empty_right (gCopy r)
    exact trans (seq_cong (trans hpc1 (seq_cong hgc (refl _))) (refl _))
      (trans (seq_assoc _ _ _) (seq_cong (refl _) hstepA))
  have hD₁_absorb :
      seq (castDiag (Nat.add_zero r) rfl (par (matArrow D₁) (gUniform a))) (rXor a) ≋
      seq (gDiscard r) (gUniform a) := by
    have h1 : castDiag (Nat.add_zero r) rfl (par (matArrow D₁) (gUniform a)) ≋
        seq (matArrow D₁) (castDiag (Nat.add_zero a) rfl (par (idDiag a) (gUniform a))) := by
      have hp : par (matArrow D₁) (gUniform a) ≋
          seq (par (matArrow D₁) empty) (par (idDiag a) (gUniform a)) :=
        trans (par_cong (symm (seq_id_right _)) (symm (seq_id_left _)))
          (symm (interchange _ _ _ _))
      have hc := castDiag_cong (Nat.add_zero r) rfl hp
      rw [castDiag_seq (Nat.add_zero r) (Nat.add_zero a) rfl] at hc
      exact trans hc (seq_cong (par_empty_right _) (refl _))
    exact trans (seq_cong h1 (refl _))
      (trans (seq_assoc _ _ _)
        (trans (seq_cong (refl _) (rXor_gUniform_absorb a))
          (trans (symm (seq_assoc _ _ _)) (seq_cong (matArrow_gDiscard D₁) (refl _)))))
  calc seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a)))
          (matArrow (M_left * (M_mid * M_right)))
      ≋ seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a)))
          (seq (matArrow M_right) (seq (matArrow M_mid) (matArrow M_left))) :=
        seq_cong (refl _) (trans (symm (matArrow_mul _ _))
          (trans (seq_cong (symm (matArrow_mul _ _)) (refl _)) (seq_assoc _ _ _)))
    _ ≋ seq (seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a))) (matArrow M_right))
          (seq (matArrow M_mid) (matArrow M_left)) := symm (seq_assoc _ _ _)
    _ ≋ seq (castDiag (Nat.add_zero r) rfl
            (par (seq (gCopy r) (par (matArrow D₁) (matArrow D₂))) (gUniform a)))
          (seq (midSwapBlock a e a 0) (par (rXor a) (idDiag e))) := by
        have htop : seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a)))
              (matArrow M_right) ≋
            castDiag (Nat.add_zero r) rfl
              (par (seq (gCopy r) (par (matArrow D₁) (matArrow D₂))) (gUniform a)) := by
          have h1 := seq_cong (refl (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a))))
            hM_right
          have hcs : seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a)))
                (par (seq (gCopy r) (par (matArrow D₁) (matArrow D₂))) (idDiag a)) =
              castDiag (Nat.add_zero r) rfl
                (seq (par (idDiag r) (gUniform a))
                  (par (seq (gCopy r) (par (matArrow D₁) (matArrow D₂))) (idDiag a))) :=
            (castDiag_seq (Nat.add_zero r) rfl rfl _ _).symm
          rw [hcs] at h1
          exact trans h1 (castDiag_cong _ rfl (trans (interchange _ _ _ _)
            (par_cong (seq_id_left _) (seq_id_right _))))
        exact seq_cong htop (seq_cong hM_mid hM_left)
    _ ≋ seq (seq (gCopy r)
            (par (castDiag (Nat.add_zero r) rfl (par (matArrow D₁) (gUniform a))) (matArrow D₂)))
          (par (rXor a) (idDiag e)) :=
        trans (symm (seq_assoc _ _ _)) (seq_cong hmid_nat (refl _))
    _ ≋ seq (gCopy r) (par (seq (gDiscard r) (gUniform a)) (matArrow D₂)) :=
        trans (seq_assoc _ _ _)
          (seq_cong (refl _) (trans (interchange _ _ _ _)
            (par_cong hD₁_absorb (seq_id_right _))))
    _ ≋ seq (seq (gCopy r) (par (gDiscard r) (idDiag r))) (par (gUniform a) (matArrow D₂)) :=
        trans (seq_cong (refl _) (trans (par_cong (refl _) (symm (seq_id_left _)))
          (symm (interchange _ _ _ _)))) (symm (seq_assoc _ _ _))
    _ ≋ castDiag (Nat.zero_add r) rfl (par (gUniform a) (matArrow D₂)) := by
        have hgd1 : seq (gCopy r) (castDiag rfl (Nat.zero_add r) (par (gDiscard r) (idDiag r))) =
            castDiag rfl (Nat.zero_add r) (seq (gCopy r) (par (gDiscard r) (idDiag r))) :=
          (castDiag_seq rfl rfl (Nat.zero_add r) _ _).symm
        have hgd : seq (seq (gCopy r) (castDiag rfl (Nat.zero_add r) (par (gDiscard r) (idDiag r))))
              (castDiag (Nat.zero_add r) rfl (par (gUniform a) (matArrow D₂))) =
            seq (seq (gCopy r) (par (gDiscard r) (idDiag r))) (par (gUniform a) (matArrow D₂)) := by
          rw [hgd1, seq_castDiag_mid (Nat.zero_add r), castDiag_comp, castDiag_rfl]
        rw [← hgd]
        exact trans (seq_cong (gCopy_gDiscard_left r) (refl _)) (seq_id_left _)

private theorem gUniform_cast_eq {a b : ℕ} (h : a = b) :
    castDiag rfl h (gUniform a) = gUniform b := by
  subst h; rfl

/-- Step 3 full: reducing `C₂` via rank normal form and absorbing the upper block leaves
`scaleDiag (2 ^ f) (seq (gUniform a ⊗ matArrow D₂) (matArrow Q₁⁻¹))`. -/
theorem reduce_uniform_stackCols {n r k' : ℕ}
    (C₁ : Matrix (Fin n) (Fin r) (ZMod 2)) (C₂ : Matrix (Fin n) (Fin k') (ZMod 2)) :
    ∃ (a e f : ℕ) (hn : a + e = n)
      (D₂ : Matrix (Fin e) (Fin r) (ZMod 2))
      (Q₁ : Matrix (Fin n) (Fin n) (ZMod 2)),
      IsUnit Q₁ ∧
      seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))
        (matArrow (stackCols C₁ C₂)) ≋
      scaleDiag ((2 : ℝ≥0) ^ f)
        (seq (castDiag (Nat.zero_add r) hn (par (gUniform a) (matArrow D₂)))
          (matArrow Q₁⁻¹)) := by
  obtain ⟨a, Q₁, V, ha_n, ha_k', hQ₁, hV, hR⟩ := exists_isUnit_mul_mul_eq_rankNormalMat C₂
  set e := n - a
  set f := k' - a
  have hn_ae : a + e = n := Nat.add_sub_cancel' ha_n
  have hk'_af : a + f = k' := Nat.add_sub_cancel' ha_k'
  let M₁ : Matrix (Fin (a + e)) (Fin r) (ZMod 2) :=
    (Q₁ * C₁).reindex (finCongr hn_ae.symm) (Equiv.refl _)
  let D₁ : Matrix (Fin a) (Fin r) (ZMod 2) :=
    Matrix.of fun i j ↦ M₁ (Fin.castAdd e i) j
  let D₂ : Matrix (Fin e) (Fin r) (ZMod 2) :=
    Matrix.of fun i j ↦ M₁ (Fin.natAdd a i) j
  let N_core : Matrix (Fin (a + e)) (Fin (r + a)) (ZMod 2) :=
    stackRows (stackCols D₁ (1 : Matrix (Fin a) (Fin a) (ZMod 2)))
      (stackCols D₂ (0 : Matrix (Fin e) (Fin a) (ZMod 2)))
  have hmat_eq :
      stackCols C₁ C₂ * blockDiag (1 : Matrix (Fin r) (Fin r) (ZMod 2)) V =
      Q₁⁻¹ * ((stackCols N_core (0 : Matrix (Fin (a + e)) (Fin f) (ZMod 2))).reindex
        (finCongr hn_ae) (finCongr (by omega : (r + a) + f = r + k'))) := by
    have hdQ : IsUnit Q₁.det := (Matrix.isUnit_iff_isUnit_det Q₁).mp hQ₁
    have h1 : Q₁ * (stackCols C₁ C₂ * blockDiag (1 : Matrix (Fin r) (Fin r) (ZMod 2)) V) =
        (stackCols N_core (0 : Matrix (Fin (a + e)) (Fin f) (ZMod 2))).reindex
          (finCongr hn_ae) (finCongr (by omega : (r + a) + f = r + k')) := by
      have hsc_mul : stackCols C₁ C₂ * blockDiag (1 : Matrix (Fin r) (Fin r) (ZMod 2)) V =
          stackCols C₁ (C₂ * V) := by
        ext i j
        simp only [Matrix.mul_apply, Fin.sum_univ_add, blockDiag_apply, stackCols_apply,
          Matrix.one_apply]
        by_cases hj : j.val < r
        · simp only [hj, ↓reduceDIte, Fin.val_castAdd, Fin.is_lt, Fin.val_natAdd,
            Nat.not_lt_of_ge (Nat.le_add_right r _), mul_zero, Finset.sum_const_zero, add_zero]
          rw [Finset.sum_eq_single ⟨j.val, hj⟩]
          · simp
          · intro t _ ht; simp [ht]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hj, ↓reduceDIte, Fin.val_castAdd, Fin.is_lt, Fin.val_natAdd,
            Nat.not_lt_of_ge (Nat.le_add_right r _), mul_zero, Finset.sum_const_zero, zero_add]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have ht : r + t.val - r = t.val := Nat.add_sub_cancel_left r t.val
          simp [ht]
      rw [hsc_mul, mul_stackCols, ← Matrix.mul_assoc, hR,
        rankNormalForm_eq_reindex_blockDiag hn_ae hk'_af]
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
        stackCols_apply, stackRows_apply, blockDiag_apply, N_core, Matrix.of_apply,
        Matrix.one_apply, Matrix.zero_apply, Fin.val_cast, D₁, D₂, M₁, Equiv.refl_symm,
        Equiv.refl_apply]
      by_cases hj : j.val < r
      · have hj1 : j.val < r + a := by omega
        simp only [hj, hj1, ↓reduceDIte]
        by_cases hi : i.val < a
        · simp only [hi, ↓reduceDIte]
          have hidx : Fin.cast hn_ae (Fin.castAdd e ⟨i.val, hi⟩) = i := Fin.ext (by simp)
          rw [hidx]
        · simp only [hi, ↓reduceDIte]
          have hidx : Fin.cast hn_ae (Fin.natAdd a ⟨i.val - a, by omega⟩) = i :=
            Fin.ext (by simp; omega)
          rw [hidx]
      · by_cases hj1 : j.val < r + a
        · have hj2 : j.val - r < a := by omega
          simp only [hj, hj1, hj2, ↓reduceDIte]
        · have hj2 : ¬ (j.val - r < a) := by omega
          simp only [hj, hj1, hj2, ↓reduceDIte]
          by_cases hi : i.val < a <;> simp [hi]
    calc stackCols C₁ C₂ * blockDiag (1 : Matrix (Fin r) (Fin r) (ZMod 2)) V
        = (Q₁⁻¹ * Q₁) * (stackCols C₁ C₂ * blockDiag (1 : Matrix (Fin r) (Fin r) (ZMod 2)) V) := by
          rw [Matrix.nonsing_inv_mul Q₁ hdQ, Matrix.one_mul]
      _ = Q₁⁻¹ * (Q₁ * (stackCols C₁ C₂ * blockDiag (1 : Matrix (Fin r) (Fin r) (ZMod 2)) V)) := by
          rw [Matrix.mul_assoc]
      _ = _ := by rw [h1]
  refine ⟨a, e, f, hn_ae, D₂, Q₁, hQ₁, ?_⟩
  have hV_absorb :
      seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))
        (matArrow (blockDiag (1 : Matrix (Fin r) (Fin r) (ZMod 2)) V)) ≋
      castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')) := by
    have h1 := seq_cong (refl (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k'))))
      (trans (matArrow_par (1 : Matrix (Fin r) (Fin r) (ZMod 2)) V)
        (par_cong (matArrow_one r) (refl _)))
    have hcs : seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))
          (par (idDiag r) (matArrow V)) =
        castDiag (Nat.add_zero r) rfl
          (seq (par (idDiag r) (gUniform k')) (par (idDiag r) (matArrow V))) :=
      (castDiag_seq (Nat.add_zero r) rfl rfl _ _).symm
    rw [hcs] at h1
    exact trans h1 (castDiag_cong _ rfl (trans (interchange _ _ _ _)
      (par_cong (seq_id_left _) (matArrow_gUniform_of_isUnit hV))))
  have hsplit_uf :
      castDiag (Nat.add_zero r) (by omega : r + k' = (r + a) + f) (par (idDiag r) (gUniform k')) ≋
      par (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a))) (gUniform f) := by
    have hgu : gUniform k' ≋
        castDiag (by omega : 0 + 0 = 0) hk'_af (par (gUniform a) (gUniform f)) := by
      rw [← gUniform_cast_eq hk'_af]
      exact castDiag_cong rfl hk'_af (gUniform_add a f)
    have h1 := castDiag_cong (Nat.add_zero r) (by omega : r + k' = (r + a) + f)
      (par_cong (refl (idDiag r)) hgu)
    have hp1 : par (idDiag r)
          (castDiag (by omega : 0 + 0 = 0) hk'_af (par (gUniform a) (gUniform f))) =
        castDiag (by omega : r + (0 + 0) = r + 0) (by omega : r + (a + f) = r + k')
          (par (idDiag r) (par (gUniform a) (gUniform f))) :=
      (castDiag_par (rfl : r = r) (rfl : r = r) (by omega : 0 + 0 = 0) hk'_af _ _).symm
    rw [hp1, castDiag_comp] at h1
    have hpa := castDiag_cong (by omega : r + (0 + 0) = r) (Nat.add_assoc r a f).symm
      (symm (par_assoc (idDiag r) (gUniform a) (gUniform f)))
    rw [castDiag_comp] at hpa
    have hp2 : castDiag (by omega : (r + 0) + 0 = r) rfl
          (par (par (idDiag r) (gUniform a)) (gUniform f)) =
        par (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a))) (gUniform f) :=
      castDiag_par (Nat.add_zero r) (rfl : r + a = r + a) (rfl : 0 = 0) (rfl : f = f) _ _
    have hpa' : castDiag (by omega : r + (0 + 0) = r) (by omega : r + (a + f) = (r + a) + f)
          (par (idDiag r) (par (gUniform a) (gUniform f))) ≋
        par (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a))) (gUniform f) := by
      rw [← hp2]; exact hpa
    exact trans h1 hpa'
  have hdrop_f :
      seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))
        (castDiag (by omega : (r + a) + f = r + k') hn_ae
          (matArrow (stackCols N_core (0 : Matrix (Fin (a + e)) (Fin f) (ZMod 2))))) ≋
      scaleDiag ((2 : ℝ≥0) ^ f)
        (castDiag (Nat.zero_add r) hn_ae (par (gUniform a) (matArrow D₂))) := by
    have hcs1 :
        seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))
          (castDiag (by omega : (r + a) + f = r + k') hn_ae
            (matArrow (stackCols N_core (0 : Matrix (Fin (a + e)) (Fin f) (ZMod 2))))) =
        castDiag rfl hn_ae
          (seq (castDiag (Nat.add_zero r) (by omega : r + k' = (r + a) + f)
              (par (idDiag r) (gUniform k')))
            (matArrow (stackCols N_core (0 : Matrix (Fin (a + e)) (Fin f) (ZMod 2))))) := by
      rw [castDiag_seq rfl (by omega : (r + a) + f = (r + a) + f) hn_ae]
      have hmid := seq_castDiag_mid (by omega : r + k' = (r + a) + f)
        (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))
        (castDiag rfl hn_ae
          (matArrow (stackCols N_core (0 : Matrix (Fin (a + e)) (Fin f) (ZMod 2)))))
      rw [castDiag_comp, castDiag_comp] at hmid
      exact hmid.symm
    rw [hcs1]
    have hcore :
        seq (castDiag (Nat.add_zero r) (by omega : r + k' = (r + a) + f)
            (par (idDiag r) (gUniform k')))
          (matArrow (stackCols N_core (0 : Matrix (Fin (a + e)) (Fin f) (ZMod 2)))) ≋
        scaleDiag ((2 : ℝ≥0) ^ f)
          (castDiag (Nat.zero_add r) rfl (par (gUniform a) (matArrow D₂))) := by
      calc seq (castDiag (Nat.add_zero r) (by omega : r + k' = (r + a) + f)
              (par (idDiag r) (gUniform k')))
            (matArrow (stackCols N_core (0 : Matrix (Fin (a + e)) (Fin f) (ZMod 2))))
          ≋ seq (par (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a))) (gUniform f))
              (castDiag rfl (Nat.add_zero (a + e)) (par (matArrow N_core) (gDiscard f))) :=
            seq_cong hsplit_uf (matArrow_stackCols_zero_right N_core f)
        _ = castDiag rfl (Nat.add_zero (a + e))
              (seq (par (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a))) (gUniform f))
                (par (matArrow N_core) (gDiscard f))) :=
            (castDiag_seq rfl rfl (Nat.add_zero (a + e)) _ _).symm
        _ ≋ castDiag rfl (Nat.add_zero (a + e))
              (par (seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform a)))
                  (matArrow N_core))
                (seq (gUniform f) (gDiscard f))) :=
            castDiag_cong rfl _ (interchange _ _ _ _)
        _ ≋ castDiag rfl (Nat.add_zero (a + e))
              (par (castDiag (Nat.zero_add r) rfl (par (gUniform a) (matArrow D₂)))
                (scalar ((2 : ℝ≥0) ^ f))) :=
            castDiag_cong rfl _ (par_cong (uniform_absorb_upper_block D₁ D₂) (gUniform_gDiscard f))
        _ ≋ scaleDiag ((2 : ℝ≥0) ^ f)
              (castDiag (Nat.zero_add r) rfl (par (gUniform a) (matArrow D₂))) := by
            let W : DecZX r (a + e) :=
              castDiag (Nat.zero_add r) rfl (par (gUniform a) (matArrow D₂))
            have h1 : castDiag (Nat.add_zero r) (Nat.add_zero (a + e))
                  (par W (scalar ((2 : ℝ≥0) ^ f))) ≋
                scaleDiag ((2 : ℝ≥0) ^ f)
                  (castDiag (Nat.add_zero r) (Nat.add_zero (a + e)) (par W empty)) := by
              have ha := castDiag_cong (Nat.add_zero r) (Nat.add_zero (a + e))
                (trans (par_cong (refl W) (symm (scaleDiag_empty ((2 : ℝ≥0) ^ f))))
                  (scaleDiag_par_right ((2 : ℝ≥0) ^ f) W empty))
              rw [scaleDiag_cast] at ha
              exact ha
            exact trans h1 (scaleDiag_cong _ (par_empty_right W))
    have hc := castDiag_cong rfl hn_ae hcore
    rw [scaleDiag_cast, castDiag_comp] at hc
    exact hc
  calc seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))
          (matArrow (stackCols C₁ C₂))
      ≋ seq (seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))
            (matArrow (blockDiag (1 : Matrix (Fin r) (Fin r) (ZMod 2)) V)))
          (matArrow (stackCols C₁ C₂)) := seq_cong (symm hV_absorb) (refl _)
    _ ≋ seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))
          (matArrow (stackCols C₁ C₂ * blockDiag (1 : Matrix (Fin r) (Fin r) (ZMod 2)) V)) :=
        trans (seq_assoc _ _ _) (seq_cong (refl _) (matArrow_mul _ _))
    _ = seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))
          (matArrow (Q₁⁻¹ * ((stackCols N_core (0 : Matrix (Fin (a + e)) (Fin f) (ZMod 2))).reindex
            (finCongr hn_ae) (finCongr (by omega : (r + a) + f = r + k'))))) := by rw [hmat_eq]
    _ ≋ seq (seq (castDiag (Nat.add_zero r) rfl (par (idDiag r) (gUniform k')))
            (castDiag (by omega : (r + a) + f = r + k') hn_ae
              (matArrow (stackCols N_core (0 : Matrix (Fin (a + e)) (Fin f) (ZMod 2))))))
          (matArrow Q₁⁻¹) :=
        trans (seq_cong (refl _) (trans (symm (matArrow_mul _ _))
          (seq_cong (matArrow_reindex hn_ae (by omega : (r + a) + f = r + k') _) (refl _))))
          (symm (seq_assoc _ _ _))
    _ ≋ scaleDiag ((2 : ℝ≥0) ^ f)
          (seq (castDiag (Nat.zero_add r) hn_ae (par (gUniform a) (matArrow D₂)))
            (matArrow Q₁⁻¹)) :=
        trans (seq_cong hdrop_f (refl _)) (scaleDiag_seq_left _ _ _)

end DiagramEq
end DecZX
end Papers.arxiv_2508_04296
