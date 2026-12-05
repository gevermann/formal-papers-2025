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

public import Papers.arxiv_2508_04296.DecZX.BlockArrows
import Mathlib.GroupTheory.Perm.Sign

/-!
# Block-Diagonal, Permutation, and Stacking Matrix-Arrow Rules

This module proves the remaining block and permutation rules of Proposition 6 (`prop:matrules`,
`main.tex:366-371`):
- Row stacking (`matArrow_fromRows`), left/right zero-column padding (`matArrow_pad_right`,
  `matArrow_pad_left`), and block-diagonal parallel composition (`matArrow_par`).
- Identity (`matArrow_one`), reindexing (`matArrow_reindex`), arbitrary wire permutations
  (`matArrow_perm`), and horizontal column stacking (`matArrow_colStack`).
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix NNReal

namespace DecZX

open scoped Papers.arxiv_2508_04296.DecZX

namespace DiagramEq

/-! ### Row stacking, padding, and block-diagonal parallel composition -/

theorem seq_castDiag_mid {n k k' m : ℕ} (h : k = k') (A : DecZX n k) (B : DecZX k' m) :
    seq (castDiag rfl h A) B = seq A (castDiag h.symm rfl B) := by
  subst h; rfl

/-- Vertical row stacking: `matArrow (stackRows A B) ≋ gCopy n ; (matArrow A ⊗ matArrow B)`. -/
theorem matArrow_fromRows {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (B : Matrix (Fin m₂) (Fin n) (ZMod 2)) :
    matArrow (stackRows A B) ≋ seq (gCopy n) (par (matArrow A) (matArrow B)) := by
  induction m₂ with
  | zero =>
    have hAB : stackRows A B = A := by
      ext i j; simp [stackRows_apply]
    rw [hAB]
    calc matArrow A
        ≋ seq (idDiag n) (matArrow A) := symm (seq_id_left _)
      _ ≋ seq (seq (gCopy n) (par (idDiag n) (gDiscard n))) (matArrow A) :=
          seq_cong (symm (gCopy_gDiscard_right n)) (refl _)
      _ ≋ seq (gCopy n) (seq (par (idDiag n) (gDiscard n))
            (castDiag (Nat.add_zero n).symm (Nat.add_zero m₁).symm (par (matArrow A) empty))) :=
          trans (seq_assoc _ _ _) (seq_cong (refl _)
            (seq_cong (refl _) (symm (par_empty_right (matArrow A)))))
      _ ≋ seq (gCopy n) (par (matArrow A) (gDiscard n)) := by
          have h1 : seq (par (idDiag n) (gDiscard n)) (par (matArrow A) empty) ≋
              par (matArrow A) (gDiscard n) :=
            trans (interchange _ _ _ _) (par_cong (seq_id_left _) (seq_id_right _))
          exact seq_cong (refl _) h1
  | succ m₂ ih =>
    set B' : Matrix (Fin m₂) (Fin n) (ZMod 2) := Matrix.of fun i j ↦ B (Fin.castAdd 1 i) j
    set r : QubitBasis n := fun j ↦ B (Fin.natAdd m₂ 0) j
    have hinit : (Matrix.of fun (i : Fin (m₁ + m₂)) j ↦
          stackRows A B (Fin.castAdd 1 i) j) = stackRows A B' := by
      ext i j
      simp only [Matrix.of_apply, stackRows_apply, Fin.val_castAdd]
      split_ifs <;> rfl
    have hlast : (fun j ↦ stackRows A B (Fin.natAdd (m₁ + m₂) (0 : Fin 1)) j) = r := by
      funext j
      simp only [stackRows_apply, Fin.val_natAdd, r]
      have hnot : ¬ (m₁ + m₂ + (0 : Fin 1).val < m₁) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)
    have hstep : matArrow (stackRows A B) =
        seq (gCopy n) (par (matArrow (stackRows A B')) (matArrowRow r)) := by
      have h : matArrow (stackRows A B) = seq (gCopy n)
          (par (matArrow (Matrix.of fun (i : Fin (m₁ + m₂)) j ↦
              stackRows A B (Fin.castAdd 1 i) j))
            (matArrowRow fun j ↦ stackRows A B (Fin.natAdd (m₁ + m₂) (0 : Fin 1)) j)) := rfl
      rw [hinit, hlast] at h
      exact h
    have hpa : par (par (matArrow A) (matArrow B')) (matArrowRow r) ≋
        castDiag (Nat.add_assoc n n n).symm (Nat.add_assoc m₁ m₂ 1).symm
          (par (matArrow A) (par (matArrow B') (matArrowRow r))) := by
      have h := castDiag_cong (Nat.add_assoc n n n).symm (Nat.add_assoc m₁ m₂ 1).symm
        (par_assoc (matArrow A) (matArrow B') (matArrowRow r))
      rw [castDiag_comp] at h
      exact h
    calc matArrow (stackRows A B)
        = seq (gCopy n) (par (matArrow (stackRows A B')) (matArrowRow r)) := hstep
      _ ≋ seq (gCopy n) (par (seq (gCopy n) (par (matArrow A) (matArrow B')))
            (seq (idDiag n) (matArrowRow r))) :=
          seq_cong (refl _) (par_cong (ih B') (symm (seq_id_left _)))
      _ ≋ seq (seq (gCopy n) (par (gCopy n) (idDiag n)))
            (par (par (matArrow A) (matArrow B')) (matArrowRow r)) :=
          trans (seq_cong (refl _) (symm (interchange _ _ _ _))) (symm (seq_assoc _ _ _))
      _ ≋ seq (castDiag rfl (Nat.add_assoc n n n).symm (seq (gCopy n) (par (idDiag n) (gCopy n))))
            (castDiag (Nat.add_assoc n n n).symm (Nat.add_assoc m₁ m₂ 1).symm
              (par (matArrow A) (par (matArrow B') (matArrowRow r)))) :=
          seq_cong (gCopy_assoc n) hpa
      _ = castDiag rfl (Nat.add_assoc m₁ m₂ 1).symm
            (seq (seq (gCopy n) (par (idDiag n) (gCopy n)))
              (par (matArrow A) (par (matArrow B') (matArrowRow r)))) :=
          (castDiag_seq rfl (Nat.add_assoc n n n).symm (Nat.add_assoc m₁ m₂ 1).symm _ _).symm
      _ ≋ castDiag rfl (Nat.add_assoc m₁ m₂ 1).symm
            (seq (gCopy n) (par (matArrow A)
              (seq (gCopy n) (par (matArrow B') (matArrowRow r))))) :=
          castDiag_cong rfl _ (trans (seq_assoc _ _ _) (seq_cong (refl _)
            (trans (interchange _ _ _ _) (par_cong (seq_id_left _) (refl _)))))

theorem matArrowRow_pad_right {n₁ n₂ : ℕ} (r : QubitBasis n₁) :
    matArrowRow ((splitBasis n₁ n₂).symm (r, 0)) ≋
      castDiag rfl (by omega : 1 + 0 = 1) (par (matArrowRow r) (gDiscard n₂)) := by
  induction n₂ with
  | zero =>
    have hr : (splitBasis n₁ 0).symm (r, 0) = r := by
      funext i; rw [splitBasis_symm_apply_lt _ _ _ i.isLt]; rfl
    rw [hr]
    exact symm (par_empty_right (matArrowRow r))
  | succ n₂ ih =>
    have hsp1 : (splitBasis (n₁ + n₂) 1 ((splitBasis n₁ (n₂ + 1)).symm (r, 0))).1 =
        (splitBasis n₁ n₂).symm (r, 0) := by
      funext i
      rw [splitBasis_apply_fst]
      have hval : (Fin.castAdd 1 i).val = i.val := Fin.val_castAdd 1 i
      by_cases hi : i.val < n₁
      · rw [splitBasis_symm_apply_lt _ _ _ hi,
          splitBasis_symm_apply_lt _ _ _ (by omega)]
        congr 1
      · rw [splitBasis_symm_apply_ge _ _ _ (by omega),
          splitBasis_symm_apply_ge _ _ _ (by omega)]
        rfl
    have hsp2 : (splitBasis (n₁ + n₂) 1 ((splitBasis n₁ (n₂ + 1)).symm (r, 0))).2 0 = 0 := by
      rw [splitBasis_apply_snd]
      have hval : (Fin.natAdd (n₁ + n₂) (0 : Fin 1)).val = n₁ + n₂ := by simp
      rw [splitBasis_symm_apply_ge _ _ _ (by omega)]
      rfl
    have hstep : matArrowRow ((splitBasis n₁ (n₂ + 1)).symm (r, 0)) =
        castDiag (Nat.add_assoc n₁ n₂ 1) (by omega : 1 + 0 = 1)
          (par (matArrowRow ((splitBasis n₁ n₂).symm (r, 0))) (gSpider 1 0 1)) := by
      have h := matArrowRow_succ_zero (n := n₁ + n₂) ((splitBasis n₁ (n₂ + 1)).symm (r, 0)) hsp2
      rw [hsp1] at h
      exact h
    rw [hstep]
    have h1 := castDiag_cong (Nat.add_assoc n₁ n₂ 1) (by omega : 1 + 0 = 1)
      (par_cong ih (refl (gSpider 1 0 1)))
    have hL : castDiag (Nat.add_assoc n₁ n₂ 1) (by omega : 1 + 0 = 1)
          (par (castDiag rfl (by omega : 1 + 0 = 1) (par (matArrowRow r) (gDiscard n₂)))
            (gSpider 1 0 1)) =
        castDiag (Nat.add_assoc n₁ n₂ 1) (by omega : (1 + 0) + 0 = 1)
          (par (par (matArrowRow r) (gDiscard n₂)) (gSpider 1 0 1)) := by
      have h := castDiag_par (rfl : n₁ + n₂ = n₁ + n₂) (by omega : 1 + 0 = 1) (rfl : 1 = 1)
        (rfl : 0 = 0) (par (matArrowRow r) (gDiscard n₂)) (gSpider 1 0 1)
      change castDiag rfl _ _ = par (castDiag rfl _ _) (gSpider 1 0 1) at h
      rw [← h, castDiag_comp]
    have hR : castDiag rfl (by omega : 1 + 0 = 1)
          (par (matArrowRow r) (castDiag rfl (by omega : 0 + 0 = 0)
            (par (gDiscard n₂) (gSpider 1 0 1)))) =
        castDiag rfl (by omega : 1 + (0 + 0) = 1)
          (par (matArrowRow r) (par (gDiscard n₂) (gSpider 1 0 1))) := by
      have h := castDiag_par (rfl : n₁ = n₁) (rfl : 1 = 1) (rfl : n₂ + 1 = n₂ + 1)
        (by omega : 0 + 0 = 0) (matArrowRow r) (par (gDiscard n₂) (gSpider 1 0 1))
      change castDiag rfl _ _ = par (matArrowRow r) (castDiag rfl _ _) at h
      rw [← h, castDiag_comp]
    rw [hL] at h1
    change _ ≋ castDiag rfl (by omega : 1 + 0 = 1)
      (par (matArrowRow r) (castDiag rfl (by omega : 0 + 0 = 0)
        (par (gDiscard n₂) (gSpider 1 0 1))))
    rw [hR]
    have hass := castDiag_cong (Nat.add_assoc n₁ n₂ 1) (by omega : (1 + 0) + 0 = 1)
      (par_assoc (matArrowRow r) (gDiscard n₂) (gSpider 1 0 1))
    rw [castDiag_comp] at hass
    exact trans h1 hass

theorem matArrowRow_pad_left {n₁ n₂ : ℕ} (r : QubitBasis n₂) :
    matArrowRow ((splitBasis n₁ n₂).symm (0, r)) ≋
      castDiag rfl (by omega : 0 + 1 = 1) (par (gDiscard n₁) (matArrowRow r)) := by
  induction n₂ with
  | zero =>
    have hr : (splitBasis n₁ 0).symm (0, r) = 0 := by
      funext i; rw [splitBasis_symm_apply_lt _ _ _ i.isLt]; rfl
    rw [hr]
    calc matArrowRow (0 : QubitBasis n₁)
        ≋ seq (gDiscard n₁) (rSpider 0 1 Prob.zero) := matArrowRow_zero_vec n₁
      _ ≋ castDiag rfl (by omega : 0 + 1 = 1) (par (gDiscard n₁) (rSpider 0 1 Prob.zero)) := by
          have h1 : par (gDiscard n₁) (rSpider 0 1 Prob.zero) ≋
              seq (castDiag (Nat.add_zero n₁).symm rfl (par (gDiscard n₁) empty))
                (castDiag rfl (Nat.zero_add 1).symm (par empty (rSpider 0 1 Prob.zero))) :=
            trans (par_cong (symm (seq_id_right _)) (symm (seq_id_left _)))
              (symm (interchange _ _ _ _))
          have h1c := castDiag_cong rfl (by omega : 0 + 1 = 1) h1
          rw [castDiag_seq rfl (by omega : 0 + 0 = 0) (by omega : 0 + 1 = 1)] at h1c
          have h2 : seq (castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n₁) empty))
              (castDiag (by omega : 0 + 0 = 0) (by omega : 0 + 1 = 1)
                (par empty (rSpider 0 1 Prob.zero))) ≋
              seq (gDiscard n₁) (rSpider 0 1 Prob.zero) :=
            seq_cong (par_empty_right _) (par_empty_left _)
          exact symm (trans h1c h2)
  | succ n₂ ih =>
    set r1 : QubitBasis n₂ := (splitBasis n₂ 1 r).1
    set b : ZMod 2 := (splitBasis n₂ 1 r).2 0
    have hsp1 : (splitBasis (n₁ + n₂) 1 ((splitBasis n₁ (n₂ + 1)).symm (0, r))).1 =
        (splitBasis n₁ n₂).symm (0, r1) := by
      funext i
      rw [splitBasis_apply_fst]
      have hval : (Fin.castAdd 1 i).val = i.val := Fin.val_castAdd 1 i
      by_cases hi : i.val < n₁
      · rw [splitBasis_symm_apply_lt _ _ _ hi,
          splitBasis_symm_apply_lt _ _ _ (by omega)]
        rfl
      · rw [splitBasis_symm_apply_ge _ _ _ (by omega),
          splitBasis_symm_apply_ge _ _ _ (by omega)]
        simp only [r1, splitBasis_apply_fst]
        congr 1
    have hsp2 : (splitBasis (n₁ + n₂) 1 ((splitBasis n₁ (n₂ + 1)).symm (0, r))).2 0 = b := by
      rw [splitBasis_apply_snd]
      have hval : (Fin.natAdd (n₁ + n₂) (0 : Fin 1)).val = n₁ + n₂ := by simp
      rw [splitBasis_symm_apply_ge _ _ _ (by omega)]
      simp only [b, splitBasis_apply_snd]
      congr 1; exact Fin.ext (by simp)
    by_cases hb : b = 0
    · rw [matArrowRow_succ_zero (n := n₁ + n₂) _ (by rw [hsp2]; exact hb),
        matArrowRow_succ_zero r hb, hsp1]
      have h1 := castDiag_cong (Nat.add_assoc n₁ n₂ 1) (by omega : 1 + 0 = 1)
        (par_cong (ih r1) (refl (gSpider 1 0 1)))
      have hL : castDiag (Nat.add_assoc n₁ n₂ 1) (by omega : 1 + 0 = 1)
            (par (castDiag rfl (by omega : 0 + 1 = 1) (par (gDiscard n₁) (matArrowRow r1)))
              (gSpider 1 0 1)) =
          castDiag (Nat.add_assoc n₁ n₂ 1) (by omega : (0 + 1) + 0 = 1)
            (par (par (gDiscard n₁) (matArrowRow r1)) (gSpider 1 0 1)) := by
        have h := castDiag_par (rfl : n₁ + n₂ = n₁ + n₂) (by omega : 0 + 1 = 1)
          (rfl : 1 = 1) (rfl : 0 = 0) (par (gDiscard n₁) (matArrowRow r1)) (gSpider 1 0 1)
        change castDiag rfl _ _ = par (castDiag rfl _ _) (gSpider 1 0 1) at h
        rw [← h, castDiag_comp]
      have hR : castDiag rfl (by omega : 0 + 1 = 1)
            (par (gDiscard n₁) (castDiag rfl (by omega : 1 + 0 = 1)
              (par (matArrowRow r1) (gSpider 1 0 1)))) =
          castDiag rfl (by omega : 0 + (1 + 0) = 1)
            (par (gDiscard n₁) (par (matArrowRow r1) (gSpider 1 0 1))) := by
        have h := castDiag_par (rfl : n₁ = n₁) (rfl : 0 = 0) (rfl : n₂ + 1 = n₂ + 1)
          (by omega : 1 + 0 = 1) (gDiscard n₁) (par (matArrowRow r1) (gSpider 1 0 1))
        change castDiag rfl _ _ = par (gDiscard n₁) (castDiag rfl _ _) at h
        rw [← h, castDiag_comp]
      rw [hL] at h1; rw [hR]
      have hass := castDiag_cong (Nat.add_assoc n₁ n₂ 1) (by omega : (0 + 1) + 0 = 1)
        (par_assoc (gDiscard n₁) (matArrowRow r1) (gSpider 1 0 1))
      rw [castDiag_comp] at hass
      exact trans h1 hass
    · rw [matArrowRow_succ_one (n := n₁ + n₂) _ (by rw [hsp2]; exact hb),
        matArrowRow_succ_one r hb, hsp1]
      have h1 := seq_cong (par_cong (ih r1) (refl wire)) (refl (rSpider 2 1 Prob.zero))
      have hL : par (castDiag rfl (by omega : 0 + 1 = 1) (par (gDiscard n₁) (matArrowRow r1)))
            wire =
          castDiag rfl (by omega : (0 + 1) + 1 = 1 + 1)
            (par (par (gDiscard n₁) (matArrowRow r1)) wire) := by
        have h := castDiag_par (rfl : n₁ + n₂ = n₁ + n₂) (by omega : 0 + 1 = 1) (rfl : 1 = 1)
          (rfl : 1 = 1) (par (gDiscard n₁) (matArrowRow r1)) wire
        change castDiag rfl _ _ = par (castDiag rfl _ _) wire at h
        exact h.symm
      rw [hL] at h1
      have h2 : seq (castDiag rfl (by omega : (0 + 1) + 1 = 1 + 1)
            (par (par (gDiscard n₁) (matArrowRow r1)) wire)) (rSpider 2 1 Prob.zero) ≋
          castDiag (Nat.add_assoc n₁ n₂ 1).symm (by omega : 0 + 1 = 1)
            (par (gDiscard n₁) (seq (par (matArrowRow r1) wire) (rSpider 2 1 Prob.zero))) := by
        have hass := castDiag_cong rfl (by omega : (0 + 1) + 1 = 1 + 1)
          (par_assoc (gDiscard n₁) (matArrowRow r1) wire)
        rw [castDiag_comp] at hass
        have hr2 := symm (par_empty_left (rSpider 2 1 Prob.zero))
        have hseq := seq_cong hass hr2
        rw [← castDiag_seq (Nat.add_assoc n₁ n₂ 1).symm (by omega : 0 + (1 + 1) = 1 + 1)
          (by omega : 0 + 1 = 1)] at hseq
        exact trans hseq (castDiag_cong _ _
          (trans (interchange _ _ _ _) (par_cong (seq_id_right _) (refl _))))
      exact trans h1 h2

theorem matArrow_pad_right {m n₁ : ℕ} (A : Matrix (Fin m) (Fin n₁) (ZMod 2)) (n₂ : ℕ) :
    matArrow (stackCols A (0 : Matrix (Fin m) (Fin n₂) (ZMod 2))) ≋
      castDiag rfl (Nat.add_zero m) (par (matArrow A) (gDiscard n₂)) := by
  induction m with
  | zero => exact gDiscard_add n₁ n₂
  | succ m ih =>
    set A' : Matrix (Fin m) (Fin n₁) (ZMod 2) := Matrix.of fun i j ↦ A (Fin.castAdd 1 i) j
    set r : QubitBasis n₁ := fun j ↦ A (Fin.natAdd m 0) j
    have hinit : (Matrix.of fun (i : Fin m) j ↦
          stackCols A (0 : Matrix (Fin (m + 1)) (Fin n₂) (ZMod 2)) (Fin.castAdd 1 i) j) =
        stackCols A' (0 : Matrix (Fin m) (Fin n₂) (ZMod 2)) := by
      ext i j; simp only [Matrix.of_apply, stackCols_apply]; split_ifs <;> rfl
    have hlast : (fun j ↦
          stackCols A (0 : Matrix (Fin (m + 1)) (Fin n₂) (ZMod 2)) (Fin.natAdd m 0) j) =
        (splitBasis n₁ n₂).symm (r, 0) := by
      funext j
      by_cases hj : j.val < n₁
      · rw [splitBasis_symm_apply_lt _ _ _ hj]
        simp [stackCols_apply, hj, r]
      · rw [splitBasis_symm_apply_ge _ _ _ (by omega)]
        simp [stackCols_apply, hj]
    calc matArrow (stackCols A (0 : Matrix (Fin (m + 1)) (Fin n₂) (ZMod 2)))
        = seq (gCopy (n₁ + n₂))
            (par (matArrow (stackCols A' (0 : Matrix (Fin m) (Fin n₂) (ZMod 2))))
              (matArrowRow ((splitBasis n₁ n₂).symm (r, 0)))) := by
          rw [matArrow_succ, hinit, hlast]
      _ ≋ seq (seq (par (gCopy n₁) (gCopy n₂)) (midSwapBlock n₁ n₁ n₂ n₂))
            (par (castDiag rfl (Nat.add_zero m) (par (matArrow A') (gDiscard n₂)))
              (castDiag rfl (Nat.add_zero 1) (par (matArrowRow r) (gDiscard n₂)))) :=
          seq_cong (gCopy_par n₁ n₂) (par_cong (ih A') (matArrowRow_pad_right r))
      _ ≋ castDiag rfl (Nat.add_zero (m + 1))
            (par (seq (gCopy n₁) (par (matArrow A') (matArrowRow r)))
              (seq (gCopy n₂) (castDiag rfl (by omega : 0 + 0 = 0)
                (par (gDiscard n₂) (gDiscard n₂))))) := by
          have hpc := castDiag_par (rfl : n₁ + n₂ = n₁ + n₂) (Nat.add_zero m)
            (rfl : n₁ + n₂ = n₁ + n₂) (Nat.add_zero 1)
            (par (matArrow A') (gDiscard n₂)) (par (matArrowRow r) (gDiscard n₂))
          rw [← hpc]
          have hnat := symm (midSwapBlock_nat (matArrow A') (matArrowRow r)
            (gDiscard n₂) (gDiscard n₂))
          have hms : seq (par (par (matArrow A') (matArrowRow r)) (par (gDiscard n₂) (gDiscard n₂)))
              (midSwapBlock m 1 0 0) ≋
              castDiag rfl (by omega : (m + 1) + (0 + 0) = (m + 0) + (1 + 0))
                (par (par (matArrow A') (matArrowRow r)) (par (gDiscard n₂) (gDiscard n₂))) := by
            have h := seq_cong (refl (par (par (matArrow A') (matArrowRow r))
              (par (gDiscard n₂) (gDiscard n₂)))) (midSwapBlock_zero_c m 1 0)
            rw [seq_castDiag_id_right] at h
            exact trans h (castDiag_cong rfl _ (seq_id_right _))
          have h1 := castDiag_cong rfl (by omega : (m + 0) + (1 + 0) = m + 1) (trans hnat hms)
          rw [castDiag_seq rfl rfl (by omega : (m + 0) + (1 + 0) = m + 1), castDiag_comp] at h1
          have h2 := trans (seq_assoc _ _ _) (seq_cong (refl (par (gCopy n₁) (gCopy n₂))) h1)
          have h2c : seq (par (gCopy n₁) (gCopy n₂))
              (castDiag rfl (by omega : (m + 1) + (0 + 0) = m + 1)
                (par (par (matArrow A') (matArrowRow r)) (par (gDiscard n₂) (gDiscard n₂)))) =
            castDiag rfl (by omega : (m + 1) + (0 + 0) = m + 1)
              (seq (par (gCopy n₁) (gCopy n₂))
                (par (par (matArrow A') (matArrowRow r)) (par (gDiscard n₂) (gDiscard n₂)))) :=
            (castDiag_seq rfl rfl (by omega : (m + 1) + (0 + 0) = m + 1) _ _).symm
          rw [h2c] at h2
          refine trans h2 ?_
          have h4 := castDiag_cong rfl (by omega : (m + 1) + (0 + 0) = m + 1)
            (interchange (gCopy n₁) (gCopy n₂) (par (matArrow A') (matArrowRow r))
              (par (gDiscard n₂) (gDiscard n₂)))
          exact h4
      _ ≋ castDiag rfl (Nat.add_zero (m + 1)) (par (matArrow A) (gDiscard n₂)) :=
          castDiag_cong rfl (Nat.add_zero (m + 1)) (par_cong (refl _) (gCopy_gDiscard_both n₂))

theorem matArrow_pad_left (n₁ : ℕ) {m n₂ : ℕ} (B : Matrix (Fin m) (Fin n₂) (ZMod 2)) :
    matArrow (stackCols (0 : Matrix (Fin m) (Fin n₁) (ZMod 2)) B) ≋
      castDiag rfl (Nat.zero_add m) (par (gDiscard n₁) (matArrow B)) := by
  induction m with
  | zero => exact gDiscard_add n₁ n₂
  | succ m ih =>
    set B' : Matrix (Fin m) (Fin n₂) (ZMod 2) := Matrix.of fun i j ↦ B (Fin.castAdd 1 i) j
    set r : QubitBasis n₂ := fun j ↦ B (Fin.natAdd m 0) j
    have hinit : (Matrix.of fun (i : Fin m) j ↦
          stackCols (0 : Matrix (Fin (m + 1)) (Fin n₁) (ZMod 2)) B (Fin.castAdd 1 i) j) =
        stackCols (0 : Matrix (Fin m) (Fin n₁) (ZMod 2)) B' := by
      ext i j; simp only [Matrix.of_apply, stackCols_apply]; split_ifs <;> rfl
    have hlast : (fun j ↦
          stackCols (0 : Matrix (Fin (m + 1)) (Fin n₁) (ZMod 2)) B (Fin.natAdd m 0) j) =
        (splitBasis n₁ n₂).symm (0, r) := by
      funext j
      by_cases hj : j.val < n₁
      · rw [splitBasis_symm_apply_lt _ _ _ hj]
        simp [stackCols_apply, hj]
      · rw [splitBasis_symm_apply_ge _ _ _ (by omega)]
        simp [stackCols_apply, hj, r]
    calc matArrow (stackCols (0 : Matrix (Fin (m + 1)) (Fin n₁) (ZMod 2)) B)
        = seq (gCopy (n₁ + n₂))
            (par (matArrow (stackCols (0 : Matrix (Fin m) (Fin n₁) (ZMod 2)) B'))
              (matArrowRow ((splitBasis n₁ n₂).symm (0, r)))) := by
          rw [matArrow_succ, hinit, hlast]
      _ ≋ seq (seq (par (gCopy n₁) (gCopy n₂)) (midSwapBlock n₁ n₁ n₂ n₂))
            (par (castDiag rfl (Nat.zero_add m) (par (gDiscard n₁) (matArrow B')))
              (castDiag rfl (Nat.zero_add 1) (par (gDiscard n₁) (matArrowRow r)))) :=
          seq_cong (gCopy_par n₁ n₂) (par_cong (ih B') (matArrowRow_pad_left r))
      _ ≋ castDiag rfl (Nat.zero_add (m + 1))
            (par (seq (gCopy n₁) (castDiag rfl (by omega : 0 + 0 = 0)
                (par (gDiscard n₁) (gDiscard n₁))))
              (seq (gCopy n₂) (par (matArrow B') (matArrowRow r)))) := by
          have hpc := castDiag_par (rfl : n₁ + n₂ = n₁ + n₂) (Nat.zero_add m)
            (rfl : n₁ + n₂ = n₁ + n₂) (Nat.zero_add 1)
            (par (gDiscard n₁) (matArrow B')) (par (gDiscard n₁) (matArrowRow r))
          rw [← hpc]
          have hnat := symm (midSwapBlock_nat (gDiscard n₁) (gDiscard n₁)
            (matArrow B') (matArrowRow r))
          have hms := midSwapBlock_zero_b 0 m 1
          have hms' : seq (par (par (gDiscard n₁) (gDiscard n₁))
              (par (matArrow B') (matArrowRow r))) (midSwapBlock 0 0 m 1) ≋
              castDiag rfl (by omega : (0 + 0) + (m + 1) = (0 + m) + (0 + 1))
                (par (par (gDiscard n₁) (gDiscard n₁))
                  (par (matArrow B') (matArrowRow r))) := by
            have h := seq_cong (refl (par (par (gDiscard n₁) (gDiscard n₁))
              (par (matArrow B') (matArrowRow r)))) hms
            rw [seq_castDiag_id_right] at h
            exact trans h (castDiag_cong rfl _ (seq_id_right _))
          have h1 := castDiag_cong rfl (by omega : (0 + m) + (0 + 1) = m + 1) (trans hnat hms')
          rw [castDiag_seq rfl rfl (by omega : (0 + m) + (0 + 1) = m + 1), castDiag_comp] at h1
          have h2 := trans (seq_assoc _ _ _) (seq_cong (refl (par (gCopy n₁) (gCopy n₂))) h1)
          have h2c : seq (par (gCopy n₁) (gCopy n₂))
              (castDiag rfl (by omega : (0 + 0) + (m + 1) = m + 1)
                (par (par (gDiscard n₁) (gDiscard n₁)) (par (matArrow B') (matArrowRow r)))) =
            castDiag rfl (by omega : (0 + 0) + (m + 1) = m + 1)
              (seq (par (gCopy n₁) (gCopy n₂))
                (par (par (gDiscard n₁) (gDiscard n₁)) (par (matArrow B') (matArrowRow r)))) :=
            (castDiag_seq rfl rfl (by omega : (0 + 0) + (m + 1) = m + 1) _ _).symm
          rw [h2c] at h2
          refine trans h2 ?_
          have h4 := castDiag_cong rfl (by omega : (0 + 0) + (m + 1) = m + 1)
            (interchange (gCopy n₁) (gCopy n₂) (par (gDiscard n₁) (gDiscard n₁))
              (par (matArrow B') (matArrowRow r)))
          exact h4
      _ ≋ castDiag rfl (Nat.zero_add (m + 1)) (par (gDiscard n₁) (matArrow B)) :=
          castDiag_cong rfl (Nat.zero_add (m + 1)) (par_cong (gCopy_gDiscard_both n₁) (refl _))

/-- Parallel composition of matrix arrows equals the block-diagonal matrix arrow. -/
theorem matArrow_par {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin m₂) (Fin n₂) (ZMod 2)) :
    matArrow (blockDiag A B) ≋ par (matArrow A) (matArrow B) := by
  calc matArrow (blockDiag A B)
      ≋ seq (gCopy (n₁ + n₂))
          (par (matArrow (stackCols A (0 : Matrix (Fin m₁) (Fin n₂) (ZMod 2))))
            (matArrow (stackCols (0 : Matrix (Fin m₂) (Fin n₁) (ZMod 2)) B))) :=
        matArrow_fromRows _ _
    _ ≋ seq (seq (par (gCopy n₁) (gCopy n₂)) (midSwapBlock n₁ n₁ n₂ n₂))
          (par (castDiag rfl (Nat.add_zero m₁) (par (matArrow A) (gDiscard n₂)))
            (castDiag rfl (Nat.zero_add m₂) (par (gDiscard n₁) (matArrow B)))) :=
        seq_cong (gCopy_par n₁ n₂) (par_cong (matArrow_pad_right A n₂) (matArrow_pad_left n₁ B))
    _ ≋ par (castDiag rfl (Nat.add_zero m₁) (seq (gCopy n₁) (par (matArrow A) (gDiscard n₁))))
          (castDiag rfl (Nat.zero_add m₂) (seq (gCopy n₂) (par (gDiscard n₂) (matArrow B)))) := by
        have hpc := castDiag_par (rfl : n₁ + n₂ = n₁ + n₂) (Nat.add_zero m₁)
          (rfl : n₁ + n₂ = n₁ + n₂) (Nat.zero_add m₂)
          (par (matArrow A) (gDiscard n₂)) (par (gDiscard n₁) (matArrow B))
        rw [← hpc]
        have hnat := symm (midSwapBlock_nat (matArrow A) (gDiscard n₁) (gDiscard n₂) (matArrow B))
        have hms : midSwapBlock m₁ 0 0 m₂ ≋
            castDiag rfl (by omega : (m₁ + 0) + (0 + m₂) = (m₁ + 0) + (0 + m₂))
              (idDiag ((m₁ + 0) + (0 + m₂))) :=
          midSwapBlock_zero_b m₁ 0 m₂
        have hms' : seq (par (par (matArrow A) (gDiscard n₁)) (par (gDiscard n₂) (matArrow B)))
            (midSwapBlock m₁ 0 0 m₂) ≋
            castDiag rfl (by omega : (m₁ + 0) + (0 + m₂) = (m₁ + 0) + (0 + m₂))
              (par (par (matArrow A) (gDiscard n₁)) (par (gDiscard n₂) (matArrow B))) := by
          have h := seq_cong
            (refl (par (par (matArrow A) (gDiscard n₁)) (par (gDiscard n₂) (matArrow B)))) hms
          rw [seq_castDiag_id_right] at h
          exact trans h (castDiag_cong rfl _ (seq_id_right _))
        have h1 := castDiag_cong rfl (by omega : (m₁ + 0) + (0 + m₂) = m₁ + m₂)
          (trans hnat hms')
        rw [castDiag_seq rfl rfl (by omega : (m₁ + 0) + (0 + m₂) = m₁ + m₂),
          castDiag_comp] at h1
        have h2 := trans (seq_assoc _ _ _) (seq_cong (refl (par (gCopy n₁) (gCopy n₂))) h1)
        have h2c : seq (par (gCopy n₁) (gCopy n₂))
            (castDiag rfl (by omega : (m₁ + 0) + (0 + m₂) = m₁ + m₂)
              (par (par (matArrow A) (gDiscard n₁)) (par (gDiscard n₂) (matArrow B)))) =
          castDiag rfl (by omega : (m₁ + 0) + (0 + m₂) = m₁ + m₂)
            (seq (par (gCopy n₁) (gCopy n₂))
              (par (par (matArrow A) (gDiscard n₁)) (par (gDiscard n₂) (matArrow B)))) :=
          (castDiag_seq rfl rfl (by omega : (m₁ + 0) + (0 + m₂) = m₁ + m₂) _ _).symm
        rw [h2c] at h2
        refine trans h2 ?_
        have h3 := castDiag_cong rfl (by omega : (m₁ + 0) + (0 + m₂) = m₁ + m₂)
          (interchange (gCopy n₁) (gCopy n₂) (par (matArrow A) (gDiscard n₁))
            (par (gDiscard n₂) (matArrow B)))
        have hp := castDiag_par (rfl : n₁ = n₁) (Nat.add_zero m₁) (rfl : n₂ = n₂)
          (Nat.zero_add m₂)
          (seq (gCopy n₁) (par (matArrow A) (gDiscard n₁)))
          (seq (gCopy n₂) (par (gDiscard n₂) (matArrow B)))
        rw [hp] at h3
        exact h3
    _ ≋ par (matArrow A) (matArrow B) := by
        have hL : castDiag rfl (Nat.add_zero m₁)
            (seq (gCopy n₁) (par (matArrow A) (gDiscard n₁))) ≋ matArrow A := by
          calc castDiag rfl (Nat.add_zero m₁)
                (seq (gCopy n₁) (par (matArrow A) (gDiscard n₁)))
              ≋ castDiag rfl (Nat.add_zero m₁)
                  (seq (gCopy n₁)
                    (par (seq (idDiag n₁) (matArrow A)) (seq (gDiscard n₁) empty))) :=
                castDiag_cong rfl _ (seq_cong (refl _)
                  (par_cong (symm (seq_id_left _)) (symm (seq_id_right _))))
            _ ≋ castDiag rfl (Nat.add_zero m₁)
                  (seq (seq (gCopy n₁) (par (idDiag n₁) (gDiscard n₁)))
                    (par (matArrow A) empty)) :=
                castDiag_cong rfl _ (trans (seq_cong (refl _) (symm (interchange _ _ _ _)))
                  (symm (seq_assoc _ _ _)))
            _ ≋ seq (idDiag n₁) (castDiag (Nat.add_zero n₁) (Nat.add_zero m₁)
                  (par (matArrow A) empty)) := by
                have h := castDiag_cong rfl (Nat.add_zero m₁)
                  (seq_cong (gCopy_gDiscard_right n₁) (refl (par (matArrow A) empty)))
                rw [castDiag_seq rfl (Nat.add_zero n₁) (Nat.add_zero m₁)] at h
                exact h
            _ ≋ matArrow A := trans (seq_id_left _) (par_empty_right (matArrow A))
        have hR : castDiag rfl (Nat.zero_add m₂)
            (seq (gCopy n₂) (par (gDiscard n₂) (matArrow B))) ≋ matArrow B := by
          calc castDiag rfl (Nat.zero_add m₂)
                (seq (gCopy n₂) (par (gDiscard n₂) (matArrow B)))
              ≋ castDiag rfl (Nat.zero_add m₂)
                  (seq (gCopy n₂)
                    (par (seq (gDiscard n₂) empty) (seq (idDiag n₂) (matArrow B)))) :=
                castDiag_cong rfl _ (seq_cong (refl _)
                  (par_cong (symm (seq_id_right _)) (symm (seq_id_left _))))
            _ ≋ castDiag rfl (Nat.zero_add m₂)
                  (seq (seq (gCopy n₂) (par (gDiscard n₂) (idDiag n₂)))
                    (par empty (matArrow B))) :=
                castDiag_cong rfl _ (trans (seq_cong (refl _) (symm (interchange _ _ _ _)))
                  (symm (seq_assoc _ _ _)))
            _ ≋ seq (idDiag n₂) (castDiag (Nat.zero_add n₂) (Nat.zero_add m₂)
                  (par empty (matArrow B))) := by
                have h := seq_cong (gCopy_gDiscard_left n₂)
                  (refl (castDiag (Nat.zero_add n₂) (Nat.zero_add m₂) (par empty (matArrow B))))
                have hcast :
                    seq (castDiag rfl (Nat.zero_add n₂)
                        (seq (gCopy n₂) (par (gDiscard n₂) (idDiag n₂))))
                      (castDiag (Nat.zero_add n₂) (Nat.zero_add m₂) (par empty (matArrow B))) =
                    castDiag rfl (Nat.zero_add m₂)
                      (seq (seq (gCopy n₂) (par (gDiscard n₂) (idDiag n₂)))
                        (par empty (matArrow B))) :=
                  (castDiag_seq rfl (Nat.zero_add n₂) (Nat.zero_add m₂) _ _).symm
                rw [castDiag_seq rfl rfl (Nat.zero_add n₂)] at hcast
                rw [← hcast]
                exact h
            _ ≋ matArrow B := trans (seq_id_left _) (par_empty_left (matArrow B))
        exact par_cong hL hR

/-! ### Identity and permutation matrix arrows -/

/-- Reindexing rows and columns of a matrix arrow by `finCongr` matches `castDiag`. -/
theorem matArrow_reindex {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (A : Matrix (Fin m₁) (Fin n₁) (ZMod 2)) :
    matArrow (A.reindex (finCongr hm) (finCongr hn)) ≋ castDiag hn hm (matArrow A) := by
  subst hm; subst hn
  have hA : A.reindex (finCongr rfl) (finCongr rfl) = A := by ext i j; rfl
  rw [hA, castDiag_rfl]
  exact refl _

/-- The `n × n` identity matrix arrow is equivalent to `idDiag n`. -/
theorem matArrow_one (n : ℕ) :
    matArrow (1 : Matrix (Fin n) (Fin n) (ZMod 2)) ≋ idDiag n := by
  induction n with
  | zero => exact refl empty
  | succ n ih =>
    have h1 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) =
        blockDiag (1 : Matrix (Fin n) (Fin n) (ZMod 2)) (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) :=
      (blockDiag_one n 1).symm
    have h1x1 : matArrow (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) ≋ wire := by
      rw [matArrow_succ]
      have hr : (fun j : Fin 1 ↦
            (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) (Fin.natAdd 0 (0 : Fin 1)) j) =
          fun _ ↦ 1 := by funext j; fin_cases j; decide
      rw [hr]
      have hrow : matArrowRow (fun _ : Fin 1 ↦ (1 : ZMod 2)) ≋ wire := by
        rw [matArrowRow_succ_one _ (by rw [splitBasis_apply_snd]; decide)]
        exact rSpider_xor_zero_left
      calc seq (gCopy 1) (par (gDiscard 1) (matArrowRow fun _ : Fin 1 ↦ 1))
          ≋ seq (gCopy 1) (par (seq (gDiscard 1) empty) (seq (idDiag 1) wire)) :=
            seq_cong (refl _) (par_cong (symm (seq_id_right _)) (trans hrow (symm (seq_id_left _))))
        _ ≋ seq (seq (gCopy 1) (par (gDiscard 1) (idDiag 1))) (par empty wire) :=
            trans (seq_cong (refl _) (symm (interchange _ _ _ _))) (symm (seq_assoc _ _ _))
        _ ≋ seq (idDiag 1) (castDiag (Nat.zero_add 1) (Nat.zero_add 1) (par empty wire)) := by
            have h := seq_cong (gCopy_gDiscard_left 1) (refl (par empty wire))
            have hc := castDiag_seq (rfl : 1 = 1) (Nat.zero_add 1) (Nat.zero_add 1)
              (idDiag 1) (par empty wire)
            exact h
        _ ≋ wire := trans (seq_id_left _) (par_empty_left wire)
    rw [h1]
    calc matArrow (blockDiag (1 : Matrix (Fin n) (Fin n) (ZMod 2))
            (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)))
        ≋ par (matArrow (1 : Matrix (Fin n) (Fin n) (ZMod 2)))
            (matArrow (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))) := matArrow_par _ _
      _ ≋ par (idDiag n) (idDiag 1) := par_cong ih (trans h1x1 (symm idDiag_one))
      _ ≋ idDiag (n + 1) := idDiag_add n 1

/-- The `2 × 2` swap permutation matrix arrow equals `swap`. -/
theorem matArrow_swap_two :
    matArrow (permMat (Equiv.swap (0 : Fin 2) 1)) ≋ swap := by
  let A : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  let B : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hst : permMat (Equiv.swap (0 : Fin 2) 1) = stackRows A B := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hA : matArrow A ≋ castDiag rfl (Nat.zero_add 1) (par (gDiscard 1) wire) := by
    have hA' : A = stackCols (0 : Matrix (Fin 1) (Fin 1) (ZMod 2))
        (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) := by
      ext i j; fin_cases i; fin_cases j <;> decide
    rw [hA']
    exact trans (matArrow_pad_left 1 (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)))
      (castDiag_cong rfl (Nat.zero_add 1) (par_cong (refl _) (trans (matArrow_one 1) idDiag_one)))
  have hB : matArrow B ≋ castDiag rfl (Nat.add_zero 1) (par wire (gDiscard 1)) := by
    have hB' : B = stackCols (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
        (0 : Matrix (Fin 1) (Fin 1) (ZMod 2)) := by
      ext i j; fin_cases i; fin_cases j <;> decide
    rw [hB']
    exact trans (matArrow_pad_right (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 1)
      (castDiag_cong rfl (Nat.add_zero 1) (par_cong (trans (matArrow_one 1) idDiag_one) (refl _)))
  rw [hst]
  calc matArrow (stackRows A B)
      ≋ seq (gCopy (1 + 1)) (par (matArrow A) (matArrow B)) := matArrow_fromRows A B
    _ ≋ seq (seq (par (gCopy 1) (gCopy 1)) (midSwapBlock 1 1 1 1))
          (par (castDiag rfl (Nat.zero_add 1) (par (gDiscard 1) wire))
            (castDiag rfl (Nat.add_zero 1) (par wire (gDiscard 1)))) :=
        seq_cong (gCopy_par 1 1) (par_cong hA hB)
    _ ≋ seq (par (castDiag rfl (Nat.zero_add 1) (seq (gCopy 1) (par (gDiscard 1) wire)))
            (castDiag rfl (Nat.add_zero 1) (seq (gCopy 1) (par wire (gDiscard 1)))))
          (swapBlock 1 1) := by
        have hpc := castDiag_par (rfl : 2 = 2) (Nat.zero_add 1) (rfl : 2 = 2) (Nat.add_zero 1)
          (par (gDiscard 1) wire) (par wire (gDiscard 1))
        rw [← hpc]
        have hnat := symm (midSwapBlock_nat (gDiscard 1) wire wire (gDiscard 1))
        have h1 := castDiag_cong rfl (by omega : (0 + 1) + (1 + 0) = 1 + 1) hnat
        rw [castDiag_seq rfl rfl (by omega : (0 + 1) + (1 + 0) = 1 + 1)] at h1
        have hms : midSwapBlock 0 1 1 0 ≋ swapBlock 1 1 := by
          have hp1 := midSwapBlock_eq_permDiag 0 1 1 0
          have heq : midSwapPerm 0 1 1 0 = swapBlockPerm 1 1 := by
            ext x
            have h1 := midSwapPerm_apply 0 1 1 0 x
            have h2 : (swapBlockPerm 1 1 x).val = 1 - x.val := by
              fin_cases x <;> decide
            fin_cases x <;> simp_all
          rw [heq] at hp1
          exact hp1
        have hseq2 := trans (trans (seq_assoc _ _ _) (seq_cong (refl (par (gCopy 1) (gCopy 1))) h1))
          (symm (seq_assoc _ _ _))
        have hp' : par (seq (gCopy 1) (par (gDiscard 1) wire))
              (seq (gCopy 1) (par wire (gDiscard 1))) =
            par (castDiag rfl (Nat.zero_add 1) (seq (gCopy 1) (par (gDiscard 1) wire)))
              (castDiag rfl (Nat.add_zero 1) (seq (gCopy 1) (par wire (gDiscard 1)))) := rfl
        refine trans hseq2 (trans (seq_cong (interchange _ _ _ _) (refl _)) ?_)
        rw [hp']
        exact seq_cong (refl _) hms
    _ ≋ seq (par wire wire) (swapBlock 1 1) := by
        have hL : castDiag rfl (Nat.zero_add 1) (seq (gCopy 1) (par (gDiscard 1) wire)) ≋
            wire := by
          calc castDiag rfl (Nat.zero_add 1) (seq (gCopy 1) (par (gDiscard 1) wire))
              ≋ castDiag rfl (Nat.zero_add 1) (seq (gCopy 1) (par (gDiscard 1) (idDiag 1))) :=
                castDiag_cong rfl _ (seq_cong (refl _) (par_cong (refl _) (symm idDiag_one)))
            _ = seq (gCopy 1) (castDiag rfl (Nat.zero_add 1) (par (gDiscard 1) (idDiag 1))) :=
                castDiag_seq rfl rfl (Nat.zero_add 1) _ _
            _ ≋ idDiag 1 := gCopy_gDiscard_left 1
            _ ≋ wire := idDiag_one
        have hR : castDiag rfl (Nat.add_zero 1) (seq (gCopy 1) (par wire (gDiscard 1))) ≋
            wire := by
          calc castDiag rfl (Nat.add_zero 1) (seq (gCopy 1) (par wire (gDiscard 1)))
              ≋ castDiag rfl (Nat.add_zero 1) (seq (gCopy 1) (par (idDiag 1) (gDiscard 1))) :=
                castDiag_cong rfl _ (seq_cong (refl _) (par_cong (symm idDiag_one) (refl _)))
            _ = seq (gCopy 1) (castDiag rfl (Nat.add_zero 1) (par (idDiag 1) (gDiscard 1))) :=
                castDiag_seq rfl rfl (Nat.add_zero 1) _ _
            _ ≋ idDiag 1 := gCopy_gDiscard_right 1
            _ ≋ wire := idDiag_one
        exact seq_cong (par_cong hL hR) (refl _)
    _ ≋ swap := by
        have hsw : swapBlock 1 1 ≋ swap := by
          have heq : swapBlockPerm 1 1 = Equiv.swap (0 : Fin 2) 1 := by decide
          change permDiag (swapBlockPerm 1 1) ≋ swap
          rw [heq]; exact perm_swap
        exact trans (seq_cong par_wire_wire (refl _)) (trans (seq_id_left _) hsw)

private theorem matArrow_adjSwap (n k : ℕ) (hk : k + 1 < n) :
    matArrow (permMat (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩)) ≋
      permDiag (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩) := by
  let r : ℕ := n - (k + 2)
  have hn : k + (2 + r) = n := by omega
  let M : Matrix (Fin (k + (2 + r))) (Fin (k + (2 + r))) (ZMod 2) :=
    blockDiag (1 : Matrix (Fin k) (Fin k) (ZMod 2))
      (blockDiag (permMat (Equiv.swap (0 : Fin 2) 1)) (1 : Matrix (Fin r) (Fin r) (ZMod 2)))
  have hM : M.reindex (finCongr hn) (finCongr hn) =
      permMat (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, M, blockDiag_apply,
      permMat_apply, Matrix.one_apply, finCongr_symm, finCongr_apply,
      Fin.val_cast]
    have hi : i.val < n := i.isLt
    have hj : j.val < n := j.isLt
    have hsw : (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ j).val =
        if j.val = k then k + 1 else if j.val = k + 1 then k else j.val := by
      by_cases h1 : j = ⟨k, by omega⟩
      · rw [h1]; simp
      · by_cases h2 : j = ⟨k + 1, hk⟩
        · rw [h2]; simp
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have h1' : j.val ≠ k := fun h ↦ h1 (Fin.ext h)
          have h2' : j.val ≠ k + 1 := fun h ↦ h2 (Fin.ext h)
          simp [h1', h2']
    have hsw2 : ∀ x : Fin 2, (Equiv.swap (0 : Fin 2) 1 x).val = 1 - x.val := by decide
    have heq_iff : i = Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ j ↔
        i.val = (if j.val = k then k + 1 else if j.val = k + 1 then k else j.val) := by
      rw [Fin.ext_iff, hsw]
    rw [if_congr heq_iff rfl rfl]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  have hdiag : castDiag hn hn (matArrow M) ≋
      permDiag (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩) := by
    have hM_eq : matArrow M ≋ par (idDiag k) (par swap (idDiag r)) :=
      trans (matArrow_par _ _) (par_cong (matArrow_one k)
        (trans (matArrow_par _ _) (par_cong matArrow_swap_two (matArrow_one r))))
    have hP_eq : par (idDiag k) (par swap (idDiag r)) ≋
        permDiag (sumPerm (1 : Equiv.Perm (Fin k))
          (sumPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin r)))) :=
      trans (par_cong (symm (perm_id k))
          (trans (par_cong (symm perm_swap) (symm (perm_id r))) (perm_par _ _)))
        (perm_par _ _)
    have hpc := castDiag_cong hn hn (trans hM_eq hP_eq)
    rw [castDiag_permDiag_eq] at hpc
    have heq : (finCongr hn).symm.trans
        ((sumPerm (1 : Equiv.Perm (Fin k))
          (sumPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin r)))).trans (finCongr hn)) =
        Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ := by
      ext x
      have hx : x.val < n := x.isLt
      have hsw2 : ∀ y : Fin 2, (Equiv.swap (0 : Fin 2) 1 y).val = 1 - y.val := by decide
      have hsw : (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ x).val =
          if x.val = k then k + 1 else if x.val = k + 1 then k else x.val := by
        by_cases h1 : x = ⟨k, by omega⟩
        · rw [h1]; simp
        · by_cases h2 : x = ⟨k + 1, hk⟩
          · rw [h2]; simp
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            have h1' : x.val ≠ k := fun h ↦ h1 (Fin.ext h)
            have h2' : x.val ≠ k + 1 := fun h ↦ h2 (Fin.ext h)
            simp [h1', h2']
      rw [hsw]
      change (finCongr hn (sumPerm (1 : Equiv.Perm (Fin k))
        (sumPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin r)))
        ((finCongr hn).symm x))).val = _
      rw [finCongr_apply, Fin.val_cast, sumPerm_val]
      have hxc : ((finCongr hn).symm x).val = x.val := by
        rw [finCongr_symm, finCongr_apply, Fin.val_cast]
      by_cases h1 : ((finCongr hn).symm x).val < k
      · simp only [h1, ↓reduceDIte, Equiv.Perm.one_apply]; grind
      · simp only [h1, ↓reduceDIte, sumPerm_val]
        by_cases h2 : ((finCongr hn).symm x).val - k < 2
        · simp only [h2, ↓reduceDIte, hsw2]; grind
        · simp only [h2, ↓reduceDIte, Equiv.Perm.one_apply]; grind
    rw [heq] at hpc
    exact hpc
  rw [← hM]
  exact trans (matArrow_reindex hn hn M) hdiag

private theorem matArrow_swap {n : ℕ} (i j : Fin n) :
    matArrow (permMat (Equiv.swap i j)) ≋ permDiag (Equiv.swap i j) := by
  have hle : ∀ (d : ℕ) (a b : Fin n), a.val ≤ b.val → b.val - a.val = d →
      matArrow (permMat (Equiv.swap a b)) ≋ permDiag (Equiv.swap a b) := by
    intro d
    induction d with
    | zero =>
      intro a b h1 h2
      have hab : a = b := Fin.ext (by omega)
      subst hab
      rw [Equiv.swap_self]
      change matArrow (permMat (1 : Equiv.Perm (Fin n))) ≋ permDiag (1 : Equiv.Perm (Fin n))
      rw [permMat_one]
      exact trans (matArrow_one n) (symm (perm_id n))
    | succ d ih =>
      intro a b h1 h2
      cases d with
      | zero =>
        have hlt : a.val + 1 < n := by have := b.isLt; omega
        have hb : b = ⟨a.val + 1, hlt⟩ := Fin.ext (by dsimp; omega)
        have ha : a = ⟨a.val, a.isLt⟩ := Fin.ext rfl
        rw [ha, hb]
        exact matArrow_adjSwap n a.val hlt
      | succ d =>
        have hlt : a.val + 1 < n := by have := b.isLt; omega
        let c : Fin n := ⟨a.val + 1, hlt⟩
        have hac : a ≠ c := fun h ↦ by
          have h' : a.val = a.val + 1 := congrArg Fin.val h; omega
        have hbc : b ≠ c := fun h ↦ by
          have h' : b.val = a.val + 1 := congrArg Fin.val h; omega
        have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
        have hdecomp : Equiv.swap a b = Equiv.swap a c * (Equiv.swap c b * Equiv.swap a c) := by
          ext x
          by_cases hx1 : x = a
          · subst hx1
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
          · by_cases hx2 : x = b
            · subst hx2
              simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
            · by_cases hx3 : x = c
              · subst hx3
                simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
                  Equiv.swap_apply_of_ne_of_ne hac hab]
              · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx1 hx2,
                  Equiv.swap_apply_of_ne_of_ne hx1 hx3, Equiv.swap_apply_of_ne_of_ne hx3 hx2]
        have h_ac : matArrow (permMat (Equiv.swap a c)) ≋ permDiag (Equiv.swap a c) := by
          have ha : a = ⟨a.val, a.isLt⟩ := Fin.ext rfl
          rw [ha]; exact matArrow_adjSwap n a.val hlt
        have h_cb : matArrow (permMat (Equiv.swap c b)) ≋ permDiag (Equiv.swap c b) :=
          ih c b (by simp [c]; omega) (by simp [c]; omega)
        rw [hdecomp, permMat_mul, permMat_mul]
        calc matArrow (permMat (Equiv.swap a c) *
                (permMat (Equiv.swap c b) * permMat (Equiv.swap a c)))
            ≋ seq (matArrow (permMat (Equiv.swap c b) * permMat (Equiv.swap a c)))
                (matArrow (permMat (Equiv.swap a c))) := symm (matArrow_mul _ _)
          _ ≋ seq (seq (matArrow (permMat (Equiv.swap a c)))
                (matArrow (permMat (Equiv.swap c b))))
                (matArrow (permMat (Equiv.swap a c))) :=
              seq_cong (symm (matArrow_mul _ _)) (refl _)
          _ ≋ seq (seq (permDiag (Equiv.swap a c)) (permDiag (Equiv.swap c b)))
                (permDiag (Equiv.swap a c)) :=
              seq_cong (seq_cong h_ac h_cb) h_ac
          _ ≋ seq (permDiag (Equiv.swap c b * Equiv.swap a c)) (permDiag (Equiv.swap a c)) :=
              seq_cong (perm_comp _ _) (refl _)
          _ ≋ permDiag (Equiv.swap a c * (Equiv.swap c b * Equiv.swap a c)) := perm_comp _ _
  by_cases h : i.val ≤ j.val
  · exact hle (j.val - i.val) i j h rfl
  · rw [Equiv.swap_comm]
    exact hle (i.val - j.val) j i (by omega) rfl

/-- Every permutation matrix arrow equals the corresponding wire permutation diagram. -/
theorem matArrow_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    matArrow (permMat σ) ≋ permDiag σ := by
  refine Equiv.Perm.swap_induction_on σ ?_ ?_
  · rw [permMat_one]
    exact trans (matArrow_one n) (symm (perm_id n))
  · intro τ x y _ ih
    rw [permMat_mul]
    calc matArrow (permMat (Equiv.swap x y) * permMat τ)
        ≋ seq (matArrow (permMat τ)) (matArrow (permMat (Equiv.swap x y))) :=
          symm (matArrow_mul _ _)
      _ ≋ seq (permDiag τ) (permDiag (Equiv.swap x y)) := seq_cong ih (matArrow_swap x y)
      _ ≋ permDiag (Equiv.swap x y * τ) := perm_comp _ _

/-! ### Column stacking rule -/

theorem matArrow_stackCols_one (m : ℕ) :
    matArrow (stackCols (1 : Matrix (Fin m) (Fin m) (ZMod 2)) 1) ≋ rXor m := by
  induction m with
  | zero => exact refl empty
  | succ m ih =>
    have h1x1 : matArrow (stackCols (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
          (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))) ≋ rSpider 2 1 Prob.zero := by
      rw [matArrow_succ]
      have hr : (fun j : Fin 2 ↦
            stackCols (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
              (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) (Fin.natAdd 0 (0 : Fin 1)) j) =
          fun _ ↦ 1 := by
        funext j; fin_cases j <;> decide
      rw [hr]
      have hrow : matArrowRow (fun _ : Fin 2 ↦ (1 : ZMod 2)) ≋ rSpider 2 1 Prob.zero := by
        rw [matArrowRow_succ_one _ (by rw [splitBasis_apply_snd]; decide)]
        have h1 : (splitBasis 1 1 fun _ : Fin 2 ↦ (1 : ZMod 2)).1 = fun _ ↦ 1 := by
          funext i; rw [splitBasis_apply_fst]
        rw [h1, matArrowRow_succ_one _ (by rw [splitBasis_apply_snd]; decide)]
        exact trans (seq_cong (par_cong rSpider_xor_zero_left (refl wire)) (refl _))
          (trans (seq_cong par_wire_wire (refl _)) (seq_id_left _))
      calc seq (gCopy 2) (par (gDiscard 2) (matArrowRow fun _ : Fin 2 ↦ 1))
          ≋ seq (gCopy 2)
              (par (seq (gDiscard 2) empty) (seq (idDiag 2) (rSpider 2 1 Prob.zero))) :=
            seq_cong (refl _) (par_cong (symm (seq_id_right _)) (trans hrow (symm (seq_id_left _))))
        _ ≋ seq (seq (gCopy 2) (par (gDiscard 2) (idDiag 2)))
              (par empty (rSpider 2 1 Prob.zero)) :=
            trans (seq_cong (refl _) (symm (interchange _ _ _ _))) (symm (seq_assoc _ _ _))
        _ ≋ seq (idDiag 2) (castDiag (Nat.zero_add 2) (Nat.zero_add 1)
              (par empty (rSpider 2 1 Prob.zero))) :=
            seq_cong (gCopy_gDiscard_left 2) (refl _)
        _ ≋ rSpider 2 1 Prob.zero := trans (seq_id_left _) (par_empty_left _)
    have hfac :
        stackCols (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)) 1 =
        (blockDiag (stackCols (1 : Matrix (Fin m) (Fin m) (ZMod 2)) 1)
          (stackCols (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 1)).reindex (finCongr rfl)
            (finCongr (by omega : (m + m) + (1 + 1) = (m + 1) + (m + 1))) *
        permMat (midSwapPerm m 1 m 1) := by
      ext i j
      simp only [Matrix.mul_apply, permMat_apply]
      rw [Finset.sum_eq_single (midSwapPerm m 1 m 1 j)]
      · simp only [↓reduceIte, mul_one, Matrix.reindex_apply, Matrix.submatrix_apply,
          finCongr_symm, finCongr_apply, blockDiag_apply, stackCols_apply,
          Matrix.one_apply, Fin.val_cast]
        have hi : i.val < m + 1 := i.isLt
        have hj : j.val < (m + 1) + (m + 1) := j.isLt
        set w := midSwapPerm m 1 m 1 j
        have hw : w.val =
            if j.val < m then j.val
            else if j.val < m + 1 then j.val + m
            else if j.val < m + 1 + m then j.val - 1
            else j.val := midSwapPerm_apply m 1 m 1 j
        by_cases h1 : i.val < m
        · simp only [h1, ↓reduceDIte]
          by_cases hw1 : w.val < m + m
          · simp only [hw1, ↓reduceDIte]
            by_cases hj1 : j.val < m + 1 <;>
              by_cases hw2 : w.val < m <;>
              simp only [hj1, hw2, ↓reduceDIte, Fin.ext_iff] <;>
              grind (splits := 20)
          · simp only [hw1, ↓reduceDIte]
            by_cases hj1 : j.val < m + 1 <;>
              simp only [hj1, ↓reduceDIte, Fin.ext_iff] <;>
              grind (splits := 20)
        · simp only [h1, ↓reduceDIte]
          by_cases hw1 : w.val < m + m
          · simp only [hw1, ↓reduceDIte]
            by_cases hj1 : j.val < m + 1 <;>
              simp only [hj1, ↓reduceDIte, Fin.ext_iff] <;>
              grind (splits := 20)
          · simp only [hw1, ↓reduceDIte]
            by_cases hj1 : j.val < m + 1 <;>
              by_cases hw2 : w.val - (m + m) < 1 <;>
              simp only [hj1, hw2, ↓reduceDIte, Fin.ext_iff] <;>
              grind (splits := 20)
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hfac]
    calc matArrow ((blockDiag (stackCols (1 : Matrix (Fin m) (Fin m) (ZMod 2)) 1)
              (stackCols (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 1)).reindex (finCongr rfl)
                (finCongr (by omega : (m + m) + (1 + 1) = (m + 1) + (m + 1))) *
            permMat (midSwapPerm m 1 m 1))
        ≋ seq (matArrow (permMat (midSwapPerm m 1 m 1)))
            (matArrow ((blockDiag (stackCols (1 : Matrix (Fin m) (Fin m) (ZMod 2)) 1)
              (stackCols (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 1)).reindex (finCongr rfl)
                (finCongr (by omega : (m + m) + (1 + 1) = (m + 1) + (m + 1))))) :=
          symm (matArrow_mul _ _)
      _ ≋ seq (permDiag (midSwapPerm m 1 m 1))
            (castDiag (by omega : (m + m) + (1 + 1) = (m + 1) + (m + 1)) rfl
              (matArrow (blockDiag (stackCols (1 : Matrix (Fin m) (Fin m) (ZMod 2)) 1)
                (stackCols (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 1)))) :=
          seq_cong (matArrow_perm _) (matArrow_reindex rfl _ _)
      _ ≋ seq (midSwapBlock m 1 m 1)
            (matArrow (blockDiag (stackCols (1 : Matrix (Fin m) (Fin m) (ZMod 2)) 1)
              (stackCols (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 1))) := by
          have hms := symm (midSwapBlock_eq_permDiag m 1 m 1)
          rw [← seq_castDiag_mid (by omega : (m + 1) + (m + 1) = (m + m) + (1 + 1))]
          exact seq_cong hms (refl _)
      _ ≋ seq (midSwapBlock m 1 m 1) (par (rXor m) (rSpider 2 1 Prob.zero)) :=
          seq_cong (refl _) (trans (matArrow_par _ _) (par_cong ih h1x1))
      _ ≋ rXor (m + 1) := symm (rXor_succ_eq m)

/-- Horizontal column stacking: `matArrow (stackCols A B) ≋ (matArrow A ⊗ matArrow B) ; rXor m`. -/
theorem matArrow_colStack {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin m) (Fin n₂) (ZMod 2)) :
    matArrow (stackCols A B) ≋ seq (par (matArrow A) (matArrow B)) (rXor m) := by
  rw [stackCols_eq_mul_blockDiag]
  exact trans (symm (matArrow_mul _ _))
    (seq_cong (matArrow_par A B) (matArrow_stackCols_one m))

end DiagramEq
end DecZX
end Papers.arxiv_2508_04296
