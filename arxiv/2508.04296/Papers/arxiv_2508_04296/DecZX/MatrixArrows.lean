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

public import Papers.arxiv_2508_04296.DecZX.Scalable

/-!
# Decohered ZX-Calculus: Matrix-Arrow Calculus (Proposition 6)

This module proves the syntactic rewrite rules for single-row arrows `matArrowRow r` and general
matrix arrows `matArrow A` (`prop:matrules`, `main.tex:366-371`) in Carette, Cojocaru, and
Vilmart, *The decohered ZX-calculus* (`arXiv:2508.04296`).

## Main results

- `DecZX.DiagramEq.gCopy_symm`: Symmetry `gCopy n ; swapBlock n n ≋ gCopy n`.
- Single-row matrix-arrow rules: `matArrowRow_zero_vec`, `matArrowRow_rZeroState`,
  `matArrowRow_gDiscard`, `matArrowRow_rShift`, `matArrowRow_gCopy`, `matArrowRow_rXor`,
  `matArrowRow_add`, `matArrowRow_mul`.
- Proposition 6 (`prop:matrules`, `main.tex:366-371`): `matArrow_gDiscard`, `matArrow_gCopy`,
  `matArrow_mul`, `matArrow_rZeroState`, `matArrow_rShift`.
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix NNReal

namespace DecZX

open scoped Papers.arxiv_2508_04296.DecZX

namespace DiagramEq

/-! ### Unfolding helpers and `gCopy` symmetry -/

theorem matArrowRow_succ_zero {n : ℕ} (r : QubitBasis (n + 1)) (hr : (splitBasis n 1 r).2 0 = 0) :
    matArrowRow r =
      castDiag rfl (by omega : 1 + 0 = 1)
        (par (matArrowRow (splitBasis n 1 r).1) (gSpider 1 0 1)) := by
  simp only [matArrowRow_succ_eq, hr, ↓reduceIte]

theorem matArrowRow_succ_one {n : ℕ} (r : QubitBasis (n + 1)) (hr : (splitBasis n 1 r).2 0 ≠ 0) :
    matArrowRow r =
      seq (par (matArrowRow (splitBasis n 1 r).1) wire) (rSpider 2 1 Prob.zero) := by
  simp only [matArrowRow_succ_eq, hr, ↓reduceIte]

theorem matArrow_succ {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) (ZMod 2)) :
    matArrow A =
      seq (gCopy n)
        (par (matArrow (Matrix.of fun (i : Fin m) j ↦ A (Fin.castAdd 1 i) j))
          (matArrowRow fun j ↦ A (Fin.natAdd m 0) j)) := rfl

private theorem sumPerm_val {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b))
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

private theorem swapBlockPerm_val (a b : ℕ) (k : Fin (a + b)) :
    (swapBlockPerm a b k).val = if k.val < a then b + k.val else k.val - a := by
  rw [DecZX.swapBlockPerm_val]
  split_ifs <;> omega

private theorem rSpider_zero_xor_zero :
    seq (castDiag (by omega : 0 + 0 = 0) rfl
      (par (rSpider 0 1 Prob.zero) (rSpider 0 1 Prob.zero))) (rSpider 2 1 Prob.zero) ≋
      rSpider 0 1 Prob.zero := by
  have h1 : par (rSpider 0 1 Prob.zero) (rSpider 0 1 Prob.zero) ≋
      seq (par (rSpider 0 1 Prob.zero) empty) (par wire (rSpider 0 1 Prob.zero)) :=
    trans (par_cong (symm (seq_wire_right _)) (symm (seq_id_left _)))
      (symm (interchange _ _ _ _))
  have h1c := castDiag_cong (by omega : 0 + 0 = 0) rfl h1
  rw [castDiag_seq (by omega : 0 + 0 = 0) (by omega : 1 + 0 = 1) rfl] at h1c
  calc seq (castDiag (by omega : 0 + 0 = 0) rfl
          (par (rSpider 0 1 Prob.zero) (rSpider 0 1 Prob.zero))) (rSpider 2 1 Prob.zero)
      ≋ seq (seq (castDiag (by omega : 0 + 0 = 0) (by omega : 1 + 0 = 1)
            (par (rSpider 0 1 Prob.zero) empty))
          (castDiag (by omega : 1 + 0 = 1) rfl (par wire (rSpider 0 1 Prob.zero))))
        (rSpider 2 1 Prob.zero) := seq_cong h1c (refl _)
    _ ≋ seq (rSpider 0 1 Prob.zero)
          (seq (castDiag (by omega : 1 + 0 = 1) rfl (par wire (rSpider 0 1 Prob.zero)))
            (rSpider 2 1 Prob.zero)) :=
        trans (seq_assoc _ _ _) (seq_cong (par_empty_right _) (refl _))
    _ ≋ seq (rSpider 0 1 Prob.zero) wire := seq_cong (refl _) rSpider_xor_zero_right
    _ ≋ rSpider 0 1 Prob.zero := seq_wire_right _

/-- Symmetry of `n`-qubit green copy: `gCopy n ; swapBlock n n ≋ gCopy n`. -/
theorem gCopy_symm (n : ℕ) : seq (gCopy n) (swapBlock n n) ≋ gCopy n := by
  induction n with
  | zero =>
    calc seq (gCopy 0) (swapBlock 0 0)
        ≋ seq empty (castDiag (Nat.zero_add 0).symm (Nat.add_zero 0).symm (idDiag 0)) :=
          seq_cong (refl _) (swapBlock_zero_left 0)
      _ ≋ empty := seq_id_left empty
  | succ n ih =>
    have hperm :
        seq (midSwapBlock n n 1 1) (swapBlock (n + 1) (n + 1)) ≋
        seq (par (swapBlock n n) swap) (midSwapBlock n n 1 1) := by
      let h1 : (n + n) + (1 + 1) = (n + 1) + (n + 1) := by omega
      have hLHS := trans (seq_cong (midSwapBlock_eq_permDiag n n 1 1)
          (refl (swapBlock (n + 1) (n + 1))))
        (permDiag_seq_cast h1 (Nat.add_comm (n + 1) (n + 1)) (midSwapPerm n n 1 1)
          (swapBlockPerm (n + 1) (n + 1)))
      have hRHS := trans (seq_cong
          (trans (par_cong (refl (swapBlock n n)) (symm perm_swap))
            (permDiag_par_cast (Nat.add_comm n n) rfl (swapBlockPerm n n)
              (Equiv.swap (0 : Fin 2) 1)))
          (midSwapBlock_eq_permDiag n n 1 1))
        (permDiag_seq_cast rfl h1 (sumPerm (swapBlockPerm n n) (Equiv.swap (0 : Fin 2) 1))
          (midSwapPerm n n 1 1))
      have heq :
          ((finCongr h1).trans ((swapBlockPerm (n + 1) (n + 1)).trans (finCongr h1).symm)) *
            midSwapPerm n n 1 1 =
          ((finCongr rfl).trans ((midSwapPerm n n 1 1).trans (finCongr rfl).symm)) *
            sumPerm (swapBlockPerm n n) (Equiv.swap (0 : Fin 2) 1) := by
        ext i
        have hi : i.val < 2 * n + 2 := by have := i.isLt; omega
        change ((finCongr h1).symm
          (swapBlockPerm (n + 1) (n + 1) (finCongr h1 (midSwapPerm n n 1 1 i)))).val =
          ((finCongr rfl).symm (midSwapPerm n n 1 1
            (finCongr rfl (sumPerm (swapBlockPerm n n) (Equiv.swap (0 : Fin 2) 1) i)))).val
        rw [finCongr_symm, finCongr_apply, Fin.val_cast, swapBlockPerm_val,
          finCongr_apply, Fin.val_cast, midSwapPerm_apply]
        rw [finCongr_symm, finCongr_apply, Fin.val_cast, midSwapPerm_apply,
          finCongr_apply, Fin.val_cast, sumPerm_val]
        have hsw : ∀ x : Fin 2, (Equiv.swap (0 : Fin 2) 1 x).val = 1 - x.val := by decide
        by_cases hlt : i.val < n + n
        · simp only [hlt, ↓reduceDIte, swapBlockPerm_val]; grind
        · simp only [hlt, ↓reduceDIte, hsw]; grind
      rw [heq] at hLHS
      exact trans hLHS (symm hRHS)
    calc seq (gCopy (n + 1)) (swapBlock (n + 1) (n + 1))
        ≋ seq (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1))
            (swapBlock (n + 1) (n + 1)) := seq_cong (gCopy_succ_eq n) (refl _)
      _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
            (seq (midSwapBlock n n 1 1) (swapBlock (n + 1) (n + 1))) := seq_assoc _ _ _
      _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
            (seq (par (swapBlock n n) swap) (midSwapBlock n n 1 1)) := seq_cong (refl _) hperm
      _ ≋ seq (seq (par (gCopy n) (gSpider 1 2 1)) (par (swapBlock n n) swap))
            (midSwapBlock n n 1 1) := symm (seq_assoc _ _ _)
      _ ≋ seq (par (seq (gCopy n) (swapBlock n n)) (seq (gSpider 1 2 1) swap))
            (midSwapBlock n n 1 1) := seq_cong (interchange _ _ _ _) (refl _)
      _ ≋ seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1) :=
          seq_cong (par_cong ih gSpider_copy_symm) (refl _)
      _ ≋ gCopy (n + 1) := symm (gCopy_succ_eq n)

/-! ### Single-row matrix arrow laws (`matArrowRow`) -/

theorem matArrowRow_zero_vec (n : ℕ) :
    matArrowRow (0 : QubitBasis n) ≋ seq (gDiscard n) (rSpider 0 1 Prob.zero) := by
  induction n with
  | zero => exact symm (seq_id_left _)
  | succ n ih =>
    have hsplit : splitBasis n 1 (0 : QubitBasis (n + 1)) = (0, 0) :=
      Prod.ext (by funext i; simp [splitBasis_apply_fst]) (by funext i; simp [splitBasis_apply_snd])
    have hr0 : (splitBasis n 1 (0 : QubitBasis (n + 1))).2 0 = 0 := by rw [hsplit]; rfl
    rw [matArrowRow_succ_zero (0 : QubitBasis (n + 1)) hr0, hsplit]
    dsimp only
    have h1 : par (seq (gDiscard n) (rSpider 0 1 Prob.zero)) (gSpider 1 0 1) ≋
        seq (par (gDiscard n) (gSpider 1 0 1)) (par (rSpider 0 1 Prob.zero) empty) :=
      trans (par_cong (refl _) (symm (seq_id_right _))) (symm (interchange _ _ _ _))
    have hc := castDiag_cong rfl (by omega : 1 + 0 = 1) (trans (par_cong ih (refl _)) h1)
    rw [castDiag_seq rfl (by omega : 0 + 0 = 0) (by omega : 1 + 0 = 1)] at hc
    exact trans hc (seq_cong (refl _) (par_empty_right _))

theorem matArrowRow_rZeroState {n : ℕ} (r : QubitBasis n) :
    seq (rZeroState n) (matArrowRow r) ≋ rSpider 0 1 Prob.zero := by
  induction n with
  | zero => exact seq_id_left _
  | succ n ih =>
    by_cases hr : (splitBasis n 1 r).2 0 = 0
    · rw [matArrowRow_succ_zero r hr]
      have hi : seq (par (rZeroState n) (rSpider 0 1 Prob.zero))
          (par (matArrowRow (splitBasis n 1 r).1) (gSpider 1 0 1)) ≋
          par (rSpider 0 1 Prob.zero) empty := by
        have hb := b3_erase 0; rw [Prob.ofBit_zero] at hb
        exact trans (interchange _ _ _ _) (par_cong (ih _) hb)
      have hc := castDiag_cong (by omega : 0 + 0 = 0) (by omega : 1 + 0 = 1) hi
      rw [castDiag_seq (by omega : 0 + 0 = 0) rfl (by omega : 1 + 0 = 1)] at hc
      exact trans hc (par_empty_right _)
    · rw [matArrowRow_succ_one r hr]
      have hi : seq (par (rZeroState n) (rSpider 0 1 Prob.zero))
          (par (matArrowRow (splitBasis n 1 r).1) wire) ≋
          par (rSpider 0 1 Prob.zero) (rSpider 0 1 Prob.zero) :=
        trans (interchange _ _ _ _) (par_cong (ih _) (seq_wire_right _))
      have hc := castDiag_cong (by omega : 0 + 0 = 0) rfl hi
      rw [castDiag_seq (by omega : 0 + 0 = 0) rfl rfl] at hc
      exact trans (symm (seq_assoc _ _ _)) (trans (seq_cong hc (refl _)) rSpider_zero_xor_zero)

theorem matArrowRow_gDiscard {n : ℕ} (r : QubitBasis n) :
    seq (matArrowRow r) (gSpider 1 0 1) ≋ gDiscard n := by
  induction n with
  | zero =>
    have hb := b3_erase 0; rw [Prob.ofBit_zero] at hb; exact hb
  | succ n ih =>
    by_cases hr : (splitBasis n 1 r).2 0 = 0
    · rw [matArrowRow_succ_zero r hr]
      have h1 : seq (par (matArrowRow (splitBasis n 1 r).1) (gSpider 1 0 1))
          (par (gSpider 1 0 1) empty) ≋ par (gDiscard n) (gSpider 1 0 1) :=
        trans (interchange _ _ _ _) (par_cong (ih _) (seq_id_right _))
      have hc := castDiag_cong rfl (by omega : 0 + 0 = 0) h1
      rw [castDiag_seq rfl (by omega : 1 + 0 = 1) (by omega : 0 + 0 = 0)] at hc
      exact trans (seq_cong (refl _) (symm (par_empty_right _))) hc
    · rw [matArrowRow_succ_one r hr]
      have h1 : seq (par (matArrowRow (splitBasis n 1 r).1) wire)
          (par (gSpider 1 0 1) (gSpider 1 0 1)) ≋ par (gDiscard n) (gSpider 1 0 1) :=
        trans (interchange _ _ _ _) (par_cong (ih _) (seq_wire_left _))
      have hc := castDiag_cong rfl (by omega : 0 + 0 = 0) h1
      rw [castDiag_seq rfl rfl (by omega : 0 + 0 = 0)] at hc
      calc seq (seq (par (matArrowRow (splitBasis n 1 r).1) wire) (rSpider 2 1 Prob.zero))
              (gSpider 1 0 1)
          ≋ seq (par (matArrowRow (splitBasis n 1 r).1) wire)
              (seq (rSpider 2 1 Prob.zero) (gSpider 1 0 1)) := seq_assoc _ _ _
        _ ≋ seq (par (matArrowRow (splitBasis n 1 r).1) wire)
              (castDiag rfl (by omega : 0 + 0 = 0) (par (gSpider 1 0 1) (gSpider 1 0 1))) :=
            seq_cong (refl _) rSpider_xor_discard
        _ ≋ gDiscard (n + 1) := hc

theorem matArrowRow_rShift {n : ℕ} (r x : QubitBasis n) :
    seq (rShift x) (matArrowRow r) ≋
      seq (matArrowRow r) (rSpider 1 1 (Prob.ofBit (bitDot r x))) := by
  induction n with
  | zero =>
    rw [bitDot_zero_dim, Prob.ofBit_zero]
    exact trans (seq_id_left _) (symm (trans (seq_cong (refl _) v2) (seq_wire_right _)))
  | succ n ih =>
    have hdot := bitDot_splitBasis (n := n) (m := 1) r x
    rw [bitDot_one] at hdot
    by_cases hr : (splitBasis n 1 r).2 0 = 0
    · rw [matArrowRow_succ_zero r hr]
      rw [hr, zero_mul, add_zero] at hdot; rw [hdot]
      have hlast : seq (rSpider 1 1 (Prob.ofBit ((splitBasis n 1 x).2 0))) (gSpider 1 0 1) ≋
          gSpider 1 0 1 := by
        rcases zmod2_eq_zero_or_one ((splitBasis n 1 x).2 0) with hb | hb
        · rw [hb, Prob.ofBit_zero]; exact trans (seq_cong v2 (refl _)) (seq_wire_left _)
        · rw [hb, Prob.ofBit_one]; exact pi_gSpider_one_zero_one
      have hL : seq (rShift x) (par (matArrowRow (splitBasis n 1 r).1) (gSpider 1 0 1)) ≋
          seq (par (matArrowRow (splitBasis n 1 r).1) (gSpider 1 0 1))
            (par (rSpider 1 1 (Prob.ofBit (bitDot (splitBasis n 1 r).1 (splitBasis n 1 x).1)))
              empty) :=
        trans (interchange _ _ _ _)
          (trans (par_cong (ih _ _) hlast)
            (trans (par_cong (refl _) (symm (seq_id_right _))) (symm (interchange _ _ _ _))))
      have hc := castDiag_cong rfl (by omega : 1 + 0 = 1) hL
      rw [castDiag_seq rfl rfl (by omega : 1 + 0 = 1),
        castDiag_seq rfl (by omega : 1 + 0 = 1) (by omega : 1 + 0 = 1)] at hc
      exact trans hc (seq_cong (refl _) (par_empty_right _))
    · rw [matArrowRow_succ_one r hr]
      have hr1 : (splitBasis n 1 r).2 0 = 1 := (zmod2_eq_zero_or_one _).resolve_left hr
      rw [hr1, one_mul] at hdot; rw [hdot]
      set bdot := bitDot (splitBasis n 1 r).1 (splitBasis n 1 x).1
      set bx := (splitBasis n 1 x).2 0
      have hL : seq (rShift x) (par (matArrowRow (splitBasis n 1 r).1) wire) ≋
          seq (par (matArrowRow (splitBasis n 1 r).1) wire)
            (par (rSpider 1 1 (Prob.ofBit bdot)) (rSpider 1 1 (Prob.ofBit bx))) :=
        trans (interchange _ _ _ _)
          (trans (par_cong (ih _ _) (trans (seq_wire_right _) (symm (seq_wire_left _))))
            (symm (interchange _ _ _ _)))
      calc seq (rShift x)
              (seq (par (matArrowRow (splitBasis n 1 r).1) wire) (rSpider 2 1 Prob.zero))
          ≋ seq (seq (rShift x) (par (matArrowRow (splitBasis n 1 r).1) wire))
              (rSpider 2 1 Prob.zero) := symm (seq_assoc _ _ _)
        _ ≋ seq (seq (par (matArrowRow (splitBasis n 1 r).1) wire)
              (par (rSpider 1 1 (Prob.ofBit bdot)) (rSpider 1 1 (Prob.ofBit bx))))
              (rSpider 2 1 Prob.zero) := seq_cong hL (refl _)
        _ ≋ seq (par (matArrowRow (splitBasis n 1 r).1) wire)
              (seq (par (rSpider 1 1 (Prob.ofBit bdot)) (rSpider 1 1 (Prob.ofBit bx)))
                (rSpider 2 1 Prob.zero)) := seq_assoc _ _ _
        _ ≋ seq (par (matArrowRow (splitBasis n 1 r).1) wire)
              (seq (rSpider 2 1 Prob.zero) (rSpider 1 1 (Prob.ofBit (bdot + bx)))) :=
            seq_cong (refl _) (rSpider_xor_rShift _ _)
        _ ≋ seq (seq (par (matArrowRow (splitBasis n 1 r).1) wire) (rSpider 2 1 Prob.zero))
              (rSpider 1 1 (Prob.ofBit (bdot + bx))) := symm (seq_assoc _ _ _)

theorem matArrowRow_gCopy {n : ℕ} (r : QubitBasis n) :
    seq (matArrowRow r) (gSpider 1 2 1) ≋
      seq (gCopy n) (par (matArrowRow r) (matArrowRow r)) := by
  induction n with
  | zero =>
    have hb := b3_copy 0; rw [Prob.ofBit_zero] at hb
    exact trans hb (symm (seq_id_left _))
  | succ n ih =>
    by_cases hr : (splitBasis n 1 r).2 0 = 0
    · rw [matArrowRow_succ_zero r hr]
      set m0 := matArrowRow (splitBasis n 1 r).1
      have hg_copy : gSpider 1 0 1 ≋
          seq (gSpider 1 2 1) (castDiag rfl (by omega : 0 + 0 = 0)
            (par (gSpider 1 0 1) (gSpider 1 0 1))) := by
        have h := gSpider_copy_fuse_effects 1 1; rw [one_mul] at h; exact symm h
      have h1 : seq (par m0 (gSpider 1 0 1)) (par (gSpider 1 2 1) empty) ≋
          seq (par (gCopy n) (gSpider 1 2 1))
            (par (par m0 m0)
              (castDiag rfl (by omega : 0 + 0 = 0) (par (gSpider 1 0 1) (gSpider 1 0 1)))) :=
        trans (interchange _ _ _ _)
          (trans (par_cong (ih _) (trans (seq_id_right _) hg_copy)) (symm (interchange _ _ _ _)))
      have hcast_r :
          par (par m0 m0)
            (castDiag rfl (by omega : 0 + 0 = 0) (par (gSpider 1 0 1) (gSpider 1 0 1))) =
          castDiag rfl (by omega : (1 + 1) + (0 + 0) = (1 + 1) + 0)
            (par (par m0 m0) (par (gSpider 1 0 1) (gSpider 1 0 1))) :=
        (castDiag_par rfl rfl rfl (by omega : 0 + 0 = 0) _ _).symm
      rw [hcast_r] at h1
      have h1c := castDiag_cong rfl (by omega : 2 + 0 = 2) h1
      rw [castDiag_seq rfl (by omega : 1 + 0 = 1) (by omega : 2 + 0 = 2),
        castDiag_seq rfl rfl (by omega : 2 + 0 = 2), castDiag_comp] at h1c
      have hsw2 :
          castDiag rfl (by omega : (1 + 1) + (0 + 0) = 2)
            (par (par m0 m0) (par (gSpider 1 0 1) (gSpider 1 0 1))) ≋
          seq (midSwapBlock n n 1 1)
            (par (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1)))
              (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1)))) := by
        have hnat := symm (midSwapBlock_nat m0 m0 (gSpider 1 0 1) (gSpider 1 0 1))
        have hms : seq (par (par m0 m0) (par (gSpider 1 0 1) (gSpider 1 0 1)))
            (midSwapBlock 1 1 0 0) ≋
            castDiag rfl (by omega : (1 + 1) + (0 + 0) = (1 + 0) + (1 + 0))
              (par (par m0 m0) (par (gSpider 1 0 1) (gSpider 1 0 1))) := by
          have h := seq_cong (refl (par (par m0 m0) (par (gSpider 1 0 1) (gSpider 1 0 1))))
            (midSwapBlock_zero_c 1 1 0)
          rw [seq_castDiag_id_right] at h; exact trans h (castDiag_cong rfl _ (seq_id_right _))
        have hc := castDiag_cong rfl (by omega : (1 + 0) + (1 + 0) = 2)
          (trans (symm hms) (symm hnat))
        rw [castDiag_comp, castDiag_seq rfl rfl (by omega : (1 + 0) + (1 + 0) = 2)] at hc
        have hpar_c :
            castDiag rfl (by omega : (1 + 0) + (1 + 0) = 2)
              (par (par m0 (gSpider 1 0 1)) (par m0 (gSpider 1 0 1))) =
            par (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1)))
              (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1))) :=
          castDiag_par rfl (by omega : 1 + 0 = 1) rfl (by omega : 1 + 0 = 1) _ _
        rw [hpar_c] at hc; exact hc
      calc seq (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1))) (gSpider 1 2 1)
          ≋ seq (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1)))
              (castDiag (by omega : 1 + 0 = 1) (by omega : 2 + 0 = 2)
                (par (gSpider 1 2 1) empty)) := seq_cong (refl _) (symm (par_empty_right _))
        _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
              (castDiag rfl (by omega : (1 + 1) + (0 + 0) = 2)
                (par (par m0 m0) (par (gSpider 1 0 1) (gSpider 1 0 1)))) := h1c
        _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
              (seq (midSwapBlock n n 1 1)
                (par (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1)))
                  (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1))))) :=
            seq_cong (refl _) hsw2
        _ ≋ seq (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1))
              (par (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1)))
                (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1)))) :=
            symm (seq_assoc _ _ _)
        _ ≋ seq (gCopy (n + 1))
              (par (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1)))
                (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1)))) :=
            seq_cong (symm (gCopy_succ_eq n)) (refl _)
    · rw [matArrowRow_succ_one r hr]
      set m0 := matArrowRow (splitBasis n 1 r).1
      have hmid_b1 :
          castDiag (by omega : 1 + (2 + 1) = 2 + 2) (by omega : 1 + (2 + 1) = 2 + 2)
            (par wire (par swap wire)) ≋ midSwapBlock 1 1 1 1 := by
        rw [midSwapBlock_eq_par]
        exact castDiag_cong _ _ (par_cong (symm idDiag_one)
          (par_cong (symm swapBlock_one_one) (symm idDiag_one)))
      have hstep :
          seq (par m0 wire) (par (gSpider 1 2 1) (gSpider 1 2 1)) ≋
          seq (par (gCopy n) (gSpider 1 2 1)) (par (par m0 m0) (par wire wire)) :=
        trans (interchange _ _ _ _)
          (trans (par_cong (ih _)
              (trans (seq_wire_left _) (symm (trans (seq_cong (refl _) par_wire_wire)
                (seq_id_right _)))))
            (symm (interchange _ _ _ _)))
      have hnat := midSwapBlock_nat m0 m0 wire wire
      calc seq (seq (par m0 wire) (rSpider 2 1 Prob.zero)) (gSpider 1 2 1)
          ≋ seq (par m0 wire) (seq (rSpider 2 1 Prob.zero) (gSpider 1 2 1)) := seq_assoc _ _ _
        _ ≋ seq (par m0 wire)
              (seq (par (gSpider 1 2 1) (gSpider 1 2 1))
                (seq (midSwapBlock 1 1 1 1)
                  (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)))) :=
            seq_cong (refl _) (trans b1 (seq_cong (refl _) (seq_cong hmid_b1 (refl _))))
        _ ≋ seq (seq (par m0 wire) (par (gSpider 1 2 1) (gSpider 1 2 1)))
              (seq (midSwapBlock 1 1 1 1)
                (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))) := symm (seq_assoc _ _ _)
        _ ≋ seq (seq (par (gCopy n) (gSpider 1 2 1)) (par (par m0 m0) (par wire wire)))
              (seq (midSwapBlock 1 1 1 1)
                (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))) := seq_cong hstep (refl _)
        _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
              (seq (seq (par (par m0 m0) (par wire wire)) (midSwapBlock 1 1 1 1))
                (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))) :=
            trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _)))
        _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
              (seq (seq (midSwapBlock n n 1 1) (par (par m0 wire) (par m0 wire)))
                (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))) :=
            seq_cong (refl _) (seq_cong hnat (refl _))
        _ ≋ seq (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1))
              (seq (par (par m0 wire) (par m0 wire))
                (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))) :=
            trans (seq_cong (refl _) (seq_assoc _ _ _)) (symm (seq_assoc _ _ _))
        _ ≋ seq (gCopy (n + 1))
              (par (seq (par m0 wire) (rSpider 2 1 Prob.zero))
                (seq (par m0 wire) (rSpider 2 1 Prob.zero))) :=
            seq_cong (symm (gCopy_succ_eq n)) (interchange _ _ _ _)

theorem matArrowRow_rXor {n : ℕ} (r : QubitBasis n) :
    seq (rXor n) (matArrowRow r) ≋
      seq (par (matArrowRow r) (matArrowRow r)) (rSpider 2 1 Prob.zero) := by
  induction n with
  | zero => exact trans (seq_id_left _) (symm rSpider_zero_xor_zero)
  | succ n ih =>
    by_cases hr : (splitBasis n 1 r).2 0 = 0
    · rw [matArrowRow_succ_zero r hr]
      set m0 := matArrowRow (splitBasis n 1 r).1
      have h1 : seq (par (rXor n) (rSpider 2 1 Prob.zero)) (par m0 (gSpider 1 0 1)) ≋
          seq (castDiag rfl (by omega : (1 + 1) + (0 + 0) = (1 + 1) + 0)
              (par (par m0 m0) (par (gSpider 1 0 1) (gSpider 1 0 1))))
            (par (rSpider 2 1 Prob.zero) empty) := by
        have hstep :
            seq (par (rXor n) (rSpider 2 1 Prob.zero)) (par m0 (gSpider 1 0 1)) ≋
            par (seq (par m0 m0) (rSpider 2 1 Prob.zero))
              (seq (castDiag rfl (by omega : 0 + 0 = 0) (par (gSpider 1 0 1) (gSpider 1 0 1)))
                empty) :=
          trans (interchange _ _ _ _)
            (par_cong (ih _) (trans rSpider_xor_discard (symm (seq_id_right _))))
        have hres := trans hstep (symm (interchange (par m0 m0)
          (castDiag rfl (by omega : 0 + 0 = 0) (par (gSpider 1 0 1) (gSpider 1 0 1)))
          (rSpider 2 1 Prob.zero) empty))
        have hcast_l :
            par (par m0 m0)
              (castDiag rfl (by omega : 0 + 0 = 0) (par (gSpider 1 0 1) (gSpider 1 0 1))) =
            castDiag rfl (by omega : (1 + 1) + (0 + 0) = (1 + 1) + 0)
              (par (par m0 m0) (par (gSpider 1 0 1) (gSpider 1 0 1))) :=
          (castDiag_par rfl rfl rfl (by omega : 0 + 0 = 0) _ _).symm
        rw [hcast_l] at hres; exact hres
      have h1c := castDiag_cong rfl (by omega : 1 + 0 = 1) h1
      rw [castDiag_seq rfl rfl (by omega : 1 + 0 = 1),
        castDiag_seq rfl (by omega : (1 + 1) + 0 = 2) (by omega : 1 + 0 = 1),
        castDiag_comp] at h1c
      have hnat := midSwapBlock_nat m0 (gSpider 1 0 1) m0 (gSpider 1 0 1)
      have hms_r : seq (par (par m0 (gSpider 1 0 1)) (par m0 (gSpider 1 0 1)))
          (midSwapBlock 1 0 1 0) ≋
          castDiag rfl (by omega : (1 + 0) + (1 + 0) = (1 + 1) + (0 + 0))
            (par (par m0 (gSpider 1 0 1)) (par m0 (gSpider 1 0 1))) := by
        have h := seq_cong (refl (par (par m0 (gSpider 1 0 1)) (par m0 (gSpider 1 0 1))))
          (midSwapBlock_zero_b 1 1 0)
        rw [seq_castDiag_id_right] at h; exact trans h (castDiag_cong rfl _ (seq_id_right _))
      have hsw_c := castDiag_cong rfl (by omega : (1 + 1) + (0 + 0) = 2) (trans (symm hnat) hms_r)
      rw [castDiag_seq rfl rfl (by omega : (1 + 1) + (0 + 0) = 2), castDiag_comp] at hsw_c
      have hpar_c :
          castDiag rfl (by omega : (1 + 0) + (1 + 0) = 2)
            (par (par m0 (gSpider 1 0 1)) (par m0 (gSpider 1 0 1))) =
          par (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1)))
            (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1))) :=
        castDiag_par rfl (by omega : 1 + 0 = 1) rfl (by omega : 1 + 0 = 1) _ _
      rw [hpar_c] at hsw_c
      have hR_emp : castDiag (by omega : (1 + 1) + 0 = 2) (by omega : 1 + 0 = 1)
          (par (rSpider 2 1 Prob.zero) empty) ≋ rSpider 2 1 Prob.zero := par_empty_right _
      calc seq (rXor (n + 1)) (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1)))
          ≋ seq (seq (midSwapBlock n 1 n 1) (par (rXor n) (rSpider 2 1 Prob.zero)))
              (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1))) :=
            seq_cong (rXor_succ_eq n) (refl _)
        _ ≋ seq (midSwapBlock n 1 n 1)
              (seq (par (rXor n) (rSpider 2 1 Prob.zero))
                (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1)))) := seq_assoc _ _ _
        _ ≋ seq (midSwapBlock n 1 n 1)
              (seq (castDiag rfl (by omega : (1 + 1) + (0 + 0) = 2)
                  (par (par m0 m0) (par (gSpider 1 0 1) (gSpider 1 0 1))))
                (castDiag (by omega : (1 + 1) + 0 = 2) (by omega : 1 + 0 = 1)
                  (par (rSpider 2 1 Prob.zero) empty))) := seq_cong (refl _) h1c
        _ ≋ seq (seq (midSwapBlock n 1 n 1)
                (castDiag rfl (by omega : (1 + 1) + (0 + 0) = 2)
                  (par (par m0 m0) (par (gSpider 1 0 1) (gSpider 1 0 1)))))
              (rSpider 2 1 Prob.zero) :=
            trans (symm (seq_assoc _ _ _)) (seq_cong (refl _) hR_emp)
        _ ≋ seq (par (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1)))
                (castDiag rfl (by omega : 1 + 0 = 1) (par m0 (gSpider 1 0 1))))
              (rSpider 2 1 Prob.zero) := seq_cong hsw_c (refl _)
    · rw [matArrowRow_succ_one r hr]
      set m0 := matArrowRow (splitBasis n 1 r).1
      have h1 : seq (par (rXor n) (rSpider 2 1 Prob.zero)) (par m0 wire) ≋
          seq (par (par m0 m0) (par wire wire))
            (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)) :=
        trans (interchange _ _ _ _)
          (trans (par_cong (ih _)
              (trans (seq_wire_right _) (symm (trans (seq_cong par_wire_wire (refl _))
                (seq_id_left _)))))
            (symm (interchange _ _ _ _)))
      have hnat := midSwapBlock_nat m0 wire m0 wire
      calc seq (rXor (n + 1)) (seq (par m0 wire) (rSpider 2 1 Prob.zero))
          ≋ seq (seq (midSwapBlock n 1 n 1) (par (rXor n) (rSpider 2 1 Prob.zero)))
              (seq (par m0 wire) (rSpider 2 1 Prob.zero)) := seq_cong (rXor_succ_eq n) (refl _)
        _ ≋ seq (midSwapBlock n 1 n 1)
              (seq (seq (par (rXor n) (rSpider 2 1 Prob.zero)) (par m0 wire))
                (rSpider 2 1 Prob.zero)) :=
            trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _)))
        _ ≋ seq (midSwapBlock n 1 n 1)
              (seq (seq (par (par m0 m0) (par wire wire))
                  (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)))
                (rSpider 2 1 Prob.zero)) := seq_cong (refl _) (seq_cong h1 (refl _))
        _ ≋ seq (seq (midSwapBlock n 1 n 1) (par (par m0 m0) (par wire wire)))
              (seq (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))
                (rSpider 2 1 Prob.zero)) :=
            trans (seq_cong (refl _) (seq_assoc _ _ _)) (symm (seq_assoc _ _ _))
        _ ≋ seq (seq (par (par m0 wire) (par m0 wire)) (midSwapBlock 1 1 1 1))
              (seq (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))
                (rSpider 2 1 Prob.zero)) := seq_cong (symm hnat) (refl _)
        _ ≋ seq (par (par m0 wire) (par m0 wire))
              (seq (midSwapBlock 1 1 1 1)
                (seq (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))
                  (rSpider 2 1 Prob.zero))) := seq_assoc _ _ _
        _ ≋ seq (par (par m0 wire) (par m0 wire))
              (seq (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))
                (rSpider 2 1 Prob.zero)) := seq_cong (refl _) rSpider_xor_four_interchange
        _ ≋ seq (par (seq (par m0 wire) (rSpider 2 1 Prob.zero))
                (seq (par m0 wire) (rSpider 2 1 Prob.zero)))
              (rSpider 2 1 Prob.zero) :=
            trans (symm (seq_assoc _ _ _)) (seq_cong (interchange _ _ _ _) (refl _))

/-- Helper: symmetry of `gCopy ; (matArrowRow r₁ ⊗ matArrowRow r₂) ; rSpider 2 1 0`. -/
private theorem matArrowRow_add_comm {n : ℕ} (r₁ r₂ : QubitBasis n) :
    seq (gCopy n) (seq (par (matArrowRow r₁) (matArrowRow r₂)) (rSpider 2 1 Prob.zero)) ≋
      seq (gCopy n) (seq (par (matArrowRow r₂) (matArrowRow r₁)) (rSpider 2 1 Prob.zero)) := by
  have hnat := perm_nat_par (matArrowRow r₂) (matArrowRow r₁)
  calc seq (gCopy n) (seq (par (matArrowRow r₁) (matArrowRow r₂)) (rSpider 2 1 Prob.zero))
      ≋ seq (seq (gCopy n) (swapBlock n n))
          (seq (par (matArrowRow r₁) (matArrowRow r₂)) (rSpider 2 1 Prob.zero)) :=
        seq_cong (symm (gCopy_symm n)) (refl _)
    _ ≋ seq (gCopy n) (seq (seq (swapBlock n n) (par (matArrowRow r₁) (matArrowRow r₂)))
          (rSpider 2 1 Prob.zero)) :=
        trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _)))
    _ ≋ seq (gCopy n) (seq (seq (par (matArrowRow r₂) (matArrowRow r₁)) (swapBlock 1 1))
          (rSpider 2 1 Prob.zero)) := seq_cong (refl _) (seq_cong (symm hnat) (refl _))
    _ ≋ seq (gCopy n) (seq (par (matArrowRow r₂) (matArrowRow r₁))
          (seq (swapBlock 1 1) (rSpider 2 1 Prob.zero))) :=
        seq_cong (refl _) (seq_assoc _ _ _)
    _ ≋ seq (gCopy n) (seq (par (matArrowRow r₂) (matArrowRow r₁)) (rSpider 2 1 Prob.zero)) :=
        seq_cong (refl _) (seq_cong (refl _)
          (trans (seq_cong swapBlock_one_one (refl _)) rSpider_xor_symm))

theorem matArrowRow_add {n : ℕ} (r₁ r₂ : QubitBasis n) :
    seq (gCopy n) (seq (par (matArrowRow r₁) (matArrowRow r₂)) (rSpider 2 1 Prob.zero)) ≋
      matArrowRow (r₁ + r₂) := by
  induction n with
  | zero => exact trans (seq_id_left _) rSpider_zero_xor_zero
  | succ n ih =>
    have hsplit : splitBasis n 1 (r₁ + r₂) =
        ((splitBasis n 1 r₁).1 + (splitBasis n 1 r₂).1,
         (splitBasis n 1 r₁).2 + (splitBasis n 1 r₂).2) :=
      Prod.ext (by funext i; simp [splitBasis_apply_fst]) (by funext i; simp [splitBasis_apply_snd])
    -- Reusable `(0, 1)` case helper so `(1, 0)` follows immediately from `matArrowRow_add_comm`
    have h01_case : ∀ (x₁ x₂ : QubitBasis (n + 1)),
        (splitBasis n 1 x₁).2 0 = 0 → (splitBasis n 1 x₂).2 0 ≠ 0 →
        seq (gCopy (n + 1)) (seq (par (matArrowRow x₁) (matArrowRow x₂)) (rSpider 2 1 Prob.zero)) ≋
          matArrowRow (x₁ + x₂) := by
      intro x₁ x₂ hx₁ hx₂
      have hsp : splitBasis n 1 (x₁ + x₂) =
          ((splitBasis n 1 x₁).1 + (splitBasis n 1 x₂).1,
           (splitBasis n 1 x₁).2 + (splitBasis n 1 x₂).2) :=
        Prod.ext (by funext i; simp [splitBasis_apply_fst])
          (by funext i; simp [splitBasis_apply_snd])
      have hsum1 : (splitBasis n 1 (x₁ + x₂)).2 0 ≠ 0 := by
        rw [hsp]; simp only [Pi.add_apply, hx₁, zero_add]; exact hx₂
      rw [matArrowRow_succ_zero x₁ hx₁, matArrowRow_succ_one x₂ hx₂,
        matArrowRow_succ_one (x₁ + x₂) hsum1, hsp]
      dsimp only
      set a₁ := (splitBasis n 1 x₁).1
      set a₂ := (splitBasis n 1 x₂).1
      have hmid_c :
          seq (midSwapBlock n n 1 1)
            (par (castDiag rfl (by omega : 1 + 0 = 1) (par (matArrowRow a₁) (gSpider 1 0 1)))
              (par (matArrowRow a₂) wire)) ≋
          castDiag rfl (by omega : (1 + 1) + (0 + 1) = 1 + 2)
            (par (par (matArrowRow a₁) (matArrowRow a₂)) (par (gSpider 1 0 1) wire)) := by
        have hpar_c :
            par (castDiag rfl (by omega : 1 + 0 = 1) (par (matArrowRow a₁) (gSpider 1 0 1)))
              (par (matArrowRow a₂) wire) =
            castDiag rfl (by omega : (1 + 0) + (1 + 1) = 1 + 2)
              (par (par (matArrowRow a₁) (gSpider 1 0 1)) (par (matArrowRow a₂) wire)) :=
          (castDiag_par rfl (by omega : 1 + 0 = 1) rfl rfl _ _).symm
        rw [hpar_c]
        have hnat := symm (midSwapBlock_nat (matArrowRow a₁) (matArrowRow a₂)
          (gSpider 1 0 1) wire)
        have hms : seq (par (par (matArrowRow a₁) (matArrowRow a₂)) (par (gSpider 1 0 1) wire))
            (midSwapBlock 1 1 0 1) ≋
            castDiag rfl (by omega : (1 + 1) + (0 + 1) = (1 + 0) + (1 + 1))
              (par (par (matArrowRow a₁) (matArrowRow a₂)) (par (gSpider 1 0 1) wire)) := by
          have h := seq_cong (refl (par (par (matArrowRow a₁) (matArrowRow a₂))
            (par (gSpider 1 0 1) wire))) (midSwapBlock_zero_c 1 1 1)
          rw [seq_castDiag_id_right] at h; exact trans h (castDiag_cong rfl _ (seq_id_right _))
        have hc := castDiag_cong rfl (by omega : (1 + 0) + (1 + 1) = 1 + 2) (trans hnat hms)
        rw [castDiag_seq rfl rfl (by omega : (1 + 0) + (1 + 1) = 1 + 2), castDiag_comp] at hc
        exact hc
      have hfactor :
          par (castDiag rfl (by omega : 1 + 0 = 1) (par (matArrowRow a₁) (gSpider 1 0 1)))
            (seq (par (matArrowRow a₂) wire) (rSpider 2 1 Prob.zero)) ≋
          seq (par (castDiag rfl (by omega : 1 + 0 = 1) (par (matArrowRow a₁) (gSpider 1 0 1)))
              (par (matArrowRow a₂) wire))
            (par wire (rSpider 2 1 Prob.zero)) :=
        trans (par_cong (symm (seq_wire_right _)) (refl _)) (symm (interchange _ _ _ _))
      have hassoc :
          seq (castDiag rfl (by omega : (1 + 1) + (0 + 1) = 1 + 2)
              (par (par (matArrowRow a₁) (matArrowRow a₂)) (par (gSpider 1 0 1) wire)))
            (seq (par wire (rSpider 2 1 Prob.zero)) (rSpider 2 1 Prob.zero)) ≋
          seq (par (par (matArrowRow a₁) (matArrowRow a₂))
              (castDiag rfl (by omega : 0 + 1 = 1) (par (gSpider 1 0 1) wire)))
            (seq (par (rSpider 2 1 Prob.zero) wire) (rSpider 2 1 Prob.zero)) := by
        have hxa := castDiag_cong (by omega : 2 + 1 = 1 + 2) rfl (symm rSpider_xor_assoc)
        rw [castDiag_seq (by omega : 2 + 1 = 1 + 2) rfl rfl, castDiag_comp] at hxa
        have hL_eq :
            castDiag rfl (by omega : (1 + 1) + (0 + 1) = 1 + 2)
              (par (par (matArrowRow a₁) (matArrowRow a₂)) (par (gSpider 1 0 1) wire)) =
            castDiag rfl (by omega : 2 + 1 = 1 + 2)
              (par (par (matArrowRow a₁) (matArrowRow a₂))
                (castDiag rfl (by omega : 0 + 1 = 1) (par (gSpider 1 0 1) wire))) := by
          have h := castDiag_par (rfl : n + n = n + n) (rfl : 1 + 1 = 1 + 1)
            (rfl : 1 + 1 = 1 + 1) (by omega : 0 + 1 = 1)
            (par (matArrowRow a₁) (matArrowRow a₂)) (par (gSpider 1 0 1) wire)
          change castDiag rfl (by omega : (1 + 1) + (0 + 1) = 2 + 1) _ =
            par (par (matArrowRow a₁) (matArrowRow a₂))
              (castDiag rfl (by omega : 0 + 1 = 1) (par (gSpider 1 0 1) wire)) at h
          rw [← h, castDiag_comp]
        rw [hL_eq]
        have h2 := seq_cong (refl (castDiag rfl (by omega : 2 + 1 = 1 + 2)
          (par (par (matArrowRow a₁) (matArrowRow a₂))
            (castDiag rfl (by omega : 0 + 1 = 1) (par (gSpider 1 0 1) wire))))) hxa
        rw [← castDiag_seq rfl (by omega : 2 + 1 = 1 + 2) rfl] at h2
        exact h2
      have hfin :
          seq (par (gCopy n) (gSpider 1 2 1))
            (seq (par (par (matArrowRow a₁) (matArrowRow a₂))
                (castDiag rfl (by omega : 0 + 1 = 1) (par (gSpider 1 0 1) wire)))
              (par (rSpider 2 1 Prob.zero) wire)) ≋
          par (matArrowRow (a₁ + a₂)) wire := by
        calc seq (par (gCopy n) (gSpider 1 2 1))
                (seq (par (par (matArrowRow a₁) (matArrowRow a₂))
                    (castDiag rfl (by omega : 0 + 1 = 1) (par (gSpider 1 0 1) wire)))
                  (par (rSpider 2 1 Prob.zero) wire))
            ≋ seq (par (gCopy n) (gSpider 1 2 1))
                (par (seq (par (matArrowRow a₁) (matArrowRow a₂)) (rSpider 2 1 Prob.zero))
                  (seq (castDiag rfl (by omega : 0 + 1 = 1) (par (gSpider 1 0 1) wire)) wire)) :=
              seq_cong (refl _) (interchange _ _ _ _)
          _ ≋ par (seq (gCopy n)
                  (seq (par (matArrowRow a₁) (matArrowRow a₂)) (rSpider 2 1 Prob.zero)))
                (seq (gSpider 1 2 1)
                  (seq (castDiag rfl (by omega : 0 + 1 = 1) (par (gSpider 1 0 1) wire)) wire)) :=
              interchange _ _ _ _
          _ ≋ par (matArrowRow (a₁ + a₂)) wire :=
              par_cong (ih _ _) (trans (seq_cong (refl _) (seq_wire_right _))
                gSpider_copy_erase_left)
      calc seq (gCopy (n + 1))
              (seq (par (castDiag rfl (by omega : 1 + 0 = 1) (par (matArrowRow a₁) (gSpider 1 0 1)))
                  (seq (par (matArrowRow a₂) wire) (rSpider 2 1 Prob.zero)))
                (rSpider 2 1 Prob.zero))
          ≋ seq (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1))
              (seq (par (castDiag rfl (by omega : 1 + 0 = 1) (par (matArrowRow a₁) (gSpider 1 0 1)))
                  (par (matArrowRow a₂) wire))
                (seq (par wire (rSpider 2 1 Prob.zero)) (rSpider 2 1 Prob.zero))) :=
            seq_cong (gCopy_succ_eq n) (trans (seq_cong hfactor (refl _)) (seq_assoc _ _ _))
        _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
              (seq (seq (midSwapBlock n n 1 1)
                  (par (castDiag rfl (by omega : 1 + 0 = 1) (par (matArrowRow a₁) (gSpider 1 0 1)))
                    (par (matArrowRow a₂) wire)))
                (seq (par wire (rSpider 2 1 Prob.zero)) (rSpider 2 1 Prob.zero))) :=
            trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _)))
        _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
              (seq (castDiag rfl (by omega : (1 + 1) + (0 + 1) = 1 + 2)
                  (par (par (matArrowRow a₁) (matArrowRow a₂)) (par (gSpider 1 0 1) wire)))
                (seq (par wire (rSpider 2 1 Prob.zero)) (rSpider 2 1 Prob.zero))) :=
            seq_cong (refl _) (seq_cong hmid_c (refl _))
        _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
              (seq (par (par (matArrowRow a₁) (matArrowRow a₂))
                  (castDiag rfl (by omega : 0 + 1 = 1) (par (gSpider 1 0 1) wire)))
                (seq (par (rSpider 2 1 Prob.zero) wire) (rSpider 2 1 Prob.zero))) :=
            seq_cong (refl _) hassoc
        _ ≋ seq (seq (par (gCopy n) (gSpider 1 2 1))
                (seq (par (par (matArrowRow a₁) (matArrowRow a₂))
                    (castDiag rfl (by omega : 0 + 1 = 1) (par (gSpider 1 0 1) wire)))
                  (par (rSpider 2 1 Prob.zero) wire)))
              (rSpider 2 1 Prob.zero) :=
            trans (seq_cong (refl _) (symm (seq_assoc _ _ _))) (symm (seq_assoc _ _ _))
        _ ≋ seq (par (matArrowRow (a₁ + a₂)) wire) (rSpider 2 1 Prob.zero) :=
            seq_cong hfin (refl _)
    rcases zmod2_eq_zero_or_one ((splitBasis n 1 r₁).2 0) with hb₁ | hb₁ <;>
      rcases zmod2_eq_zero_or_one ((splitBasis n 1 r₂).2 0) with hb₂ | hb₂
    · -- Case `(0, 0)`
      have hsum0 : (splitBasis n 1 (r₁ + r₂)).2 0 = 0 := by
        rw [hsplit]; simp [Pi.add_apply, hb₁, hb₂]
      rw [matArrowRow_succ_zero r₁ hb₁, matArrowRow_succ_zero r₂ hb₂,
        matArrowRow_succ_zero (r₁ + r₂) hsum0, hsplit]
      dsimp only
      set a₁ := (splitBasis n 1 r₁).1
      set a₂ := (splitBasis n 1 r₂).1
      have hpar_c :
          par (castDiag rfl (by omega : 1 + 0 = 1) (par (matArrowRow a₁) (gSpider 1 0 1)))
            (castDiag rfl (by omega : 1 + 0 = 1) (par (matArrowRow a₂) (gSpider 1 0 1))) =
          castDiag rfl (by omega : (1 + 0) + (1 + 0) = 2)
            (par (par (matArrowRow a₁) (gSpider 1 0 1))
              (par (matArrowRow a₂) (gSpider 1 0 1))) :=
        (castDiag_par rfl (by omega : 1 + 0 = 1) rfl (by omega : 1 + 0 = 1) _ _).symm
      rw [hpar_c]
      have hmid_c : seq (midSwapBlock n n 1 1)
            (castDiag rfl (by omega : (1 + 0) + (1 + 0) = 2)
              (par (par (matArrowRow a₁) (gSpider 1 0 1))
                (par (matArrowRow a₂) (gSpider 1 0 1)))) ≋
          castDiag rfl (by omega : (1 + 1) + (0 + 0) = 2)
            (par (par (matArrowRow a₁) (matArrowRow a₂))
              (par (gSpider 1 0 1) (gSpider 1 0 1))) := by
        have hnat := symm (midSwapBlock_nat (matArrowRow a₁) (matArrowRow a₂)
          (gSpider 1 0 1) (gSpider 1 0 1))
        have hms : seq (par (par (matArrowRow a₁) (matArrowRow a₂))
              (par (gSpider 1 0 1) (gSpider 1 0 1))) (midSwapBlock 1 1 0 0) ≋
            castDiag rfl (by omega : (1 + 1) + (0 + 0) = (1 + 0) + (1 + 0))
              (par (par (matArrowRow a₁) (matArrowRow a₂))
                (par (gSpider 1 0 1) (gSpider 1 0 1))) := by
          have h := seq_cong (refl (par (par (matArrowRow a₁) (matArrowRow a₂))
            (par (gSpider 1 0 1) (gSpider 1 0 1)))) (midSwapBlock_zero_c 1 1 0)
          rw [seq_castDiag_id_right] at h; exact trans h (castDiag_cong rfl _ (seq_id_right _))
        have hc := castDiag_cong rfl (by omega : (1 + 0) + (1 + 0) = 2) (trans hnat hms)
        rw [castDiag_seq rfl rfl (by omega : (1 + 0) + (1 + 0) = 2), castDiag_comp] at hc
        exact hc
      have hgf := gSpider_copy_fuse_effects 1 1; rw [one_mul] at hgf
      have hstep :
          seq (par (gCopy n) (gSpider 1 2 1))
            (seq (par (par (matArrowRow a₁) (matArrowRow a₂))
                (par (gSpider 1 0 1) (gSpider 1 0 1)))
              (par (rSpider 2 1 Prob.zero) empty)) ≋
          par (matArrowRow (a₁ + a₂)) (gSpider 1 0 1) := by
        calc seq (par (gCopy n) (gSpider 1 2 1))
                (seq (par (par (matArrowRow a₁) (matArrowRow a₂))
                    (par (gSpider 1 0 1) (gSpider 1 0 1)))
                  (par (rSpider 2 1 Prob.zero) empty))
            ≋ seq (par (gCopy n) (gSpider 1 2 1))
                (par (seq (par (matArrowRow a₁) (matArrowRow a₂)) (rSpider 2 1 Prob.zero))
                  (seq (par (gSpider 1 0 1) (gSpider 1 0 1)) empty)) :=
              seq_cong (refl _) (interchange _ _ _ _)
          _ ≋ par (seq (gCopy n)
                  (seq (par (matArrowRow a₁) (matArrowRow a₂)) (rSpider 2 1 Prob.zero)))
                (seq (gSpider 1 2 1) (seq (par (gSpider 1 0 1) (gSpider 1 0 1)) empty)) :=
              interchange _ _ _ _
          _ ≋ par (matArrowRow (a₁ + a₂)) (gSpider 1 0 1) :=
              par_cong (ih _ _) (trans (seq_cong (refl _) (seq_id_right _)) hgf)
      have hsc := castDiag_cong rfl (by omega : 1 + 0 = 1) hstep
      rw [castDiag_seq rfl rfl (by omega : 1 + 0 = 1),
        castDiag_seq rfl (by omega : (1 + 1) + (0 + 0) = 2) (by omega : 1 + 0 = 1)] at hsc
      have hR_emp : castDiag (by omega : (1 + 1) + (0 + 0) = 2) (by omega : 1 + 0 = 1)
          (par (rSpider 2 1 Prob.zero) empty) ≋ rSpider 2 1 Prob.zero := par_empty_right _
      calc seq (gCopy (n + 1))
              (seq (castDiag rfl (by omega : (1 + 0) + (1 + 0) = 2)
                  (par (par (matArrowRow a₁) (gSpider 1 0 1))
                    (par (matArrowRow a₂) (gSpider 1 0 1))))
                (rSpider 2 1 Prob.zero))
          ≋ seq (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1))
              (seq (castDiag rfl (by omega : (1 + 0) + (1 + 0) = 2)
                  (par (par (matArrowRow a₁) (gSpider 1 0 1))
                    (par (matArrowRow a₂) (gSpider 1 0 1))))
                (rSpider 2 1 Prob.zero)) := seq_cong (gCopy_succ_eq n) (refl _)
        _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
              (seq (seq (midSwapBlock n n 1 1)
                  (castDiag rfl (by omega : (1 + 0) + (1 + 0) = 2)
                    (par (par (matArrowRow a₁) (gSpider 1 0 1))
                      (par (matArrowRow a₂) (gSpider 1 0 1)))))
                (rSpider 2 1 Prob.zero)) :=
            trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _)))
        _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
              (seq (castDiag rfl (by omega : (1 + 1) + (0 + 0) = 2)
                  (par (par (matArrowRow a₁) (matArrowRow a₂))
                    (par (gSpider 1 0 1) (gSpider 1 0 1))))
                (castDiag (by omega : (1 + 1) + (0 + 0) = 2) (by omega : 1 + 0 = 1)
                  (par (rSpider 2 1 Prob.zero) empty))) :=
            seq_cong (refl _) (seq_cong hmid_c (symm hR_emp))
        _ ≋ castDiag rfl (by omega : 1 + 0 = 1) (par (matArrowRow (a₁ + a₂)) (gSpider 1 0 1)) :=
            hsc
    · -- Case `(0, 1)`
      exact h01_case r₁ r₂ hb₁ (by rw [hb₂]; exact one_ne_zero)
    · -- Case `(1, 0)` via `matArrowRow_add_comm`
      rw [add_comm r₁ r₂]
      exact trans (matArrowRow_add_comm r₁ r₂)
        (h01_case r₂ r₁ hb₂ (by rw [hb₁]; exact one_ne_zero))
    · -- Case `(1, 1)` via Hopf law `b2`
      have hsum0 : (splitBasis n 1 (r₁ + r₂)).2 0 = 0 := by
        rw [hsplit]; simp [Pi.add_apply, hb₁, hb₂, show (1 + 1 : ZMod 2) = 0 by decide]
      rw [matArrowRow_succ_one r₁ (by rw [hb₁]; exact one_ne_zero),
        matArrowRow_succ_one r₂ (by rw [hb₂]; exact one_ne_zero),
        matArrowRow_succ_zero (r₁ + r₂) hsum0, hsplit]
      dsimp only
      set a₁ := (splitBasis n 1 r₁).1
      set a₂ := (splitBasis n 1 r₂).1
      have hmid_c :
          seq (midSwapBlock n n 1 1)
            (par (par (matArrowRow a₁) wire) (par (matArrowRow a₂) wire)) ≋
          seq (par (par (matArrowRow a₁) (matArrowRow a₂)) (par wire wire))
            (midSwapBlock 1 1 1 1) :=
        symm (midSwapBlock_nat (matArrowRow a₁) (matArrowRow a₂) wire wire)
      have hhopf :
          seq (par (gCopy n) (gSpider 1 2 1))
            (seq (par (par (matArrowRow a₁) (matArrowRow a₂)) (par wire wire))
              (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))) ≋
          seq (par (matArrowRow (a₁ + a₂)) (gSpider 1 0 1))
            (par wire (rSpider 0 1 Prob.zero)) := by
        have hhopf1 : seq (gSpider 1 2 1) (seq (par wire wire) (rSpider 2 1 Prob.zero)) ≋
            seq (gSpider 1 0 1) (rSpider 0 1 Prob.zero) :=
          trans (seq_cong (refl _) (trans (seq_cong par_wire_wire (refl _)) (seq_id_left _))) b2
        calc seq (par (gCopy n) (gSpider 1 2 1))
                (seq (par (par (matArrowRow a₁) (matArrowRow a₂)) (par wire wire))
                  (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)))
            ≋ seq (par (gCopy n) (gSpider 1 2 1))
                (par (seq (par (matArrowRow a₁) (matArrowRow a₂)) (rSpider 2 1 Prob.zero))
                  (seq (par wire wire) (rSpider 2 1 Prob.zero))) :=
              seq_cong (refl _) (interchange _ _ _ _)
          _ ≋ par (seq (gCopy n)
                  (seq (par (matArrowRow a₁) (matArrowRow a₂)) (rSpider 2 1 Prob.zero)))
                (seq (gSpider 1 2 1) (seq (par wire wire) (rSpider 2 1 Prob.zero))) :=
              interchange _ _ _ _
          _ ≋ par (seq (matArrowRow (a₁ + a₂)) wire)
                (seq (gSpider 1 0 1) (rSpider 0 1 Prob.zero)) :=
              par_cong (trans (ih _ _) (symm (seq_wire_right _))) hhopf1
          _ ≋ seq (par (matArrowRow (a₁ + a₂)) (gSpider 1 0 1))
                (par wire (rSpider 0 1 Prob.zero)) := symm (interchange _ _ _ _)
      have hzero : seq (par (matArrowRow (a₁ + a₂)) (gSpider 1 0 1))
            (seq (par wire (rSpider 0 1 Prob.zero)) (rSpider 2 1 Prob.zero)) ≋
          castDiag rfl (by omega : 1 + 0 = 1) (par (matArrowRow (a₁ + a₂)) (gSpider 1 0 1)) := by
        have h1 := seq_cong (refl (castDiag rfl (by omega : 1 + 0 = 1)
            (par (matArrowRow (a₁ + a₂)) (gSpider 1 0 1))))
          rSpider_xor_zero_right
        have heq : seq (castDiag rfl (by omega : 1 + 0 = 1)
              (par (matArrowRow (a₁ + a₂)) (gSpider 1 0 1)))
            (seq (castDiag (by omega : 1 + 0 = 1) rfl (par wire (rSpider 0 1 Prob.zero)))
              (rSpider 2 1 Prob.zero)) =
            seq (par (matArrowRow (a₁ + a₂)) (gSpider 1 0 1))
              (seq (par wire (rSpider 0 1 Prob.zero)) (rSpider 2 1 Prob.zero)) := by
          have hbc : seq (castDiag (by omega : 1 + 0 = 1) rfl (par wire (rSpider 0 1 Prob.zero)))
              (rSpider 2 1 Prob.zero) =
            castDiag (by omega : 1 + 0 = 1) rfl
              (seq (par wire (rSpider 0 1 Prob.zero)) (rSpider 2 1 Prob.zero)) :=
            (castDiag_seq (by omega : 1 + 0 = 1) rfl rfl _ _).symm
          rw [hbc, ← castDiag_seq rfl (by omega : 1 + 0 = 1) rfl]
          rfl
        rw [heq] at h1
        exact trans h1 (seq_wire_right _)
      calc seq (gCopy (n + 1))
              (seq (par (seq (par (matArrowRow a₁) wire) (rSpider 2 1 Prob.zero))
                  (seq (par (matArrowRow a₂) wire) (rSpider 2 1 Prob.zero)))
                (rSpider 2 1 Prob.zero))
          ≋ seq (seq (par (gCopy n) (gSpider 1 2 1)) (midSwapBlock n n 1 1))
              (seq (par (par (matArrowRow a₁) wire) (par (matArrowRow a₂) wire))
                (seq (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))
                  (rSpider 2 1 Prob.zero))) :=
            seq_cong (gCopy_succ_eq n)
              (trans (seq_cong (symm (interchange _ _ _ _)) (refl _)) (seq_assoc _ _ _))
        _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
              (seq (seq (midSwapBlock n n 1 1)
                  (par (par (matArrowRow a₁) wire) (par (matArrowRow a₂) wire)))
                (seq (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))
                  (rSpider 2 1 Prob.zero))) :=
            trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _)))
        _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
              (seq (par (par (matArrowRow a₁) (matArrowRow a₂)) (par wire wire))
                (seq (midSwapBlock 1 1 1 1)
                  (seq (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))
                    (rSpider 2 1 Prob.zero)))) :=
            seq_cong (refl _) (trans (seq_cong hmid_c (refl _)) (seq_assoc _ _ _))
        _ ≋ seq (par (gCopy n) (gSpider 1 2 1))
              (seq (par (par (matArrowRow a₁) (matArrowRow a₂)) (par wire wire))
                (seq (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))
                  (rSpider 2 1 Prob.zero))) :=
            seq_cong (refl _) (seq_cong (refl _) rSpider_xor_four_interchange)
        _ ≋ seq (seq (par (gCopy n) (gSpider 1 2 1))
                (seq (par (par (matArrowRow a₁) (matArrowRow a₂)) (par wire wire))
                  (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))))
              (rSpider 2 1 Prob.zero) :=
            trans (seq_cong (refl _) (symm (seq_assoc _ _ _))) (symm (seq_assoc _ _ _))
        _ ≋ seq (seq (par (matArrowRow (a₁ + a₂)) (gSpider 1 0 1))
                (par wire (rSpider 0 1 Prob.zero)))
              (rSpider 2 1 Prob.zero) := seq_cong hhopf (refl _)
        _ ≋ castDiag rfl (by omega : 1 + 0 = 1) (par (matArrowRow (a₁ + a₂)) (gSpider 1 0 1)) :=
            trans (seq_assoc _ _ _) hzero

/-! ### Full matrix arrow laws (`prop:matrules`, `main.tex:366-371`) -/

private theorem gCopy_gDiscard_both (n : ℕ) :
    seq (gCopy n) (castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gDiscard n))) ≋
      gDiscard n := by
  have hsplit : par (gDiscard n) (gDiscard n) ≋
      seq (par (idDiag n) (gDiscard n)) (par (gDiscard n) empty) :=
    trans (par_cong (symm (seq_id_left _)) (symm (seq_id_right _))) (symm (interchange _ _ _ _))
  have hsc := castDiag_cong rfl (by omega : 0 + 0 = 0) hsplit
  rw [castDiag_seq rfl (by omega : n + 0 = n) (by omega : 0 + 0 = 0)] at hsc
  calc seq (gCopy n) (castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gDiscard n)))
      ≋ seq (gCopy n)
          (seq (castDiag rfl (by omega : n + 0 = n) (par (idDiag n) (gDiscard n)))
            (castDiag (by omega : n + 0 = n) (by omega : 0 + 0 = 0)
              (par (gDiscard n) empty))) := seq_cong (refl _) hsc
    _ ≋ seq (seq (gCopy n) (castDiag rfl (by omega : n + 0 = n) (par (idDiag n) (gDiscard n))))
          (castDiag (by omega : n + 0 = n) (by omega : 0 + 0 = 0)
            (par (gDiscard n) empty)) := symm (seq_assoc _ _ _)
    _ ≋ seq (idDiag n) (gDiscard n) := seq_cong (gCopy_gDiscard_right n) (par_empty_right _)
    _ ≋ gDiscard n := seq_id_left _

theorem matArrow_gDiscard {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    seq (matArrow A) (gDiscard m) ≋ gDiscard n := by
  induction m with
  | zero => exact seq_id_right _
  | succ m ih =>
    rw [matArrow_succ]
    have h1 : seq (par (matArrow (Matrix.of fun (i : Fin m) j ↦ A (Fin.castAdd 1 i) j))
            (matArrowRow fun j ↦ A (Fin.natAdd m 0) j))
          (par (gDiscard m) (gSpider 1 0 1)) ≋
        par (gDiscard n) (gDiscard n) :=
      trans (interchange _ _ _ _) (par_cong (ih _) (matArrowRow_gDiscard _))
    have hc := castDiag_cong rfl (by omega : 0 + 0 = 0) h1
    rw [castDiag_seq rfl rfl (by omega : 0 + 0 = 0)] at hc
    exact trans (seq_assoc _ _ _) (trans (seq_cong (refl _) hc) (gCopy_gDiscard_both n))

/-- Proposition 6 (part): matrix arrow commutes with `gCopy` (`main.tex:366-371`). -/
theorem matArrow_gCopy {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    seq (matArrow A) (gCopy m) ≋ seq (gCopy n) (par (matArrow A) (matArrow A)) := by
  induction m with
  | zero => exact trans (seq_id_right _) (symm (gCopy_gDiscard_both n))
  | succ m ih =>
    rw [matArrow_succ]
    set A' : Matrix (Fin m) (Fin n) (ZMod 2) :=
      Matrix.of fun (i : Fin m) j ↦ A (Fin.castAdd 1 i) j
    set r : QubitBasis n := fun j ↦ A (Fin.natAdd m 0) j
    have hstep :
        seq (par (matArrow A') (matArrowRow r)) (par (gCopy m) (gSpider 1 2 1)) ≋
        seq (par (gCopy n) (gCopy n))
          (par (par (matArrow A') (matArrow A')) (par (matArrowRow r) (matArrowRow r))) :=
      trans (interchange _ _ _ _)
        (trans (par_cong (ih A') (matArrowRow_gCopy r)) (symm (interchange _ _ _ _)))
    calc seq (seq (gCopy n) (par (matArrow A') (matArrowRow r))) (gCopy (m + 1))
        ≋ seq (seq (gCopy n) (par (matArrow A') (matArrowRow r)))
            (seq (par (gCopy m) (gSpider 1 2 1)) (midSwapBlock m m 1 1)) :=
          seq_cong (refl _) (gCopy_succ_eq m)
      _ ≋ seq (gCopy n)
            (seq (seq (par (matArrow A') (matArrowRow r)) (par (gCopy m) (gSpider 1 2 1)))
              (midSwapBlock m m 1 1)) :=
          trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _)))
      _ ≋ seq (gCopy n)
            (seq (seq (par (gCopy n) (gCopy n))
                (par (par (matArrow A') (matArrow A')) (par (matArrowRow r) (matArrowRow r))))
              (midSwapBlock m m 1 1)) := seq_cong (refl _) (seq_cong hstep (refl _))
      _ ≋ seq (gCopy n)
            (seq (par (gCopy n) (gCopy n))
              (seq (par (par (matArrow A') (matArrow A')) (par (matArrowRow r) (matArrowRow r)))
                (midSwapBlock m m 1 1))) := seq_cong (refl _) (seq_assoc _ _ _)
      _ ≋ seq (gCopy n)
            (seq (par (gCopy n) (gCopy n))
              (seq (midSwapBlock n n n n)
                (par (par (matArrow A') (matArrowRow r)) (par (matArrow A') (matArrowRow r))))) :=
          seq_cong (refl _) (seq_cong (refl _) (midSwapBlock_nat _ _ _ _))
      _ ≋ seq (seq (gCopy n) (seq (par (gCopy n) (gCopy n)) (midSwapBlock n n n n)))
            (par (par (matArrow A') (matArrowRow r)) (par (matArrow A') (matArrowRow r))) :=
          trans (seq_cong (refl _) (symm (seq_assoc _ _ _))) (symm (seq_assoc _ _ _))
      _ ≋ seq (seq (gCopy n) (par (gCopy n) (gCopy n)))
            (par (par (matArrow A') (matArrowRow r)) (par (matArrow A') (matArrowRow r))) :=
          seq_cong (gCopy_four_midSwap n) (refl _)
      _ ≋ seq (gCopy n)
            (par (seq (gCopy n) (par (matArrow A') (matArrowRow r)))
              (seq (gCopy n) (par (matArrow A') (matArrowRow r)))) :=
          trans (seq_assoc _ _ _) (seq_cong (refl _) (interchange _ _ _ _))

/-- Proposition 6 (part): composing a matrix arrow with a single-row arrow (`main.tex:366-371`). -/
theorem matArrowRow_mul {k n : ℕ} (B : Matrix (Fin k) (Fin n) (ZMod 2)) (r : QubitBasis k) :
    seq (matArrow B) (matArrowRow r) ≋ matArrowRow (Bᵀ.mulVec r) := by
  induction k with
  | zero =>
    have h0 : Bᵀ.mulVec r = 0 := by funext j; simp [Matrix.mulVec, dotProduct]
    rw [h0]; exact symm (matArrowRow_zero_vec n)
  | succ k ih =>
    rw [matArrow_succ]
    set B' : Matrix (Fin k) (Fin n) (ZMod 2) :=
      Matrix.of fun (i : Fin k) j ↦ B (Fin.castAdd 1 i) j
    set b : QubitBasis n := fun j ↦ B (Fin.natAdd k 0) j
    have hmul : Bᵀ.mulVec r =
        B'ᵀ.mulVec (splitBasis k 1 r).1 + ((splitBasis k 1 r).2 0) • b := by
      funext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Fin.sum_univ_castSucc, B', b, Matrix.of_apply]
      congr 1
      · apply Finset.sum_congr rfl; intro i _
        have h1 : Fin.castAdd 1 i = i.castSucc := Fin.ext rfl
        rw [splitBasis_apply_fst, h1]
      · rw [splitBasis_apply_snd]
        have h2 : Fin.natAdd k (0 : Fin 1) = Fin.last k := Fin.ext (by simp)
        rw [h2, mul_comm]
    by_cases hr : (splitBasis k 1 r).2 0 = 0
    · rw [matArrowRow_succ_zero r hr]
      rw [hr, zero_smul, add_zero] at hmul; rw [hmul]
      have h1 : seq (par (matArrow B') (matArrowRow b))
            (par (matArrowRow (splitBasis k 1 r).1) (gSpider 1 0 1)) ≋
          par (matArrowRow (B'ᵀ.mulVec (splitBasis k 1 r).1)) (gDiscard n) :=
        trans (interchange _ _ _ _) (par_cong (ih B' _) (matArrowRow_gDiscard b))
      have h2 : par (matArrowRow (B'ᵀ.mulVec (splitBasis k 1 r).1)) (gDiscard n) ≋
          seq (par (idDiag n) (gDiscard n))
            (par (matArrowRow (B'ᵀ.mulVec (splitBasis k 1 r).1)) empty) :=
        trans (par_cong (symm (seq_id_left _)) (symm (seq_id_right _))) (symm (interchange _ _ _ _))
      have hc := castDiag_cong rfl (by omega : 1 + 0 = 1) (trans h1 h2)
      rw [castDiag_seq rfl rfl (by omega : 1 + 0 = 1),
        castDiag_seq rfl (by omega : n + 0 = n) (by omega : 1 + 0 = 1)] at hc
      calc seq (seq (gCopy n) (par (matArrow B') (matArrowRow b)))
              (castDiag rfl (by omega : 1 + 0 = 1)
                (par (matArrowRow (splitBasis k 1 r).1) (gSpider 1 0 1)))
          ≋ seq (gCopy n)
              (seq (castDiag rfl (by omega : n + 0 = n) (par (idDiag n) (gDiscard n)))
                (castDiag (by omega : n + 0 = n) (by omega : 1 + 0 = 1)
                  (par (matArrowRow (B'ᵀ.mulVec (splitBasis k 1 r).1)) empty))) :=
            trans (seq_assoc _ _ _) (seq_cong (refl _) hc)
        _ ≋ seq (seq (gCopy n) (castDiag rfl (by omega : n + 0 = n) (par (idDiag n) (gDiscard n))))
              (castDiag (by omega : n + 0 = n) (by omega : 1 + 0 = 1)
                (par (matArrowRow (B'ᵀ.mulVec (splitBasis k 1 r).1)) empty)) :=
            symm (seq_assoc _ _ _)
        _ ≋ seq (idDiag n) (matArrowRow (B'ᵀ.mulVec (splitBasis k 1 r).1)) :=
            seq_cong (gCopy_gDiscard_right n) (par_empty_right _)
        _ ≋ matArrowRow (B'ᵀ.mulVec (splitBasis k 1 r).1) := seq_id_left _
    · rw [matArrowRow_succ_one r hr]
      have hr1 : (splitBasis k 1 r).2 0 = 1 := (zmod2_eq_zero_or_one _).resolve_left hr
      rw [hr1, one_smul] at hmul; rw [hmul]
      have h1 : seq (par (matArrow B') (matArrowRow b))
            (par (matArrowRow (splitBasis k 1 r).1) wire) ≋
          par (matArrowRow (B'ᵀ.mulVec (splitBasis k 1 r).1)) (matArrowRow b) :=
        trans (interchange _ _ _ _) (par_cong (ih B' _) (seq_wire_right _))
      calc seq (seq (gCopy n) (par (matArrow B') (matArrowRow b)))
              (seq (par (matArrowRow (splitBasis k 1 r).1) wire) (rSpider 2 1 Prob.zero))
          ≋ seq (gCopy n)
              (seq (seq (par (matArrow B') (matArrowRow b))
                  (par (matArrowRow (splitBasis k 1 r).1) wire))
                (rSpider 2 1 Prob.zero)) :=
            trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _)))
        _ ≋ seq (gCopy n)
              (seq (par (matArrowRow (B'ᵀ.mulVec (splitBasis k 1 r).1)) (matArrowRow b))
                (rSpider 2 1 Prob.zero)) := seq_cong (refl _) (seq_cong h1 (refl _))
        _ ≋ matArrowRow (B'ᵀ.mulVec (splitBasis k 1 r).1 + b) := matArrowRow_add _ _

/-- Proposition 6 (composition): `matArrow B ; matArrow A ≋ matArrow (A * B)`
(`main.tex:366-371`). -/
theorem matArrow_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) (ZMod 2))
    (B : Matrix (Fin k) (Fin n) (ZMod 2)) :
    seq (matArrow B) (matArrow A) ≋ matArrow (A * B) := by
  induction m with
  | zero => exact matArrow_gDiscard B
  | succ m ih =>
    set A' : Matrix (Fin m) (Fin k) (ZMod 2) :=
      Matrix.of fun (i : Fin m) j ↦ A (Fin.castAdd 1 i) j
    set a : QubitBasis k := fun j ↦ A (Fin.natAdd m 0) j
    have hAB' : A' * B = Matrix.of fun (i : Fin m) j ↦ (A * B) (Fin.castAdd 1 i) j := by
      ext i j; simp [A', Matrix.mul_apply]
    have hBa : Bᵀ.mulVec a = fun j ↦ (A * B) (Fin.natAdd m 0) j := by
      funext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, a, Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro l _; exact mul_comm _ _
    rw [matArrow_succ A, matArrow_succ (A * B), ← hAB', ← hBa]
    calc seq (matArrow B) (seq (gCopy k) (par (matArrow A') (matArrowRow a)))
        ≋ seq (seq (matArrow B) (gCopy k)) (par (matArrow A') (matArrowRow a)) :=
          symm (seq_assoc _ _ _)
      _ ≋ seq (seq (gCopy n) (par (matArrow B) (matArrow B)))
            (par (matArrow A') (matArrowRow a)) := seq_cong (matArrow_gCopy B) (refl _)
      _ ≋ seq (gCopy n)
            (seq (par (matArrow B) (matArrow B)) (par (matArrow A') (matArrowRow a))) :=
          seq_assoc _ _ _
      _ ≋ seq (gCopy n)
            (par (seq (matArrow B) (matArrow A')) (seq (matArrow B) (matArrowRow a))) :=
          seq_cong (refl _) (interchange _ _ _ _)
      _ ≋ seq (gCopy n) (par (matArrow (A' * B)) (matArrowRow (Bᵀ.mulVec a))) :=
          seq_cong (refl _) (par_cong (ih A') (matArrowRow_mul B a))

private theorem rZeroState_gDiscard (n : ℕ) : seq (rZeroState n) (gDiscard n) ≋ empty := by
  induction n with
  | zero => exact seq_id_left empty
  | succ n ih =>
    have hb0 := b3_erase 0; rw [Prob.ofBit_zero] at hb0
    have hi : seq (par (rZeroState n) (rSpider 0 1 Prob.zero)) (par (gDiscard n) (gSpider 1 0 1)) ≋
        par empty empty := trans (interchange _ _ _ _) (par_cong ih hb0)
    have hc := castDiag_cong (by omega : 0 + 0 = 0) (by omega : 0 + 0 = 0) hi
    rw [castDiag_seq (by omega : 0 + 0 = 0) rfl (by omega : 0 + 0 = 0)] at hc
    exact trans hc (par_empty_left empty)

private theorem rZeroState_gCopy (k : ℕ) :
    seq (rZeroState k) (gCopy k) ≋
      castDiag (by omega : 0 + 0 = 0) rfl (par (rZeroState k) (rZeroState k)) := by
  induction k with
  | zero => exact trans (seq_id_left empty) (symm (par_empty_left empty))
  | succ k ih =>
    have hb0 := b3_copy 0; rw [Prob.ofBit_zero] at hb0
    have h1 : seq (par (rZeroState k) (rSpider 0 1 Prob.zero)) (par (gCopy k) (gSpider 1 2 1)) ≋
        par (castDiag (by omega : 0 + 0 = 0) rfl (par (rZeroState k) (rZeroState k)))
          (castDiag (by omega : 0 + 0 = 0) rfl
            (par (rSpider 0 1 Prob.zero) (rSpider 0 1 Prob.zero))) :=
      trans (interchange _ _ _ _) (par_cong ih hb0)
    have hpar_c :
        par (castDiag (by omega : 0 + 0 = 0) rfl (par (rZeroState k) (rZeroState k)))
          (castDiag (by omega : 0 + 0 = 0) rfl
            (par (rSpider 0 1 Prob.zero) (rSpider 0 1 Prob.zero))) =
        castDiag (by omega : (0 + 0) + (0 + 0) = 0 + 0) rfl
          (par (par (rZeroState k) (rZeroState k))
            (par (rSpider 0 1 Prob.zero) (rSpider 0 1 Prob.zero))) :=
      (castDiag_par (by omega : 0 + 0 = 0) rfl (by omega : 0 + 0 = 0) rfl _ _).symm
    rw [hpar_c] at h1
    have h1c := castDiag_cong (by omega : 0 + 0 = 0) rfl h1
    rw [castDiag_seq (by omega : 0 + 0 = 0) rfl rfl, castDiag_comp] at h1c
    have hnat := midSwapBlock_nat (rZeroState k) (rZeroState k)
      (rSpider 0 1 Prob.zero) (rSpider 0 1 Prob.zero)
    have hms0 := midSwapBlock_zero_b 0 0 0
    have hnat_c :
        seq (castDiag (by omega : (0 + 0) + (0 + 0) = 0) rfl
            (par (par (rZeroState k) (rZeroState k))
              (par (rSpider 0 1 Prob.zero) (rSpider 0 1 Prob.zero))))
          (midSwapBlock k k 1 1) ≋
        castDiag (by omega : (0 + 0) + (0 + 0) = 0) rfl
          (par (par (rZeroState k) (rSpider 0 1 Prob.zero))
            (par (rZeroState k) (rSpider 0 1 Prob.zero))) := by
      have hdrop : seq (midSwapBlock 0 0 0 0)
            (par (par (rZeroState k) (rSpider 0 1 Prob.zero))
              (par (rZeroState k) (rSpider 0 1 Prob.zero))) ≋
          par (par (rZeroState k) (rSpider 0 1 Prob.zero))
            (par (rZeroState k) (rSpider 0 1 Prob.zero)) :=
        trans (seq_cong hms0 (refl _)) (seq_id_left _)
      have hc := castDiag_cong (by omega : (0 + 0) + (0 + 0) = 0) rfl (trans hnat hdrop)
      rw [castDiag_seq (by omega : (0 + 0) + (0 + 0) = 0) rfl rfl] at hc
      exact hc
    have hrpar :
        castDiag (by omega : (0 + 0) + (0 + 0) = 0) rfl
          (par (par (rZeroState k) (rSpider 0 1 Prob.zero))
            (par (rZeroState k) (rSpider 0 1 Prob.zero))) =
        castDiag (by omega : 0 + 0 = 0) rfl (par (rZeroState (k + 1)) (rZeroState (k + 1))) := by
      have h := castDiag_par (by omega : 0 + 0 = 0) rfl (by omega : 0 + 0 = 0) rfl
        (par (rZeroState k) (rSpider 0 1 Prob.zero))
        (par (rZeroState k) (rSpider 0 1 Prob.zero))
      change castDiag (by omega : (0 + 0) + (0 + 0) = 0) rfl
          (par (par (rZeroState k) (rSpider 0 1 Prob.zero))
            (par (rZeroState k) (rSpider 0 1 Prob.zero))) =
        castDiag (by omega : 0 + 0 = 0) rfl
          (par (castDiag (by omega : 0 + 0 = 0) rfl (par (rZeroState k) (rSpider 0 1 Prob.zero)))
            (castDiag (by omega : 0 + 0 = 0) rfl (par (rZeroState k) (rSpider 0 1 Prob.zero))))
      rw [← h, castDiag_comp]
    rw [hrpar] at hnat_c
    calc seq (rZeroState (k + 1)) (gCopy (k + 1))
        ≋ seq (rZeroState (k + 1)) (seq (par (gCopy k) (gSpider 1 2 1)) (midSwapBlock k k 1 1)) :=
          seq_cong (refl _) (gCopy_succ_eq k)
      _ ≋ seq (seq (rZeroState (k + 1)) (par (gCopy k) (gSpider 1 2 1)))
            (midSwapBlock k k 1 1) := symm (seq_assoc _ _ _)
      _ ≋ seq (castDiag (by omega : (0 + 0) + (0 + 0) = 0) rfl
              (par (par (rZeroState k) (rZeroState k))
                (par (rSpider 0 1 Prob.zero) (rSpider 0 1 Prob.zero))))
            (midSwapBlock k k 1 1) := seq_cong h1c (refl _)
      _ ≋ castDiag (by omega : 0 + 0 = 0) rfl (par (rZeroState (k + 1)) (rZeroState (k + 1))) :=
          hnat_c

/-- Proposition 6: `rZeroState n ; matArrow A ≋ rZeroState m` (`main.tex:366-371`). -/
theorem matArrow_rZeroState {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    seq (rZeroState n) (matArrow A) ≋ rZeroState m := by
  induction m with
  | zero => exact rZeroState_gDiscard n
  | succ m ih =>
    rw [matArrow_succ]
    set A' : Matrix (Fin m) (Fin n) (ZMod 2) :=
      Matrix.of fun (i : Fin m) j ↦ A (Fin.castAdd 1 i) j
    set a : QubitBasis n := fun j ↦ A (Fin.natAdd m 0) j
    have hi := castDiag_cong (by omega : 0 + 0 = 0) rfl
      (trans (interchange (rZeroState n) (rZeroState n) (matArrow A') (matArrowRow a))
        (par_cong (ih A') (matArrowRow_rZeroState a)))
    rw [castDiag_seq (by omega : 0 + 0 = 0) rfl rfl] at hi
    exact trans (symm (seq_assoc _ _ _)) (trans (seq_cong (rZeroState_gCopy n) (refl _)) hi)

/-- Proposition 6: `rShift x ; matArrow A ≋ matArrow A ; rShift (A.mulVec x)`
(`main.tex:366-371`). -/
theorem matArrow_rShift {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (x : QubitBasis n) :
    seq (rShift x) (matArrow A) ≋ seq (matArrow A) (rShift (A.mulVec x)) := by
  induction m with
  | zero => exact trans (rShift_gDiscard x) (symm (seq_id_right _))
  | succ m ih =>
    rw [matArrow_succ]
    set A' : Matrix (Fin m) (Fin n) (ZMod 2) :=
      Matrix.of fun (i : Fin m) j ↦ A (Fin.castAdd 1 i) j
    set a : QubitBasis n := fun j ↦ A (Fin.natAdd m 0) j
    have hsp1 : (splitBasis m 1 (A.mulVec x)).1 = A'.mulVec x := by
      funext i; simp [A', splitBasis_apply_fst, Matrix.mulVec, dotProduct]
    have hsp2 : (splitBasis m 1 (A.mulVec x)).2 0 = bitDot a x := by
      rw [splitBasis_apply_snd, bitDot_eq_sum]; rfl
    change seq (rShift x) (seq (gCopy n) (par (matArrow A') (matArrowRow a))) ≋
      seq (seq (gCopy n) (par (matArrow A') (matArrowRow a)))
        (par (rShift (splitBasis m 1 (A.mulVec x)).1)
          (rSpider 1 1 (Prob.ofBit ((splitBasis m 1 (A.mulVec x)).2 0))))
    rw [hsp1, hsp2]
    calc seq (rShift x) (seq (gCopy n) (par (matArrow A') (matArrowRow a)))
        ≋ seq (seq (rShift x) (gCopy n)) (par (matArrow A') (matArrowRow a)) :=
          symm (seq_assoc _ _ _)
      _ ≋ seq (seq (gCopy n) (par (rShift x) (rShift x))) (par (matArrow A') (matArrowRow a)) :=
          seq_cong (rShift_gCopy x) (refl _)
      _ ≋ seq (gCopy n)
            (seq (par (rShift x) (rShift x)) (par (matArrow A') (matArrowRow a))) :=
          seq_assoc _ _ _
      _ ≋ seq (gCopy n)
            (par (seq (rShift x) (matArrow A')) (seq (rShift x) (matArrowRow a))) :=
          seq_cong (refl _) (interchange _ _ _ _)
      _ ≋ seq (gCopy n)
            (par (seq (matArrow A') (rShift (A'.mulVec x)))
              (seq (matArrowRow a) (rSpider 1 1 (Prob.ofBit (bitDot a x))))) :=
          seq_cong (refl _) (par_cong (ih A') (matArrowRow_rShift a x))
      _ ≋ seq (gCopy n)
            (seq (par (matArrow A') (matArrowRow a))
              (par (rShift (A'.mulVec x)) (rSpider 1 1 (Prob.ofBit (bitDot a x))))) :=
          seq_cong (refl _) (symm (interchange _ _ _ _))
      _ ≋ seq (seq (gCopy n) (par (matArrow A') (matArrowRow a)))
            (par (rShift (A'.mulVec x)) (rSpider 1 1 (Prob.ofBit (bitDot a x)))) :=
          symm (seq_assoc _ _ _)

end DiagramEq
end DecZX
end Papers.arxiv_2508_04296
