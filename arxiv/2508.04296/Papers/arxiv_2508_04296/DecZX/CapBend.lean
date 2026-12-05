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

public import Papers.arxiv_2508_04296.DecZX.Affine
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# `capN` Bending Laws and Uniform-Absorption Identities

This module establishes the compact-closed `capN` bending laws and uniform-state absorption lemmas
used to derive the block-affine normal form (Proposition 12, `prop:banf`, `main.tex:428-430`) in
`DecZX/BlockAffine.lean`:
- `capN_one_eq`, `capN_add`, `capN_symm`: block decomposition and symmetry of `capN`.
- `capN_rShift`, `capN_perm`, `capN_cnot`, `capN_matArrow_of_isUnit`: sliding bit-flip shifts,
  permutations, and invertible `GL_n(𝔽₂)` matrix arrows across `capN n`.
- `capN_rZeroState_eq_rZeroEffect`, `gUniform_gCopy_eq_cupN`, `unnameDiag_gUniform_gCopy`,
  `gUniform_gDiscard`, and `rXor_gUniform_absorb`.
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix NNReal

namespace DecZX

open scoped Papers.arxiv_2508_04296.DecZX

namespace DiagramEq

private theorem swapBlockPerm_val' (a b : ℕ) (i : Fin (a + b)) :
    (swapBlockPerm a b i).val = if i.val < a then i.val + b else i.val - a :=
  DecZX.swapBlockPerm_val a b i

/-! ### Block decomposition and symmetry of `capN` -/

theorem capN_one_eq : capN 1 ≋ cap := by
  have h0 := capN_succ_eq 0
  have hm : midSwapBlock 0 1 0 1 ≋
      castDiag rfl (by omega : (0 + 1) + (0 + 1) = (0 + 0) + (1 + 1))
        (idDiag ((0 + 1) + (0 + 1))) :=
    midSwapBlock_zero_c 0 1 1
  have h1 : seq (midSwapBlock 0 1 0 1) (castDiag rfl (by omega : 0 + 0 = 0) (par empty cap)) ≋
      cap := by
    have hs := seq_cong hm (refl (castDiag rfl (by omega : 0 + 0 = 0) (par empty cap)))
    rw [seq_castDiag_mid (by omega : (0 + 1) + (0 + 1) = (0 + 0) + (1 + 1)), castDiag_comp] at hs
    exact trans hs (trans (seq_id_left _) (par_empty_left cap))
  exact trans h0 h1

theorem capN_add (a b : ℕ) :
    capN (a + b) ≋
      seq (midSwapBlock a b a b) (castDiag rfl (by omega : 0 + 0 = 0) (par (capN a) (capN b))) := by
  induction b with
  | zero =>
    have hms := midSwapBlock_zero_b a a 0
    have h := seq_cong hms (refl (castDiag rfl (by omega : 0 + 0 = 0) (par (capN a) empty)))
    rw [seq_castDiag_mid (by omega : (a + 0) + (a + 0) = (a + a) + (0 + 0)), castDiag_comp] at h
    exact trans (symm (trans (seq_id_left _) (par_empty_right (capN a)))) (symm h)
  | succ b ih =>
    have hL : capN ((a + b) + 1) ≋
        seq (seq (midSwapBlock (a + b) 1 (a + b) 1) (par (midSwapBlock a b a b) (idDiag 2)))
          (castDiag rfl (by omega : (0 + 0) + 0 = 0) (par (par (capN a) (capN b)) cap)) := by
      have hp : par (capN (a + b)) cap ≋
          seq (par (midSwapBlock a b a b) (idDiag 2))
            (par (castDiag rfl (by omega : 0 + 0 = 0) (par (capN a) (capN b))) cap) :=
        trans (par_cong ih (symm (seq_id_left cap))) (symm (interchange _ _ _ _))
      have hpc := castDiag_cong rfl (by omega : 0 + 0 = 0) hp
      rw [castDiag_seq rfl rfl (by omega : 0 + 0 = 0)] at hpc
      exact trans (capN_succ_eq (a + b)) (trans (seq_cong (refl _) hpc) (symm (seq_assoc _ _ _)))
    have hR : seq (midSwapBlock a (b + 1) a (b + 1))
          (castDiag rfl (by omega : 0 + 0 = 0) (par (capN a) (capN (b + 1)))) ≋
        seq (seq (midSwapBlock a (b + 1) a (b + 1)) (par (idDiag (a + a)) (midSwapBlock b 1 b 1)))
          (castDiag rfl (by omega : 0 + (0 + 0) = 0) (par (capN a) (par (capN b) cap))) := by
      have hp : par (capN a) (capN (b + 1)) ≋
          seq (par (idDiag (a + a)) (midSwapBlock b 1 b 1))
            (par (capN a) (castDiag rfl (by omega : 0 + 0 = 0) (par (capN b) cap))) :=
        trans (par_cong (symm (seq_id_left (capN a))) (capN_succ_eq b))
          (symm (interchange _ _ _ _))
      have hpc := castDiag_cong rfl (by omega : 0 + 0 = 0) hp
      rw [castDiag_seq rfl rfl (by omega : 0 + 0 = 0)] at hpc
      exact trans (seq_cong (refl _) hpc) (symm (seq_assoc _ _ _))
    have hperm :
        seq (midSwapBlock (a + b) 1 (a + b) 1) (par (midSwapBlock a b a b) (idDiag 2)) ≋
        castDiag rfl (Nat.add_assoc (a + a) (b + b) 2).symm
          (seq (midSwapBlock a (b + 1) a (b + 1))
            (par (idDiag (a + a)) (midSwapBlock b 1 b 1))) := by
      let h1 : ((a + b) + 1) + ((a + b) + 1) = ((a + b) + (a + b)) + (1 + 1) := by omega
      let h2 : ((a + b) + (a + b)) + (1 + 1) = ((a + a) + (b + b)) + 2 := by omega
      let hr1 : (a + (b + 1)) + (a + (b + 1)) = (a + a) + ((b + 1) + (b + 1)) := by omega
      let hr2 : (a + a) + ((b + 1) + (b + 1)) = (a + a) + ((b + b) + (1 + 1)) := by omega
      let σ₁ : Equiv.Perm (Fin (((a + b) + 1) + ((a + b) + 1))) := midSwapPerm (a + b) 1 (a + b) 1
      let σ₂ : Equiv.Perm (Fin (((a + b) + (a + b)) + (1 + 1))) :=
        sumPerm (midSwapPerm a b a b) (1 : Equiv.Perm (Fin 2))
      let τ₁ : Equiv.Perm (Fin ((a + (b + 1)) + (a + (b + 1)))) :=
        midSwapPerm a (b + 1) a (b + 1)
      let τ₂ : Equiv.Perm (Fin ((a + a) + ((b + 1) + (b + 1)))) :=
        sumPerm (1 : Equiv.Perm (Fin (a + a))) (midSwapPerm b 1 b 1)
      have hL2 : par (midSwapBlock a b a b) (idDiag 2) ≋ castDiag rfl h2 (permDiag σ₂) :=
        trans (par_cong (midSwapBlock_eq_permDiag a b a b) (symm (perm_id 2)))
          (permDiag_par_cast (by omega : (a + b) + (a + b) = (a + a) + (b + b)) (rfl : 2 = 2) _ _)
      have hR2 : par (idDiag (a + a)) (midSwapBlock b 1 b 1) ≋ castDiag rfl hr2 (permDiag τ₂) :=
        trans (par_cong (symm (perm_id (a + a))) (midSwapBlock_eq_permDiag b 1 b 1))
          (permDiag_par_cast (rfl : a + a = a + a)
            (by omega : (b + 1) + (b + 1) = (b + b) + (1 + 1)) _ _)
      have hLHS := trans (seq_cong (midSwapBlock_eq_permDiag (a + b) 1 (a + b) 1) hL2)
        (permDiag_seq_cast h1 h2 σ₁ σ₂)
      have hRHS_raw := trans (seq_cong (midSwapBlock_eq_permDiag a (b + 1) a (b + 1)) hR2)
        (permDiag_seq_cast hr1 hr2 τ₁ τ₂)
      have hRHS := castDiag_cong rfl (Nat.add_assoc (a + a) (b + b) 2).symm hRHS_raw
      rw [castDiag_comp] at hRHS
      have heq :
          ((finCongr h1).trans (σ₂.trans (finCongr h1).symm)) * σ₁ =
          ((finCongr hr1).trans (τ₂.trans (finCongr hr1).symm)) * τ₁ := by
        ext i
        have hi : i.val < 2 * a + 2 * b + 2 := by have := i.isLt; omega
        simp only [σ₁, σ₂, τ₁, τ₂, Equiv.trans_apply, Equiv.Perm.mul_apply, finCongr_symm,
          finCongr_apply, Fin.val_cast, midSwapPerm_apply, sumPerm_val, Equiv.Perm.one_apply]
        grind (splits := 20)
      rw [heq] at hLHS
      exact trans hLHS (symm hRHS)
    have hpa := castDiag_cong rfl (by omega : 0 + (0 + 0) = 0)
      (par_assoc (capN a) (capN b) cap)
    rw [castDiag_comp] at hpa
    calc capN (a + (b + 1))
        ≋ seq (castDiag rfl (Nat.add_assoc (a + a) (b + b) 2).symm
              (seq (midSwapBlock a (b + 1) a (b + 1))
                (par (idDiag (a + a)) (midSwapBlock b 1 b 1))))
            (castDiag rfl (by omega : (0 + 0) + 0 = 0) (par (par (capN a) (capN b)) cap)) :=
          trans hL (seq_cong hperm (refl _))
      _ = seq (seq (midSwapBlock a (b + 1) a (b + 1)) (par (idDiag (a + a)) (midSwapBlock b 1 b 1)))
            (castDiag (Nat.add_assoc (a + a) (b + b) 2) (by omega : (0 + 0) + 0 = 0)
              (par (par (capN a) (capN b)) cap)) := by
          rw [seq_castDiag_mid (Nat.add_assoc (a + a) (b + b) 2).symm, castDiag_comp]
      _ ≋ seq (seq (midSwapBlock a (b + 1) a (b + 1)) (par (idDiag (a + a)) (midSwapBlock b 1 b 1)))
            (castDiag rfl (by omega : 0 + (0 + 0) = 0) (par (capN a) (par (capN b) cap))) :=
          seq_cong (refl _) hpa
      _ ≋ seq (midSwapBlock a (b + 1) a (b + 1))
            (castDiag rfl (by omega : 0 + 0 = 0) (par (capN a) (capN (b + 1)))) := symm hR

theorem capN_symm (n : ℕ) : seq (swapBlock n n) (capN n) ≋ capN n := by
  induction n with
  | zero => exact trans (seq_cong (swapBlock_zero_left 0) (refl _)) (seq_id_left _)
  | succ n ih =>
    have hperm :
        seq (swapBlock (n + 1) (n + 1)) (midSwapBlock n 1 n 1) ≋
        seq (midSwapBlock n 1 n 1) (par (swapBlock n n) swap) := by
      let h1 : (n + 1) + (n + 1) = (n + n) + (1 + 1) := by omega
      let σ₁ : Equiv.Perm (Fin ((n + 1) + (n + 1))) := swapBlockPerm (n + 1) (n + 1)
      let σ₂ : Equiv.Perm (Fin ((n + 1) + (n + 1))) := midSwapPerm n 1 n 1
      let τ₂ : Equiv.Perm (Fin ((n + n) + (1 + 1))) :=
        sumPerm (swapBlockPerm n n) (Equiv.swap (0 : Fin 2) 1)
      have hL := trans (seq_cong (refl (swapBlock (n + 1) (n + 1)))
          (midSwapBlock_eq_permDiag n 1 n 1))
        (permDiag_seq_cast rfl h1 σ₁ σ₂)
      have hsw2 : par (swapBlock n n) swap ≋ permDiag τ₂ :=
        trans (par_cong (refl _) (symm perm_swap)) (perm_par _ _)
      have hR := trans (seq_cong (midSwapBlock_eq_permDiag n 1 n 1) hsw2)
        (permDiag_seq_cast h1 rfl σ₂ τ₂)
      have heq :
          ((finCongr (rfl : (n + 1) + (n + 1) = (n + 1) + (n + 1))).trans
            (σ₂.trans (finCongr rfl).symm)) * σ₁ =
          ((finCongr h1).trans (τ₂.trans (finCongr h1).symm)) * σ₂ := by
        ext i
        have hi : i.val < 2 * n + 2 := by have := i.isLt; omega
        have hsw : ∀ x : Fin 2, (Equiv.swap (0 : Fin 2) 1 x).val = 1 - x.val := by decide
        simp only [σ₁, σ₂, τ₂, Equiv.Perm.mul_apply, Equiv.trans_apply, finCongr_symm,
          finCongr_apply, Fin.val_cast, midSwapPerm_apply, swapBlockPerm_val', sumPerm_val, hsw]
        grind (splits := 20)
      rw [heq] at hL
      exact trans hL (symm hR)
    calc seq (swapBlock (n + 1) (n + 1)) (capN (n + 1))
        ≋ seq (seq (swapBlock (n + 1) (n + 1)) (midSwapBlock n 1 n 1))
            (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap)) :=
          trans (seq_cong (refl _) (capN_succ_eq n)) (symm (seq_assoc _ _ _))
      _ ≋ seq (midSwapBlock n 1 n 1)
            (seq (par (swapBlock n n) swap)
              (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap))) :=
          trans (seq_cong hperm (refl _)) (seq_assoc _ _ _)
      _ ≋ seq (midSwapBlock n 1 n 1)
            (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap)) := by
          have hcs : seq (par (swapBlock n n) swap)
                (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap)) =
              castDiag rfl (by omega : 0 + 0 = 0)
                (seq (par (swapBlock n n) swap) (par (capN n) cap)) :=
            (castDiag_seq rfl rfl (by omega : 0 + 0 = 0) _ _).symm
          rw [hcs]
          exact seq_cong (refl _) (castDiag_cong rfl _
            (trans (interchange _ _ _ _) (par_cong ih cap_symm)))
      _ ≋ capN (n + 1) := symm (capN_succ_eq n)

/-! ### Sliding shifts, permutations, CNOT, and `GL_n(𝔽₂)` across `capN` -/

theorem capN_rShift {n : ℕ} (x : QubitBasis n) :
    seq (par (rShift x) (idDiag n)) (capN n) ≋ seq (par (idDiag n) (rShift x)) (capN n) := by
  induction n with
  | zero => exact refl _
  | succ n ih =>
    set x1 : QubitBasis n := (splitBasis n 1 x).1
    set b : ZMod 2 := (splitBasis n 1 x).2 0
    have h1 : seq (par (rSpider 1 1 (Prob.ofBit b)) wire) cap ≋
        seq (par wire (rSpider 1 1 (Prob.ofBit b))) cap := by
      have hL : seq (par (rSpider 1 1 (Prob.ofBit b)) wire) (rSpider 2 0 Prob.zero) ≋
          rSpider 2 0 (Prob.ofBit b) := by
        have hf := f2 1 0 1 0 (Prob.ofBit b) Prob.zero
        rw [Prob.xor_zero] at hf
        exact trans (seq_cong (par_cong (refl _) (symm idDiag_one))
          (symm (par_empty_left _))) hf
      have hR : seq (par wire (rSpider 1 1 (Prob.ofBit b))) (rSpider 2 0 Prob.zero) ≋
          rSpider 2 0 (Prob.ofBit b) := by
        have hsw : seq swap (par wire (rSpider 1 1 (Prob.ofBit b))) ≋
            seq (par (rSpider 1 1 (Prob.ofBit b)) wire) swap :=
          trans (seq_cong (symm swapBlock_one_one) (refl _))
            (trans (symm (perm_nat_par (rSpider 1 1 (Prob.ofBit b)) wire))
              (seq_cong (refl _) swapBlock_one_one))
        have hss : seq swap swap ≋ idDiag 2 :=
          trans (seq_cong (symm swapBlock_one_one) (symm swapBlock_one_one)) (swapBlock_self 1 1)
        calc seq (par wire (rSpider 1 1 (Prob.ofBit b))) (rSpider 2 0 Prob.zero)
            ≋ seq (seq swap swap)
                (seq (par wire (rSpider 1 1 (Prob.ofBit b))) (rSpider 2 0 Prob.zero)) :=
              trans (symm (seq_id_left _)) (seq_cong (symm hss) (refl _))
          _ ≋ seq swap (seq (seq swap (par wire (rSpider 1 1 (Prob.ofBit b))))
                (rSpider 2 0 Prob.zero)) :=
              trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _)))
          _ ≋ seq swap (seq (par (rSpider 1 1 (Prob.ofBit b)) wire)
                (seq swap (rSpider 2 0 Prob.zero))) :=
              seq_cong (refl _) (trans (seq_cong hsw (refl _)) (seq_assoc _ _ _))
          _ ≋ seq swap (rSpider 2 0 (Prob.ofBit b)) :=
              seq_cong (refl _) (trans (seq_cong (refl _)
                (trans (seq_cong (symm perm_swap) (refl _)) (rSpider_perm_in _ _))) hL)
          _ ≋ rSpider 2 0 (Prob.ofBit b) :=
              trans (seq_cong (symm perm_swap) (refl _)) (rSpider_perm_in _ _)
      exact trans (seq_cong (refl _) (symm rSpider_two_zero_zero_eq_cap))
        (trans (trans hL (symm hR)) (seq_cong (refl _) rSpider_two_zero_zero_eq_cap))
    have hid : idDiag (n + 1) ≋ par (idDiag n) wire :=
      trans (symm (idDiag_add n 1)) (par_cong (refl _) idDiag_one)
    have hL : seq (par (rShift x) (idDiag (n + 1))) (capN (n + 1)) ≋
        seq (midSwapBlock n 1 n 1)
          (castDiag rfl (by omega : 0 + 0 = 0)
            (par (seq (par (rShift x1) (idDiag n)) (capN n))
              (seq (par (rSpider 1 1 (Prob.ofBit b)) wire) cap))) := by
      have hnat := midSwapBlock_nat (rShift x1) (rSpider 1 1 (Prob.ofBit b)) (idDiag n) wire
      calc seq (par (rShift x) (idDiag (n + 1))) (capN (n + 1))
          ≋ seq (par (par (rShift x1) (rSpider 1 1 (Prob.ofBit b))) (par (idDiag n) wire))
              (seq (midSwapBlock n 1 n 1)
                (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap))) :=
            seq_cong (par_cong (refl _) hid) (capN_succ_eq n)
        _ ≋ seq (midSwapBlock n 1 n 1)
              (seq (par (par (rShift x1) (idDiag n)) (par (rSpider 1 1 (Prob.ofBit b)) wire))
                (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap))) :=
            trans (symm (seq_assoc _ _ _)) (trans (seq_cong hnat (refl _)) (seq_assoc _ _ _))
        _ ≋ seq (midSwapBlock n 1 n 1)
              (castDiag rfl (by omega : 0 + 0 = 0)
                (par (seq (par (rShift x1) (idDiag n)) (capN n))
                  (seq (par (rSpider 1 1 (Prob.ofBit b)) wire) cap))) := by
            have hcs : seq (par (par (rShift x1) (idDiag n))
                    (par (rSpider 1 1 (Prob.ofBit b)) wire))
                  (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap)) =
                castDiag rfl (by omega : 0 + 0 = 0)
                  (seq (par (par (rShift x1) (idDiag n))
                    (par (rSpider 1 1 (Prob.ofBit b)) wire)) (par (capN n) cap)) :=
              (castDiag_seq rfl rfl (by omega : 0 + 0 = 0) _ _).symm
            rw [hcs]
            exact seq_cong (refl _) (castDiag_cong rfl _ (interchange _ _ _ _))
    have hR : seq (par (idDiag (n + 1)) (rShift x)) (capN (n + 1)) ≋
        seq (midSwapBlock n 1 n 1)
          (castDiag rfl (by omega : 0 + 0 = 0)
            (par (seq (par (idDiag n) (rShift x1)) (capN n))
              (seq (par wire (rSpider 1 1 (Prob.ofBit b))) cap))) := by
      have hnat := midSwapBlock_nat (idDiag n) wire (rShift x1) (rSpider 1 1 (Prob.ofBit b))
      calc seq (par (idDiag (n + 1)) (rShift x)) (capN (n + 1))
          ≋ seq (par (par (idDiag n) wire) (par (rShift x1) (rSpider 1 1 (Prob.ofBit b))))
              (seq (midSwapBlock n 1 n 1)
                (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap))) :=
            seq_cong (par_cong hid (refl _)) (capN_succ_eq n)
        _ ≋ seq (midSwapBlock n 1 n 1)
              (seq (par (par (idDiag n) (rShift x1)) (par wire (rSpider 1 1 (Prob.ofBit b))))
                (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap))) :=
            trans (symm (seq_assoc _ _ _)) (trans (seq_cong hnat (refl _)) (seq_assoc _ _ _))
        _ ≋ seq (midSwapBlock n 1 n 1)
              (castDiag rfl (by omega : 0 + 0 = 0)
                (par (seq (par (idDiag n) (rShift x1)) (capN n))
                  (seq (par wire (rSpider 1 1 (Prob.ofBit b))) cap))) := by
            have hcs : seq (par (par (idDiag n) (rShift x1))
                    (par wire (rSpider 1 1 (Prob.ofBit b))))
                  (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap)) =
                castDiag rfl (by omega : 0 + 0 = 0)
                  (seq (par (par (idDiag n) (rShift x1))
                    (par wire (rSpider 1 1 (Prob.ofBit b)))) (par (capN n) cap)) :=
              (castDiag_seq rfl rfl (by omega : 0 + 0 = 0) _ _).symm
            rw [hcs]
            exact seq_cong (refl _) (castDiag_cong rfl _ (interchange _ _ _ _))
    exact trans hL (trans (seq_cong (refl _) (castDiag_cong rfl _ (par_cong (ih x1) h1))) (symm hR))

private theorem capN_swap :
    seq (par swap (idDiag 2)) (capN 2) ≋ seq (par (idDiag 2) swap) (capN 2) := by
  have h2 : capN 2 ≋
      seq (midSwapBlock 1 1 1 1) (castDiag rfl (by omega : 0 + 0 = 0) (par cap cap)) :=
    trans (capN_succ_eq 1)
      (seq_cong (refl _) (castDiag_cong rfl _ (par_cong capN_one_eq (refl cap))))
  have hcap_sw : seq (swapBlock 2 2) (castDiag rfl (by omega : 0 + 0 = 0) (par cap cap)) ≋
      castDiag rfl (by omega : 0 + 0 = 0) (par cap cap) := by
    have hnat := perm_nat_par cap cap
    have hsw0 := swapBlock_zero_left 0
    have h1 : seq (par cap cap) (swapBlock 0 0) ≋ par cap cap :=
      trans (seq_cong (refl _) hsw0) (seq_id_right _)
    have hc := castDiag_cong rfl (by omega : 0 + 0 = 0) (trans (symm hnat) h1)
    rw [castDiag_seq rfl rfl (by omega : 0 + 0 = 0)] at hc
    exact hc
  have hperm :
      seq (par swap (idDiag 2)) (midSwapBlock 1 1 1 1) ≋
      seq (par (idDiag 2) swap) (seq (midSwapBlock 1 1 1 1) (swapBlock 2 2)) := by
    let σL : Equiv.Perm (Fin 4) :=
      midSwapPerm 1 1 1 1 * sumPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin 2))
    let σR : Equiv.Perm (Fin 4) :=
      swapBlockPerm 2 2 * (midSwapPerm 1 1 1 1 *
        sumPerm (1 : Equiv.Perm (Fin 2)) (Equiv.swap (0 : Fin 2) 1))
    have hL : seq (par swap (idDiag 2)) (midSwapBlock 1 1 1 1) ≋ permDiag σL :=
      trans (seq_cong (trans (par_cong (symm perm_swap) (symm (perm_id 2))) (perm_par _ _))
        (midSwapBlock_eq_permDiag 1 1 1 1)) (perm_comp _ _)
    have hR : seq (par (idDiag 2) swap) (seq (midSwapBlock 1 1 1 1) (swapBlock 2 2)) ≋
        permDiag σR :=
      trans (seq_cong (trans (par_cong (symm (perm_id 2)) (symm perm_swap)) (perm_par _ _))
        (trans (seq_cong (midSwapBlock_eq_permDiag 1 1 1 1) (refl _)) (perm_comp _ _)))
        (perm_comp _ _)
    have heq : σL = σR := by
      have hsw2 : ∀ x : Fin 2, (Equiv.swap (0 : Fin 2) 1 x).val = 1 - x.val := by decide
      have hms : ∀ x : Fin 4, (midSwapPerm 1 1 1 1 x).val =
          if x.val < 1 then x.val
          else if x.val < 1 + 1 then x.val + 1
          else if x.val < (1 + 1) + 1 then x.val - 1
          else x.val := midSwapPerm_apply 1 1 1 1
      have hsb : ∀ x : Fin 4, (swapBlockPerm 2 2 x).val =
          if x.val < 2 then x.val + 2 else x.val - 2 := swapBlockPerm_val' 2 2
      have hsp1 : ∀ x : Fin 4,
          (sumPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin 2)) x).val =
          if hx : x.val < 2 then (Equiv.swap (0 : Fin 2) 1 ⟨x.val, hx⟩).val
          else 2 + ((1 : Equiv.Perm (Fin 2)) ⟨x.val - 2, by omega⟩).val :=
        sumPerm_val (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin 2))
      have hsp2 : ∀ x : Fin 4,
          (sumPerm (1 : Equiv.Perm (Fin 2)) (Equiv.swap (0 : Fin 2) 1) x).val =
          if hx : x.val < 2 then ((1 : Equiv.Perm (Fin 2)) ⟨x.val, hx⟩).val
          else 2 + (Equiv.swap (0 : Fin 2) 1 ⟨x.val - 2, by omega⟩).val :=
        sumPerm_val (1 : Equiv.Perm (Fin 2)) (Equiv.swap (0 : Fin 2) 1)
      ext i
      have hi : i.val < 4 := i.isLt
      simp only [σL, σR, Equiv.Perm.mul_apply, hms, hsb, hsp1, hsp2, Equiv.Perm.one_apply, hsw2]
      grind (splits := 20)
    rw [heq] at hL; exact trans hL (symm hR)
  calc seq (par swap (idDiag 2)) (capN 2)
      ≋ seq (seq (par swap (idDiag 2)) (midSwapBlock 1 1 1 1))
          (castDiag rfl (by omega : 0 + 0 = 0) (par cap cap)) :=
        trans (seq_cong (refl _) h2) (symm (seq_assoc _ _ _))
    _ ≋ seq (par (idDiag 2) swap) (seq (midSwapBlock 1 1 1 1)
          (seq (swapBlock 2 2) (castDiag rfl (by omega : 0 + 0 = 0) (par cap cap)))) :=
        trans (seq_cong hperm (refl _))
          (trans (seq_assoc _ _ _) (seq_cong (refl _) (seq_assoc _ _ _)))
    _ ≋ seq (par (idDiag 2) swap) (seq (midSwapBlock 1 1 1 1)
          (castDiag rfl (by omega : 0 + 0 = 0) (par cap cap))) :=
        seq_cong (refl _) (seq_cong (refl _) hcap_sw)
    _ ≋ seq (par (idDiag 2) swap) (capN 2) := seq_cong (refl _) (symm h2)

theorem capN_par_block {a b : ℕ} (A₁ A₂ : DecZX a a) (B₁ B₂ : DecZX b b)
    (hA : seq (par A₁ (idDiag a)) (capN a) ≋ seq (par (idDiag a) A₂) (capN a))
    (hB : seq (par B₁ (idDiag b)) (capN b) ≋ seq (par (idDiag b) B₂) (capN b)) :
    seq (par (par A₁ B₁) (idDiag (a + b))) (capN (a + b)) ≋
      seq (par (idDiag (a + b)) (par A₂ B₂)) (capN (a + b)) := by
  have hL : seq (par (par A₁ B₁) (idDiag (a + b))) (capN (a + b)) ≋
      seq (midSwapBlock a b a b)
        (castDiag rfl (by omega : 0 + 0 = 0)
          (par (seq (par A₁ (idDiag a)) (capN a)) (seq (par B₁ (idDiag b)) (capN b)))) := by
    have hnat := midSwapBlock_nat A₁ B₁ (idDiag a) (idDiag b)
    calc seq (par (par A₁ B₁) (idDiag (a + b))) (capN (a + b))
        ≋ seq (par (par A₁ B₁) (par (idDiag a) (idDiag b)))
            (seq (midSwapBlock a b a b)
              (castDiag rfl (by omega : 0 + 0 = 0) (par (capN a) (capN b)))) :=
          seq_cong (par_cong (refl _) (symm (idDiag_add a b))) (capN_add a b)
      _ ≋ seq (midSwapBlock a b a b)
            (seq (par (par A₁ (idDiag a)) (par B₁ (idDiag b)))
              (castDiag rfl (by omega : 0 + 0 = 0) (par (capN a) (capN b)))) :=
          trans (symm (seq_assoc _ _ _)) (trans (seq_cong hnat (refl _)) (seq_assoc _ _ _))
      _ ≋ seq (midSwapBlock a b a b)
            (castDiag rfl (by omega : 0 + 0 = 0)
              (par (seq (par A₁ (idDiag a)) (capN a)) (seq (par B₁ (idDiag b)) (capN b)))) := by
          have hcs : seq (par (par A₁ (idDiag a)) (par B₁ (idDiag b)))
                (castDiag rfl (by omega : 0 + 0 = 0) (par (capN a) (capN b))) =
              castDiag rfl (by omega : 0 + 0 = 0)
                (seq (par (par A₁ (idDiag a)) (par B₁ (idDiag b))) (par (capN a) (capN b))) :=
            (castDiag_seq rfl rfl (by omega : 0 + 0 = 0) _ _).symm
          rw [hcs]
          exact seq_cong (refl _) (castDiag_cong rfl _ (interchange _ _ _ _))
  have hR : seq (par (idDiag (a + b)) (par A₂ B₂)) (capN (a + b)) ≋
      seq (midSwapBlock a b a b)
        (castDiag rfl (by omega : 0 + 0 = 0)
          (par (seq (par (idDiag a) A₂) (capN a)) (seq (par (idDiag b) B₂) (capN b)))) := by
    have hnat := midSwapBlock_nat (idDiag a) (idDiag b) A₂ B₂
    calc seq (par (idDiag (a + b)) (par A₂ B₂)) (capN (a + b))
        ≋ seq (par (par (idDiag a) (idDiag b)) (par A₂ B₂))
            (seq (midSwapBlock a b a b)
              (castDiag rfl (by omega : 0 + 0 = 0) (par (capN a) (capN b)))) :=
          seq_cong (par_cong (symm (idDiag_add a b)) (refl _)) (capN_add a b)
      _ ≋ seq (midSwapBlock a b a b)
            (seq (par (par (idDiag a) A₂) (par (idDiag b) B₂))
              (castDiag rfl (by omega : 0 + 0 = 0) (par (capN a) (capN b)))) :=
          trans (symm (seq_assoc _ _ _)) (trans (seq_cong hnat (refl _)) (seq_assoc _ _ _))
      _ ≋ seq (midSwapBlock a b a b)
            (castDiag rfl (by omega : 0 + 0 = 0)
              (par (seq (par (idDiag a) A₂) (capN a)) (seq (par (idDiag b) B₂) (capN b)))) := by
          have hcs : seq (par (par (idDiag a) A₂) (par (idDiag b) B₂))
                (castDiag rfl (by omega : 0 + 0 = 0) (par (capN a) (capN b))) =
              castDiag rfl (by omega : 0 + 0 = 0)
                (seq (par (par (idDiag a) A₂) (par (idDiag b) B₂)) (par (capN a) (capN b))) :=
            (castDiag_seq rfl rfl (by omega : 0 + 0 = 0) _ _).symm
          rw [hcs]
          exact seq_cong (refl _) (castDiag_cong rfl _ (interchange _ _ _ _))
  exact trans hL (trans (seq_cong (refl _) (castDiag_cong rfl _ (par_cong hA hB))) (symm hR))

theorem capN_castDiag {a b : ℕ} (h : a = b) (A₁ A₂ : DecZX a a)
    (hA : seq (par A₁ (idDiag a)) (capN a) ≋ seq (par (idDiag a) A₂) (capN a)) :
    seq (par (castDiag h h A₁) (idDiag b)) (capN b) ≋
      seq (par (idDiag b) (castDiag h h A₂)) (capN b) := by
  subst h; exact hA

theorem capN_seq_comp {n : ℕ} (A₁ A₂ B₁ B₂ : DecZX n n)
    (hA : seq (par A₁ (idDiag n)) (capN n) ≋ seq (par (idDiag n) A₂) (capN n))
    (hB : seq (par B₁ (idDiag n)) (capN n) ≋ seq (par (idDiag n) B₂) (capN n)) :
    seq (par (seq A₁ B₁) (idDiag n)) (capN n) ≋
      seq (par (idDiag n) (seq B₂ A₂)) (capN n) := by
  calc seq (par (seq A₁ B₁) (idDiag n)) (capN n)
      ≋ seq (par A₁ (idDiag n)) (seq (par B₁ (idDiag n)) (capN n)) :=
        trans (seq_cong (trans (par_cong (refl _) (symm (seq_id_left _)))
          (symm (interchange _ _ _ _))) (refl _)) (seq_assoc _ _ _)
    _ ≋ seq (par A₁ (idDiag n)) (seq (par (idDiag n) B₂) (capN n)) :=
        seq_cong (refl _) hB
    _ ≋ seq (par (idDiag n) B₂) (seq (par A₁ (idDiag n)) (capN n)) := by
        have hcomm : seq (par A₁ (idDiag n)) (par (idDiag n) B₂) ≋
            seq (par (idDiag n) B₂) (par A₁ (idDiag n)) :=
          trans (trans (interchange _ _ _ _) (par_cong (seq_id_right _) (seq_id_left _)))
            (symm (trans (interchange _ _ _ _) (par_cong (seq_id_left _) (seq_id_right _))))
        exact trans (symm (seq_assoc _ _ _)) (trans (seq_cong hcomm (refl _)) (seq_assoc _ _ _))
    _ ≋ seq (par (idDiag n) B₂) (seq (par (idDiag n) A₂) (capN n)) :=
        seq_cong (refl _) hA
    _ ≋ seq (par (idDiag n) (seq B₂ A₂)) (capN n) :=
        trans (symm (seq_assoc _ _ _))
          (seq_cong (trans (interchange _ _ _ _) (par_cong (seq_id_left _) (refl _))) (refl _))

theorem capN_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    seq (par (permDiag σ) (idDiag n)) (capN n) ≋
      seq (par (idDiag n) (permDiag σ.symm)) (capN n) := by
  refine perm_induction_adjSwap
    (fun τ ↦ seq (par (permDiag τ) (idDiag n)) (capN n) ≋
      seq (par (idDiag n) (permDiag τ.symm)) (capN n)) ?_ ?_ ?_ σ
  · exact trans (seq_cong (par_cong (perm_id n) (refl _)) (refl _))
      (symm (seq_cong (par_cong (refl _) (perm_id n)) (refl _)))
  · intro k hk
    have hsw_symm : (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩).symm =
        Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ := Equiv.symm_swap _ _
    rw [hsw_symm]
    have hadj := permDiag_adjSwap_eq hk
    have hinner :
        seq (par (par (idDiag k) (par swap (idDiag (n - (k + 2)))))
              (idDiag (k + (2 + (n - (k + 2))))))
            (capN (k + (2 + (n - (k + 2))))) ≋
        seq (par (idDiag (k + (2 + (n - (k + 2)))))
              (par (idDiag k) (par swap (idDiag (n - (k + 2))))))
            (capN (k + (2 + (n - (k + 2))))) :=
      capN_par_block (idDiag k) (idDiag k) (par swap (idDiag (n - (k + 2))))
        (par swap (idDiag (n - (k + 2)))) (refl _)
        (capN_par_block swap swap (idDiag (n - (k + 2))) (idDiag (n - (k + 2))) capN_swap (refl _))
    exact trans (seq_cong (par_cong hadj (refl _)) (refl _))
      (trans (capN_castDiag (by omega : k + (2 + (n - (k + 2))) = n) _ _ hinner)
        (seq_cong (par_cong (refl _) (symm hadj)) (refl _)))
  · intro τ₁ τ₂ h₁ h₂
    have hinv : (τ₁ * τ₂).symm = τ₂.symm * τ₁.symm := mul_inv_rev τ₁ τ₂
    rw [hinv]
    calc seq (par (permDiag (τ₁ * τ₂)) (idDiag n)) (capN n)
        ≋ seq (par (seq (permDiag τ₂) (permDiag τ₁)) (idDiag n)) (capN n) :=
          seq_cong (par_cong (symm (perm_comp τ₂ τ₁)) (refl _)) (refl _)
      _ ≋ seq (par (idDiag n) (seq (permDiag τ₁.symm) (permDiag τ₂.symm))) (capN n) :=
          capN_seq_comp _ _ _ _ h₂ h₁
      _ ≋ seq (par (idDiag n) (permDiag (τ₂.symm * τ₁.symm))) (capN n) :=
          seq_cong (par_cong (refl _) (perm_comp τ₁.symm τ₂.symm)) (refl _)

theorem capN_cnot :
    seq (par (matArrow cnotMat) (idDiag 2)) (capN 2) ≋
      seq (par (idDiag 2) (matArrow cnotMat)) (capN 2) := by
  let core : DecZX 4 0 :=
    seq (midSwapBlock 1 1 1 1)
      (seq (castDiag rfl (by omega : 2 + 1 = 3) (par (idDiag 2) (gSpider 2 1 1)))
        (rSpider 3 0 Prob.zero))
  have hLHS_core : seq (par (matArrow cnotMat) (idDiag 2)) (capN 2) ≋ core := by
    have h2 : capN 2 ≋
        seq (midSwapBlock 1 1 1 1) (castDiag rfl (by omega : 0 + 0 = 0) (par cap cap)) :=
      trans (capN_succ_eq 1)
        (seq_cong (refl _) (castDiag_cong rfl _ (par_cong capN_one_eq (refl cap))))
    have hr3 : seq (castDiag rfl (by omega : 1 + 1 = 2) (par (rSpider 2 1 Prob.zero) wire)) cap ≋
        rSpider 3 0 Prob.zero := by
      have hb := rSpider_cap_bend 2 0 Prob.zero
      exact trans (seq_cong (refl _) (symm (par_empty_left cap))) hb
    have hg2 : seq (castDiag rfl (by omega : (1 + 1) + 1 = 1 + 2) (par (gSpider 1 2 1) wire))
        (castDiag rfl (by omega : 1 + 0 = 1) (par wire cap)) ≋ gSpider 2 1 1 :=
      trans (seq_cong (refl _) (castDiag_cong rfl _ (par_cong (symm idDiag_one) (refl cap))))
        (gSpider_cap_bend 1 1 1)
    -- Rewrite `par (matArrow cnotMat) (idDiag 2) ; capN 2` into `core` by bending `rSpider 2 1 0`
    -- across the first `cap` and `gSpider 1 2 1` across the second `cap`.
    have hstep1 :
        seq (par (par (rSpider 2 1 Prob.zero) wire) (par wire wire))
          (seq (midSwapBlock 1 1 1 1) (castDiag rfl (by omega : 0 + 0 = 0) (par cap cap))) ≋
        seq (castDiag (by omega : (2 + 1) + (1 + 1) = (2 + 1) + (1 + 1))
              (by omega : (2 + 1) + (1 + 1) = 3 + 2)
              (midSwapBlock 2 1 1 1))
          (castDiag rfl (by omega : 0 + 0 = 0) (par (rSpider 3 0 Prob.zero) cap)) := by
      have hnat := midSwapBlock_nat (rSpider 2 1 Prob.zero) wire wire wire
      have hpar_eq :
          seq (par (par (rSpider 2 1 Prob.zero) wire) (par wire wire))
            (castDiag rfl (by omega : 0 + 0 = 0) (par cap cap)) ≋
          castDiag rfl (by omega : 0 + 0 = 0) (par (rSpider 3 0 Prob.zero) cap) := by
        have hcs : seq (par (par (rSpider 2 1 Prob.zero) wire) (par wire wire))
              (castDiag rfl (by omega : 0 + 0 = 0) (par cap cap)) =
            castDiag rfl (by omega : 0 + 0 = 0)
              (seq (par (par (rSpider 2 1 Prob.zero) wire) (par wire wire)) (par cap cap)) :=
          (castDiag_seq rfl rfl (by omega : 0 + 0 = 0) _ _).symm
        rw [hcs]
        exact castDiag_cong rfl _
          (trans (interchange _ _ _ _) (par_cong hr3 (trans (seq_cong par_wire_wire (refl cap))
            (seq_id_left cap))))
      exact trans (symm (seq_assoc _ _ _)) (trans (seq_cong hnat (refl _))
        (trans (seq_assoc _ _ _) (seq_cong (refl _) hpar_eq)))
    have hperm_5 :
        seq (castDiag rfl (by omega : (1 + 1) + (2 + 1) = 3 + 2)
              (par (par wire wire) (par (gSpider 1 2 1) wire)))
            (castDiag rfl (by omega : 0 + 0 = 0) (par (rSpider 3 0 Prob.zero) cap)) ≋
        seq (castDiag rfl (by omega : 2 + 1 = 3) (par (idDiag 2) (gSpider 2 1 1)))
          (rSpider 3 0 Prob.zero) := by
      -- On `(u₀, v₀, u₁, v₁)`:
      -- `par (par wire wire) (par (gSpider 1 2 1) wire)` produces `(u₀, v₀, c₁, c₂, v₁)`.
      -- Split `(u₀, v₀, c₁, c₂, v₁)` as `(u₀, v₀) ⊗ (c₁, c₂, v₁)` and apply `wire ⊗ cap` to
      -- `(c₁, c₂, v₁)` via `hg2` to get `(u₀, v₀, c₁) = (idDiag 2 ⊗ gSpider 2 1 1)`!
      have h1 : castDiag rfl (by omega : 0 + 0 = 0) (par (rSpider 3 0 Prob.zero) cap) ≋
          seq (castDiag (by omega : 2 + (1 + 2) = 3 + 2) (by omega : 2 + 1 = 3)
                (par (idDiag 2) (castDiag rfl (by omega : 1 + 0 = 1) (par wire cap))))
            (rSpider 3 0 Prob.zero) := by
        have hp : par (rSpider 3 0 Prob.zero) cap ≋
            seq (par (par (idDiag 2) wire) cap) (par (rSpider 3 0 Prob.zero) empty) := by
          have hid3 : rSpider 3 0 Prob.zero ≋ seq (par (idDiag 2) wire) (rSpider 3 0 Prob.zero) :=
            symm (trans (seq_cong (trans (par_cong (refl _) (symm idDiag_one)) (idDiag_add 2 1))
              (refl _)) (seq_id_left _))
          exact trans (par_cong hid3 (symm (seq_id_right cap))) (symm (interchange _ _ _ _))
        have hpc := castDiag_cong rfl (by omega : 0 + 0 = 0) hp
        rw [castDiag_seq rfl (by omega : (2 + 1) + 0 = 3) (by omega : 0 + 0 = 0)] at hpc
        have ha := castDiag_cong (by omega : 2 + (1 + 2) = 3 + 2) (by omega : 2 + (1 + 0) = 3)
          (par_assoc (idDiag 2) wire cap)
        rw [castDiag_comp] at ha
        have hpc2 : castDiag (by omega : 2 + (1 + 2) = 3 + 2) (by omega : 2 + (1 + 0) = 3)
              (par (idDiag 2) (par wire cap)) =
            castDiag (by omega : 2 + (1 + 2) = 3 + 2) (by omega : 2 + 1 = 3)
              (par (idDiag 2) (castDiag rfl (by omega : 1 + 0 = 1) (par wire cap))) := by
          have h : castDiag rfl (by omega : 2 + (1 + 0) = 2 + 1) (par (idDiag 2) (par wire cap)) =
              par (idDiag 2) (castDiag rfl (by omega : 1 + 0 = 1) (par wire cap)) :=
            castDiag_par (rfl : 2 = 2) (rfl : 2 = 2) (rfl : 1 + 2 = 1 + 2)
              (by omega : 1 + 0 = 1) (idDiag 2) (par wire cap)
          rw [← h, castDiag_comp]
        rw [hpc2] at ha
        exact trans hpc (seq_cong ha (par_empty_right _))
      have h2 : seq (castDiag rfl (by omega : (1 + 1) + (2 + 1) = 3 + 2)
              (par (par wire wire) (par (gSpider 1 2 1) wire)))
            (castDiag (by omega : 2 + (1 + 2) = 3 + 2) (by omega : 2 + 1 = 3)
              (par (idDiag 2) (castDiag rfl (by omega : 1 + 0 = 1) (par wire cap)))) ≋
          castDiag rfl (by omega : 2 + 1 = 3) (par (idDiag 2) (gSpider 2 1 1)) := by
        have hA : seq (par (par wire wire) (castDiag rfl (by omega : (1 + 1) + 1 = 1 + 2)
                (par (gSpider 1 2 1) wire)))
              (par (idDiag 2) (castDiag rfl (by omega : 1 + 0 = 1) (par wire cap))) ≋
            par (idDiag 2) (gSpider 2 1 1) :=
          trans (interchange _ _ _ _)
            (par_cong (trans (seq_cong par_wire_wire (refl _)) (seq_id_left _)) hg2)
        have hpcL : castDiag rfl (by omega : (1 + 1) + (2 + 1) = 2 + (1 + 2))
              (par (par wire wire) (par (gSpider 1 2 1) wire)) =
            par (par wire wire)
              (castDiag rfl (by omega : (1 + 1) + 1 = 1 + 2) (par (gSpider 1 2 1) wire)) :=
          castDiag_par (rfl : 1 + 1 = 1 + 1) (rfl : 1 + 1 = 1 + 1)
            (rfl : 1 + 1 = 1 + 1) (by omega : (1 + 1) + 1 = 1 + 2)
            (par wire wire) (par (gSpider 1 2 1) wire)
        have hc := castDiag_cong rfl (by omega : 2 + 1 = 3) hA
        rw [← hpcL, castDiag_seq rfl (by omega : 2 + (1 + 2) = 3 + 2) (by omega : 2 + 1 = 3),
          castDiag_comp] at hc
        exact hc
      exact trans (seq_cong (refl _) h1) (trans (symm (seq_assoc _ _ _)) (seq_cong h2 (refl _)))
    -- Connect `(matArrow cnotMat ⊗ idDiag 2) ; capN 2` to `midSwapBlock 1 1 1 1 ; hperm_5`:
    have hsw_cnot :
        seq (par (castDiag rfl (by omega : 1 + 2 = 2 + 1) (par wire (gSpider 1 2 1)))
              (par wire wire))
          (midSwapBlock 2 1 1 1) ≋
        seq (midSwapBlock 1 1 1 1)
          (seq (castDiag rfl (by omega : (1 + 1) + (2 + 1) = 3 + 2)
                (par (par wire wire) (par (gSpider 1 2 1) wire)))
            (par (permDiag (sumPerm (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1)))
              (idDiag 2))) := by
      -- Compare `par (par wire (gSpider 1 2 1)) (par wire wire)` after swapping `(u₁, v₀)`!
      -- Step A: `midSwapBlock_nat wire (gSpider 1 2 1) wire wire`!
      have hnat := midSwapBlock_nat wire (gSpider 1 2 1) wire wire
      -- `hnat : (par (par wire (gSpider 1 2 1)) (par wire wire)) ; midSwapBlock 1 2 1 1
      --       ≋ midSwapBlock 1 1 1 1 ; par (par wire wire) (par (gSpider 1 2 1) wire)`!
      have hperm5 :
          castDiag (by omega : (2 + 1) + (1 + 1) = (1 + 2) + (1 + 1)) rfl (midSwapBlock 2 1 1 1) ≋
          seq (midSwapBlock 1 2 1 1)
            (castDiag (by omega : 3 + 2 = (1 + 1) + (2 + 1)) rfl
              (par (permDiag (sumPerm (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1)))
                (idDiag 2))) := by
        let h_in : (1 + 2) + (1 + 1) = (2 + 1) + (1 + 1) := by omega
        let h_m : (1 + 2) + (1 + 1) = (1 + 1) + (2 + 1) := by omega
        let h_out : (1 + 1) + (2 + 1) = 3 + 2 := by omega
        let σL : Equiv.Perm (Fin ((1 + 2) + (1 + 1))) :=
          (finCongr h_in).trans ((midSwapPerm 2 1 1 1).trans (finCongr h_in).symm)
        let σ1 : Equiv.Perm (Fin ((1 + 2) + (1 + 1))) := midSwapPerm 1 2 1 1
        let σ2 : Equiv.Perm (Fin ((1 + 1) + (2 + 1))) :=
          (finCongr h_out).trans
            ((sumPerm (sumPerm (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1))
              (1 : Equiv.Perm (Fin 2))).trans (finCongr h_out).symm)
        have hLHS : castDiag h_in.symm rfl (midSwapBlock 2 1 1 1) ≋
            castDiag rfl (by omega : (1 + 2) + (1 + 1) = (2 + 1) + (1 + 1)) (permDiag σL) := by
          have h := castDiag_cong h_in.symm rfl (midSwapBlock_eq_permDiag 2 1 1 1)
          rw [castDiag_comp] at h
          have hsp : castDiag h_in.symm (by omega : (2 + 1) + (1 + 1) = (2 + 1) + (1 + 1))
                (permDiag (midSwapPerm 2 1 1 1)) =
              castDiag rfl h_in
                (castDiag h_in.symm h_in.symm (permDiag (midSwapPerm 2 1 1 1))) := by
            rw [castDiag_comp]
          rw [hsp, castDiag_permDiag_eq] at h; exact h
        have hP2 : castDiag h_out.symm rfl
              (par (permDiag (sumPerm (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1)))
                (idDiag 2)) ≋
            castDiag rfl h_out (permDiag σ2) := by
          have h := trans (par_cong
              (refl (permDiag (sumPerm (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1))))
              (symm (perm_id 2))) (perm_par _ _)
          have hc := castDiag_cong h_out.symm rfl h
          have hsp : castDiag h_out.symm rfl
                (permDiag (sumPerm (sumPerm (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1))
                  (1 : Equiv.Perm (Fin 2)))) =
              castDiag rfl h_out (castDiag h_out.symm h_out.symm
                (permDiag (sumPerm (sumPerm (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1))
                  (1 : Equiv.Perm (Fin 2))))) := by rw [castDiag_comp]
          rw [hsp, castDiag_permDiag_eq] at hc; exact hc
        have hRHS := trans (seq_cong (midSwapBlock_eq_permDiag 1 2 1 1) hP2)
          (permDiag_seq_cast h_m h_out σ1 σ2)
        have heq : σL = ((finCongr h_m).trans (σ2.trans (finCongr h_m).symm)) * σ1 := by
          have hsw2 : ∀ x : Fin 2, (Equiv.swap (0 : Fin 2) 1 x).val = 1 - x.val := by decide
          ext i
          have hi : i.val < 5 := i.isLt
          simp only [σL, σ1, σ2, Equiv.Perm.mul_apply, Equiv.trans_apply, finCongr_symm,
            finCongr_apply, Fin.val_cast, midSwapPerm_apply, sumPerm_val, Equiv.Perm.one_apply,
            hsw2]
          grind (splits := 20)
        rw [heq] at hLHS
        exact trans hLHS (symm hRHS)
      have hpc : castDiag rfl (by omega : (1 + 2) + (1 + 1) = (2 + 1) + (1 + 1))
            (par (par wire (gSpider 1 2 1)) (par wire wire)) =
          par (castDiag rfl (by omega : 1 + 2 = 2 + 1) (par wire (gSpider 1 2 1)))
            (par wire wire) :=
        castDiag_par (rfl : 1 + 1 = 1 + 1) (by omega : 1 + 2 = 2 + 1)
          (rfl : 1 + 1 = 1 + 1) (rfl : 1 + 1 = 1 + 1) (par wire (gSpider 1 2 1)) (par wire wire)
      rw [← hpc, seq_castDiag_mid (by omega : (1 + 2) + (1 + 1) = (2 + 1) + (1 + 1))]
      have h1 := trans (seq_cong (refl _) hperm5)
        (trans (symm (seq_assoc _ _ _)) (trans (seq_cong hnat (refl _)) (seq_assoc _ _ _)))
      have hmid :
          seq (par (par wire wire) (par (gSpider 1 2 1) wire))
            (castDiag (by omega : 3 + 2 = (1 + 1) + (2 + 1)) rfl
              (par (permDiag (sumPerm (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1)))
                (idDiag 2))) =
          seq (castDiag rfl (by omega : (1 + 1) + (2 + 1) = 3 + 2)
                (par (par wire wire) (par (gSpider 1 2 1) wire)))
            (par (permDiag (sumPerm (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1)))
              (idDiag 2)) := by
        rw [seq_castDiag_mid (by omega : (1 + 1) + (2 + 1) = 3 + 2)]
      rw [hmid] at h1; exact h1
    have hperm_absorb :
        seq (par (permDiag (sumPerm (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1)))
              (idDiag 2))
          (castDiag rfl (by omega : 0 + 0 = 0) (par (rSpider 3 0 Prob.zero) cap)) ≋
        castDiag rfl (by omega : 0 + 0 = 0) (par (rSpider 3 0 Prob.zero) cap) := by
      have hcs : seq (par (permDiag (sumPerm (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1)))
              (idDiag 2))
            (castDiag rfl (by omega : 0 + 0 = 0) (par (rSpider 3 0 Prob.zero) cap)) =
          castDiag rfl (by omega : 0 + 0 = 0)
            (seq (par (permDiag (sumPerm (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1)))
              (idDiag 2)) (par (rSpider 3 0 Prob.zero) cap)) :=
        (castDiag_seq rfl rfl (by omega : 0 + 0 = 0) _ _).symm
      rw [hcs]
      exact castDiag_cong rfl _
        (trans (interchange _ _ _ _) (par_cong (rSpider_perm_in Prob.zero _) (seq_id_left cap)))
    calc seq (par (matArrow cnotMat) (idDiag 2)) (capN 2)
        ≋ seq (par (seq (castDiag rfl (by omega : 1 + 2 = 2 + 1) (par wire (gSpider 1 2 1)))
                (par (rSpider 2 1 Prob.zero) wire))
              (seq (par wire wire) (par wire wire)))
            (seq (midSwapBlock 1 1 1 1)
              (castDiag rfl (by omega : 0 + 0 = 0) (par cap cap))) :=
          seq_cong (par_cong matArrow_cnotMat (trans (symm (seq_id_left (idDiag 2)))
            (seq_cong (symm par_wire_wire) (symm par_wire_wire)))) h2
      _ ≋ seq (par (castDiag rfl (by omega : 1 + 2 = 2 + 1) (par wire (gSpider 1 2 1)))
              (par wire wire))
            (seq (par (par (rSpider 2 1 Prob.zero) wire) (par wire wire))
              (seq (midSwapBlock 1 1 1 1)
                (castDiag rfl (by omega : 0 + 0 = 0) (par cap cap)))) :=
          trans (seq_cong (symm (interchange _ _ _ _)) (refl _)) (seq_assoc _ _ _)
      _ ≋ seq (seq (par (castDiag rfl (by omega : 1 + 2 = 2 + 1) (par wire (gSpider 1 2 1)))
                (par wire wire)) (midSwapBlock 2 1 1 1))
            (castDiag rfl (by omega : 0 + 0 = 0) (par (rSpider 3 0 Prob.zero) cap)) :=
          trans (seq_cong (refl _) hstep1) (symm (seq_assoc _ _ _))
      _ ≋ seq (midSwapBlock 1 1 1 1)
            (seq (castDiag rfl (by omega : (1 + 1) + (2 + 1) = 3 + 2)
                  (par (par wire wire) (par (gSpider 1 2 1) wire)))
              (seq (par (permDiag (sumPerm (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1)))
                    (idDiag 2))
                (castDiag rfl (by omega : 0 + 0 = 0) (par (rSpider 3 0 Prob.zero) cap)))) :=
          trans (seq_cong hsw_cnot (refl _)) (trans (seq_assoc _ _ _)
            (seq_cong (refl _) (seq_assoc _ _ _)))
      _ ≋ seq (midSwapBlock 1 1 1 1)
            (seq (castDiag rfl (by omega : (1 + 1) + (2 + 1) = 3 + 2)
                  (par (par wire wire) (par (gSpider 1 2 1) wire)))
              (castDiag rfl (by omega : 0 + 0 = 0) (par (rSpider 3 0 Prob.zero) cap))) :=
          seq_cong (refl _) (seq_cong (refl _) hperm_absorb)
      _ ≋ core := seq_cong (refl _) hperm_5
  -- Now symmetry under `swapBlock 2 2` proves `RHS ≋ core` in 6 lines!
  have hcore_symm : seq (swapBlock 2 2) core ≋ core := by
    have hperm : seq (swapBlock 2 2) (midSwapBlock 1 1 1 1) ≋
        seq (midSwapBlock 1 1 1 1) (par swap swap) := by
      let σL : Equiv.Perm (Fin 4) := midSwapPerm 1 1 1 1 * swapBlockPerm 2 2
      let σR : Equiv.Perm (Fin 4) :=
        sumPerm (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1) * midSwapPerm 1 1 1 1
      have hL : seq (swapBlock 2 2) (midSwapBlock 1 1 1 1) ≋ permDiag σL :=
        trans (seq_cong (refl _) (midSwapBlock_eq_permDiag 1 1 1 1)) (perm_comp _ _)
      have hR : seq (midSwapBlock 1 1 1 1) (par swap swap) ≋ permDiag σR :=
        trans (seq_cong (midSwapBlock_eq_permDiag 1 1 1 1)
          (trans (par_cong (symm perm_swap) (symm perm_swap)) (perm_par _ _))) (perm_comp _ _)
      have heq : σL = σR := by
        have hsw2 : ∀ x : Fin 2, (Equiv.swap (0 : Fin 2) 1 x).val = 1 - x.val := by decide
        have hms : ∀ x : Fin 4, (midSwapPerm 1 1 1 1 x).val =
            if x.val < 1 then x.val
            else if x.val < 1 + 1 then x.val + 1
            else if x.val < (1 + 1) + 1 then x.val - 1
            else x.val := midSwapPerm_apply 1 1 1 1
        have hsb : ∀ x : Fin 4, (swapBlockPerm 2 2 x).val =
            if x.val < 2 then x.val + 2 else x.val - 2 := swapBlockPerm_val' 2 2
        have hsp : ∀ x : Fin 4,
            (sumPerm (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1) x).val =
            if hx : x.val < 2 then (Equiv.swap (0 : Fin 2) 1 ⟨x.val, hx⟩).val
            else 2 + (Equiv.swap (0 : Fin 2) 1 ⟨x.val - 2, by omega⟩).val :=
          sumPerm_val (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1)
        ext i
        have hi : i.val < 4 := i.isLt
        simp only [σL, σR, Equiv.Perm.mul_apply, hms, hsb, hsp, hsw2]
        grind (splits := 20)
      rw [heq] at hL; exact trans hL (symm hR)
    have hmid :
        seq (par swap swap)
          (seq (castDiag rfl (by omega : 2 + 1 = 3) (par (idDiag 2) (gSpider 2 1 1)))
            (rSpider 3 0 Prob.zero)) ≋
        seq (castDiag rfl (by omega : 2 + 1 = 3) (par (idDiag 2) (gSpider 2 1 1)))
          (rSpider 3 0 Prob.zero) := by
      have h1 : seq (par swap swap) (par (idDiag 2) (gSpider 2 1 1)) ≋
          seq (par (idDiag 2) (gSpider 2 1 1)) (par swap wire) := by
        calc seq (par swap swap) (par (idDiag 2) (gSpider 2 1 1))
            ≋ par (seq swap (idDiag 2)) (seq swap (gSpider 2 1 1)) := interchange _ _ _ _
          _ ≋ par (seq (idDiag 2) swap) (seq (gSpider 2 1 1) wire) :=
              par_cong (trans (seq_id_right swap) (symm (seq_id_left swap)))
                (trans (trans (seq_cong (symm perm_swap) (refl _)) (gSpider_perm_in 1 _))
                  (symm (seq_wire_right _)))
          _ ≋ seq (par (idDiag 2) (gSpider 2 1 1)) (par swap wire) := symm (interchange _ _ _ _)
      have h1c := castDiag_cong rfl (by omega : 2 + 1 = 3) h1
      rw [castDiag_seq rfl rfl (by omega : 2 + 1 = 3),
        castDiag_seq rfl (by omega : 2 + 1 = 3) (by omega : 2 + 1 = 3)] at h1c
      have hsw3 : seq (castDiag (by omega : 2 + 1 = 3) (by omega : 2 + 1 = 3) (par swap wire))
          (rSpider 3 0 Prob.zero) ≋ rSpider 3 0 Prob.zero := by
        have hp : par swap wire ≋
            permDiag (sumPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin 1))) :=
          trans (par_cong (symm perm_swap) (trans (symm idDiag_one) (symm (perm_id 1))))
            (perm_par _ _)
        exact trans (seq_cong hp (refl _)) (rSpider_perm_in Prob.zero _)
      exact trans (symm (seq_assoc _ _ _)) (trans (seq_cong h1c (refl _))
        (trans (seq_assoc _ _ _) (seq_cong (refl _) hsw3)))
    calc seq (swapBlock 2 2) core
        ≋ seq (seq (swapBlock 2 2) (midSwapBlock 1 1 1 1))
            (seq (castDiag rfl (by omega : 2 + 1 = 3) (par (idDiag 2) (gSpider 2 1 1)))
              (rSpider 3 0 Prob.zero)) := symm (seq_assoc _ _ _)
      _ ≋ seq (midSwapBlock 1 1 1 1) (seq (par swap swap)
            (seq (castDiag rfl (by omega : 2 + 1 = 3) (par (idDiag 2) (gSpider 2 1 1)))
              (rSpider 3 0 Prob.zero))) :=
          trans (seq_cong hperm (refl _)) (seq_assoc _ _ _)
      _ ≋ core := seq_cong (refl _) hmid
  have hRHS_core : seq (par (idDiag 2) (matArrow cnotMat)) (capN 2) ≋ core := by
    calc seq (par (idDiag 2) (matArrow cnotMat)) (capN 2)
        ≋ seq (par (idDiag 2) (matArrow cnotMat)) (seq (swapBlock 2 2) (capN 2)) :=
          seq_cong (refl _) (symm (capN_symm 2))
      _ ≋ seq (seq (par (idDiag 2) (matArrow cnotMat)) (swapBlock 2 2)) (capN 2) :=
          symm (seq_assoc _ _ _)
      _ ≋ seq (seq (swapBlock 2 2) (par (matArrow cnotMat) (idDiag 2))) (capN 2) :=
          seq_cong (perm_nat_par (idDiag 2) (matArrow cnotMat)) (refl _)
      _ ≋ seq (swapBlock 2 2) (seq (par (matArrow cnotMat) (idDiag 2)) (capN 2)) :=
          seq_assoc _ _ _
      _ ≋ seq (swapBlock 2 2) core := seq_cong (refl _) hLHS_core
      _ ≋ core := hcore_symm
  exact trans hLHS_core (symm hRHS_core)

private theorem zmod2_diag_eq_one_of_isUnit {n : ℕ} (D : Fin n → ZMod 2)
    (hD : IsUnit (Matrix.diagonal D)) : Matrix.diagonal D = 1 := by
  rcases hD with ⟨u, hu⟩
  have h1 : ∀ i : Fin n, D i = 1 := by
    intro i
    have hmul : (Matrix.diagonal D * (u⁻¹ : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ).val) i i = 1 := by
      rw [← hu, Units.mul_inv]; simp
    rw [Matrix.diagonal_mul] at hmul
    have hne : D i ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    rcases zmod2_eq_zero_or_one (D i) with h | h
    · exact (hne h).elim
    · exact h
  ext i j
  simp [Matrix.diagonal, Matrix.one_apply, h1]

private theorem isUnit_transvec_list' {n : ℕ}
    (L : List (Matrix.TransvectionStruct (Fin n) (ZMod 2))) :
    IsUnit (L.map Matrix.TransvectionStruct.toMatrix).prod := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.prod_cons]
    have ht : IsUnit t.toMatrix :=
      ⟨⟨t.toMatrix, t.inv.toMatrix, t.mul_inv, t.inv_mul⟩, rfl⟩
    exact ht.mul ih

private theorem transvec_eq_conj_cnot' {n : ℕ} (t : Matrix.TransvectionStruct (Fin n) (ZMod 2))
    (hc : t.c = 1) :
    ∃ (hn : 2 + (n - 2) = n) (σ : Equiv.Perm (Fin n)),
      t.toMatrix =
        permMat σ *
          ((blockDiag cnotMat (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) (ZMod 2))).reindex
            (finCongr hn) (finCongr hn)) *
          permMat σ.symm := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hsub : Subsingleton (Fin n) :=
      ⟨fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
    exact t.hij (Subsingleton.elim t.i t.j)
  have hn : 2 + (n - 2) = n := by omega
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i0 t.i
  let j' : Fin n := σ₁.symm t.j
  have hj' : j' ≠ i0 := by
    intro h
    have h1 : t.j = σ₁ i0 := by rw [← h, Equiv.apply_symm_apply]
    rw [Equiv.swap_apply_left] at h1
    exact t.hij h1.symm
  let σ : Equiv.Perm (Fin n) := σ₁ * Equiv.swap i1 j'
  have hσ0 : σ i0 = t.i := by
    simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 hj'.symm, σ₁]
  have hσ1 : σ i1 = t.j := by
    simp [σ, Equiv.Perm.mul_apply, j', Equiv.apply_symm_apply]
  refine ⟨hn, σ, ?_⟩
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm b)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm a)]
    · simp only [permMat_apply, Equiv.apply_symm_apply, ↓reduceIte, one_mul, mul_one,
        Matrix.reindex_apply, Matrix.submatrix_apply, blockDiag_apply,
        Matrix.of_apply, Matrix.one_apply, Matrix.TransvectionStruct.toMatrix,
        Matrix.transvection, Matrix.add_apply, Matrix.single, hc, cnotMat_apply]
      have ha_val : ((finCongr hn).symm (σ.symm a)).val = (σ.symm a).val := by
        rw [finCongr_symm, finCongr_apply, Fin.val_cast]
      have hb_val : ((finCongr hn).symm (σ.symm b)).val = (σ.symm b).val := by
        rw [finCongr_symm, finCongr_apply, Fin.val_cast]
      have ha0 : (σ.symm a).val = 0 ↔ a = t.i := by
        rw [← hσ0]; constructor
        · intro h; have : σ.symm a = i0 := Fin.ext h; rw [← this, Equiv.apply_symm_apply]
        · intro h; rw [h, Equiv.symm_apply_apply]
      have hb1 : (σ.symm b).val = 1 ↔ b = t.j := by
        rw [← hσ1]; constructor
        · intro h; have : σ.symm b = i1 := Fin.ext h; rw [← this, Equiv.apply_symm_apply]
        · intro h; rw [h, Equiv.symm_apply_apply]
      have hab_eq : (σ.symm a).val = (σ.symm b).val ↔ a = b := by
        rw [← Fin.ext_iff, Equiv.apply_eq_iff_eq]
      by_cases hab : a = b
      · subst hab
        have hne : ¬ (t.i = a ∧ t.j = a) := fun h ↦ t.hij (h.1.trans h.2.symm)
        simp only [↓reduceIte, hne, add_zero, ha_val]
        by_cases hlt : (σ.symm a).val < 2 <;> simp [hlt]
      · have hne_ab : (σ.symm a).val ≠ (σ.symm b).val := mt hab_eq.mp hab
        simp only [hab, ↓reduceIte, zero_add, ha_val, hb_val]
        by_cases h1 : a = t.i ∧ b = t.j
        · have ha' : (σ.symm a).val = 0 := ha0.mpr h1.1
          have hb' : (σ.symm b).val = 1 := hb1.mpr h1.2
          simp [h1.1.symm, h1.2.symm, ha', hb']
        · have h1' : ¬ (t.i = a ∧ t.j = b) := fun h ↦ h1 ⟨h.1.symm, h.2.symm⟩
          simp only [h1', ↓reduceIte]
          by_cases ha2 : (σ.symm a).val < 2 <;> by_cases hb2 : (σ.symm b).val < 2
          · simp only [ha2, hb2, ↓reduceDIte]
            have hn0 : ¬ ((⟨(σ.symm a).val, ha2⟩ : Fin 2) = ⟨(σ.symm b).val, hb2⟩ ∨
                ((⟨(σ.symm a).val, ha2⟩ : Fin 2) = 0 ∧ (⟨(σ.symm b).val, hb2⟩ : Fin 2) = 1)) := by
              rintro (h | ⟨h0, h1''⟩)
              · exact hne_ab (congrArg (Fin.val : Fin 2 → ℕ) h)
              · exact h1 ⟨ha0.mp (congrArg (Fin.val : Fin 2 → ℕ) h0),
                  hb1.mp (congrArg (Fin.val : Fin 2 → ℕ) h1'')⟩
            simp only [hn0, ↓reduceIte]
          · simp [ha2, hb2]
          · simp [ha2, hb2]
          · simp only [ha2, hb2, ↓reduceDIte]
            have hne2 : (⟨(σ.symm a).val - 2, by omega⟩ : Fin (n - 2)) ≠
                ⟨(σ.symm b).val - 2, by omega⟩ := by
              intro h; apply hne_ab; have := congrArg Fin.val h; dsimp at this; omega
            simp [hne2]
    · intro k _ hk
      have hne : a ≠ σ k := fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])
      simp [permMat_apply, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk
    simp [permMat_apply, hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem capN_transvec {n : ℕ} (t : Matrix.TransvectionStruct (Fin n) (ZMod 2)) :
    seq (par (matArrow t.toMatrix) (idDiag n)) (capN n) ≋
      seq (par (idDiag n) (matArrow t.toMatrix)) (capN n) := by
  rcases zmod2_eq_zero_or_one t.c with hc0 | hc1
  · have h1 : t.toMatrix = 1 := by
      ext i j; simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, hc0]
    rw [h1]
    exact trans (seq_cong (par_cong (matArrow_one n) (refl _)) (refl _))
      (symm (seq_cong (par_cong (refl _) (matArrow_one n)) (refl _)))
  · obtain ⟨hn, σ, ht⟩ := transvec_eq_conj_cnot' t hc1
    set B := blockDiag cnotMat (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) (ZMod 2))
    have hB : seq (par (matArrow B) (idDiag (2 + (n - 2)))) (capN (2 + (n - 2))) ≋
        seq (par (idDiag (2 + (n - 2))) (matArrow B)) (capN (2 + (n - 2))) := by
      have hB_par : matArrow B ≋ par (matArrow cnotMat) (idDiag (n - 2)) :=
        trans (matArrow_par _ _) (par_cong (refl _) (matArrow_one (n - 2)))
      exact trans (seq_cong (par_cong hB_par (refl _)) (refl _))
        (trans (capN_par_block (matArrow cnotMat) (matArrow cnotMat) (idDiag (n - 2))
          (idDiag (n - 2)) capN_cnot (refl _))
          (seq_cong (par_cong (refl _) (symm hB_par)) (refl _)))
    have hB_re : seq (par (matArrow (B.reindex (finCongr hn) (finCongr hn))) (idDiag n)) (capN n) ≋
        seq (par (idDiag n) (matArrow (B.reindex (finCongr hn) (finCongr hn)))) (capN n) :=
      trans (seq_cong (par_cong (matArrow_reindex hn hn B) (refl _)) (refl _))
        (trans (capN_castDiag hn (matArrow B) (matArrow B) hB)
          (seq_cong (par_cong (refl _) (symm (matArrow_reindex hn hn B))) (refl _)))
    have hP1 : seq (par (matArrow (permMat σ)) (idDiag n)) (capN n) ≋
        seq (par (idDiag n) (matArrow (permMat σ.symm))) (capN n) :=
      trans (seq_cong (par_cong (matArrow_perm σ) (refl _)) (refl _))
        (trans (capN_perm σ) (seq_cong (par_cong (refl _) (symm (matArrow_perm σ.symm))) (refl _)))
    have hP2 : seq (par (matArrow (permMat σ.symm)) (idDiag n)) (capN n) ≋
        seq (par (idDiag n) (matArrow (permMat σ))) (capN n) :=
      trans (seq_cong (par_cong (matArrow_perm σ.symm) (refl _)) (refl _))
        (trans (capN_perm σ.symm) (seq_cong (par_cong (refl _) (symm (matArrow_perm σ))) (refl _)))
    rw [ht]
    calc seq (par (matArrow (permMat σ * (B.reindex (finCongr hn) (finCongr hn)) * permMat σ.symm))
            (idDiag n)) (capN n)
        ≋ seq (par (seq (matArrow (permMat σ.symm))
              (seq (matArrow (B.reindex (finCongr hn) (finCongr hn))) (matArrow (permMat σ))))
            (idDiag n)) (capN n) :=
          seq_cong (par_cong (trans (symm (matArrow_mul _ _))
            (seq_cong (refl _) (symm (matArrow_mul _ _)))) (refl _)) (refl _)
      _ ≋ seq (par (idDiag n)
            (seq (seq (matArrow (permMat σ.symm))
                (matArrow (B.reindex (finCongr hn) (finCongr hn)))) (matArrow (permMat σ))))
            (capN n) :=
          capN_seq_comp _ _ _ _ hP2 (capN_seq_comp _ _ _ _ hB_re hP1)
      _ ≋ seq (par (idDiag n)
            (matArrow (permMat σ * (B.reindex (finCongr hn) (finCongr hn)) * permMat σ.symm)))
            (capN n) := by
          rw [mul_assoc]
          exact seq_cong (par_cong (refl _) (trans (seq_cong (matArrow_mul _ _) (refl _))
            (matArrow_mul _ _))) (refl _)

/-- Sliding any invertible `A ∈ GL_n(𝔽₂)` across `capN n` inverts it to `A⁻¹`. -/
theorem capN_matArrow_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : IsUnit A) :
    seq (par (matArrow A) (idDiag n)) (capN n) ≋
      seq (par (idDiag n) (matArrow A⁻¹)) (capN n) := by
  obtain ⟨L₁, L₂, D, hdecomp⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  have hL_bend : ∀ L : List (Matrix.TransvectionStruct (Fin n) (ZMod 2)),
      seq (par (matArrow (L.map Matrix.TransvectionStruct.toMatrix).prod) (idDiag n)) (capN n) ≋
      seq (par (idDiag n)
        (matArrow ((L.reverse.map Matrix.TransvectionStruct.toMatrix).prod))) (capN n) := by
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.reverse_nil]
      exact trans (seq_cong (par_cong (matArrow_one n) (refl _)) (refl _))
        (symm (seq_cong (par_cong (refl _) (matArrow_one n)) (refl _)))
    | cons t L ih =>
      simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
        List.prod_append, List.map_nil, List.prod_nil, mul_one]
      calc seq (par (matArrow (t.toMatrix * (L.map Matrix.TransvectionStruct.toMatrix).prod))
              (idDiag n)) (capN n)
          ≋ seq (par (seq (matArrow (L.map Matrix.TransvectionStruct.toMatrix).prod)
                (matArrow t.toMatrix)) (idDiag n)) (capN n) :=
            seq_cong (par_cong (symm (matArrow_mul _ _)) (refl _)) (refl _)
        _ ≋ seq (par (idDiag n) (seq (matArrow t.toMatrix)
              (matArrow (L.reverse.map Matrix.TransvectionStruct.toMatrix).prod))) (capN n) :=
            capN_seq_comp _ _ _ _ ih (capN_transvec t)
        _ ≋ seq (par (idDiag n)
              (matArrow ((L.reverse.map Matrix.TransvectionStruct.toMatrix).prod * t.toMatrix)))
              (capN n) :=
            seq_cong (par_cong (refl _) (matArrow_mul _ _)) (refl _)
  have hL_inv : ∀ L : List (Matrix.TransvectionStruct (Fin n) (ZMod 2)),
      (L.map Matrix.TransvectionStruct.toMatrix).prod *
        (L.reverse.map Matrix.TransvectionStruct.toMatrix).prod = 1 := by
    intro L
    induction L with
    | nil => simp
    | cons t L ih =>
      simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
        List.prod_append, List.map_nil, List.prod_nil, mul_one]
      have ht2 : t.toMatrix * t.toMatrix = 1 := by
        have hinv : t.inv = t := by
          cases t with
          | mk i j hij c =>
            simp only [Matrix.TransvectionStruct.inv]
            congr 1
            rcases zmod2_eq_zero_or_one c with rfl | rfl <;> decide
        calc t.toMatrix * t.toMatrix = t.inv.toMatrix * t.toMatrix := by rw [hinv]
          _ = 1 := t.inv_mul
      rw [mul_assoc, ← mul_assoc (L.map Matrix.TransvectionStruct.toMatrix).prod, ih, one_mul, ht2]
  set P₁ := (L₁.map Matrix.TransvectionStruct.toMatrix).prod
  set P₂ := (L₂.map Matrix.TransvectionStruct.toMatrix).prod
  set Q₁ := (L₁.reverse.map Matrix.TransvectionStruct.toMatrix).prod
  set Q₂ := (L₂.reverse.map Matrix.TransvectionStruct.toMatrix).prod
  have hQP1 : Q₁ * P₁ = 1 := by
    have hrev := hL_inv L₁.reverse
    simpa only [List.reverse_reverse] using hrev
  have hPQ2 : P₂ * Q₂ = 1 := hL_inv L₂
  have hD_eq : Matrix.diagonal D = Q₁ * A * Q₂ := by
    calc Matrix.diagonal D = (Q₁ * P₁) * Matrix.diagonal D * (P₂ * Q₂) := by
          rw [hQP1, hPQ2, one_mul, mul_one]
      _ = Q₁ * (P₁ * Matrix.diagonal D * P₂) * Q₂ := by simp [mul_assoc]
      _ = Q₁ * A * Q₂ := by rw [← hdecomp]
  have hD_unit : IsUnit (Matrix.diagonal D) := by
    rw [hD_eq]
    exact ((isUnit_transvec_list' L₁.reverse).mul hA).mul (isUnit_transvec_list' L₂.reverse)
  have hD1 : Matrix.diagonal D = 1 := zmod2_diag_eq_one_of_isUnit D hD_unit
  have hA_eq : A = P₁ * P₂ := by
    simpa only [hD1, mul_one] using hdecomp
  have hAinv_eq : A⁻¹ = Q₂ * Q₁ := by
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hmul : A * (Q₂ * Q₁) = 1 := by
      rw [hA_eq, mul_assoc, ← mul_assoc P₂ Q₂, hPQ2, one_mul, hL_inv L₁]
    calc A⁻¹ = A⁻¹ * 1 := (mul_one _).symm
      _ = A⁻¹ * (A * (Q₂ * Q₁)) := by rw [hmul]
      _ = (A⁻¹ * A) * (Q₂ * Q₁) := (mul_assoc _ _ _).symm
      _ = Q₂ * Q₁ := by rw [Matrix.nonsing_inv_mul A hdet, one_mul]
  rw [hAinv_eq, hA_eq]
  calc seq (par (matArrow (P₁ * P₂)) (idDiag n)) (capN n)
      ≋ seq (par (seq (matArrow P₂) (matArrow P₁)) (idDiag n)) (capN n) :=
        seq_cong (par_cong (symm (matArrow_mul P₁ P₂)) (refl _)) (refl _)
    _ ≋ seq (par (idDiag n) (seq (matArrow Q₁) (matArrow Q₂))) (capN n) :=
        capN_seq_comp _ _ _ _ (hL_bend L₂) (hL_bend L₁)
    _ ≋ seq (par (idDiag n) (matArrow (Q₂ * Q₁))) (capN n) :=
        seq_cong (par_cong (refl _) (matArrow_mul Q₂ Q₁)) (refl _)

/-! ### Auxiliary bending and uniform-absorption identities for Proposition 12 -/

theorem capN_rZeroState_eq_rZeroEffect (n : ℕ) :
    seq (castDiag (Nat.zero_add n) rfl (par (rZeroState n) (idDiag n))) (capN n) ≋
      rZeroEffect n := by
  induction n with
  | zero => exact trans (seq_cong (par_empty_left empty) (refl _)) (seq_id_left empty)
  | succ n ih =>
    have h1 : seq (castDiag (Nat.zero_add 1) rfl (par (rSpider 0 1 Prob.zero) wire)) cap ≋
        rSpider 1 0 Prob.zero := by
      have hb := rSpider_cap_bend 0 0 Prob.zero
      exact trans (seq_cong (refl _) (symm (par_empty_left cap))) hb
    have hid : idDiag (n + 1) ≋ par (idDiag n) wire :=
      trans (symm (idDiag_add n 1)) (par_cong (refl _) idDiag_one)
    have hnat := midSwapBlock_nat (rZeroState n) (rSpider 0 1 Prob.zero) (idDiag n) wire
    have hms0 : midSwapBlock 0 0 n 1 ≋
        castDiag rfl (by omega : (0 + 0) + (n + 1) = (0 + n) + (0 + 1))
          (idDiag ((0 + 0) + (n + 1))) := midSwapBlock_zero_b 0 n 1
    have htop :
        seq (castDiag (Nat.zero_add (n + 1)) rfl (par (rZeroState (n + 1)) (idDiag (n + 1))))
          (midSwapBlock n 1 n 1) ≋
        par (castDiag (Nat.zero_add n) rfl (par (rZeroState n) (idDiag n)))
          (castDiag (Nat.zero_add 1) rfl (par (rSpider 0 1 Prob.zero) wire)) := by
      have hA : par (rZeroState (n + 1)) (idDiag (n + 1)) ≋
          castDiag (by omega : (0 + 0) + (n + 1) = 0 + (n + 1)) rfl
            (par (par (rZeroState n) (rSpider 0 1 Prob.zero)) (par (idDiag n) wire)) := by
        have hpc : castDiag (by omega : (0 + 0) + (n + 1) = 0 + (n + 1)) rfl
              (par (par (rZeroState n) (rSpider 0 1 Prob.zero)) (par (idDiag n) wire)) =
            par (castDiag (by omega : 0 + 0 = 0) rfl (par (rZeroState n) (rSpider 0 1 Prob.zero)))
              (par (idDiag n) wire) :=
          castDiag_par (by omega : 0 + 0 = 0) (rfl : n + 1 = n + 1)
            (rfl : n + 1 = n + 1) (rfl : n + 1 = n + 1) _ _
        rw [hpc]
        exact par_cong (refl _) hid
      have hpc2 : castDiag (by omega : (0 + n) + (0 + 1) = n + 1) rfl
            (par (par (rZeroState n) (idDiag n)) (par (rSpider 0 1 Prob.zero) wire)) =
          par (castDiag (Nat.zero_add n) rfl (par (rZeroState n) (idDiag n)))
            (castDiag (Nat.zero_add 1) rfl (par (rSpider 0 1 Prob.zero) wire)) :=
        castDiag_par (Nat.zero_add n) (rfl : n + n = n + n) (Nat.zero_add 1) (rfl : 1 + 1 = 1 + 1)
          _ _
      have hC := castDiag_cong (by omega : (0 + 0) + (n + 1) = n + 1) rfl hnat
      rw [castDiag_seq (by omega : (0 + 0) + (n + 1) = n + 1) rfl rfl,
        castDiag_seq (by omega : (0 + 0) + (n + 1) = n + 1)
          (by omega : (0 + n) + (0 + 1) = n + 1) rfl, hpc2] at hC
      have hms_id : castDiag (by omega : (0 + 0) + (n + 1) = n + 1)
            (by omega : (0 + n) + (0 + 1) = n + 1) (midSwapBlock 0 0 n 1) ≋ idDiag (n + 1) := by
        have h := castDiag_cong (by omega : (0 + 0) + (n + 1) = n + 1)
          (by omega : (0 + n) + (0 + 1) = n + 1) hms0
        rw [castDiag_comp] at h
        have hi : castDiag (by omega : (0 + 0) + (n + 1) = n + 1)
            (by omega : (0 + 0) + (n + 1) = n + 1) (idDiag ((0 + 0) + (n + 1))) = idDiag (n + 1) :=
          castDiag_idDiag (a := (0 + 0) + (n + 1)) (d := n + 1) (by omega) (by omega) (by omega)
        rw [hi] at h; exact h
      have hAc := castDiag_cong (Nat.zero_add (n + 1)) rfl hA
      rw [castDiag_comp] at hAc
      exact trans (seq_cong hAc (refl _))
        (trans hC (trans (seq_cong hms_id (refl _)) (seq_id_left _)))
    calc seq (castDiag (Nat.zero_add (n + 1)) rfl (par (rZeroState (n + 1)) (idDiag (n + 1))))
            (capN (n + 1))
        ≋ seq (seq (castDiag (Nat.zero_add (n + 1)) rfl (par (rZeroState (n + 1)) (idDiag (n + 1))))
              (midSwapBlock n 1 n 1))
            (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap)) :=
          trans (seq_cong (refl _) (capN_succ_eq n)) (symm (seq_assoc _ _ _))
      _ ≋ seq (par (castDiag (Nat.zero_add n) rfl (par (rZeroState n) (idDiag n)))
              (castDiag (Nat.zero_add 1) rfl (par (rSpider 0 1 Prob.zero) wire)))
            (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap)) :=
          seq_cong htop (refl _)
      _ ≋ castDiag rfl (by omega : 0 + 0 = 0) (par (rZeroEffect n) (rSpider 1 0 Prob.zero)) := by
          have hcs : seq (par (castDiag (Nat.zero_add n) rfl (par (rZeroState n) (idDiag n)))
                  (castDiag (Nat.zero_add 1) rfl (par (rSpider 0 1 Prob.zero) wire)))
                (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap)) =
              castDiag rfl (by omega : 0 + 0 = 0)
                (seq (par (castDiag (Nat.zero_add n) rfl (par (rZeroState n) (idDiag n)))
                  (castDiag (Nat.zero_add 1) rfl (par (rSpider 0 1 Prob.zero) wire)))
                  (par (capN n) cap)) :=
            (castDiag_seq rfl rfl (by omega : 0 + 0 = 0) _ _).symm
          rw [hcs]
          exact castDiag_cong rfl _ (trans (interchange _ _ _ _) (par_cong ih h1))

theorem gUniform_gCopy_eq_cupN (n : ℕ) :
    seq (gUniform n) (gCopy n) ≋ scaleDiag ((2 : ℝ≥0) ^ n) (cupN n) := by
  induction n with
  | zero =>
    rw [gUniform_zero, pow_zero]
    exact trans (seq_cong (scaleDiag_one empty) (refl _))
      (trans (seq_id_left empty) (symm (scaleDiag_one empty)))
  | succ n ih =>
    have h1 : seq (gUniform 1) (gSpider 1 2 1) ≋ scaleDiag 2 cup := by
      have hg1 : gUniform 1 ≋ scaleDiag 2 (gSpider 0 1 1) := gUniform_one_eq
      have hf : seq (gSpider 0 1 1) (gSpider 1 2 1) ≋ gSpider 0 2 1 := by
        have h := f1 0 0 0 2 1 1; rw [one_mul] at h
        exact trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _))) h
      exact trans (seq_cong hg1 (refl _))
        (trans (scaleDiag_seq_left 2 _ _) (scaleDiag_cong 2 (trans hf gSpider_zero_two_one_eq_cup)))
    have hpar : seq (castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform n) (gUniform 1)))
          (par (gCopy n) (gSpider 1 2 1)) ≋
        scaleDiag ((2 : ℝ≥0) ^ (n + 1))
          (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN n) cup)) := by
      have hA : seq (par (gUniform n) (gUniform 1)) (par (gCopy n) (gSpider 1 2 1)) ≋
          scaleDiag ((2 : ℝ≥0) ^ (n + 1)) (par (cupN n) cup) := by
        calc seq (par (gUniform n) (gUniform 1)) (par (gCopy n) (gSpider 1 2 1))
            ≋ par (seq (gUniform n) (gCopy n)) (seq (gUniform 1) (gSpider 1 2 1)) :=
              interchange _ _ _ _
          _ ≋ par (scaleDiag ((2 : ℝ≥0) ^ n) (cupN n)) (scaleDiag 2 cup) := par_cong ih h1
          _ ≋ scaleDiag ((2 : ℝ≥0) ^ n) (scaleDiag 2 (par (cupN n) cup)) :=
              trans (scaleDiag_par_left _ _ _) (scaleDiag_cong _ (scaleDiag_par_right _ _ _))
          _ ≋ scaleDiag ((2 : ℝ≥0) ^ (n + 1)) (par (cupN n) cup) := by
              rw [pow_succ]; exact scaleDiag_mul _ _ _
      have hc := castDiag_cong (by omega : 0 + 0 = 0) rfl hA
      rw [castDiag_seq (by omega : 0 + 0 = 0) rfl rfl, castDiag_rfl, scaleDiag_cast] at hc
      exact hc
    calc seq (gUniform (n + 1)) (gCopy (n + 1))
        ≋ seq (seq (castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform n) (gUniform 1)))
              (par (gCopy n) (gSpider 1 2 1))) (midSwapBlock n n 1 1) :=
          trans (seq_cong (gUniform_add n 1) (gCopy_succ_eq n)) (symm (seq_assoc _ _ _))
      _ ≋ seq (scaleDiag ((2 : ℝ≥0) ^ (n + 1))
              (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN n) cup))) (midSwapBlock n n 1 1) :=
          seq_cong hpar (refl _)
      _ ≋ scaleDiag ((2 : ℝ≥0) ^ (n + 1)) (cupN (n + 1)) :=
          trans (scaleDiag_seq_left _ _ _) (scaleDiag_cong _ (symm (cupN_succ_eq n)))

theorem unnameDiag_gUniform_gCopy (n : ℕ) :
    unnameDiag (seq (gUniform n) (gCopy n)) ≋ scaleDiag ((2 : ℝ≥0) ^ n) (idDiag n) := by
  have hcup_nm : cupN n ≋ nameDiag (idDiag n) := by
    rw [nameDiag_eq_seq]
    exact symm (trans (seq_cong (refl _) (idDiag_add n n)) (seq_id_right _))
  rw [unnameDiag_eq_seq]
  calc seq (castDiag (Nat.zero_add n) (Nat.add_assoc n n n)
            (par (seq (gUniform n) (gCopy n)) (idDiag n)))
          (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN n)))
      ≋ seq (castDiag (Nat.zero_add n) (Nat.add_assoc n n n)
            (par (scaleDiag ((2 : ℝ≥0) ^ n) (cupN n)) (idDiag n)))
          (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN n))) :=
        seq_cong (castDiag_cong _ _ (par_cong (gUniform_gCopy_eq_cupN n) (refl _))) (refl _)
    _ ≋ seq (scaleDiag ((2 : ℝ≥0) ^ n)
            (castDiag (Nat.zero_add n) (Nat.add_assoc n n n) (par (cupN n) (idDiag n))))
          (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN n))) := by
        refine seq_cong (trans (castDiag_cong _ _ (scaleDiag_par_left _ _ _)) ?_) (refl _)
        rw [scaleDiag_cast]; exact refl _
    _ ≋ scaleDiag ((2 : ℝ≥0) ^ n) (unnameDiag (nameDiag (idDiag n))) :=
        trans (scaleDiag_seq_left _ _ _) (scaleDiag_cong _
          (seq_cong (castDiag_cong _ _ (par_cong hcup_nm (refl _))) (refl _)))
    _ ≋ scaleDiag ((2 : ℝ≥0) ^ n) (idDiag n) := scaleDiag_cong _ (unnameDiag_nameDiag (idDiag n))

theorem gUniform_gDiscard (n : ℕ) :
    seq (gUniform n) (gDiscard n) ≋ scalar ((2 : ℝ≥0) ^ n) := by
  induction n with
  | zero =>
    rw [gUniform_zero, pow_zero]
    exact trans (seq_cong (scaleDiag_one empty) (refl _))
      (trans (seq_id_left empty) (symm scalar_one))
  | succ n ih =>
    have h1 : seq (gUniform 1) (gSpider 1 0 1) ≋ scalar 2 := by
      have hg1 : gUniform 1 ≋ scaleDiag 2 (gSpider 0 1 1) := gUniform_one_eq
      have hf : seq (gSpider 0 1 1) (gSpider 1 0 1) ≋ empty := by
        have h := f1 0 0 0 0 1 1; rw [one_mul] at h
        have h0 := gSpider_zero_zero 1
        have hsc : ((1 : ℝ≥0) + 1) / 2 = 1 := by norm_num
        rw [hsc] at h0
        exact trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _)))
          (trans h (trans h0 scalar_one))
      exact trans (seq_cong hg1 (refl _))
        (trans (scaleDiag_seq_left 2 _ _) (trans (scaleDiag_cong 2 hf) (scaleDiag_empty 2)))
    have hA : seq (par (gUniform n) (gUniform 1)) (par (gDiscard n) (gSpider 1 0 1)) ≋
        par (scalar ((2 : ℝ≥0) ^ n)) (scalar 2) :=
      trans (interchange _ _ _ _) (par_cong ih h1)
    have hc := castDiag_cong (by omega : 0 + 0 = 0) (by omega : 0 + 0 = 0) hA
    rw [castDiag_seq (by omega : 0 + 0 = 0) rfl (by omega : 0 + 0 = 0)] at hc
    calc seq (gUniform (n + 1)) (gDiscard (n + 1))
        ≋ seq (castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform n) (gUniform 1)))
            (castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard n) (gSpider 1 0 1))) :=
          seq_cong (gUniform_add n 1) (refl _)
      _ ≋ castDiag (by omega : 0 + 0 = 0) (by omega : 0 + 0 = 0)
            (par (scalar ((2 : ℝ≥0) ^ n)) (scalar 2)) := hc
      _ ≋ scalar ((2 : ℝ≥0) ^ (n + 1)) := by rw [pow_succ]; exact scalar_par _ _

/-- Absorbing a uniform state through `rXor a` discards the input and leaves `gUniform a`. -/
theorem rXor_gUniform_absorb (a : ℕ) :
    seq (castDiag (Nat.add_zero a) rfl (par (idDiag a) (gUniform a))) (rXor a) ≋
      seq (gDiscard a) (gUniform a) := by
  induction a with
  | zero =>
    rw [gUniform_zero]
    exact trans (seq_cong (par_empty_left _) (refl _))
      (trans (seq_id_right _) (symm (seq_id_left _)))
  | succ a ih =>
    have h1 : seq (castDiag (Nat.add_zero 1) rfl (par wire (gUniform 1))) (rSpider 2 1 Prob.zero) ≋
        seq (gSpider 1 0 1) (gUniform 1) := by
      have hg1 : gUniform 1 ≋ scaleDiag 2 (gSpider 0 1 1) := gUniform_one_eq
      have hcore : seq (castDiag (Nat.add_zero 1) rfl (par wire (gSpider 0 1 1)))
          (rSpider 2 1 Prob.zero) ≋ seq (gSpider 1 0 1) (gSpider 0 1 1) := by
        have hsw : seq (castDiag (Nat.add_zero 1) rfl (par wire (gSpider 0 1 1))) swap ≋
            castDiag (Nat.zero_add 1) rfl (par (gSpider 0 1 1) wire) := by
          have hnat := perm_nat_par wire (gSpider 0 1 1)
          have hsw10 := swapBlock_zero_right 1
          have h := castDiag_cong (Nat.add_zero 1) rfl
            (trans (seq_cong (refl _) (symm swapBlock_one_one))
              (trans hnat (seq_cong hsw10 (refl _))))
          rw [castDiag_seq (Nat.add_zero 1) rfl rfl,
            castDiag_seq (Nat.add_zero 1) (Nat.zero_add 1) rfl, castDiag_comp, castDiag_rfl] at h
          exact trans h (seq_id_left _)
        have hcoin : gSpider 0 1 1 ≋ rSpider 0 1 Prob.half := by
          have h := rule_m 1
          have hsc : ((1 : ℝ≥0) + 1) / 2 = 1 := by norm_num
          rw [hsc, Prob.fromParam_one] at h
          exact trans h (scaleDiag_one _)
        have hf : seq (castDiag (Nat.zero_add 1) rfl (par (rSpider 0 1 Prob.half) wire))
            (rSpider 2 1 Prob.zero) ≋ rSpider 1 1 Prob.half := by
          have h := f2 0 0 1 1 Prob.half Prob.zero
          rw [Prob.xor_zero] at h
          have hc := castDiag_cong (Nat.zero_add 1) (Nat.zero_add 1) h
          rw [castDiag_seq (Nat.zero_add 1) rfl (Nat.zero_add 1)] at hc
          exact trans (seq_cong (castDiag_cong _ rfl (par_cong (refl _) (symm idDiag_one)))
            (symm (par_empty_left _))) hc
        calc seq (castDiag (Nat.add_zero 1) rfl (par wire (gSpider 0 1 1))) (rSpider 2 1 Prob.zero)
            ≋ seq (seq (castDiag (Nat.add_zero 1) rfl (par wire (gSpider 0 1 1))) swap)
                (rSpider 2 1 Prob.zero) :=
              trans (seq_cong (refl _) (symm rSpider_xor_symm)) (symm (seq_assoc _ _ _))
          _ ≋ seq (castDiag (Nat.zero_add 1) rfl (par (rSpider 0 1 Prob.half) wire))
                (rSpider 2 1 Prob.zero) :=
              seq_cong (trans hsw (castDiag_cong _ rfl (par_cong hcoin (refl wire)))) (refl _)
          _ ≋ rSpider 1 1 Prob.half := hf
          _ ≋ seq (gSpider 1 0 1) (gSpider 0 1 1) := rSpider_half_explode
      calc seq (castDiag (Nat.add_zero 1) rfl (par wire (gUniform 1))) (rSpider 2 1 Prob.zero)
          ≋ seq (scaleDiag 2 (castDiag (Nat.add_zero 1) rfl (par wire (gSpider 0 1 1))))
              (rSpider 2 1 Prob.zero) := by
            refine seq_cong (trans (castDiag_cong _ rfl (trans (par_cong (refl _) hg1)
              (scaleDiag_par_right 2 _ _))) ?_) (refl _)
            rw [scaleDiag_cast]; exact refl _
        _ ≋ scaleDiag 2 (seq (gSpider 1 0 1) (gSpider 0 1 1)) :=
            trans (scaleDiag_seq_left 2 _ _) (scaleDiag_cong 2 hcore)
        _ ≋ seq (gSpider 1 0 1) (gUniform 1) :=
            trans (symm (scaleDiag_seq_right 2 _ _)) (seq_cong (refl _) (symm hg1))
    have hid : idDiag (a + 1) ≋ par (idDiag a) wire :=
      trans (symm (idDiag_add a 1)) (par_cong (refl _) idDiag_one)
    have htop :
        seq (castDiag (Nat.add_zero (a + 1)) rfl (par (idDiag (a + 1)) (gUniform (a + 1))))
          (midSwapBlock a 1 a 1) ≋
        par (castDiag (Nat.add_zero a) rfl (par (idDiag a) (gUniform a)))
          (castDiag (Nat.add_zero 1) rfl (par wire (gUniform 1))) := by
      have hA : par (idDiag (a + 1)) (gUniform (a + 1)) ≋
          castDiag (by omega : (a + 1) + (0 + 0) = (a + 1) + 0) rfl
            (par (par (idDiag a) wire) (par (gUniform a) (gUniform 1))) := by
        have hpc : castDiag (by omega : (a + 1) + (0 + 0) = (a + 1) + 0) rfl
              (par (par (idDiag a) wire) (par (gUniform a) (gUniform 1))) =
            par (par (idDiag a) wire)
              (castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform a) (gUniform 1))) :=
          castDiag_par (rfl : a + 1 = a + 1) (rfl : a + 1 = a + 1) (by omega : 0 + 0 = 0)
            (rfl : a + 1 = a + 1) _ _
        rw [hpc]
        exact par_cong hid (gUniform_add a 1)
      have hnat := midSwapBlock_nat (idDiag a) wire (gUniform a) (gUniform 1)
      have hms0 : midSwapBlock a 1 0 0 ≋
          castDiag rfl (by omega : (a + 1) + (0 + 0) = (a + 0) + (1 + 0))
            (idDiag ((a + 1) + (0 + 0))) := midSwapBlock_zero_c a 1 0
      have hpc2 : castDiag (by omega : (a + 0) + (1 + 0) = a + 1) rfl
            (par (par (idDiag a) (gUniform a)) (par wire (gUniform 1))) =
          par (castDiag (Nat.add_zero a) rfl (par (idDiag a) (gUniform a)))
            (castDiag (Nat.add_zero 1) rfl (par wire (gUniform 1))) :=
        castDiag_par (Nat.add_zero a) (rfl : a + a = a + a) (Nat.add_zero 1) (rfl : 1 + 1 = 1 + 1)
          _ _
      have hC := castDiag_cong (by omega : (a + 1) + (0 + 0) = a + 1) rfl hnat
      rw [castDiag_seq (by omega : (a + 1) + (0 + 0) = a + 1) rfl rfl,
        castDiag_seq (by omega : (a + 1) + (0 + 0) = a + 1)
          (by omega : (a + 0) + (1 + 0) = a + 1) rfl, hpc2] at hC
      have hms_id : castDiag (by omega : (a + 1) + (0 + 0) = a + 1)
            (by omega : (a + 0) + (1 + 0) = a + 1) (midSwapBlock a 1 0 0) ≋ idDiag (a + 1) := by
        have h := castDiag_cong (by omega : (a + 1) + (0 + 0) = a + 1)
          (by omega : (a + 0) + (1 + 0) = a + 1) hms0
        rw [castDiag_comp] at h
        have hi : castDiag (by omega : (a + 1) + (0 + 0) = a + 1)
            (by omega : (a + 1) + (0 + 0) = a + 1) (idDiag ((a + 1) + (0 + 0))) = idDiag (a + 1) :=
          castDiag_idDiag (a := (a + 1) + (0 + 0)) (d := a + 1) (by omega) (by omega) (by omega)
        rw [hi] at h; exact h
      have hAc := castDiag_cong (Nat.add_zero (a + 1)) rfl hA
      rw [castDiag_comp] at hAc
      exact trans (seq_cong hAc (refl _))
        (trans hC (trans (seq_cong hms_id (refl _)) (seq_id_left _)))
    calc seq (castDiag (Nat.add_zero (a + 1)) rfl (par (idDiag (a + 1)) (gUniform (a + 1))))
            (rXor (a + 1))
        ≋ seq (seq (castDiag (Nat.add_zero (a + 1)) rfl (par (idDiag (a + 1)) (gUniform (a + 1))))
              (midSwapBlock a 1 a 1)) (par (rXor a) (rSpider 2 1 Prob.zero)) :=
          trans (seq_cong (refl _) (rXor_succ_eq a)) (symm (seq_assoc _ _ _))
      _ ≋ seq (par (castDiag (Nat.add_zero a) rfl (par (idDiag a) (gUniform a)))
              (castDiag (Nat.add_zero 1) rfl (par wire (gUniform 1))))
            (par (rXor a) (rSpider 2 1 Prob.zero)) := seq_cong htop (refl _)
      _ ≋ par (seq (gDiscard a) (gUniform a)) (seq (gSpider 1 0 1) (gUniform 1)) :=
          trans (interchange _ _ _ _) (par_cong ih h1)
      _ ≋ seq (par (gDiscard a) (gSpider 1 0 1)) (par (gUniform a) (gUniform 1)) :=
          symm (interchange _ _ _ _)
      _ = seq (castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard a) (gSpider 1 0 1)))
            (castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform a) (gUniform 1))) := rfl
      _ ≋ seq (gDiscard (a + 1)) (gUniform (a + 1)) :=
          seq_cong (refl _) (symm (gUniform_add a 1))

end DiagramEq
end DecZX
end Papers.arxiv_2508_04296
