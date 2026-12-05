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

public import Papers.arxiv_2508_04296.DecZX.AffineDefs

/-!
# State Affine Normal Form (Propositions 10 and 11)

This module completes the theory of affine state normal forms (`main.tex:416-425`):
- `nameDiag_gSpider`, `nameDiag_rSpider`: bending all inputs of a spider around via `nameDiag`.
- `gSpider_zero_eq_sanf`, `rSpider_zero_eq_sanf`, `rSpider_one_eq_sanf`: every affine spider state
  rewrites to a `sanf`.
- `isAffine_nameDiag_eq_sanf`: for every affine diagram `D : n → m`, `nameDiag D` rewrites to a
  `sanf`.
- `prop_sanf`: Proposition 10 (`main.tex:416-418`).
- `prop_interpgaa`: Proposition 11 (`main.tex:422-424`).
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix NNReal

namespace DecZX

open scoped Papers.arxiv_2508_04296.DecZX

namespace DiagramEq

private theorem swapBlockPerm_val (a b : ℕ) (i : Fin (a + b)) :
    (swapBlockPerm a b i).val = if i.val < a then i.val + b else i.val - a :=
  DecZX.swapBlockPerm_val a b i

private theorem swapBlockPerm_symm_val (a b : ℕ) (i : Fin (a + b)) :
    ((swapBlockPerm a b).symm i).val = if i.val < b then i.val + a else i.val - b := by
  have h := swapBlockPerm_val a b ((swapBlockPerm a b).symm i)
  rw [Equiv.apply_symm_apply] at h
  have hi := i.isLt
  have hj := ((swapBlockPerm a b).symm i).isLt
  split_ifs at h ⊢ <;> omega

/-! ### Reducing every affine generator's `nameDiag` to `sanf` -/

theorem nameDiag_zero_in {m : ℕ} (D : DecZX 0 m) : nameDiag D ≋ D :=
  trans (seq_id_left _) (par_empty_right D)

/-- Bending the last input wire of `D : n + 1 → m` around via `cup` yields a diagram
`bendLast D : n → m + 1`. -/
private def bendLast {n m : ℕ} (D : DecZX (n + 1) m) : DecZX n (m + 1) :=
  seq (castDiag (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1) (par (idDiag n) cup))
    (par D wire)

private theorem cup_move_left (n : ℕ) :
    castDiag (Nat.add_zero n) rfl (par (idDiag n) cup) ≋
      seq (castDiag (Nat.zero_add n) rfl (par cup (idDiag n))) (swapBlock 2 n) := by
  have hnat := perm_nat_par (idDiag n) cup
  have hsw := swapBlock_zero_right n
  have hA := seq_cong (trans hnat (seq_cong hsw (refl _))) (refl (swapBlock 2 n))
  have hL : seq (seq (par (idDiag n) cup) (swapBlock n 2)) (swapBlock 2 n) ≋ par (idDiag n) cup :=
    trans (seq_assoc _ _ _) (trans (seq_cong (refl _) (swapBlock_self n 2)) (seq_id_right _))
  have hB := trans (symm hL) hA
  have hC := castDiag_cong (Nat.add_zero n) rfl hB
  rw [castDiag_seq (Nat.add_zero n) rfl rfl,
    castDiag_seq (Nat.add_zero n) (Nat.zero_add n) rfl, castDiag_comp, castDiag_rfl] at hC
  exact trans hC (seq_cong (seq_id_left _) (refl _))

private theorem nameDiag_eq_nameDiag_bendLast {n m : ℕ} (D : DecZX (n + 1) m) :
    nameDiag D ≋
      seq (castDiag rfl (by omega : (m + 1) + n = m + (1 + n)) (nameDiag (bendLast D)))
        (par (idDiag m) (swapBlock 1 n)) := by
  rw [nameDiag_eq_seq, nameDiag_eq_seq]
  unfold bendLast
  have hid : idDiag (n + 1) ≋ par (idDiag n) wire :=
    trans (symm (idDiag_add n 1)) (par_cong (refl _) idDiag_one)
  have htop :
      seq (cupN (n + 1)) (par D (idDiag (n + 1))) ≋
      seq (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN n) cup))
        (seq (midSwapBlock n n 1 1) (par D (par (idDiag n) wire))) :=
    trans (seq_cong (cupN_succ_eq n) (par_cong (refl D) hid)) (seq_assoc _ _ _)
  have hmid :
      seq (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN n) cup)) (midSwapBlock n n 1 1) ≋
      seq (cupN n)
        (seq (par (castDiag (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1)
              (par (idDiag n) cup)) (idDiag n))
          (castDiag (by omega : (n + 1) + (1 + n) = ((n + 1) + 1) + n) rfl
            (par (idDiag (n + 1)) (swapBlock 1 n)))) := by
    have h1 : castDiag (by omega : 0 + 0 = 0) rfl (par (cupN n) cup) ≋
        seq (cupN n) (castDiag (Nat.add_zero (n + n)) rfl (par (idDiag (n + n)) cup)) := by
      have hp : par (cupN n) cup ≋ seq (par (cupN n) empty) (par (idDiag (n + n)) cup) :=
        trans (par_cong (symm (seq_id_right _)) (symm (seq_id_left cup)))
          (symm (interchange _ _ _ _))
      have hc := castDiag_cong (by omega : 0 + 0 = 0) rfl hp
      rw [castDiag_seq (by omega : 0 + 0 = 0) (Nat.add_zero (n + n)) rfl] at hc
      exact trans hc (seq_cong (par_empty_right _) (refl _))
    have hcup_r :
        castDiag (Nat.add_zero (n + n)) rfl (par (idDiag (n + n)) cup) ≋
        seq (par (castDiag (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1)
              (par (idDiag n) cup)) (idDiag n))
          (castDiag (by omega : n + (2 + n) = ((n + 1) + 1) + n)
            (Nat.add_assoc n n 2).symm (par (idDiag n) (swapBlock 2 n))) := by
      have h1' : par (idDiag (n + n)) cup ≋
          castDiag (Nat.add_assoc n n 0).symm (Nat.add_assoc n n 2).symm
            (par (idDiag n) (par (idDiag n) cup)) := by
        have hp := castDiag_cong (Nat.add_assoc n n 0).symm (Nat.add_assoc n n 2).symm
          (par_assoc (idDiag n) (idDiag n) cup)
        rw [castDiag_comp, castDiag_rfl] at hp
        exact trans (par_cong (symm (idDiag_add n n)) (refl cup)) hp
      have h2' : par (idDiag n) (castDiag (Nat.add_zero n) rfl (par (idDiag n) cup)) ≋
          seq (par (idDiag n) (castDiag (Nat.zero_add n) rfl (par cup (idDiag n))))
            (par (idDiag n) (swapBlock 2 n)) :=
        trans (par_cong (refl _) (cup_move_left n))
          (trans (par_cong (symm (seq_id_left (idDiag n))) (refl _)) (symm (interchange _ _ _ _)))
      have hpcA : castDiag (by omega : n + (n + 0) = n + n) rfl
            (par (idDiag n) (par (idDiag n) cup)) =
          par (idDiag n) (castDiag (Nat.add_zero n) rfl (par (idDiag n) cup)) :=
        castDiag_par (rfl : n = n) (rfl : n = n) (Nat.add_zero n) rfl _ _
      have hpcB : castDiag (by omega : n + (0 + n) = n + n) rfl
            (par (idDiag n) (par cup (idDiag n))) =
          par (idDiag n) (castDiag (Nat.zero_add n) rfl (par cup (idDiag n))) :=
        castDiag_par (rfl : n = n) (rfl : n = n) (Nat.zero_add n) rfl _ _
      have ha2 : castDiag (by omega : n + (0 + n) = n + n) rfl
            (par (idDiag n) (par cup (idDiag n))) ≋
          castDiag (by omega : (n + 0) + n = n + n) (Nat.add_assoc n 2 n)
            (par (par (idDiag n) cup) (idDiag n)) := by
        have h := castDiag_cong (by omega : n + (0 + n) = n + n) rfl
          (symm (par_assoc (idDiag n) cup (idDiag n)))
        rw [castDiag_comp] at h; exact h
      have hpcC : castDiag (by omega : (n + 0) + n = n + n)
            (by omega : (n + 2) + n = ((n + 1) + 1) + n)
            (par (par (idDiag n) cup) (idDiag n)) =
          par (castDiag (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1)
            (par (idDiag n) cup)) (idDiag n) :=
        castDiag_par (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1) (rfl : n = n) (rfl : n = n)
          (par (idDiag n) cup) (idDiag n)
      have hc := castDiag_cong (Nat.add_zero (n + n)) rfl h1'
      rw [castDiag_comp] at hc
      have heq : castDiag (by omega : n + (n + 0) = n + n) (Nat.add_assoc n n 2).symm
            (par (idDiag n) (par (idDiag n) cup)) =
          castDiag rfl (Nat.add_assoc n n 2).symm
            (par (idDiag n) (castDiag (Nat.add_zero n) rfl (par (idDiag n) cup))) := by
        rw [← hpcA, castDiag_comp]
      rw [heq] at hc
      have hstep := castDiag_cong rfl (Nat.add_assoc n n 2).symm h2'
      rw [castDiag_seq rfl (by omega : n + (2 + n) = ((n + 1) + 1) + n)
        (Nat.add_assoc n n 2).symm, ← hpcB] at hstep
      have hL_eq : castDiag rfl (by omega : n + (2 + n) = ((n + 1) + 1) + n)
            (castDiag (by omega : n + (0 + n) = n + n) rfl (par (idDiag n) (par cup (idDiag n)))) ≋
          par (castDiag (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1)
            (par (idDiag n) cup)) (idDiag n) := by
        have h := castDiag_cong rfl (by omega : n + (2 + n) = ((n + 1) + 1) + n) ha2
        conv_rhs at h => rw [castDiag_comp, hpcC]
        exact h
      exact trans hc (trans hstep (seq_cong hL_eq (refl _)))
    have hperm_eq :
        seq (castDiag (by omega : n + (2 + n) = ((n + 1) + 1) + n)
              (Nat.add_assoc n n 2).symm (par (idDiag n) (swapBlock 2 n)))
            (midSwapBlock n n 1 1) ≋
        castDiag (by omega : (n + 1) + (1 + n) = ((n + 1) + 1) + n) rfl
          (par (idDiag (n + 1)) (swapBlock 1 n)) := by
      let h_in : n + (2 + n) = ((n + 1) + 1) + n := by omega
      let h1 : ((n + 1) + 1) + n = (n + n) + (1 + 1) := by omega
      let h2 : (n + n) + (1 + 1) = (n + 1) + (n + 1) := by omega
      let h_r : (n + 1) + (1 + n) = ((n + 1) + 1) + n := by omega
      let σ₁ : Equiv.Perm (Fin (((n + 1) + 1) + n)) :=
        (finCongr h_in).symm.trans
          ((sumPerm (1 : Equiv.Perm (Fin n)) (swapBlockPerm 2 n)).trans (finCongr h_in))
      let σ₂ : Equiv.Perm (Fin ((n + n) + (1 + 1))) := midSwapPerm n n 1 1
      let τ : Equiv.Perm (Fin (((n + 1) + 1) + n)) :=
        (finCongr h_r).symm.trans
          ((sumPerm (1 : Equiv.Perm (Fin (n + 1))) (swapBlockPerm 1 n)).trans (finCongr h_r))
      have hP1 : castDiag h_in (Nat.add_assoc n n 2).symm (par (idDiag n) (swapBlock 2 n)) ≋
          castDiag rfl h1 (permDiag σ₁) := by
        have h := trans (par_cong (symm (perm_id n)) (refl (swapBlock 2 n)))
          (permDiag_par_cast (rfl : n = n) (Nat.add_comm 2 n)
            (1 : Equiv.Perm (Fin n)) (swapBlockPerm 2 n))
        have hc := castDiag_cong h_in (Nat.add_assoc n n 2).symm h
        rw [castDiag_comp] at hc
        have hsp : castDiag h_in (by omega : n + (2 + n) = (n + n) + (1 + 1))
              (permDiag (sumPerm (1 : Equiv.Perm (Fin n)) (swapBlockPerm 2 n))) =
            castDiag rfl h1 (castDiag h_in h_in
              (permDiag (sumPerm (1 : Equiv.Perm (Fin n)) (swapBlockPerm 2 n)))) := by
          rw [castDiag_comp]
        rw [hsp, castDiag_permDiag_eq] at hc; exact hc
      have hLHS := trans (seq_cong hP1 (midSwapBlock_eq_permDiag n n 1 1))
        (permDiag_seq_cast h1 h2 σ₁ σ₂)
      have hRHS : castDiag h_r rfl (par (idDiag (n + 1)) (swapBlock 1 n)) ≋
          castDiag rfl (h1.trans h2) (permDiag τ) := by
        have h := trans (par_cong (symm (perm_id (n + 1))) (refl (swapBlock 1 n)))
          (permDiag_par_cast (rfl : n + 1 = n + 1) (Nat.add_comm 1 n)
            (1 : Equiv.Perm (Fin (n + 1))) (swapBlockPerm 1 n))
        have hc := castDiag_cong h_r rfl h
        rw [castDiag_comp] at hc
        have hsp : castDiag h_r (by omega : (n + 1) + (1 + n) = (n + 1) + (n + 1))
              (permDiag (sumPerm (1 : Equiv.Perm (Fin (n + 1))) (swapBlockPerm 1 n))) =
            castDiag rfl (h1.trans h2) (castDiag h_r h_r
              (permDiag (sumPerm (1 : Equiv.Perm (Fin (n + 1))) (swapBlockPerm 1 n)))) := by
          rw [castDiag_comp]
        rw [hsp, castDiag_permDiag_eq] at hc; exact hc
      have hpeq : ((finCongr h1).trans (σ₂.trans (finCongr h1).symm)) * σ₁ = τ := by
        ext i
        have hi : i.val < 2 * n + 2 := by have := i.isLt; omega
        simp only [σ₁, σ₂, τ, Equiv.Perm.mul_apply, Equiv.trans_apply, finCongr_symm,
          finCongr_apply, Fin.val_cast, sumPerm_val, Equiv.Perm.one_apply, midSwapPerm_apply,
          swapBlockPerm_val]
        grind (splits := 20)
      rw [hpeq] at hLHS
      exact trans hLHS (symm hRHS)
    have h2 :=
      trans (seq_cong hcup_r (refl _)) (trans (seq_assoc _ _ _) (seq_cong (refl _) hperm_eq))
    exact trans (seq_cong h1 (refl _)) (trans (seq_assoc _ _ _) (seq_cong (refl _) h2))
  have hpush :
      seq (castDiag (by omega : (n + 1) + (1 + n) = ((n + 1) + 1) + n) rfl
            (par (idDiag (n + 1)) (swapBlock 1 n)))
          (par D (par (idDiag n) wire)) ≋
      seq (castDiag rfl (by omega : (m + 1) + n = m + (1 + n)) (par (par D wire) (idDiag n)))
        (par (idDiag m) (swapBlock 1 n)) := by
    have ha1 := par_assoc D wire (idDiag n)
    have hnat : seq (swapBlock 1 n) (par (idDiag n) wire) ≋
        seq (par wire (idDiag n)) (swapBlock 1 n) := symm (perm_nat_par wire (idDiag n))
    have h1 : seq (par (idDiag (n + 1)) (swapBlock 1 n)) (par D (par (idDiag n) wire)) ≋
        seq (par D (par wire (idDiag n))) (par (idDiag m) (swapBlock 1 n)) := by
      calc seq (par (idDiag (n + 1)) (swapBlock 1 n)) (par D (par (idDiag n) wire))
          ≋ par (seq (idDiag (n + 1)) D) (seq (swapBlock 1 n) (par (idDiag n) wire)) :=
            interchange _ _ _ _
        _ ≋ par (seq D (idDiag m)) (seq (par wire (idDiag n)) (swapBlock 1 n)) :=
            par_cong (trans (seq_id_left D) (symm (seq_id_right D))) hnat
        _ ≋ seq (par D (par wire (idDiag n))) (par (idDiag m) (swapBlock 1 n)) :=
            symm (interchange _ _ _ _)
    have hc := castDiag_cong (by omega : (n + 1) + (1 + n) = ((n + 1) + 1) + n) rfl h1
    rw [castDiag_seq (by omega : (n + 1) + (1 + n) = ((n + 1) + 1) + n) rfl rfl,
      castDiag_seq (by omega : (n + 1) + (1 + n) = ((n + 1) + 1) + n) rfl rfl] at hc
    have hA : castDiag (by omega : (n + 1) + (1 + n) = ((n + 1) + 1) + n) rfl
          (par D (par wire (idDiag n))) ≋
        castDiag rfl (by omega : (m + 1) + n = m + (1 + n)) (par (par D wire) (idDiag n)) := by
      have h := castDiag_cong (by omega : (n + 1) + (1 + n) = ((n + 1) + 1) + n) rfl (symm ha1)
      rw [castDiag_comp] at h; exact h
    exact trans hc (seq_cong hA (refl _))
  have hstep :
      seq (par (castDiag (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1)
            (par (idDiag n) cup)) (idDiag n))
        (castDiag rfl (by omega : (m + 1) + n = m + (1 + n)) (par (par D wire) (idDiag n))) ≋
      castDiag rfl (by omega : (m + 1) + n = m + (1 + n))
        (par (seq (castDiag (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1)
            (par (idDiag n) cup)) (par D wire)) (idDiag n)) := by
    have h1 : seq (par (castDiag (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1)
            (par (idDiag n) cup)) (idDiag n))
          (par (par D wire) (idDiag n)) ≋
        par (seq (castDiag (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1)
            (par (idDiag n) cup)) (par D wire)) (idDiag n) :=
      trans (interchange _ _ _ _) (par_cong (refl _) (seq_id_left _))
    have hc := castDiag_cong rfl (by omega : (m + 1) + n = m + (1 + n)) h1
    rw [castDiag_seq rfl rfl (by omega : (m + 1) + n = m + (1 + n))] at hc
    exact hc
  have hfin :
      seq (cupN n)
        (seq (par (castDiag (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1)
              (par (idDiag n) cup)) (idDiag n))
          (seq (castDiag rfl (by omega : (m + 1) + n = m + (1 + n))
                (par (par D wire) (idDiag n)))
            (par (idDiag m) (swapBlock 1 n)))) ≋
      seq (castDiag rfl (by omega : (m + 1) + n = m + (1 + n))
            (seq (cupN n) (par (seq (castDiag (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1)
                (par (idDiag n) cup)) (par D wire)) (idDiag n))))
        (par (idDiag m) (swapBlock 1 n)) := by
    have h1 := trans (seq_cong (refl (cupN n))
      (trans (symm (seq_assoc _ _ _))
        (seq_cong hstep (refl (par (idDiag m) (swapBlock 1 n)))))) (symm (seq_assoc _ _ _))
    have hcs : seq (cupN n) (castDiag rfl (by omega : (m + 1) + n = m + (1 + n))
          (par (seq (castDiag (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1)
              (par (idDiag n) cup)) (par D wire)) (idDiag n))) =
        castDiag rfl (by omega : (m + 1) + n = m + (1 + n))
          (seq (cupN n) (par (seq (castDiag (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1)
              (par (idDiag n) cup)) (par D wire)) (idDiag n))) :=
      (castDiag_seq rfl rfl (by omega : (m + 1) + n = m + (1 + n)) _ _).symm
    rw [hcs] at h1; exact h1
  calc seq (cupN (n + 1)) (par D (idDiag (n + 1)))
      ≋ seq (seq (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN n) cup))
            (midSwapBlock n n 1 1)) (par D (par (idDiag n) wire)) :=
        trans htop (symm (seq_assoc _ _ _))
    _ ≋ seq (cupN n) (seq (par (castDiag (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1)
              (par (idDiag n) cup)) (idDiag n))
            (seq (castDiag (by omega : (n + 1) + (1 + n) = ((n + 1) + 1) + n) rfl
                  (par (idDiag (n + 1)) (swapBlock 1 n)))
              (par D (par (idDiag n) wire)))) :=
        trans (seq_cong hmid (refl _))
          (trans (seq_assoc _ _ _) (seq_cong (refl _) (seq_assoc _ _ _)))
    _ ≋ seq (cupN n) (seq (par (castDiag (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1)
              (par (idDiag n) cup)) (idDiag n))
            (seq (castDiag rfl (by omega : (m + 1) + n = m + (1 + n))
                  (par (par D wire) (idDiag n)))
              (par (idDiag m) (swapBlock 1 n)))) :=
        seq_cong (refl _) (seq_cong (refl _) hpush)
    _ ≋ seq (castDiag rfl (by omega : (m + 1) + n = m + (1 + n))
            (seq (cupN n) (par (seq (castDiag (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1)
                (par (idDiag n) cup)) (par D wire)) (idDiag n))))
          (par (idDiag m) (swapBlock 1 n)) := hfin

private theorem bendLast_of_perm_inv {n m : ℕ} (D : DecZX (n + 1) m)
    (hpin : ∀ σ : Equiv.Perm (Fin (n + 1)), seq (permDiag σ) D ≋ D) :
    bendLast D ≋
      seq (castDiag (Nat.zero_add n) (by omega : 2 + n = 1 + (n + 1)) (par cup (idDiag n)))
        (seq (par wire D) (swapBlock 1 m)) := by
  unfold bendLast
  have hL : castDiag (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1) (par (idDiag n) cup) ≋
      seq (castDiag (Nat.zero_add n) (by omega : 2 + n = 1 + (n + 1)) (par cup (idDiag n)))
        (seq (castDiag (by omega : 2 + n = 1 + (n + 1)) (by omega : 2 + n = 1 + (n + 1))
              (par swap (idDiag n)))
          (castDiag (by omega : 2 + n = 1 + (n + 1)) (by omega : n + 2 = (n + 1) + 1)
            (swapBlock 2 n))) := by
    have hcup_s : par cup (idDiag n) ≋ seq (par cup (idDiag n)) (par swap (idDiag n)) :=
      trans (par_cong (symm cup_symm) (symm (seq_id_right (idDiag n)))) (symm (interchange _ _ _ _))
    have hc := castDiag_cong rfl (by omega : n + 2 = (n + 1) + 1) (cup_move_left n)
    rw [castDiag_comp, castDiag_seq rfl (by omega : 2 + n = 1 + (n + 1))
      (by omega : n + 2 = (n + 1) + 1), castDiag_comp] at hc
    have hc2 := castDiag_cong (Nat.zero_add n) (by omega : 2 + n = 1 + (n + 1)) hcup_s
    rw [castDiag_seq (Nat.zero_add n) (by omega : 2 + n = 1 + (n + 1))
      (by omega : 2 + n = 1 + (n + 1))] at hc2
    exact trans hc (trans (seq_cong hc2 (refl _)) (seq_assoc _ _ _))
  have hperm_in :
      seq (castDiag (by omega : 2 + n = 1 + (n + 1)) (by omega : 2 + n = 1 + (n + 1))
            (par swap (idDiag n)))
          (castDiag (by omega : 2 + n = 1 + (n + 1)) (by omega : n + 2 = (n + 1) + 1)
            (swapBlock 2 n)) ≋
      seq (par wire (permDiag (swapBlockPerm n 1).symm)) (swapBlock 1 (n + 1)) := by
    let h1 : 2 + n = 1 + (n + 1) := by omega
    let h2 : 1 + (n + 1) = (n + 1) + 1 := by omega
    let σ0 : Equiv.Perm (Fin (1 + (n + 1))) :=
      (finCongr h1).symm.trans
        ((sumPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin n))).trans (finCongr h1))
    let σL : Equiv.Perm (Fin (1 + (n + 1))) :=
      (finCongr h1).symm.trans ((swapBlockPerm 2 n).trans (finCongr h1))
    let σ1 : Equiv.Perm (Fin (1 + (n + 1))) :=
      sumPerm (1 : Equiv.Perm (Fin 1)) (swapBlockPerm n 1).symm
    let σ2 : Equiv.Perm (Fin (1 + (n + 1))) := swapBlockPerm 1 (n + 1)
    have hP0 : castDiag h1 h1 (par swap (idDiag n)) ≋ permDiag σ0 := by
      have hp : par swap (idDiag n) ≋
          permDiag (sumPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin n))) :=
        trans (par_cong (symm perm_swap) (symm (perm_id n))) (perm_par _ _)
      have hc := castDiag_cong h1 h1 hp
      rw [castDiag_permDiag_eq] at hc; exact hc
    have hPL : castDiag h1 (by omega : n + 2 = (n + 1) + 1) (swapBlock 2 n) =
        castDiag rfl h2 (permDiag σL) := by
      rw [swapBlock_eq_permDiag]
      rw [castDiag_comp]
      have hsp : castDiag h1 (by omega : 2 + n = (n + 1) + 1) (permDiag (swapBlockPerm 2 n)) =
          castDiag rfl h2 (castDiag h1 h1 (permDiag (swapBlockPerm 2 n))) := by rw [castDiag_comp]
      rw [hsp, castDiag_permDiag_eq]
    have hLHS : seq (castDiag h1 h1 (par swap (idDiag n)))
          (castDiag h1 (by omega : n + 2 = (n + 1) + 1) (swapBlock 2 n)) ≋
        castDiag rfl h2 (permDiag (σL * σ0)) := by
      rw [hPL]
      exact trans (seq_cong hP0 (refl _)) (permDiag_seq_cast rfl h2 σ0 σL)
    have hRHS : seq (par wire (permDiag (swapBlockPerm n 1).symm)) (swapBlock 1 (n + 1)) ≋
        castDiag rfl h2 (permDiag (σ2 * σ1)) := by
      have hp1 : par wire (permDiag (swapBlockPerm n 1).symm) ≋ permDiag σ1 :=
        trans (par_cong (trans (symm idDiag_one) (symm (perm_id 1))) (refl _)) (perm_par _ _)
      exact trans (seq_cong hp1 (refl _)) (permDiag_seq_cast rfl h2 σ1 σ2)
    have heq : σL * σ0 = σ2 * σ1 := by
      ext i
      have hi : i.val < n + 2 := by have := i.isLt; omega
      have hsw2 : ∀ x : Fin 2, (Equiv.swap (0 : Fin 2) 1 x).val = 1 - x.val := by decide
      simp only [σL, σ0, σ1, σ2, Equiv.Perm.mul_apply, Equiv.trans_apply, finCongr_symm,
        finCongr_apply, Fin.val_cast, sumPerm_val, Equiv.Perm.one_apply, swapBlockPerm_val,
        swapBlockPerm_symm_val, hsw2]
      grind (splits := 20)
    rw [heq] at hLHS
    exact trans hLHS (symm hRHS)
  calc seq (castDiag (Nat.add_zero n) (by omega : n + 2 = (n + 1) + 1) (par (idDiag n) cup))
          (par D wire)
      ≋ seq (castDiag (Nat.zero_add n) (by omega : 2 + n = 1 + (n + 1)) (par cup (idDiag n)))
          (seq (par wire (permDiag (swapBlockPerm n 1).symm))
            (seq (swapBlock 1 (n + 1)) (par D wire))) :=
        trans (seq_cong hL (refl _))
          (trans (seq_assoc _ _ _) (seq_cong (refl _)
            (trans (seq_cong hperm_in (refl _)) (seq_assoc _ _ _))))
    _ ≋ seq (castDiag (Nat.zero_add n) (by omega : 2 + n = 1 + (n + 1)) (par cup (idDiag n)))
          (seq (par wire (permDiag (swapBlockPerm n 1).symm)) (seq (par wire D) (swapBlock 1 m))) :=
        seq_cong (refl _) (seq_cong (refl _) (symm (perm_nat_par wire D)))
    _ ≋ seq (castDiag (Nat.zero_add n) (by omega : 2 + n = 1 + (n + 1)) (par cup (idDiag n)))
          (seq (par wire D) (swapBlock 1 m)) := by
        refine seq_cong (refl _) (trans (symm (seq_assoc _ _ _)) (seq_cong ?_ (refl _)))
        exact trans (interchange _ _ _ _)
          (par_cong (seq_wire_left wire) (hpin (swapBlockPerm n 1).symm))

private theorem bendLast_gSpider (n m : ℕ) (μ : ℝ≥0) :
    bendLast (gSpider (n + 1) m μ) ≋ gSpider n (m + 1) μ := by
  have h1 := bendLast_of_perm_inv (gSpider (n + 1) m μ) (gSpider_perm_in μ)
  have hsw : seq (par wire (gSpider (n + 1) m μ)) (swapBlock 1 m) =
      seq (castDiag rfl (by omega : 1 + m = m + 1) (par wire (gSpider (n + 1) m μ)))
        (castDiag (by omega : 1 + m = m + 1) rfl (swapBlock 1 m)) := by
    rw [seq_castDiag_mid (by omega : 1 + m = m + 1), castDiag_comp, castDiag_rfl]
  rw [hsw] at h1
  have h2 : seq (gSpider n (m + 1) μ)
        (castDiag (by omega : 1 + m = m + 1) rfl (swapBlock 1 m)) ≋ gSpider n (m + 1) μ := by
    rw [swapBlock_eq_permDiag, castDiag_comp]
    have h : ∀ (k : ℕ) (hk : k = m + 1) (τ : Equiv.Perm (Fin k)),
        seq (gSpider n (m + 1) μ) (castDiag hk hk (permDiag τ)) ≋ gSpider n (m + 1) μ := by
      intro k hk τ; subst hk; exact gSpider_perm_out μ τ
    exact h (1 + m) (by omega) (swapBlockPerm 1 m)
  exact trans h1
    (trans (symm (seq_assoc _ _ _)) (trans (seq_cong (gSpider_cup_bend n m μ) (refl _)) h2))

private theorem bendLast_rSpider (n m : ℕ) (p : Prob) :
    bendLast (rSpider (n + 1) m p) ≋ rSpider n (m + 1) p := by
  have h1 := bendLast_of_perm_inv (rSpider (n + 1) m p) (rSpider_perm_in p)
  have hsw : seq (par wire (rSpider (n + 1) m p)) (swapBlock 1 m) =
      seq (castDiag rfl (by omega : 1 + m = m + 1) (par wire (rSpider (n + 1) m p)))
        (castDiag (by omega : 1 + m = m + 1) rfl (swapBlock 1 m)) := by
    rw [seq_castDiag_mid (by omega : 1 + m = m + 1), castDiag_comp, castDiag_rfl]
  rw [hsw] at h1
  have h2 : seq (rSpider n (m + 1) p)
        (castDiag (by omega : 1 + m = m + 1) rfl (swapBlock 1 m)) ≋ rSpider n (m + 1) p := by
    rw [swapBlock_eq_permDiag, castDiag_comp]
    have h : ∀ (k : ℕ) (hk : k = m + 1) (τ : Equiv.Perm (Fin k)),
        seq (rSpider n (m + 1) p) (castDiag hk hk (permDiag τ)) ≋ rSpider n (m + 1) p := by
      intro k hk τ; subst hk; exact rSpider_perm_out p τ
    exact h (1 + m) (by omega) (swapBlockPerm 1 m)
  exact trans h1
    (trans (symm (seq_assoc _ _ _)) (trans (seq_cong (rSpider_cup_bend n m p) (refl _)) h2))

theorem nameDiag_gSpider (n m : ℕ) (μ : ℝ≥0) :
    nameDiag (gSpider n m μ) ≋ gSpider 0 (m + n) μ := by
  induction n generalizing m with
  | zero => exact nameDiag_zero_in (gSpider 0 m μ)
  | succ n ih =>
    have h1 := nameDiag_eq_nameDiag_bendLast (gSpider (n + 1) m μ)
    have h2 : nameDiag (bendLast (gSpider (n + 1) m μ)) ≋ gSpider 0 ((m + 1) + n) μ :=
      trans ((prop_mapstate _ _).1.mp (bendLast_gSpider n m μ)) (ih (m + 1))
    have h3 : castDiag rfl (by omega : (m + 1) + n = m + (1 + n)) (gSpider 0 ((m + 1) + n) μ) =
        castDiag rfl (by omega : m + (n + 1) = m + (1 + n)) (gSpider 0 (m + (n + 1)) μ) := by
      have h : ∀ {a b : ℕ} (ha : a = m + (1 + n)) (hb : b = m + (1 + n)),
          castDiag rfl ha (gSpider 0 a μ) = castDiag rfl hb (gSpider 0 b μ) := by
        intro a b ha hb; subst ha; subst hb; rfl
      exact h _ _
    have h4 : seq (castDiag rfl (by omega : m + (n + 1) = m + (1 + n)) (gSpider 0 (m + (n + 1)) μ))
          (par (idDiag m) (swapBlock 1 n)) ≋ gSpider 0 (m + (n + 1)) μ := by
      have hp : par (idDiag m) (swapBlock 1 n) ≋
          castDiag rfl (by omega : m + (1 + n) = m + (n + 1))
            (permDiag (sumPerm (1 : Equiv.Perm (Fin m)) (swapBlockPerm 1 n))) :=
        trans (par_cong (symm (perm_id m)) (refl _))
          (permDiag_par_cast rfl (Nat.add_comm 1 n) _ _)
      have hs := seq_cong (refl (castDiag rfl (by omega : m + (n + 1) = m + (1 + n))
        (gSpider 0 (m + (n + 1)) μ))) hp
      have hmid_eq :
          seq (castDiag rfl (by omega : m + (n + 1) = m + (1 + n)) (gSpider 0 (m + (n + 1)) μ))
            (castDiag rfl (by omega : m + (1 + n) = m + (n + 1))
              (permDiag (sumPerm (1 : Equiv.Perm (Fin m)) (swapBlockPerm 1 n)))) =
          seq (gSpider 0 (m + (n + 1)) μ)
            (castDiag (by omega : m + (1 + n) = m + (n + 1))
              (by omega : m + (1 + n) = m + (n + 1))
              (permDiag (sumPerm (1 : Equiv.Perm (Fin m)) (swapBlockPerm 1 n)))) := by
        rw [seq_castDiag_mid (by omega : m + (n + 1) = m + (1 + n)), castDiag_comp]
      rw [hmid_eq] at hs
      have h : ∀ (k : ℕ) (hk : k = m + (n + 1)) (τ : Equiv.Perm (Fin k)),
          seq (gSpider 0 (m + (n + 1)) μ) (castDiag hk hk (permDiag τ)) ≋
            gSpider 0 (m + (n + 1)) μ := by
        intro k hk τ; subst hk; exact gSpider_perm_out μ τ
      exact trans hs (h (m + (1 + n)) (by omega) _)
    exact trans h1 (trans (seq_cong (by rw [← h3]; exact castDiag_cong rfl _ h2) (refl _)) h4)

theorem nameDiag_rSpider (n m : ℕ) (p : Prob) :
    nameDiag (rSpider n m p) ≋ rSpider 0 (m + n) p := by
  induction n generalizing m with
  | zero => exact nameDiag_zero_in (rSpider 0 m p)
  | succ n ih =>
    have h1 := nameDiag_eq_nameDiag_bendLast (rSpider (n + 1) m p)
    have h2 : nameDiag (bendLast (rSpider (n + 1) m p)) ≋ rSpider 0 ((m + 1) + n) p :=
      trans ((prop_mapstate _ _).1.mp (bendLast_rSpider n m p)) (ih (m + 1))
    have h3 : castDiag rfl (by omega : (m + 1) + n = m + (1 + n)) (rSpider 0 ((m + 1) + n) p) =
        castDiag rfl (by omega : m + (n + 1) = m + (1 + n)) (rSpider 0 (m + (n + 1)) p) := by
      have h : ∀ {a b : ℕ} (ha : a = m + (1 + n)) (hb : b = m + (1 + n)),
          castDiag rfl ha (rSpider 0 a p) = castDiag rfl hb (rSpider 0 b p) := by
        intro a b ha hb; subst ha; subst hb; rfl
      exact h _ _
    have h4 : seq (castDiag rfl (by omega : m + (n + 1) = m + (1 + n)) (rSpider 0 (m + (n + 1)) p))
          (par (idDiag m) (swapBlock 1 n)) ≋ rSpider 0 (m + (n + 1)) p := by
      have hp : par (idDiag m) (swapBlock 1 n) ≋
          castDiag rfl (by omega : m + (1 + n) = m + (n + 1))
            (permDiag (sumPerm (1 : Equiv.Perm (Fin m)) (swapBlockPerm 1 n))) :=
        trans (par_cong (symm (perm_id m)) (refl _))
          (permDiag_par_cast rfl (Nat.add_comm 1 n) _ _)
      have hs := seq_cong (refl (castDiag rfl (by omega : m + (n + 1) = m + (1 + n))
        (rSpider 0 (m + (n + 1)) p))) hp
      have hmid_eq :
          seq (castDiag rfl (by omega : m + (n + 1) = m + (1 + n)) (rSpider 0 (m + (n + 1)) p))
            (castDiag rfl (by omega : m + (1 + n) = m + (n + 1))
              (permDiag (sumPerm (1 : Equiv.Perm (Fin m)) (swapBlockPerm 1 n)))) =
          seq (rSpider 0 (m + (n + 1)) p)
            (castDiag (by omega : m + (1 + n) = m + (n + 1))
              (by omega : m + (1 + n) = m + (n + 1))
              (permDiag (sumPerm (1 : Equiv.Perm (Fin m)) (swapBlockPerm 1 n)))) := by
        rw [seq_castDiag_mid (by omega : m + (n + 1) = m + (1 + n)), castDiag_comp]
      rw [hmid_eq] at hs
      have h : ∀ (k : ℕ) (hk : k = m + (n + 1)) (τ : Equiv.Perm (Fin k)),
          seq (rSpider 0 (m + (n + 1)) p) (castDiag hk hk (permDiag τ)) ≋
            rSpider 0 (m + (n + 1)) p := by
        intro k hk τ; subst hk; exact rSpider_perm_out p τ
      exact trans hs (h (m + (1 + n)) (by omega) _)
    exact trans h1 (trans (seq_cong (by rw [← h3]; exact castDiag_cong rfl _ h2) (refl _)) h4)

theorem gSpider_zero_eq_sanf :
    ∀ k : ℕ, ∃ (d : ℕ) (s : ℝ≥0) (A : Matrix (Fin k) (Fin d) (ZMod 2)) (x : QubitBasis k),
      gSpider 0 k 1 ≋ sanf s A x
  | 0 => ⟨0, 1, 0, 0, by
      rw [sanf_eq_scaleDiag]
      have h0 : gSpider 0 0 1 ≋ empty := by
        have h := gSpider_zero_zero 1
        have hsc : ((1 : ℝ≥0) + 1) / 2 = 1 := by norm_num
        rw [hsc] at h; exact trans h scalar_one
      have hR : scaleDiag 1 (seq (gUniform 0) (seq (matArrow (0 : Matrix (Fin 0) (Fin 0) (ZMod 2)))
          (rShift (0 : QubitBasis 0)))) ≋ empty := by
        have hgu : gUniform 0 ≋ empty := gUniform_zero_eq
        exact trans (scaleDiag_one _)
          (trans (seq_cong hgu (seq_id_left empty)) (seq_id_left empty))
      exact trans h0 (symm hR)⟩
  | k + 1 => by
    refine ⟨1, (2 : ℝ≥0)⁻¹, Matrix.of fun _ _ ↦ 1, 0, ?_⟩
    have hones : ∀ m : ℕ,
        seq (gSpider 0 1 1)
          (matArrow (Matrix.of fun _ _ ↦ 1 : Matrix (Fin (m + 1)) (Fin 1) (ZMod 2))) ≋
        gSpider 0 (m + 1) 1 := by
      intro m
      induction m with
      | zero =>
        have h1 : (Matrix.of fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) = 1 := by
          ext i j; fin_cases i; fin_cases j; simp
        rw [h1]
        exact trans (seq_cong (refl _) (matArrow_one 1)) (seq_id_right _)
      | succ m ih =>
        have hne1 : (splitBasis 0 1 (fun _ : Fin 1 ↦ (1 : ZMod 2))).2 0 ≠ 0 := by
          rw [splitBasis_apply_snd]; decide
        have hrow : matArrowRow (fun _ : Fin 1 ↦ (1 : ZMod 2)) ≋ wire := by
          rw [matArrowRow_succ_one _ hne1]; exact rSpider_xor_zero_left
        have hstep :
            seq (gSpider 0 (m + 1) 1)
              (castDiag rfl (by omega : m + 2 = (m + 1) + 1) (par (idDiag m) (gSpider 1 2 1))) ≋
            gSpider 0 (m + 2) 1 := by
          have hf := f1 0 m 0 2 1 1
          rw [mul_one] at hf
          have hc := castDiag_cong (Nat.add_zero 0) (by omega : m + 2 = (m + 1) + 1) hf
          rw [castDiag_seq (Nat.add_zero 0) (Nat.add_zero (m + 1))
            (by omega : m + 2 = (m + 1) + 1), castDiag_comp] at hc
          have hcg : castDiag (Nat.add_zero 0) (by omega : m + 2 = (m + 1) + 1)
              (gSpider (0 + 0) (m + 2) 1) = gSpider 0 (m + 2) 1 := by
            have h : ∀ {a : ℕ} (ha : a = (m + 1) + 1),
                castDiag rfl ha (gSpider 0 a 1) = gSpider 0 ((m + 1) + 1) 1 := by
              intro a ha; subst ha; rfl
            exact h _
          rw [hcg] at hc
          exact trans (seq_cong (symm (par_empty_right _)) (refl _)) hc
        let M : Matrix (Fin ((m + 1) + 1)) (Fin (m + 1)) (ZMod 2) :=
          stackRows (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2))
            (Matrix.of fun _ j ↦ if j = Fin.last m then 1 else 0)
        have hM_mul : M * (Matrix.of fun _ _ ↦ 1 : Matrix (Fin (m + 1)) (Fin 1) (ZMod 2)) =
            (Matrix.of fun _ _ ↦ 1 : Matrix (Fin ((m + 1) + 1)) (Fin 1) (ZMod 2)) := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, M, stackRows_apply]
          by_cases hi : i.val < m + 1
          · simp only [hi, ↓reduceDIte, Matrix.one_apply]
            rw [Finset.sum_eq_single ⟨i.val, hi⟩]
            · simp
            · intro l _ hl; simp [Ne.symm hl]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp only [hi, ↓reduceDIte]
            rw [Finset.sum_eq_single (Fin.last m)]
            · simp
            · intro l _ hl; simp [hl]
            · intro h; exact (h (Finset.mem_univ _)).elim
        have hM_diag : matArrow M ≋
            castDiag rfl (by omega : m + 2 = (m + 1) + 1) (par (idDiag m) (gSpider 1 2 1)) := by
          have hM_blk : M =
              (blockDiag (1 : Matrix (Fin m) (Fin m) (ZMod 2))
                (Matrix.of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 1) (ZMod 2))).reindex
                (finCongr (by omega : m + 2 = (m + 1) + 1)) (Equiv.refl _) := by
            ext i j
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
              Equiv.refl_apply, finCongr_symm, finCongr_apply, M, stackRows_apply, blockDiag_apply,
              Matrix.of_apply, Fin.val_cast]
            by_cases hi : i.val < m + 1
            · by_cases hi2 : i.val < m
              · simp only [hi, hi2, ↓reduceDIte, Matrix.one_apply]
                by_cases hj : j.val < m
                · simp only [hj, ↓reduceDIte, Fin.val_cast]
                  have hiff : (⟨i.val, hi⟩ : Fin (m + 1)) = j ↔
                      (⟨i.val, hi2⟩ : Fin m) = ⟨j.val, hj⟩ := by simp [Fin.ext_iff]
                  by_cases h : (⟨i.val, hi⟩ : Fin (m + 1)) = j
                  · simp [h, hiff.mp h]
                  · have h' : (⟨i.val, hi2⟩ : Fin m) ≠ ⟨j.val, hj⟩ := fun hx ↦ h (hiff.mpr hx)
                    simp [h, h']
                · simp only [hj, ↓reduceDIte]
                  have hne : (⟨i.val, hi⟩ : Fin (m + 1)) ≠ j := fun h ↦ by
                    have := congrArg Fin.val h; dsimp at this; omega
                  simp [hne]
              · simp only [hi, hi2, ↓reduceDIte, Matrix.one_apply]
                by_cases hj : j.val < m
                · simp only [hj, ↓reduceDIte]
                  have hne : (⟨i.val, hi⟩ : Fin (m + 1)) ≠ j := fun h ↦ by
                    have := congrArg Fin.val h; dsimp at this; omega
                  simp [hne]
                · simp only [hj, ↓reduceDIte]
                  have heq : (⟨i.val, hi⟩ : Fin (m + 1)) = j :=
                    Fin.ext (by have := j.isLt; dsimp; omega)
                  simp [heq]
            · have hi2 : ¬ i.val < m := by omega
              simp only [hi, hi2, ↓reduceDIte]
              by_cases hj : j.val < m
              · simp only [hj, ↓reduceDIte]
                have hne : j ≠ Fin.last m := fun h ↦ by
                  have := congrArg Fin.val h; simp at this; omega
                simp [hne]
              · simp only [hj, ↓reduceDIte]
                have heq : j = Fin.last m := Fin.ext (by have := j.isLt; simp; omega)
                simp [heq]
          have h21 : matArrow (Matrix.of fun _ _ ↦ 1 : Matrix (Fin 2) (Fin 1) (ZMod 2)) ≋
              gSpider 1 2 1 := by
            rw [matArrow_succ]
            have h11 :
                matArrow (Matrix.of fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) ≋ wire := by
              have heq : (Matrix.of fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) = 1 := by
                ext i j; fin_cases i; fin_cases j; simp
              rw [heq]; exact trans (matArrow_one 1) idDiag_one
            exact trans (seq_cong gCopy_one_eq (par_cong h11 hrow))
              (trans (seq_cong (refl _) par_wire_wire) (seq_id_right _))
          rw [hM_blk]
          exact trans (matArrow_reindex (by omega : m + 2 = (m + 1) + 1) rfl _)
            (castDiag_cong rfl _ (trans (matArrow_par _ _) (par_cong (matArrow_one m) h21)))
        calc seq (gSpider 0 1 1)
                (matArrow (Matrix.of fun _ _ ↦ 1 : Matrix (Fin (m + 2)) (Fin 1) (ZMod 2)))
            ≋ seq (gSpider 0 1 1)
                (seq (matArrow (Matrix.of fun _ _ ↦ 1 : Matrix (Fin (m + 1)) (Fin 1) (ZMod 2)))
                  (matArrow M)) :=
              seq_cong (refl _) (by rw [← hM_mul]; exact symm (matArrow_mul M _))
          _ ≋ seq (seq (gSpider 0 1 1)
                  (matArrow (Matrix.of fun _ _ ↦ 1 : Matrix (Fin (m + 1)) (Fin 1) (ZMod 2))))
                (castDiag rfl (by omega : m + 2 = (m + 1) + 1) (par (idDiag m) (gSpider 1 2 1))) :=
              trans (symm (seq_assoc _ _ _)) (seq_cong (refl _) hM_diag)
          _ ≋ seq (gSpider 0 (m + 1) 1)
                (castDiag rfl (by omega : m + 2 = (m + 1) + 1) (par (idDiag m) (gSpider 1 2 1))) :=
              seq_cong ih (refl _)
          _ ≋ gSpider 0 (m + 2) 1 := hstep
    rw [sanf_eq_scaleDiag]
    have hgu1 : scaleDiag (2 : ℝ≥0)⁻¹ (gUniform 1) ≋ gSpider 0 1 1 := by
      have hsc : ((2 : ℝ≥0)⁻¹ * 2) = 1 := inv_mul_cancel₀ (by norm_num)
      exact trans (scaleDiag_cong _ gUniform_one_eq)
        (trans (scaleDiag_mul _ _ _) (by rw [hsc]; exact scaleDiag_one _))
    exact symm (by
      calc scaleDiag (2 : ℝ≥0)⁻¹
              (seq (gUniform 1)
                (seq (matArrow (Matrix.of fun _ _ ↦ 1 : Matrix (Fin (k + 1)) (Fin 1) (ZMod 2)))
                  (rShift (0 : QubitBasis (k + 1)))))
          ≋ seq (scaleDiag (2 : ℝ≥0)⁻¹ (gUniform 1))
              (seq (matArrow (Matrix.of fun _ _ ↦ 1 : Matrix (Fin (k + 1)) (Fin 1) (ZMod 2)))
                (rShift (0 : QubitBasis (k + 1)))) := symm (scaleDiag_seq_left _ _ _)
        _ ≋ seq (gSpider 0 1 1)
              (matArrow (Matrix.of fun _ _ ↦ 1 : Matrix (Fin (k + 1)) (Fin 1) (ZMod 2))) :=
            seq_cong hgu1 (trans (seq_cong (refl _) (rShift_zero _)) (seq_id_right _))
        _ ≋ gSpider 0 (k + 1) 1 := hones k)

theorem rSpider_zero_eq_sanf :
    ∀ k : ℕ, ∃ (d : ℕ) (s : ℝ≥0) (A : Matrix (Fin k) (Fin d) (ZMod 2)) (x : QubitBasis k),
      rSpider 0 k Prob.zero ≋ sanf s A x
  | 0 => ⟨0, 2, 0, 0, by
      rw [sanf_eq_scaleDiag]
      have h0 : rSpider 0 0 Prob.zero ≋ scalar 2 := by
        have h := rSpider_zero_zero Prob.zero
        simp only [Prob.compl_zero, Prob.one_val, mul_one] at h; exact h
      have hR : scaleDiag 2 (seq (gUniform 0) (seq (matArrow (0 : Matrix (Fin 0) (Fin 0) (ZMod 2)))
          (rShift (0 : QubitBasis 0)))) ≋ scalar 2 := by
        have hgu : gUniform 0 ≋ empty := gUniform_zero_eq
        exact trans (scaleDiag_cong 2
            (trans (seq_cong hgu (seq_id_left empty)) (seq_id_left empty)))
          (scaleDiag_empty 2)
      exact trans h0 (symm hR)⟩
  | 1 => ⟨0, 1, 0, 0, by
      rw [sanf_eq_scaleDiag]
      have h0 : rSpider 0 1 Prob.zero ≋
          seq (gUniform 0) (matArrow (0 : Matrix (Fin 1) (Fin 0) (ZMod 2))) := by
        have hgu : gUniform 0 ≋ empty := gUniform_zero_eq
        have hM : matArrow (0 : Matrix (Fin 1) (Fin 0) (ZMod 2)) ≋ rSpider 0 1 Prob.zero := by
          rw [matArrow_succ]
          exact trans (seq_id_left _) (par_empty_left _)
        exact symm (trans (seq_cong hgu hM) (seq_id_left _))
      exact trans h0 (symm (trans (scaleDiag_one _)
        (seq_cong (refl _) (trans (seq_cong (refl _) (rShift_zero 1)) (seq_id_right _)))))⟩
  | k + 2 => by
    obtain ⟨d, s, A, x, ih⟩ := rSpider_zero_eq_sanf (k + 1)
    obtain ⟨d2, s2, A2, x2, hcup⟩ := gSpider_zero_eq_sanf 2
    have hr2 : rSpider 0 2 Prob.zero ≋ sanf s2 A2 x2 :=
      trans rSpider_zero_two_zero_eq_cup (trans (symm gSpider_zero_two_one_eq_cup) hcup)
    let M_xor : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of fun _ _ ↦ 1
    have hM_xor : matArrow M_xor ≋ rSpider 2 1 Prob.zero := by
      have hne2 : (splitBasis 1 1 (fun _ : Fin 2 ↦ (1 : ZMod 2))).2 0 ≠ 0 := by
        rw [splitBasis_apply_snd]; decide
      have hne1 : (splitBasis 0 1 (fun _ : Fin 1 ↦ (1 : ZMod 2))).2 0 ≠ 0 := by
        rw [splitBasis_apply_snd]; decide
      have hsp : (splitBasis 1 1 (fun _ : Fin 2 ↦ (1 : ZMod 2))).1 = (fun _ : Fin 1 ↦ 1) := by
        funext i; rw [splitBasis_apply_fst]
      have hrow : matArrowRow (fun _ : Fin 2 ↦ (1 : ZMod 2)) ≋ rSpider 2 1 Prob.zero := by
        rw [matArrowRow_succ_one _ hne2, hsp]
        have h1 : matArrowRow (fun _ : Fin 1 ↦ (1 : ZMod 2)) ≋ wire := by
          rw [matArrowRow_succ_one _ hne1]; exact rSpider_xor_zero_left
        exact trans (seq_cong (par_cong h1 (refl wire)) (refl _))
          (trans (seq_cong par_wire_wire (refl _)) (seq_id_left _))
      rw [matArrow_succ]
      have hp : par (gDiscard 2) (rSpider 2 1 Prob.zero) ≋
          seq (par (gDiscard 2) (idDiag 2)) (par empty (rSpider 2 1 Prob.zero)) :=
        trans (par_cong (symm (seq_id_right _)) (symm (seq_id_left _)))
          (symm (interchange _ _ _ _))
      have hc := castDiag_cong rfl (Nat.zero_add 1) hp
      rw [castDiag_seq rfl (Nat.zero_add 2) (Nat.zero_add 1)] at hc
      exact trans (seq_cong (refl _) (par_cong (refl _) hrow))
        (trans (seq_cong (refl _) hc) (trans (symm (seq_assoc _ _ _))
          (trans (seq_cong (gCopy_gDiscard_left 2) (par_empty_left _)) (seq_id_left _))))
    have hfuse :
        seq (castDiag (by omega : 0 + 0 = 0) (by omega : (k + 1) + 2 = (k + 2) + 1)
              (par (rSpider 0 (k + 1) Prob.zero) (rSpider 0 2 Prob.zero)))
          (castDiag rfl (by omega : (k + 1) + 1 = k + 2)
            (par (par (idDiag k) (rSpider 2 1 Prob.zero)) wire)) ≋
        rSpider 0 (k + 2) Prob.zero := by
      have hr12 : seq (castDiag (Nat.add_zero 1) (by omega : 1 + 2 = 2 + 1)
            (par wire (rSpider 0 2 Prob.zero)))
          (par (rSpider 2 1 Prob.zero) wire) ≋ rSpider 1 2 Prob.zero := by
        have hf := f2 0 1 1 1 Prob.zero Prob.zero
        rw [Prob.xor_zero] at hf
        have hsw : seq (castDiag (Nat.zero_add 1) rfl (par (rSpider 0 2 Prob.zero) wire))
            (castDiag (by omega : 1 + 2 = 2 + 1) rfl (par wire (rSpider 2 1 Prob.zero))) ≋
            rSpider 1 2 Prob.zero := by
          have hc := castDiag_cong (Nat.zero_add 1) rfl hf
          rw [castDiag_seq (Nat.zero_add 1) rfl rfl] at hc
          exact trans (seq_cong (castDiag_cong _ rfl (par_cong (refl _) (symm idDiag_one)))
            (castDiag_cong _ rfl (par_cong (symm idDiag_one) (refl _)))) hc
        have hnat1 := perm_nat_par wire (rSpider 0 2 Prob.zero)
        have hnat2 := perm_nat_par wire (rSpider 2 1 Prob.zero)
        have hsw10 := swapBlock_zero_right 1
        have htop : castDiag (Nat.add_zero 1) (by omega : 1 + 2 = 2 + 1)
              (par wire (rSpider 0 2 Prob.zero)) ≋
            seq (castDiag (Nat.zero_add 1) rfl (par (rSpider 0 2 Prob.zero) wire))
              (castDiag rfl (by omega : 1 + 2 = 2 + 1) (swapBlock 2 1)) := by
          have h1 := seq_cong (trans hnat1 (seq_cong hsw10 (refl _))) (refl (swapBlock 2 1))
          have h2 : seq (seq (par wire (rSpider 0 2 Prob.zero)) (swapBlock 1 2)) (swapBlock 2 1) ≋
              par wire (rSpider 0 2 Prob.zero) :=
            trans (seq_assoc _ _ _)
              (trans (seq_cong (refl _) (swapBlock_self 1 2)) (seq_id_right _))
          have h3 := castDiag_cong (Nat.add_zero 1) (by omega : 1 + 2 = 2 + 1) (trans (symm h2) h1)
          rw [castDiag_seq (Nat.add_zero 1) (rfl : 2 + 1 = 2 + 1) (by omega : 1 + 2 = 2 + 1),
            castDiag_seq (Nat.add_zero 1) (Nat.zero_add 1) (rfl : 2 + 1 = 2 + 1),
            castDiag_comp, castDiag_rfl] at h3
          exact trans h3 (seq_cong (seq_id_left _) (refl _))
        have hr02_sw : seq (par (rSpider 0 2 Prob.zero) wire) (par swap wire) ≋
            par (rSpider 0 2 Prob.zero) wire :=
          trans (interchange _ _ _ _) (par_cong
            (trans (seq_cong (refl _) (symm perm_swap)) (rSpider_perm_out Prob.zero _))
            (seq_wire_left wire))
        have hr21_sw : seq (par swap wire) (par (rSpider 2 1 Prob.zero) wire) ≋
            par (rSpider 2 1 Prob.zero) wire :=
          trans (interchange _ _ _ _) (par_cong rSpider_xor_symm (seq_wire_left wire))
        have hperm3 :
            seq (par swap wire)
              (seq (castDiag rfl (by omega : 1 + 2 = 2 + 1) (swapBlock 2 1)) (par swap wire)) ≋
            castDiag (by omega : 1 + 2 = 2 + 1) rfl (swapBlock 1 2) := by
          let σ_sw : Equiv.Perm (Fin 3) :=
            sumPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin 1))
          have hsw_p : par swap wire ≋ permDiag σ_sw :=
            trans (par_cong (symm perm_swap) (trans (symm idDiag_one) (symm (perm_id 1))))
              (perm_par _ _)
          have hsb21 : castDiag rfl (by omega : 1 + 2 = 2 + 1) (swapBlock 2 1) =
              permDiag (swapBlockPerm 2 1) := by
            rw [swapBlock_eq_permDiag, castDiag_comp, castDiag_rfl]
          have hsb12 : castDiag (by omega : 1 + 2 = 2 + 1) rfl (swapBlock 1 2) =
              permDiag ((finCongr (by omega : 1 + 2 = 2 + 1)).symm.trans
                ((swapBlockPerm 1 2).trans (finCongr (by omega : 1 + 2 = 2 + 1)))) := by
            rw [swapBlock_eq_permDiag, castDiag_comp, castDiag_permDiag_eq]
          rw [hsb21, hsb12]
          have hpeq : σ_sw * (swapBlockPerm 2 1 * σ_sw) =
              (finCongr (by omega : 1 + 2 = 2 + 1)).symm.trans
                ((swapBlockPerm 1 2).trans (finCongr (by omega : 1 + 2 = 2 + 1))) := by
            have hsw2 : ∀ x : Fin 2, (Equiv.swap (0 : Fin 2) 1 x).val = 1 - x.val := by decide
            have h_sw : ∀ x : Fin (2 + 1), (σ_sw x).val = if x.val < 2 then 1 - x.val else 2 := by
              intro x
              change (sumPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin 1)) x).val = _
              rw [sumPerm_val]
              split_ifs with hx
              · simp [hsw2]
              · simp
            ext i
            change (σ_sw (swapBlockPerm 2 1 (σ_sw i))).val =
              (swapBlockPerm 1 2 (Fin.cast (by omega : 2 + 1 = 1 + 2) i)).val
            rw [h_sw, swapBlockPerm_val, h_sw, swapBlockPerm_val]
            have hi : i.val < 3 := i.isLt
            simp only [Fin.val_cast]
            grind (splits := 20)
          calc seq (par swap wire) (seq (permDiag (swapBlockPerm 2 1)) (par swap wire))
              ≋ seq (permDiag σ_sw) (seq (permDiag (swapBlockPerm 2 1)) (permDiag σ_sw)) :=
                seq_cong hsw_p (seq_cong (refl _) hsw_p)
            _ ≋ permDiag (σ_sw * (swapBlockPerm 2 1 * σ_sw)) :=
                trans (symm (seq_assoc _ _ _))
                  (trans (seq_cong (perm_comp _ _) (refl _)) (perm_comp _ _))
            _ = _ := by rw [hpeq]
        have hnat2c :
            seq (castDiag (by omega : 1 + 2 = 2 + 1) rfl (swapBlock 1 2))
              (par (rSpider 2 1 Prob.zero) wire) ≋
            seq (castDiag (by omega : 1 + 2 = 2 + 1) rfl (par wire (rSpider 2 1 Prob.zero)))
              (swapBlock 1 1) := by
          have h := castDiag_cong (by omega : 1 + 2 = 2 + 1) rfl (symm hnat2)
          rw [castDiag_seq (by omega : 1 + 2 = 2 + 1) rfl rfl,
            castDiag_seq (by omega : 1 + 2 = 2 + 1) rfl rfl] at h
          exact h
        calc seq (castDiag (Nat.add_zero 1) (by omega : 1 + 2 = 2 + 1)
                (par wire (rSpider 0 2 Prob.zero))) (par (rSpider 2 1 Prob.zero) wire)
            ≋ seq (castDiag (Nat.zero_add 1) rfl (par (rSpider 0 2 Prob.zero) wire))
                (seq (castDiag rfl (by omega : 1 + 2 = 2 + 1) (swapBlock 2 1))
                  (par (rSpider 2 1 Prob.zero) wire)) :=
              trans (seq_cong htop (refl _)) (seq_assoc _ _ _)
          _ ≋ seq (castDiag (Nat.zero_add 1) rfl (par (rSpider 0 2 Prob.zero) wire))
                (seq (par swap wire)
                  (seq (castDiag rfl (by omega : 1 + 2 = 2 + 1) (swapBlock 2 1))
                    (seq (par swap wire) (par (rSpider 2 1 Prob.zero) wire)))) := by
              have hL' : castDiag (Nat.zero_add 1) rfl (par (rSpider 0 2 Prob.zero) wire) ≋
                  seq (castDiag (Nat.zero_add 1) rfl (par (rSpider 0 2 Prob.zero) wire))
                    (par swap wire) := by
                have h := castDiag_cong (Nat.zero_add 1) rfl (symm hr02_sw)
                rw [castDiag_seq (Nat.zero_add 1) rfl rfl] at h; exact h
              exact trans (seq_cong hL' (seq_cong (refl _) (symm hr21_sw))) (seq_assoc _ _ _)
          _ ≋ seq (castDiag (Nat.zero_add 1) rfl (par (rSpider 0 2 Prob.zero) wire))
                (seq (castDiag (by omega : 1 + 2 = 2 + 1) rfl (swapBlock 1 2))
                  (par (rSpider 2 1 Prob.zero) wire)) := by
              refine seq_cong (refl _) ?_
              calc seq (par swap wire)
                      (seq (castDiag rfl (by omega : 1 + 2 = 2 + 1) (swapBlock 2 1))
                        (seq (par swap wire) (par (rSpider 2 1 Prob.zero) wire)))
                  ≋ seq (seq (par swap wire)
                        (seq (castDiag rfl (by omega : 1 + 2 = 2 + 1) (swapBlock 2 1))
                          (par swap wire))) (par (rSpider 2 1 Prob.zero) wire) :=
                    trans (seq_cong (refl _) (symm (seq_assoc _ _ _))) (symm (seq_assoc _ _ _))
                _ ≋ seq (castDiag (by omega : 1 + 2 = 2 + 1) rfl (swapBlock 1 2))
                      (par (rSpider 2 1 Prob.zero) wire) := seq_cong hperm3 (refl _)
          _ ≋ seq (castDiag (Nat.zero_add 1) rfl (par (rSpider 0 2 Prob.zero) wire))
                (seq (castDiag (by omega : 1 + 2 = 2 + 1) rfl (par wire (rSpider 2 1 Prob.zero)))
                  (swapBlock 1 1)) := seq_cong (refl _) hnat2c
          _ ≋ seq (rSpider 1 2 Prob.zero) swap :=
              trans (symm (seq_assoc _ _ _)) (seq_cong hsw swapBlock_one_one)
          _ ≋ rSpider 1 2 Prob.zero :=
              trans (seq_cong (refl _) (symm perm_swap)) (rSpider_perm_out Prob.zero _)
      have hfk : seq (rSpider 0 (k + 1) Prob.zero)
            (par (idDiag k) (rSpider 1 2 Prob.zero)) ≋ rSpider 0 (k + 2) Prob.zero := by
        have hf := f2 0 k 0 2 Prob.zero Prob.zero
        rw [Prob.xor_zero] at hf
        have hc := castDiag_cong (Nat.add_zero 0) rfl hf
        rw [castDiag_seq (Nat.add_zero 0) (Nat.add_zero (k + 1)) rfl] at hc
        exact trans (seq_cong (symm (par_empty_right _)) (refl _)) hc
      have hpar_split :
          castDiag (by omega : 0 + 0 = 0) (by omega : (k + 1) + 2 = (k + 2) + 1)
            (par (rSpider 0 (k + 1) Prob.zero) (rSpider 0 2 Prob.zero)) ≋
          seq (rSpider 0 (k + 1) Prob.zero)
            (castDiag rfl (by omega : k + (2 + 1) = (k + 2) + 1)
              (par (idDiag k) (castDiag (Nat.add_zero 1) (by omega : 1 + 2 = 2 + 1)
                (par wire (rSpider 0 2 Prob.zero))))) := by
        have h1 : par (rSpider 0 (k + 1) Prob.zero) (rSpider 0 2 Prob.zero) ≋
            seq (par (rSpider 0 (k + 1) Prob.zero) empty)
              (par (par (idDiag k) wire) (rSpider 0 2 Prob.zero)) :=
          trans (par_cong (symm (trans (seq_cong (refl _)
              (trans (par_cong (refl _) (symm idDiag_one)) (idDiag_add k 1)))
              (seq_id_right _))) (symm (seq_id_left _))) (symm (interchange _ _ _ _))
        have hc := castDiag_cong (by omega : 0 + 0 = 0) (by omega : (k + 1) + 2 = (k + 2) + 1) h1
        rw [castDiag_seq (by omega : 0 + 0 = 0) (Nat.add_zero (k + 1))
          (by omega : (k + 1) + 2 = (k + 2) + 1)] at hc
        have ha := castDiag_cong (by omega : k + (1 + 0) = k + 1)
          (by omega : k + (1 + 2) = (k + 2) + 1) (par_assoc (idDiag k) wire (rSpider 0 2 Prob.zero))
        rw [castDiag_comp] at ha
        have hpc : castDiag (by omega : k + (1 + 0) = k + 1)
              (by omega : k + (1 + 2) = k + (2 + 1))
              (par (idDiag k) (par wire (rSpider 0 2 Prob.zero))) =
            par (idDiag k) (castDiag (Nat.add_zero 1) (by omega : 1 + 2 = 2 + 1)
              (par wire (rSpider 0 2 Prob.zero))) :=
          castDiag_par (rfl : k = k) (rfl : k = k) (Nat.add_zero 1)
            (by omega : 1 + 2 = 2 + 1) (idDiag k) (par wire (rSpider 0 2 Prob.zero))
        have hpc2 : castDiag (by omega : k + (1 + 0) = k + 1)
              (by omega : k + (1 + 2) = (k + 2) + 1)
              (par (idDiag k) (par wire (rSpider 0 2 Prob.zero))) =
            castDiag rfl (by omega : k + (2 + 1) = (k + 2) + 1)
              (par (idDiag k) (castDiag (Nat.add_zero 1) (by omega : 1 + 2 = 2 + 1)
                (par wire (rSpider 0 2 Prob.zero)))) := by
          rw [← hpc, castDiag_comp]
        rw [hpc2] at ha
        exact trans hc (seq_cong (par_empty_right _) ha)
      have ha_bot := castDiag_cong (by omega : k + (2 + 1) = (k + 2) + 1)
        (by omega : k + (1 + 1) = k + 2) (par_assoc (idDiag k) (rSpider 2 1 Prob.zero) wire)
      rw [castDiag_comp] at ha_bot
      calc seq (castDiag (by omega : 0 + 0 = 0) (by omega : (k + 1) + 2 = (k + 2) + 1)
              (par (rSpider 0 (k + 1) Prob.zero) (rSpider 0 2 Prob.zero)))
            (castDiag rfl (by omega : (k + 1) + 1 = k + 2)
              (par (par (idDiag k) (rSpider 2 1 Prob.zero)) wire))
          ≋ seq (rSpider 0 (k + 1) Prob.zero)
              (seq (castDiag rfl (by omega : k + (2 + 1) = (k + 2) + 1)
                    (par (idDiag k) (castDiag (Nat.add_zero 1) (by omega : 1 + 2 = 2 + 1)
                      (par wire (rSpider 0 2 Prob.zero)))))
                (castDiag (by omega : k + (2 + 1) = (k + 2) + 1) (by omega : k + (1 + 1) = k + 2)
                  (par (idDiag k) (par (rSpider 2 1 Prob.zero) wire)))) :=
            trans (seq_cong hpar_split ha_bot) (seq_assoc _ _ _)
        _ ≋ seq (rSpider 0 (k + 1) Prob.zero) (par (idDiag k) (rSpider 1 2 Prob.zero)) := by
            refine seq_cong (refl _) ?_
            rw [seq_castDiag_mid (by omega : k + (2 + 1) = (k + 2) + 1), castDiag_comp,
              castDiag_rfl]
            exact trans (interchange _ _ _ _) (par_cong (seq_id_left _) hr12)
        _ ≋ rSpider 0 (k + 2) Prob.zero := hfk
    let M_step : Matrix (Fin ((k + 1) + 1)) (Fin ((k + 2) + 1)) (ZMod 2) :=
      blockDiag (blockDiag (1 : Matrix (Fin k) (Fin k) (ZMod 2)) M_xor)
        (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
    have hM_step : matArrow M_step ≋ par (par (idDiag k) (rSpider 2 1 Prob.zero)) wire :=
      trans (matArrow_par _ _) (par_cong
        (trans (matArrow_par _ _) (par_cong (matArrow_one k) hM_xor))
        (trans (matArrow_one 1) idDiag_one))
    let hdim : (k + 1) + 2 = (k + 2) + 1 := by omega
    have hpar_sanf :
        castDiag (by omega : 0 + 0 = 0) hdim
          (par (rSpider 0 (k + 1) Prob.zero) (rSpider 0 2 Prob.zero)) ≋
        sanf (s * s2) ((blockDiag A A2).reindex (finCongr hdim) (Equiv.refl _))
          (castBasis hdim ((splitBasis (k + 1) 2).symm (x, x2))) := by
      have h1 := castDiag_cong rfl hdim (trans (castDiag_cong (by omega : 0 + 0 = 0) rfl
        (par_cong ih hr2)) (sanf_par s A x s2 A2 x2))
      rw [castDiag_comp, sanf_castDiag hdim] at h1; exact h1
    refine ⟨d + d2, s * s2,
      (M_step * (blockDiag A A2).reindex (finCongr hdim) (Equiv.refl _)).reindex
        (finCongr (by omega : (k + 1) + 1 = k + 2)) (Equiv.refl _),
      castBasis (by omega : (k + 1) + 1 = k + 2)
        (M_step.mulVec (castBasis hdim ((splitBasis (k + 1) 2).symm (x, x2)))), ?_⟩
    have hstep := trans (symm hfuse) (seq_cong hpar_sanf (castDiag_cong rfl _ (symm hM_step)))
    have hcs : seq (sanf (s * s2) ((blockDiag A A2).reindex (finCongr hdim) (Equiv.refl _))
          (castBasis hdim ((splitBasis (k + 1) 2).symm (x, x2))))
        (castDiag rfl (by omega : (k + 1) + 1 = k + 2) (matArrow M_step)) =
        castDiag rfl (by omega : (k + 1) + 1 = k + 2)
          (seq (sanf (s * s2) ((blockDiag A A2).reindex (finCongr hdim) (Equiv.refl _))
            (castBasis hdim ((splitBasis (k + 1) 2).symm (x, x2)))) (matArrow M_step)) :=
      (castDiag_seq rfl rfl (by omega : (k + 1) + 1 = k + 2) _ _).symm
    rw [hcs] at hstep
    have hfin := trans hstep (castDiag_cong rfl (by omega : (k + 1) + 1 = k + 2)
      (sanf_matArrow _ _ _ M_step))
    rw [sanf_castDiag (by omega : (k + 1) + 1 = k + 2)] at hfin
    exact hfin

theorem rSpider_one_eq_sanf :
    ∀ k : ℕ, ∃ (d : ℕ) (s : ℝ≥0) (A : Matrix (Fin k) (Fin d) (ZMod 2)) (x : QubitBasis k),
      rSpider 0 k Prob.one ≋ sanf s A x
  | 0 => ⟨0, 0, 0, 0, by
      rw [sanf_eq_scaleDiag]
      have h0 : rSpider 0 0 Prob.one ≋ scalar 0 := by
        have h := rSpider_zero_zero Prob.one
        simp only [Prob.compl_one, Prob.zero_val, mul_zero] at h; exact h
      have hR : scaleDiag 0 (seq (gUniform 0) (seq (matArrow (0 : Matrix (Fin 0) (Fin 0) (ZMod 2)))
          (rShift (0 : QubitBasis 0)))) ≋ scalar 0 := by
        have hgu : gUniform 0 ≋ empty := gUniform_zero_eq
        exact trans (scaleDiag_cong 0
            (trans (seq_cong hgu (seq_id_left empty)) (seq_id_left empty)))
          (scaleDiag_empty 0)
      exact trans h0 (symm hR)⟩
  | k + 1 => by
    obtain ⟨d, s, A, x, h0⟩ := rSpider_zero_eq_sanf (k + 1)
    let eLast : QubitBasis (k + 1) := Pi.single (Fin.last k) 1
    have hr1 : rSpider 0 (k + 1) Prob.one ≋ seq (rSpider 0 (k + 1) Prob.zero) (rShift eLast) := by
      have hf := f2 0 k 0 1 Prob.zero Prob.one
      rw [Prob.xor_comm, Prob.xor_zero] at hf
      have hc := castDiag_cong (Nat.add_zero 0) rfl hf
      rw [castDiag_seq (Nat.add_zero 0) (Nat.add_zero (k + 1)) rfl] at hc
      have hsh : rShift eLast ≋ par (idDiag k) (rSpider 1 1 Prob.one) := by
        have hsp1 : (splitBasis k 1 eLast).1 = 0 := by
          funext i; rw [splitBasis_apply_fst]
          have hne : Fin.castAdd 1 i ≠ Fin.last k := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simp [eLast, Pi.single_eq_of_ne hne]
        have hsp2 : (splitBasis k 1 eLast).2 0 = 1 := by
          rw [splitBasis_apply_snd]
          have heq : Fin.natAdd k (0 : Fin 1) = Fin.last k := Fin.ext (by simp)
          rw [heq]; simp [eLast]
        change par (rShift (splitBasis k 1 eLast).1)
            (rSpider 1 1 (Prob.ofBit ((splitBasis k 1 eLast).2 0))) ≋
          par (idDiag k) (rSpider 1 1 Prob.one)
        rw [hsp1, hsp2, Prob.ofBit_one]
        exact par_cong (rShift_zero k) (refl _)
      exact symm (trans (seq_cong (symm (par_empty_right _)) hsh) hc)
    exact ⟨d, s, A, x + eLast, trans hr1 (trans (seq_cong h0 (refl _)) (sanf_rShift s A x eLast))⟩

/-! ### Propositions 10 & 11 (`prop:sanf`, `prop:interpgaa`, `main.tex:416-424`) -/

/-- Structural theorem: for every affine diagram `D : n → m`, its state dual `nameDiag D` rewrites
into a `sanf`. -/
theorem isAffine_nameDiag_eq_sanf {n m : ℕ} {D : DecZX n m} (h : IsAffine D) :
    ∃ (k : ℕ) (s : ℝ≥0) (A : Matrix (Fin (m + n)) (Fin k) (ZMod 2)) (x : QubitBasis (m + n)),
      nameDiag D ≋ sanf s A x := by
  induction h with
  | empty =>
    refine ⟨0, 1, 0, 0, ?_⟩
    rw [sanf_eq_scaleDiag]
    have hgu : gUniform 0 ≋ empty := gUniform_zero_eq
    have hR : scaleDiag 1 (seq (gUniform 0) (seq (matArrow (0 : Matrix (Fin 0) (Fin 0) (ZMod 2)))
        (rShift (0 : QubitBasis 0)))) ≋ empty :=
      trans (scaleDiag_one _) (trans (seq_cong hgu (seq_id_left empty)) (seq_id_left empty))
    exact trans (nameDiag_zero_in empty) (symm hR)
  | wire =>
    obtain ⟨k, s, A, x, hg⟩ := gSpider_zero_eq_sanf 2
    exact ⟨k, s, A, x, trans ((prop_mapstate _ _).1.mp (symm v1))
      (trans (nameDiag_gSpider 1 1 1) hg)⟩
  | swap =>
    obtain ⟨k1, s1, A1, x1, h1⟩ := gSpider_zero_eq_sanf 2
    have hcup : cup ≋ sanf s1 A1 x1 := trans (symm gSpider_zero_two_one_eq_cup) h1
    have hcup2 : cupN 2 ≋ seq (castDiag (by omega : 0 + 0 = 0) rfl (par cup cup))
        (midSwapBlock 1 1 1 1) := by
      have h := cupN_add 1 1
      have hc1 : cupN 1 ≋ cup := by
        have h0 := cupN_succ_eq 0
        have hm := midSwapBlock_zero_b 0 1 1
        have h1' := seq_cong (refl (castDiag (by omega : 0 + 0 = 0) rfl (par empty cup))) hm
        rw [seq_castDiag_id_right] at h1'
        exact trans h0 (trans h1' (trans (castDiag_cong rfl _ (seq_id_right _))
          (par_empty_left cup)))
      exact trans h (seq_cong (castDiag_cong _ rfl (par_cong hc1 hc1)) (refl _))
    have hpar_cup : castDiag (by omega : 0 + 0 = 0) rfl (par cup cup) ≋
        sanf (s1 * s1) (blockDiag A1 A1) ((splitBasis 2 2).symm (x1, x1)) :=
      trans (castDiag_cong _ rfl (par_cong hcup hcup)) (sanf_par s1 A1 x1 s1 A1 x1)
    let σ : Equiv.Perm (Fin 4) :=
      sumPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin 2)) * midSwapPerm 1 1 1 1
    have hperm : seq (midSwapBlock 1 1 1 1) (par swap (idDiag 2)) ≋ permDiag σ := by
      have hsw : par swap (idDiag 2) ≋
          permDiag (sumPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin 2))) :=
        trans (par_cong (symm perm_swap) (symm (perm_id 2))) (perm_par _ _)
      exact trans (seq_cong (midSwapBlock_eq_permDiag 1 1 1 1) hsw) (perm_comp _ _)
    refine ⟨k1 + k1, s1 * s1, permMat σ * blockDiag A1 A1,
      (permMat σ).mulVec ((splitBasis 2 2).symm (x1, x1)), ?_⟩
    rw [nameDiag_eq_seq]
    exact trans (seq_cong hcup2 (refl _))
      (trans (seq_assoc _ _ _)
        (trans (seq_cong hpar_cup hperm) (sanf_perm _ _ _ σ)))
  | cup =>
    obtain ⟨k, s, A, x, hg⟩ := gSpider_zero_eq_sanf 2
    exact ⟨k, s, A, x, trans (nameDiag_zero_in cup)
      (trans (symm gSpider_zero_two_one_eq_cup) hg)⟩
  | cap =>
    obtain ⟨k, s, A, x, hr⟩ := rSpider_zero_eq_sanf 2
    exact ⟨k, s, A, x, trans ((prop_mapstate _ _).1.mp (symm rSpider_two_zero_zero_eq_cap))
      (trans (nameDiag_rSpider 2 0 Prob.zero) hr)⟩
  | gSpider n m =>
    obtain ⟨k, s, A, x, hg⟩ := gSpider_zero_eq_sanf (m + n)
    exact ⟨k, s, A, x, trans (nameDiag_gSpider n m 1) hg⟩
  | rSpider_zero n m =>
    obtain ⟨k, s, A, x, hr⟩ := rSpider_zero_eq_sanf (m + n)
    exact ⟨k, s, A, x, trans (nameDiag_rSpider n m Prob.zero) hr⟩
  | rSpider_one n m =>
    obtain ⟨k, s, A, x, hr⟩ := rSpider_one_eq_sanf (m + n)
    exact ⟨k, s, A, x, trans (nameDiag_rSpider n m Prob.one) hr⟩
  | scalar s =>
    refine ⟨0, s, 0, 0, ?_⟩
    rw [sanf_eq_scaleDiag]
    have hgu : gUniform 0 ≋ empty := gUniform_zero_eq
    have hR : scaleDiag s (seq (gUniform 0) (seq (matArrow (0 : Matrix (Fin 0) (Fin 0) (ZMod 2)))
        (rShift (0 : QubitBasis 0)))) ≋ scalar s :=
      trans (scaleDiag_cong s (trans (seq_cong hgu (seq_id_left empty)) (seq_id_left empty)))
        (scaleDiag_empty s)
    exact trans (nameDiag_zero_in (scalar s)) (symm hR)
  | @par n₁ m₁ n₂ m₂ D₁ D₂ _ _ ih₁ ih₂ =>
    obtain ⟨k₁, s₁, A₁, x₁, h₁⟩ := ih₁
    obtain ⟨k₂, s₂, A₂, x₂, h₂⟩ := ih₂
    let σ := midSwapPerm m₁ n₁ m₂ n₂
    let hdim : (m₁ + n₁) + (m₂ + n₂) = (m₁ + m₂) + (n₁ + n₂) := by omega
    refine ⟨k₁ + k₂, s₁ * s₂,
      (permMat σ * blockDiag A₁ A₂).reindex (finCongr hdim) (Equiv.refl _),
      castBasis hdim ((permMat σ).mulVec ((splitBasis (m₁ + n₁) (m₂ + n₂)).symm (x₁, x₂))), ?_⟩
    have h1 := trans (nameDiag_par D₁ D₂)
      (seq_cong (trans (castDiag_cong _ rfl (par_cong h₁ h₂)) (sanf_par s₁ A₁ x₁ s₂ A₂ x₂))
        (midSwapBlock_eq_permDiag m₁ n₁ m₂ n₂))
    have hcs : seq (sanf (s₁ * s₂) (blockDiag A₁ A₂)
          ((splitBasis (m₁ + n₁) (m₂ + n₂)).symm (x₁, x₂)))
        (castDiag rfl hdim (permDiag σ)) =
        castDiag rfl hdim
          (seq (sanf (s₁ * s₂) (blockDiag A₁ A₂)
            ((splitBasis (m₁ + n₁) (m₂ + n₂)).symm (x₁, x₂))) (permDiag σ)) :=
      (castDiag_seq rfl rfl hdim _ _).symm
    rw [hcs] at h1
    have h2 := trans h1 (castDiag_cong rfl hdim (sanf_perm _ _ _ σ))
    rw [sanf_castDiag hdim] at h2
    exact h2
  | @seq n k m D₁ D₂ _ _ ih₁ ih₂ =>
    obtain ⟨k₁, s₁, A₁, x₁, h₁⟩ := ih₁
    obtain ⟨k₂, s₂, A₂, x₂, h₂⟩ := ih₂
    let hdim : (m + k) + (k + n) = (m + (k + k)) + n := by omega
    have hpar := castDiag_cong rfl hdim
      (trans (castDiag_cong (by omega : 0 + 0 = 0) rfl (par_cong h₂ h₁))
        (sanf_par s₂ A₂ x₂ s₁ A₁ x₁))
    rw [castDiag_comp, sanf_castDiag hdim] at hpar
    obtain ⟨k', s', A', x', hmid⟩ := sanf_capN_mid (s₂ * s₁)
      ((blockDiag A₂ A₁).reindex (finCongr hdim) (Equiv.refl _))
      (castBasis hdim ((splitBasis (m + k) (k + n)).symm (x₂, x₁)))
    exact ⟨k', s', A', x',
      trans (nameDiag_seq D₁ D₂) (trans (seq_cong hpar (refl _)) hmid)⟩

/-- Proposition 10 (`prop:sanf`, `main.tex:416-418`): every affine state `D : 0 → n` can be
rewritten into state affine normal form `sanf s A x`. -/
theorem prop_sanf {n : ℕ} {D : DecZX 0 n} (h : IsAffine D) :
    ∃ (k : ℕ) (s : ℝ≥0) (A : Matrix (Fin n) (Fin k) (ZMod 2)) (x : QubitBasis n),
      D ≋ sanf s A x := by
  obtain ⟨k, s, A, x, hnm⟩ := isAffine_nameDiag_eq_sanf h
  exact ⟨k, s, A, x, trans (symm (nameDiag_zero_in D)) hnm⟩

/-- Proposition 11 (`prop:interpgaa`, `main.tex:422-424`): the interpretation of every affine
state `D : 0 → n` is of the form `s ∑_{y ∈ 𝔽₂^k} |A y + x⟩`. -/
theorem prop_interpgaa {n : ℕ} {D : DecZX 0 n} (h : IsAffine D) :
    ∃ (k : ℕ) (s : ℝ≥0) (A : Matrix (Fin n) (Fin k) (ZMod 2)) (x : QubitBasis n),
      ∀ u z, D.interp u z = s * ∑ y : QubitBasis k, if u = A.mulVec y + x then 1 else 0 := by
  obtain ⟨k, s, A, x, heq⟩ := prop_sanf h
  refine ⟨k, s, A, x, fun u z ↦ ?_⟩
  rw [heq.sound, interp_sanf]

end DiagramEq
end DecZX
end Papers.arxiv_2508_04296
