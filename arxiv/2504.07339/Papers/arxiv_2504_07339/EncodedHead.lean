module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavio T. Principato, Javier Esparza,
   Philipp Czerner, "Undecidability of the Emptiness Problem for Weak Models of Distributed
   Computing", arXiv:2504.07339, https://arxiv.org/abs/2504.07339. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07339.DetHead
public import Papers.arxiv_2504_07339.FoldedEncode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic

/-!
# Primitive-Recursive Table Encoding of `detHeadMachine (foldedTM M₀' w)`

This module constructs the primitive-recursive machine builder
`encodeHeadMachine : List UnivΓ → EncodedMachine` producing an explicit `WellFormed` table
encoding isomorphic to `detHeadMachine (foldedTM Turing.TM0.Universal.M₀' w)
(foldedStateEquiv w.length)`.

## Main definitions

* `encodeHeadMachine`: primitive-recursive `EncodedMachine` encoding of the deterministic head
  simulator for `foldedTM M₀' w`.

## Main results

* `primrec_encodeHeadMachine`: `encodeHeadMachine` is primitive recursive.
* `encodeHeadMachine_wellFormed`: `encodeHeadMachine w` is `WellFormed` for every `w : List UnivΓ`.
* `encodeHeadMachine_iso`: canonical `DistributedMachine.Iso` with
  `detHeadMachine (foldedTM M₀' w) (foldedStateEquiv w.length)`.
-/

namespace Papers.arxiv_2504_07339

public section

/-! ### `HeadState` Mixed-Radix Bijection & Block Scanners -/

/-- Counter base for `foldedTM M₀' w` as a function of `L = w.length`. -/
private noncomputable def headBaseCode (L : ℕ) : ℕ := (nFoldQ L + 2) * (nFoldSym + 1)

private theorem headBase_foldedTM (w : List UnivΓ) :
    headBase (foldedTM Turing.TM0.Universal.M₀' w) = headBaseCode w.length := by
  rw [headBase_eq, foldedTM_Q, foldedTM_Γ]
  dsimp only [headBaseCode]
  rw [Nat.card_congr (foldedStateEquiv w.length), Nat.card_congr foldedSymEquiv,
    Nat.card_fin, Nat.card_fin]

private theorem headBaseCode_ge_six (L : ℕ) : 6 ≤ headBaseCode L := by
  have h1 := two_lt_nFoldQ L
  have h2 := two_lt_nFoldSym
  dsimp only [headBaseCode]
  have h3 : 3 * 2 ≤ (nFoldQ L + 2) * (nFoldSym + 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Number of `.tape` states per `ZMod 3` label. -/
private noncomputable def headBlock (L : ℕ) : ℕ :=
  nFoldSym * (nFoldQ L + 1) * headBaseCode L * 2

private theorem headBlock_pos (L : ℕ) : 0 < headBlock L := by
  have hs := two_lt_nFoldSym
  have hb := headBaseCode_ge_six L
  dsimp only [headBlock]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)

/-- Total number of states in `HeadState (foldedTM M₀' w)` for `w.length = L`. -/
private noncomputable def headNumQ (L : ℕ) : ℕ := 5 + 3 * headBlock L

/-- Pack `.tape n sym hCode d carry` (`hCode = 0` for `none`, `q + 1` for `some q`) into `ℕ`. -/
private noncomputable def packTape (L n sym hCode d carry : ℕ) : ℕ :=
  5 + n * headBlock L + (((sym * (nFoldQ L + 1) + hCode) * headBaseCode L + d) * 2 + carry)

private theorem packTape_inner_lt {L sym hCode d carry : ℕ}
    (hs : sym < nFoldSym) (hh : hCode < nFoldQ L + 1) (hd : d < headBaseCode L) (hc : carry < 2) :
    ((sym * (nFoldQ L + 1) + hCode) * headBaseCode L + d) * 2 + carry < headBlock L := by
  dsimp only [headBlock]
  have h1 : sym * (nFoldQ L + 1) + hCode < nFoldSym * (nFoldQ L + 1) := by
    have hm := Nat.mul_le_mul_right (nFoldQ L + 1) (show sym + 1 ≤ nFoldSym by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm; omega
  have h2 : (sym * (nFoldQ L + 1) + hCode) * headBaseCode L + d <
      nFoldSym * (nFoldQ L + 1) * headBaseCode L := by
    have hm := Nat.mul_le_mul_right (headBaseCode L)
      (show sym * (nFoldQ L + 1) + hCode + 1 ≤ nFoldSym * (nFoldQ L + 1) by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm; omega
  omega

private theorem packTape_lt {L n sym hCode d carry : ℕ} (hn : n < 3)
    (hs : sym < nFoldSym) (hh : hCode < nFoldQ L + 1) (hd : d < headBaseCode L) (hc : carry < 2) :
    packTape L n sym hCode d carry < headNumQ L := by
  have hi := packTape_inner_lt hs hh hd hc
  have hm := Nat.mul_le_mul_right (headBlock L) (show n + 1 ≤ 3 by omega)
  rw [Nat.add_mul, Nat.one_mul] at hm
  dsimp only [packTape, headNumQ]; omega

private noncomputable def foldedTMStateEquiv (w : List UnivΓ) :
    (foldedTM Turing.TM0.Universal.M₀' w).Q ≃ Fin (nFoldQ w.length) :=
  foldedStateEquiv w.length

private noncomputable def foldedTMSymEquiv (w : List UnivΓ) :
    (foldedTM Turing.TM0.Universal.M₀' w).Γ ≃ Fin nFoldSym :=
  foldedSymEquiv

private noncomputable def headCode (w : List UnivΓ) :
    Option (foldedTM Turing.TM0.Universal.M₀' w).Q → ℕ
  | none => 0
  | some q => (foldedTMStateEquiv w q).val + 1

private theorem headCode_lt {w : List UnivΓ}
    (head : Option (foldedTM Turing.TM0.Universal.M₀' w).Q) :
    headCode w head < nFoldQ w.length + 1 := by
  cases head with
  | none => exact Nat.succ_pos _
  | some q => exact Nat.succ_lt_succ (foldedTMStateEquiv w q).isLt

private theorem foldedDeltaCode_tm_spec (w : List UnivΓ)
    (q : (foldedTM Turing.TM0.Universal.M₀' w).Q)
    (s : (foldedTM Turing.TM0.Universal.M₀' w).Γ) :
    foldedDeltaCode (w.map fun a ↦ (eUnivΓ a).val)
        (foldedTMStateEquiv w q).val (foldedTMSymEquiv w s).val =
      match (foldedTM Turing.TM0.Universal.M₀' w).delta q s with
      | none => 0
      | some (q', γ', dir) =>
        packDelta (foldedTMStateEquiv w q').val (foldedTMSymEquiv w γ').val
          (match dir with | .left => 0 | .right => 1) :=
  foldedDeltaCode_spec w q s

private theorem symIdx_lt {L j : ℕ} (hj : j < headBlock L) :
    j / 2 / headBaseCode L / (nFoldQ L + 1) < nFoldSym := by
  have hj1 : j / 2 < nFoldSym * (nFoldQ L + 1) * headBaseCode L := by
    have hj' : j < 2 * (nFoldSym * (nFoldQ L + 1) * headBaseCode L) := by
      rw [Nat.mul_comm]; exact hj
    exact Nat.div_lt_of_lt_mul hj'
  have hj2 : j / 2 / headBaseCode L < nFoldSym * (nFoldQ L + 1) :=
    Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hj1)
  exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hj2)

private noncomputable def headStateEquiv (w : List UnivΓ) :
    HeadState (foldedTM Turing.TM0.Universal.M₀' w) ≃ Fin (headNumQ w.length) where
  toFun
    | .init n => ⟨n.val, by have := ZMod.val_lt n; dsimp only [headNumQ]; omega⟩
    | .accept => ⟨3, by dsimp only [headNumQ]; omega⟩
    | .reject => ⟨4, by dsimp only [headNumQ]; omega⟩
    | .tape n sym head digit carry =>
      ⟨packTape w.length n.val (foldedTMSymEquiv w sym).val (headCode w head) digit.val
          carry.toNat,
        packTape_lt (ZMod.val_lt n) (foldedTMSymEquiv w sym).isLt (headCode_lt head)
          (by rw [← headBase_foldedTM w]; exact digit.isLt)
          (by cases carry <;> simp)⟩
  invFun k :=
    if h3 : k.val < 3 then .init (k.val : ZMod 3)
    else if k.val = 3 then .accept
    else if k.val = 4 then .reject
    else
      let off := k.val - 5
      let n : ZMod 3 := ((off / headBlock w.length : ℕ) : ZMod 3)
      let j := off % headBlock w.length
      let carry : Bool := decide (j % 2 = 1)
      let j1 := j / 2
      let b := headBaseCode w.length
      let d : Fin (headBase (foldedTM Turing.TM0.Universal.M₀' w)) :=
        ⟨j1 % b, by
          rw [headBase_foldedTM]
          exact Nat.mod_lt _ (by have := headBaseCode_ge_six w.length; omega)⟩
      let j2 := j1 / b
      let hCode := j2 % (nFoldQ w.length + 1)
      let symIdx := j2 / (nFoldQ w.length + 1)
      let sym : (foldedTM Turing.TM0.Universal.M₀' w).Γ := (foldedTMSymEquiv w).symm ⟨symIdx,
        symIdx_lt (Nat.mod_lt _ (headBlock_pos w.length))⟩
      let head : Option (foldedTM Turing.TM0.Universal.M₀' w).Q :=
        if _hh : hCode = 0 then none
        else some ((foldedTMStateEquiv w).symm ⟨hCode - 1, by
          have := Nat.mod_lt j2 (show 0 < nFoldQ w.length + 1 by omega); omega⟩)
      .tape n sym head d carry
  left_inv s := by
    have hbpos : 0 < headBaseCode w.length := by have := headBaseCode_ge_six w.length; omega
    cases s with
    | init n =>
      have hn := ZMod.val_lt n
      simp only [hn, ↓reduceDIte, ZMod.natCast_zmod_val]
    | accept => simp
    | reject => simp
    | tape n sym head digit carry =>
      dsimp only []
      have hge5 : 5 ≤ packTape w.length n.val (foldedTMSymEquiv w sym).val (headCode w head)
          digit.val carry.toNat := by dsimp only [packTape]; omega
      simp only [show ¬ packTape w.length n.val (foldedTMSymEquiv w sym).val (headCode w head)
          digit.val carry.toNat < 3 by omega,
        show packTape w.length n.val (foldedTMSymEquiv w sym).val (headCode w head) digit.val
          carry.toNat ≠ 3 by omega,
        show packTape w.length n.val (foldedTMSymEquiv w sym).val (headCode w head) digit.val
          carry.toNat ≠ 4 by omega,
        ↓reduceDIte, ↓reduceIte]
      set b := headBaseCode w.length
      set hCode := headCode w head
      have hh : hCode < nFoldQ w.length + 1 := headCode_lt head
      have hd : digit.val < b := by dsimp only [b]; rw [← headBase_foldedTM w]; exact digit.isLt
      have hc : carry.toNat < 2 := by cases carry <;> simp
      have hoff : packTape w.length n.val (foldedTMSymEquiv w sym).val hCode digit.val
            carry.toNat - 5 =
          n.val * headBlock w.length +
            ((((foldedTMSymEquiv w sym).val * (nFoldQ w.length + 1) + hCode) * b + digit.val) * 2 +
              carry.toNat) := by dsimp only [packTape, b]; omega
      have hinner := packTape_inner_lt (foldedTMSymEquiv w sym).isLt hh hd hc
      have hdiv_blk : (packTape w.length n.val (foldedTMSymEquiv w sym).val hCode digit.val
          carry.toNat - 5) / headBlock w.length = n.val := by
        rw [hoff]; exact mul_right_add_div (headBlock_pos w.length) hinner
      have hmod_blk : (packTape w.length n.val (foldedTMSymEquiv w sym).val hCode digit.val
          carry.toNat - 5) % headBlock w.length =
          (((foldedTMSymEquiv w sym).val * (nFoldQ w.length + 1) + hCode) * b + digit.val) * 2 +
            carry.toNat := by
        rw [hoff]; exact mul_right_add_mod hinner
      have hj1 : ((((foldedTMSymEquiv w sym).val * (nFoldQ w.length + 1) + hCode) * b +
          digit.val) * 2 + carry.toNat) / 2 =
          ((foldedTMSymEquiv w sym).val * (nFoldQ w.length + 1) + hCode) * b + digit.val :=
        mul_right_add_div (by omega) hc
      have hj2 : (((foldedTMSymEquiv w sym).val * (nFoldQ w.length + 1) + hCode) * b +
          digit.val) / b =
          (foldedTMSymEquiv w sym).val * (nFoldQ w.length + 1) + hCode :=
        mul_right_add_div hbpos hd
      congr 1
      · rw [hdiv_blk, ZMod.natCast_zmod_val]
      · apply (foldedTMSymEquiv w).injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        dsimp only []
        rw [hmod_blk, hj1, hj2]
        exact mul_right_add_div (Nat.succ_pos _) hh
      · have hhc_val : (packTape w.length n.val (foldedTMSymEquiv w sym).val hCode digit.val
            carry.toNat - 5) % headBlock w.length / 2 / b % (nFoldQ w.length + 1) = hCode := by
          rw [hmod_blk, hj1, hj2]; exact mul_right_add_mod hh
        cases head with
        | none =>
          have hhc0 : (packTape w.length n.val (foldedTMSymEquiv w sym).val (headCode w none)
              digit.val carry.toNat - 5) % headBlock w.length / 2 / headBaseCode w.length %
              (nFoldQ w.length + 1) = 0 := hhc_val
          simp only [hhc0, ↓reduceDIte]
        | some q =>
          have hhcq : (packTape w.length n.val (foldedTMSymEquiv w sym).val (headCode w (some q))
              digit.val carry.toNat - 5) % headBlock w.length / 2 / headBaseCode w.length %
              (nFoldQ w.length + 1) = (foldedTMStateEquiv w q).val + 1 := hhc_val
          simp only [hhcq, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
            Equiv.symm_apply_apply]
      · apply Fin.ext; dsimp only []; rw [hmod_blk, hj1, mul_right_add_mod hd]
      · rw [hmod_blk, mul_right_add_mod hc]; cases carry <;> decide
  right_inv k := by
    apply Fin.ext
    dsimp only []
    by_cases h3 : k.val < 3
    · simp only [h3, ↓reduceDIte, ZMod.val_natCast, Nat.mod_eq_of_lt h3]
    · simp only [h3, ↓reduceDIte]
      by_cases h3e : k.val = 3
      · simp only [h3e, ↓reduceIte]
      · simp only [h3e, ↓reduceIte]
        by_cases h4e : k.val = 4
        · simp only [h4e, ↓reduceIte]
        · simp only [h4e, ↓reduceIte]
          have hk : k.val < 5 + 3 * headBlock w.length := k.isLt
          set b := headBaseCode w.length
          set off := k.val - 5
          set j := off % headBlock w.length
          have hnlt : off / headBlock w.length < 3 :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
          have hj_eq : ((((j / 2 / b / (nFoldQ w.length + 1)) * (nFoldQ w.length + 1) +
              j / 2 / b % (nFoldQ w.length + 1)) * b + j / 2 % b) * 2 +
                (decide (j % 2 = 1)).toNat) = j := by
            have h1 : j / 2 / b / (nFoldQ w.length + 1) * (nFoldQ w.length + 1) +
                j / 2 / b % (nFoldQ w.length + 1) = j / 2 / b := by
              rw [Nat.mul_comm, Nat.div_add_mod]
            have h2 : j / 2 / b * b + j / 2 % b = j / 2 := by rw [Nat.mul_comm, Nat.div_add_mod]
            have h3' : (decide (j % 2 = 1)).toNat = j % 2 := by
              have : j % 2 < 2 := Nat.mod_lt j (by omega)
              rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hm | hm <;> simp [hm]
            rw [h1, h2, h3']; omega
          dsimp only [packTape]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hnlt, Equiv.apply_symm_apply]
          have hh_eq : headCode w (if _hh : j / 2 / b % (nFoldQ w.length + 1) = 0 then none
                else some ((foldedTMStateEquiv w).symm ⟨j / 2 / b % (nFoldQ w.length + 1) - 1, by
                  have := Nat.mod_lt (j / 2 / b) (show 0 < nFoldQ w.length + 1 by omega)
                  omega⟩)) = j / 2 / b % (nFoldQ w.length + 1) := by
            by_cases h0 : j / 2 / b % (nFoldQ w.length + 1) = 0
            · simp only [h0, ↓reduceDIte, headCode]
            · simp only [h0, ↓reduceDIte, headCode, Equiv.apply_symm_apply]
              exact Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
          rw [hh_eq, hj_eq]
          have hdm : off / headBlock w.length * headBlock w.length + j = off := by
            rw [Nat.mul_comm, Nat.div_add_mod]
          omega

private theorem headStateEquiv_tape_val (w : List UnivΓ) (n : ZMod 3)
    (sym : (foldedTM Turing.TM0.Universal.M₀' w).Γ)
    (head : Option (foldedTM Turing.TM0.Universal.M₀' w).Q)
    (digit : Fin (headBase (foldedTM Turing.TM0.Universal.M₀' w))) (carry : Bool) :
    (headStateEquiv w (.tape n sym head digit carry)).val =
      packTape w.length n.val (foldedTMSymEquiv w sym).val (headCode w head) digit.val
        carry.toNat := rfl

private def anyTapeInBlock (nc off block : ℕ) (onlyCarry : Bool) : Bool :=
  (List.range block).foldl
    (fun acc j ↦ acc || (decide (0 < nbhdDigit 1 nc (off + j)) &&
      (!onlyCarry || decide (j % 2 = 1)))) false

private theorem primrec_anyTapeInBlock :
    Primrec fun x : (ℕ × ℕ) × (ℕ × Bool) ↦ anyTapeInBlock x.1.1 x.1.2 x.2.1 x.2.2 := by
  let X := (ℕ × ℕ) × (ℕ × Bool)
  dsimp only [anyTapeInBlock]
  have hstep : Primrec₂ fun (x : X) (aj : Bool × ℕ) ↦
      aj.1 || (decide (0 < nbhdDigit 1 x.1.1 (x.1.2 + aj.2)) &&
        (!x.2.2 || decide (aj.2 % 2 = 1))) := by
    let Z := X × Bool × ℕ
    have hdig : Primrec fun z : Z ↦ nbhdDigit 1 z.1.1.1 (z.1.1.2 + z.2.2) :=
      (primrec_nbhdDigit.comp
        (Primrec.pair
          (Primrec.pair (Primrec.const 1) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.snd)))).of_eq fun _ ↦ rfl
    have hpos := (Primrec.nat_lt.comp (Primrec.const 0) hdig).decide
    have hZ_oc : Primrec fun z : Z ↦ z.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hZ_j : Primrec fun z : Z ↦ z.2.2 := Primrec.snd.comp Primrec.snd
    have hcar : Primrec fun z : Z ↦ !z.1.2.2 || decide (z.2.2 % 2 = 1) :=
      (Primrec.or.comp (Primrec.not.comp hZ_oc)
        ((Primrec.eq.comp (Primrec.nat_mod.comp hZ_j (Primrec.const 2))
          (Primrec.const 1)).decide)).of_eq fun _ ↦ rfl
    exact (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.and.comp hpos hcar)).to₂
  exact Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const false) hstep

private theorem foldl_range_or (p : ℕ → Bool) (m : ℕ) :
    (List.range m).foldl (fun acc j ↦ acc || p j) false = true ↔ ∃ j < m, p j = true := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨j, hj, hp⟩ | hp)
      · exact ⟨j, by omega, hp⟩
      · exact ⟨m, by omega, hp⟩
    · rintro ⟨j, hj, hp⟩
      by_cases hjm : j < m
      · exact Or.inl ⟨j, hjm, hp⟩
      · have : j = m := by omega
        subst this; exact Or.inr hp

private theorem anyTapeInBlock_eq_true_iff (w : List UnivΓ)
    (N : Fin (headNumQ w.length) → Fin 2) (n : ZMod 3) (onlyCarry : Bool) :
    anyTapeInBlock (encodeNbhd 1 N) (5 + n.val * headBlock w.length) (headBlock w.length)
        onlyCarry = true ↔
      ∃ sym head digit carry,
        0 < (N (headStateEquiv w (.tape n sym head digit carry))).val ∧
        (onlyCarry = true → carry = true) := by
  dsimp only [anyTapeInBlock]
  rw [foldl_range_or]
  have hbound : 5 + n.val * headBlock w.length + headBlock w.length ≤ headNumQ w.length := by
    have hn : n.val + 1 ≤ 3 := ZMod.val_lt n
    have hm := Nat.mul_le_mul_right (headBlock w.length) hn
    rw [Nat.add_mul, Nat.one_mul] at hm; dsimp only [headNumQ]; omega
  constructor
  · rintro ⟨j, hj, hcond⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨hdig, hcar⟩
    let k : Fin (headNumQ w.length) := ⟨5 + n.val * headBlock w.length + j, by omega⟩
    rw [nbhdDigit_encodeNbhd 1 N k] at hdig
    rcases hs : (headStateEquiv w).symm k with n' | ⟨n', sym, head, digit, carry⟩ | _ | _
    · exfalso
      have hkn := congrArg Fin.val ((headStateEquiv w).apply_symm_apply k)
      rw [hs] at hkn; have := ZMod.val_lt n'; dsimp only [headStateEquiv, Equiv.coe_fn_mk, k] at hkn
      omega
    · have hk_eq : k = headStateEquiv w (.tape n' sym head digit carry) := by
        rw [← hs, Equiv.apply_symm_apply]
      have hkn := congrArg Fin.val hk_eq
      rw [headStateEquiv_tape_val] at hkn
      dsimp only [packTape, k] at hkn
      have hinner : (((foldedTMSymEquiv w sym).val * (nFoldQ w.length + 1) +
          headCode w head) * headBaseCode w.length + digit.val) * 2 + carry.toNat <
            headBlock w.length :=
        packTape_inner_lt (foldedTMSymEquiv w sym).isLt (headCode_lt head)
          (by rw [← headBase_foldedTM w]; exact digit.isLt) (by cases carry <;> simp)
      have hn'_eq : n' = n := by
        have hdiv1 := mul_right_add_div (a := n.val) (headBlock_pos w.length) hj
        have hdiv2 := mul_right_add_div (a := n'.val) (headBlock_pos w.length) hinner
        have heq_sub : n.val * headBlock w.length + j =
            n'.val * headBlock w.length +
              ((((foldedTMSymEquiv w sym).val * (nFoldQ w.length + 1) +
                headCode w head) * headBaseCode w.length + digit.val) * 2 + carry.toNat) := by omega
        have hval : n'.val = n.val := by rw [← hdiv2, ← heq_sub, hdiv1]
        rw [← ZMod.natCast_zmod_val n', ← ZMod.natCast_zmod_val n, hval]
      subst hn'_eq
      have hj_eq : j = (((foldedTMSymEquiv w sym).val * (nFoldQ w.length + 1) +
          headCode w head) * headBaseCode w.length + digit.val) * 2 + carry.toNat := by omega
      refine ⟨sym, head, digit, carry, by rwa [← hk_eq], fun hoc ↦ ?_⟩
      rcases hcar with hnoc | hj1
      · rw [hoc] at hnoc; cases hnoc
      · rw [hj_eq, mul_right_add_mod (by cases carry <;> simp)] at hj1
        cases carry <;> simp at hj1 ⊢
    · exfalso
      have hkn := congrArg Fin.val ((headStateEquiv w).apply_symm_apply k)
      rw [hs] at hkn; dsimp only [headStateEquiv, Equiv.coe_fn_mk, k] at hkn; omega
    · exfalso
      have hkn := congrArg Fin.val ((headStateEquiv w).apply_symm_apply k)
      rw [hs] at hkn; dsimp only [headStateEquiv, Equiv.coe_fn_mk, k] at hkn; omega
  · rintro ⟨sym, head, digit, carry, hpos, hcar⟩
    let hCode := match head with | none => 0 | some q => (foldedTMStateEquiv w q).val + 1
    let j := (((foldedTMSymEquiv w sym).val * (nFoldQ w.length + 1) + hCode) *
        headBaseCode w.length + digit.val) * 2 + carry.toNat
    have hj : j < headBlock w.length :=
      packTape_inner_lt (foldedTMSymEquiv w sym).isLt (headCode_lt head)
        (by rw [← headBase_foldedTM w]; exact digit.isLt) (by cases carry <;> simp)
    refine ⟨j, hj, ?_⟩
    have hk_eq : (⟨5 + n.val * headBlock w.length + j, by omega⟩ : Fin (headNumQ w.length)) =
        headStateEquiv w (.tape n sym head digit carry) := Fin.ext rfl
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨by rw [nbhdDigit_encodeNbhd 1 N ⟨5 + n.val * headBlock w.length + j, by omega⟩, hk_eq]
               exact hpos, ?_⟩
    cases onlyCarry with
    | false => exact Or.inl rfl
    | true =>
      right
      dsimp only [j]; rw [hcar rfl, mul_right_add_mod (show true.toNat < 2 by decide)]; rfl

private theorem foldl_range_min_le (init : ℕ) (f : ℕ → ℕ) (m : ℕ) :
    (List.range m).foldl (fun acc j ↦ min acc (f j)) init ≤ init ∧
    (∀ j < m, (List.range m).foldl (fun acc j ↦ min acc (f j)) init ≤ f j) ∧
    ((List.range m).foldl (fun acc j ↦ min acc (f j)) init = init ∨
      ∃ j < m, (List.range m).foldl (fun acc j ↦ min acc (f j)) init = f j) := by
  induction m with
  | zero => exact ⟨le_refl _, fun _ h ↦ by omega, Or.inl rfl⟩
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set r := (List.range m).foldl (fun acc j ↦ min acc (f j)) init
    refine ⟨le_trans (min_le_left _ _) ih.1, fun j hj ↦ ?_, ?_⟩
    · by_cases hjm : j < m
      · exact le_trans (min_le_left _ _) (ih.2.1 j hjm)
      · have : j = m := by omega
        subst this; exact min_le_right _ _
    · by_cases hle : r ≤ f m
      · rw [min_eq_left hle]
        rcases ih.2.2 with h | ⟨j, hj, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, by omega, h⟩
      · rw [min_eq_right (le_of_not_ge hle)]
        exact Or.inr ⟨m, by omega, rfl⟩

private theorem foldl_min_eq_detFindMin {Q : Type} {nQ m : ℕ} (eQ : Q ≃ Fin nQ) (P : Q → Prop)
    (f : ℕ → ℕ)
    (hf_mem : ∀ j < m, ∀ k : Fin nQ, f j = k.val → P (eQ.symm k))
    (hf_ex : ∀ q : Q, P q → ∃ j < m, f j = (eQ q).val) :
    (List.range m).foldl (fun acc j ↦ min acc (f j)) nQ =
      (detFindMin eQ P).elim nQ (fun q ↦ (eQ q).val) := by
  set r := (List.range m).foldl (fun acc j ↦ min acc (f j)) nQ
  obtain ⟨hr_le, hr_min, hr_eq⟩ := foldl_range_min_le nQ f m
  cases hfind : detFindMin eQ P with
  | none =>
    dsimp only [Option.elim]
    have hall := (detFindMin_eq_none_iff eQ P).mp hfind
    rcases hr_eq with h | ⟨j, hj, h⟩
    · exact h
    · by_contra hne
      have hrlt : r < nQ := by omega
      exact hall _ (hf_mem j hj ⟨r, hrlt⟩ h.symm)
  | some q =>
    dsimp only [Option.elim]
    obtain ⟨hq, hmin⟩ := (detFindMin_eq_some_iff eQ P q).mp hfind
    obtain ⟨j, hj, hfj⟩ := hf_ex q hq
    have hr_le_q : r ≤ (eQ q).val := hfj ▸ hr_min j hj
    have hrlt : r < nQ := lt_of_le_of_lt hr_le_q (eQ q).isLt
    rcases hr_eq with h | ⟨j', hj', hfj'⟩
    · omega
    · have hPr := hf_mem j' hj' ⟨r, hrlt⟩ hfj'.symm
      by_cases hlt : r < (eQ q).val
      · exact absurd hPr (hmin (eQ.symm ⟨r, hrlt⟩) (by rw [Equiv.apply_symm_apply]; exact hlt))
      · omega

private noncomputable def incomingCand (wn : List ℕ) (nc off wantDir j : ℕ) : ℕ :=
  let L := wn.length
  let nQ := nFoldQ L
  let b := headBaseCode L
  if 0 < nbhdDigit 1 nc (off + j) then
    let j2 := (j / 2) / b
    let hCode := j2 % (nQ + 1)
    let sym := j2 / (nQ + 1)
    if 0 < hCode then
      let d := foldedDeltaCode wn (hCode - 1) sym
      if 0 < d ∧ (d - 1) % 2 = wantDir then ((d - 1) / 2) / nFoldSym else nQ
    else nQ
  else nQ

private noncomputable def minIncomingInBlock (wn : List ℕ) (nc off wantDir : ℕ) : ℕ :=
  (List.range (headBlock wn.length)).foldl
    (fun acc j ↦ min acc (incomingCand wn nc off wantDir j)) (nFoldQ wn.length)

private theorem primrec_headBaseCode : Primrec headBaseCode :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp primrec_nFoldQ (Primrec.const 2))
    (Primrec.const (nFoldSym + 1))

private theorem primrec_headBlock : Primrec headBlock :=
  Primrec.nat_mul.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const nFoldSym) (Primrec.succ.comp primrec_nFoldQ))
      primrec_headBaseCode)
    (Primrec.const 2)

private theorem primrec_minIncomingInBlock :
    Primrec fun x : (List ℕ × ℕ) × (ℕ × ℕ) ↦
      minIncomingInBlock x.1.1 x.1.2 x.2.1 x.2.2 := by
  let X := (List ℕ × ℕ) × (ℕ × ℕ)
  dsimp only [minIncomingInBlock]
  have hL : Primrec fun x : X ↦ x.1.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)
  have hblk : Primrec fun x : X ↦ headBlock x.1.1.length := primrec_headBlock.comp hL
  have hnQ : Primrec fun x : X ↦ nFoldQ x.1.1.length := primrec_nFoldQ.comp hL
  have hstep : Primrec₂ fun (x : X) (aj : ℕ × ℕ) ↦
      min aj.1 (incomingCand x.1.1 x.1.2 x.2.1 x.2.2 aj.2) := by
    let Z := X × ℕ × ℕ
    have hwnZ : Primrec fun z : Z ↦ z.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hncZ : Primrec fun z : Z ↦ z.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hoffZ : Primrec fun z : Z ↦ z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hdirZ : Primrec fun z : Z ↦ z.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hjZ : Primrec fun z : Z ↦ z.2.2 := Primrec.snd.comp Primrec.snd
    have hLZ : Primrec fun z : Z ↦ z.1.1.1.length := Primrec.list_length.comp hwnZ
    have hnQZ : Primrec fun z : Z ↦ nFoldQ z.1.1.1.length := primrec_nFoldQ.comp hLZ
    have hbZ : Primrec fun z : Z ↦ headBaseCode z.1.1.1.length := primrec_headBaseCode.comp hLZ
    have hdig := (primrec_nbhdDigit.comp
      (Primrec.pair (Primrec.pair (Primrec.const 1) hncZ)
        (Primrec.nat_add.comp hoffZ hjZ))).of_eq fun _ ↦ rfl
    have hj2 := Primrec.nat_div.comp (Primrec.nat_div.comp hjZ (Primrec.const 2)) hbZ
    have hhC := Primrec.nat_mod.comp hj2 (Primrec.succ.comp hnQZ)
    have hsym := Primrec.nat_div.comp hj2 (Primrec.succ.comp hnQZ)
    have hd := (primrec_foldedDeltaCode.comp
      (Primrec.pair hwnZ (Primrec.pair (Primrec.nat_sub.comp hhC (Primrec.const 1)) hsym))).of_eq
      fun _ ↦ rfl
    have hcand : Primrec fun z : Z ↦ incomingCand z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2.2 :=
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) hdig)
        (Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) hhC)
          (Primrec.ite
            ((Primrec.nat_lt.comp (Primrec.const 0) hd).and
              (Primrec.eq.comp
                (Primrec.nat_mod.comp (Primrec.nat_sub.comp hd (Primrec.const 1)) (Primrec.const 2))
                hdirZ))
            (Primrec.nat_div.comp
              (Primrec.nat_div.comp (Primrec.nat_sub.comp hd (Primrec.const 1)) (Primrec.const 2))
              (Primrec.const nFoldSym))
            hnQZ)
          hnQZ)
        hnQZ).of_eq fun _ ↦ rfl
    exact (Primrec.nat_min.comp (Primrec.fst.comp Primrec.snd) hcand).to₂
  exact Primrec.list_foldl (Primrec.list_range.comp hblk) hnQ hstep

private theorem minIncomingInBlock_spec (w : List UnivΓ)
    (N : Fin (headNumQ w.length) → Fin 2) (n : ZMod 3) (dir : Dir) :
    let N' : HeadState (foldedTM Turing.TM0.Universal.M₀' w) → Fin 2 :=
      fun s ↦ N (headStateEquiv w s)
    let wantDir := match dir with | .left => 0 | .right => 1
    let nbLabel := match dir with | .left => n + 1 | .right => n - 1
    minIncomingInBlock (w.map fun a ↦ (eUnivΓ a).val) (encodeNbhd 1 N)
        (5 + nbLabel.val * headBlock w.length) wantDir =
      match detFindMin (foldedTMStateEquiv w) (fun q' ↦
          ∃ sym' q d' c' γ',
            0 < (N' (.tape nbLabel sym' (some q) d' c')).val ∧
            (foldedTM Turing.TM0.Universal.M₀' w).delta q sym' = some (q', γ', dir)) with
      | none => nFoldQ w.length
      | some q' => (foldedTMStateEquiv w q').val := by
  intro N' wantDir nbLabel
  set wn := w.map fun a ↦ (eUnivΓ a).val
  have hlen : wn.length = w.length := List.length_map _
  have hbound : 5 + nbLabel.val * headBlock w.length + headBlock w.length ≤ headNumQ w.length := by
    have hn : nbLabel.val + 1 ≤ 3 := ZMod.val_lt nbLabel
    have hm := Nat.mul_le_mul_right (headBlock w.length) hn
    rw [Nat.add_mul, Nat.one_mul] at hm; dsimp only [headNumQ]; omega
  dsimp only [minIncomingInBlock]; rw [hlen]
  have hmain := foldl_min_eq_detFindMin (m := headBlock w.length) (foldedTMStateEquiv w)
    (fun q' ↦ ∃ sym' q d' c' γ',
      0 < (N' (.tape nbLabel sym' (some q) d' c')).val ∧
      (foldedTM Turing.TM0.Universal.M₀' w).delta q sym' = some (q', γ', dir))
    (incomingCand wn (encodeNbhd 1 N) (5 + nbLabel.val * headBlock w.length) wantDir) ?_ ?_
  · rw [hmain]; cases detFindMin _ _ <;> rfl
  · intro j hj k hcand
    dsimp only [incomingCand] at hcand; rw [hlen] at hcand
    have hlt_nQ : k.val < nFoldQ w.length := k.isLt
    have hdig : 0 < nbhdDigit 1 (encodeNbhd 1 N) (5 + nbLabel.val * headBlock w.length + j) := by
      by_contra h0; simp only [h0, ↓reduceIte] at hcand; omega
    simp only [hdig, ↓reduceIte] at hcand
    set j2 := (j / 2) / headBaseCode w.length
    set hCode := j2 % (nFoldQ w.length + 1)
    set symIdx := j2 / (nFoldQ w.length + 1)
    have hhpos : 0 < hCode := by
      by_contra h0; simp only [h0, ↓reduceIte] at hcand; omega
    simp only [hhpos, ↓reduceIte] at hcand
    have hcond : 0 < foldedDeltaCode wn (hCode - 1) symIdx ∧
        (foldedDeltaCode wn (hCode - 1) symIdx - 1) % 2 = wantDir := by
      by_contra h0; simp only [h0, ↓reduceIte] at hcand; omega
    rw [ite_eq_left hcond] at hcand
    have hsym_lt : symIdx < nFoldSym := by
      have hj1 : j / 2 < nFoldSym * (nFoldQ w.length + 1) * headBaseCode w.length := by
        have hj' : j < 2 * (nFoldSym * (nFoldQ w.length + 1) * headBaseCode w.length) := by
          rw [Nat.mul_comm]; exact hj
        exact Nat.div_lt_of_lt_mul hj'
      have hj2 : j2 < nFoldSym * (nFoldQ w.length + 1) :=
        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hj1)
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hj2)
    have hq_lt : hCode - 1 < nFoldQ w.length := by
      have := Nat.mod_lt j2 (show 0 < nFoldQ w.length + 1 by omega); omega
    let sym' : (foldedTM Turing.TM0.Universal.M₀' w).Γ :=
      (foldedTMSymEquiv w).symm ⟨symIdx, hsym_lt⟩
    let q : (foldedTM Turing.TM0.Universal.M₀' w).Q :=
      (foldedTMStateEquiv w).symm ⟨hCode - 1, hq_lt⟩
    let d' : Fin (headBase (foldedTM Turing.TM0.Universal.M₀' w)) :=
      ⟨(j / 2) % headBaseCode w.length, by
        rw [headBase_foldedTM]; exact Nat.mod_lt _ (by have := headBaseCode_ge_six w.length; omega)⟩
    let c' : Bool := decide (j % 2 = 1)
    have hspec := foldedDeltaCode_tm_spec w q sym'
    simp only [q, sym', Equiv.apply_symm_apply] at hspec
    cases hdel : (foldedTM Turing.TM0.Universal.M₀' w).delta q sym' with
    | none =>
      rw [hdel] at hspec
      change foldedDeltaCode wn _ _ = 0 at hspec
      rw [hspec] at hcond; omega
    | some res =>
      rcases res with ⟨q', γ', dir'⟩
      rw [hdel] at hspec
      dsimp only [] at hspec
      have hdir_lt : (match dir' with | .left => 0 | .right => 1) < 2 := by cases dir' <;> decide
      change foldedDeltaCode wn _ _ = _ at hspec
      rw [hspec, packDelta_dir _ _ _ hdir_lt] at hcond
      have hdir_eq : dir' = dir := by cases dir <;> cases dir' <;> simp_all [wantDir]
      subst hdir_eq
      rw [hspec, packDelta_state _ _ _ hdir_lt (foldedTMSymEquiv w γ').isLt] at hcand
      have hq'_eq : q' = (foldedTMStateEquiv w).symm k := by
        apply (foldedTMStateEquiv w).injective; rw [Equiv.apply_symm_apply]; exact Fin.ext hcand
      subst hq'_eq
      refine ⟨sym', q, d', c', γ', ?_, hdel⟩
      have hk_eq : (⟨5 + nbLabel.val * headBlock w.length + j, by omega⟩ :
            Fin (headNumQ w.length)) =
          headStateEquiv w (.tape nbLabel sym' (some q) d' c') := by
        apply Fin.ext
        rw [headStateEquiv_tape_val]
        dsimp only [packTape, headCode, sym', q, d', c']
        simp only [Equiv.apply_symm_apply, show hCode - 1 + 1 = hCode by omega]
        have h1 : symIdx * (nFoldQ w.length + 1) + hCode = j2 := by
          dsimp only [symIdx, hCode]; rw [Nat.mul_comm, Nat.div_add_mod]
        have h2 : j2 * headBaseCode w.length + (j / 2) % headBaseCode w.length = j / 2 := by
          dsimp only [j2]; rw [Nat.mul_comm, Nat.div_add_mod]
        have h3 : (decide (j % 2 = 1)).toNat = j % 2 := by
          have : j % 2 < 2 := Nat.mod_lt j (by omega)
          rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hm | hm <;> simp [hm]
        rw [h1, h2, h3]; omega
      rw [nbhdDigit_encodeNbhd 1 N ⟨5 + nbLabel.val * headBlock w.length + j, by omega⟩,
        hk_eq] at hdig
      exact hdig
  · rintro q' ⟨sym', q, d', c', γ', hpos, hdel⟩
    let j := (((foldedTMSymEquiv w sym').val * (nFoldQ w.length + 1) +
        ((foldedTMStateEquiv w q).val + 1)) * headBaseCode w.length + d'.val) * 2 + c'.toNat
    have hj : j < headBlock w.length :=
      packTape_inner_lt (foldedTMSymEquiv w sym').isLt
        (Nat.succ_lt_succ (foldedTMStateEquiv w q).isLt)
        (by rw [← headBase_foldedTM w]; exact d'.isLt) (by cases c' <;> simp)
    refine ⟨j, hj, ?_⟩
    dsimp only [incomingCand]; rw [hlen]
    have hk_eq : (⟨5 + nbLabel.val * headBlock w.length + j, by omega⟩ : Fin (headNumQ w.length)) =
        headStateEquiv w (.tape nbLabel sym' (some q) d' c') := Fin.ext rfl
    have hdig : 0 < nbhdDigit 1 (encodeNbhd 1 N) (5 + nbLabel.val * headBlock w.length + j) := by
      rw [nbhdDigit_encodeNbhd 1 N ⟨5 + nbLabel.val * headBlock w.length + j, by omega⟩, hk_eq]
      exact hpos
    have hbpos : 0 < headBaseCode w.length := by have := headBaseCode_ge_six w.length; omega
    have hd_lt : d'.val < headBaseCode w.length := by rw [← headBase_foldedTM w]; exact d'.isLt
    have hj1 : j / 2 = ((foldedTMSymEquiv w sym').val * (nFoldQ w.length + 1) +
        ((foldedTMStateEquiv w q).val + 1)) * headBaseCode w.length + d'.val :=
      mul_right_add_div (by omega) (by cases c' <;> simp)
    have hj2 : (j / 2) / headBaseCode w.length =
        (foldedTMSymEquiv w sym').val * (nFoldQ w.length + 1) +
          ((foldedTMStateEquiv w q).val + 1) := by
      rw [hj1]; exact mul_right_add_div hbpos hd_lt
    have hhC : (j / 2) / headBaseCode w.length % (nFoldQ w.length + 1) =
        (foldedTMStateEquiv w q).val + 1 := by
      rw [hj2]; exact mul_right_add_mod (Nat.succ_lt_succ (foldedTMStateEquiv w q).isLt)
    have hsym : (j / 2) / headBaseCode w.length / (nFoldQ w.length + 1) =
        (foldedTMSymEquiv w sym').val := by
      rw [hj2]
      exact mul_right_add_div (Nat.succ_pos _) (Nat.succ_lt_succ (foldedTMStateEquiv w q).isLt)
    simp only [hdig, ↓reduceIte, hhC, Nat.succ_pos, Nat.add_sub_cancel, hsym]
    have hspec := foldedDeltaCode_tm_spec w q sym'
    rw [hdel] at hspec
    dsimp only [] at hspec
    change foldedDeltaCode wn _ _ = _ at hspec
    rw [hspec]
    have hdir_lt : wantDir < 2 := by cases dir <;> decide
    have hcond : 0 < packDelta (foldedTMStateEquiv w q').val (foldedTMSymEquiv w γ').val wantDir ∧
        (packDelta (foldedTMStateEquiv w q').val (foldedTMSymEquiv w γ').val wantDir - 1) % 2 =
          wantDir :=
      ⟨packDelta_pos _ _ _, packDelta_dir _ _ _ hdir_lt⟩
    rw [ite_eq_left hcond]
    exact packDelta_state _ _ _ hdir_lt (foldedTMSymEquiv w γ').isLt

/-! ### Primitive-Recursive `encodeHeadMachine` -/

private noncomputable def encodeHeadDelta (wn : List ℕ) (qnc : ℕ × ℕ) : ℕ :=
  let L := wn.length
  let q := qnc.1
  let nc := qnc.2
  if q = 3 then 3
  else if q = 4 then 4
  else if q < 3 then
    if q = 0 ∧ nbhdDigit 1 nc 2 = 0 then packTape L 0 0 1 0 0
    else packTape L q 0 0 0 0
  else
    if 0 < nbhdDigit 1 nc 3 then 3
    else if 0 < nbhdDigit 1 nc 4 then 4
    else
      let blk := headBlock L
      let off := q - 5
      let n := off / blk
      let j := off % blk
      let carry := j % 2
      let b := headBaseCode L
      let d := (j / 2) % b
      let j2 := (j / 2) / b
      let nQ := nFoldQ L
      let hCode := j2 % (nQ + 1)
      let sym := j2 / (nQ + 1)
      let nextOff := 5 + ((n + 1) % 3) * blk
      let prevOff := 5 + ((n + 2) % 3) * blk
      let hasNext := anyTapeInBlock nc nextOff blk false
      let hasPrev := anyTapeInBlock nc prevOff blk false
      if carry = 1 ∧ hasNext = false then 4
      else
        let prevCar := anyTapeInBlock nc prevOff blk true
        let inc := hasPrev = false ∨ prevCar = true
        let d' := if inc then if d + 1 < b then d + 1 else 0 else d
        let c' := if inc then if d + 1 < b then 0 else 1 else 0
        if 0 < hCode then
          let del := foldedDeltaCode wn (hCode - 1) sym
          if del = 0 then 3
          else
            let r := del - 1
            let dir := r % 2
            let γ' := (r / 2) % nFoldSym
            let q' := (r / 2) / nFoldSym
            if dir = 1 then
              if hasNext = false then 4 else packTape L n γ' 0 d' c'
            else
              if hasPrev = false then packTape L n γ' (q' + 1) d' c'
              else packTape L n γ' 0 d' c'
        else
          let inL := minIncomingInBlock wn nc prevOff 1
          if inL < nQ then packTape L n sym (inL + 1) d' c'
          else
            let inR := minIncomingInBlock wn nc nextOff 0
            if inR < nQ then packTape L n sym (inR + 1) d' c'
            else packTape L n sym 0 d' c'

private noncomputable def encodeHeadMachineOfList (wn : List ℕ) : EncodedMachine :=
  EncodedMachine.mkFromFn
    (fun l : List ℕ ↦ headNumQ l.length)
    (fun _ ↦ 3)
    (fun _ ↦ 1)
    (fun _ l ↦ l)
    (fun _ q ↦ decide (q = 3))
    (fun _ q ↦ decide (q = 4))
    encodeHeadDelta
    wn

/-- Primitive-recursive `EncodedMachine` encoding of
`detHeadMachine (foldedTM M₀' w) (foldedStateEquiv w.length)`. -/
noncomputable def encodeHeadMachine (w : List UnivΓ) : EncodedMachine :=
  encodeHeadMachineOfList (w.map fun a ↦ (eUnivΓ a).val)

private theorem primrec_packTape {α : Type*} [Primcodable α] {L n sym h d c : α → ℕ}
    (hL : Primrec L) (hn : Primrec n) (hs : Primrec sym) (hh : Primrec h)
    (hd : Primrec d) (hc : Primrec c) :
    Primrec fun x ↦ packTape (L x) (n x) (sym x) (h x) (d x) (c x) :=
  (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 5) (Primrec.nat_mul.comp hn (primrec_headBlock.comp hL)))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp
            (Primrec.nat_add.comp
              (Primrec.nat_mul.comp hs (Primrec.succ.comp (primrec_nFoldQ.comp hL))) hh)
            (primrec_headBaseCode.comp hL)) hd) (Primrec.const 2)) hc)).of_eq fun _ ↦ rfl

private theorem primrec_encodeHeadDelta : Primrec₂ encodeHeadDelta := by
  let Y := List ℕ × ℕ × ℕ
  have hwn : Primrec fun y : Y ↦ y.1 := Primrec.fst
  have hq : Primrec fun y : Y ↦ y.2.1 := Primrec.fst.comp Primrec.snd
  have hnc : Primrec fun y : Y ↦ y.2.2 := Primrec.snd.comp Primrec.snd
  have hL : Primrec fun y : Y ↦ y.1.length := Primrec.list_length.comp hwn
  have hblk : Primrec fun y : Y ↦ headBlock y.1.length := primrec_headBlock.comp hL
  have hb : Primrec fun y : Y ↦ headBaseCode y.1.length := primrec_headBaseCode.comp hL
  have hnQ : Primrec fun y : Y ↦ nFoldQ y.1.length := primrec_nFoldQ.comp hL
  have hdig (idx : ℕ) : Primrec fun y : Y ↦ nbhdDigit 1 y.2.2 idx :=
    (primrec_nbhdDigit.comp
      (Primrec.pair (Primrec.pair (Primrec.const 1) hnc) (Primrec.const idx))).of_eq fun _ ↦ rfl
  have hinit :=
    (Primrec.ite
      ((Primrec.eq.comp hq (Primrec.const 0)).and (Primrec.eq.comp (hdig 2) (Primrec.const 0)))
      (primrec_packTape hL (Primrec.const 0) (Primrec.const 0) (Primrec.const 1)
        (Primrec.const 0) (Primrec.const 0))
      (primrec_packTape hL hq (Primrec.const 0) (Primrec.const 0)
        (Primrec.const 0) (Primrec.const 0))).of_eq fun _ ↦ rfl
  have hoff := Primrec.nat_sub.comp hq (Primrec.const 5)
  have hn := Primrec.nat_div.comp hoff hblk
  have hj := Primrec.nat_mod.comp hoff hblk
  have hcar := Primrec.nat_mod.comp hj (Primrec.const 2)
  have hj1 := Primrec.nat_div.comp hj (Primrec.const 2)
  have hd := Primrec.nat_mod.comp hj1 hb
  have hj2 := Primrec.nat_div.comp hj1 hb
  have hhC := Primrec.nat_mod.comp hj2 (Primrec.succ.comp hnQ)
  have hsym := Primrec.nat_div.comp hj2 (Primrec.succ.comp hnQ)
  have hnextOff :=
    (Primrec.nat_add.comp (Primrec.const 5)
      (Primrec.nat_mul.comp
        (Primrec.nat_mod.comp (Primrec.succ.comp hn) (Primrec.const 3)) hblk)).of_eq fun _ ↦ rfl
  have hprevOff :=
    (Primrec.nat_add.comp (Primrec.const 5)
      (Primrec.nat_mul.comp
        (Primrec.nat_mod.comp (Primrec.nat_add.comp hn (Primrec.const 2)) (Primrec.const 3))
        hblk)).of_eq fun _ ↦ rfl
  have hhasNext :=
    (primrec_anyTapeInBlock.comp
      (Primrec.pair (Primrec.pair hnc hnextOff) (Primrec.pair hblk (Primrec.const false)))).of_eq
      fun _ ↦ rfl
  have hhasPrev :=
    (primrec_anyTapeInBlock.comp
      (Primrec.pair (Primrec.pair hnc hprevOff) (Primrec.pair hblk (Primrec.const false)))).of_eq
      fun _ ↦ rfl
  have hprevCar :=
    (primrec_anyTapeInBlock.comp
      (Primrec.pair (Primrec.pair hnc hprevOff) (Primrec.pair hblk (Primrec.const true)))).of_eq
      fun _ ↦ rfl
  have hinc :=
    (Primrec.eq.comp hhasPrev (Primrec.const false)).or
      (Primrec.eq.comp hprevCar (Primrec.const true))
  have hdlt := Primrec.nat_lt.comp (Primrec.succ.comp hd) hb
  have hd' :=
    (Primrec.ite hinc (Primrec.ite hdlt (Primrec.succ.comp hd) (Primrec.const 0)) hd).of_eq
      fun _ ↦ rfl
  have hc' :=
    (Primrec.ite hinc (Primrec.ite hdlt (Primrec.const 0) (Primrec.const 1))
      (Primrec.const 0)).of_eq
      fun _ ↦ rfl
  have hdel :=
    (primrec_foldedDeltaCode.comp
      (Primrec.pair hwn (Primrec.pair (Primrec.nat_sub.comp hhC (Primrec.const 1)) hsym))).of_eq
      fun _ ↦ rfl
  have hr := Primrec.nat_sub.comp hdel (Primrec.const 1)
  have hdir := Primrec.nat_mod.comp hr (Primrec.const 2)
  have hγ' := Primrec.nat_mod.comp (Primrec.nat_div.comp hr (Primrec.const 2))
    (Primrec.const nFoldSym)
  have hq' := Primrec.nat_div.comp (Primrec.nat_div.comp hr (Primrec.const 2))
    (Primrec.const nFoldSym)
  have hsome :=
    (Primrec.ite (Primrec.eq.comp hdel (Primrec.const 0)) (Primrec.const 3)
      (Primrec.ite (Primrec.eq.comp hdir (Primrec.const 1))
        (Primrec.ite (Primrec.eq.comp hhasNext (Primrec.const false)) (Primrec.const 4)
          (primrec_packTape hL hn hγ' (Primrec.const 0) hd' hc'))
        (Primrec.ite (Primrec.eq.comp hhasPrev (Primrec.const false))
          (primrec_packTape hL hn hγ' (Primrec.succ.comp hq') hd' hc')
          (primrec_packTape hL hn hγ' (Primrec.const 0) hd' hc')))).of_eq fun _ ↦ rfl
  have hinL :=
    (primrec_minIncomingInBlock.comp
      (Primrec.pair (Primrec.pair hwn hnc) (Primrec.pair hprevOff (Primrec.const 1)))).of_eq
      fun _ ↦ rfl
  have hinR :=
    (primrec_minIncomingInBlock.comp
      (Primrec.pair (Primrec.pair hwn hnc) (Primrec.pair hnextOff (Primrec.const 0)))).of_eq
      fun _ ↦ rfl
  have hnone :=
    (Primrec.ite (Primrec.nat_lt.comp hinL hnQ)
      (primrec_packTape hL hn hsym (Primrec.succ.comp hinL) hd' hc')
      (Primrec.ite (Primrec.nat_lt.comp hinR hnQ)
        (primrec_packTape hL hn hsym (Primrec.succ.comp hinR) hd' hc')
        (primrec_packTape hL hn hsym (Primrec.const 0) hd' hc'))).of_eq fun _ ↦ rfl
  have htape :=
    (Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) (hdig 3)) (Primrec.const 3)
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) (hdig 4)) (Primrec.const 4)
        (Primrec.ite
          ((Primrec.eq.comp hcar (Primrec.const 1)).and
            (Primrec.eq.comp hhasNext (Primrec.const false)))
          (Primrec.const 4)
          (Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) hhC) hsome hnone)))).of_eq
      fun _ ↦ rfl
  exact ((Primrec.ite (Primrec.eq.comp hq (Primrec.const 3)) (Primrec.const 3)
    (Primrec.ite (Primrec.eq.comp hq (Primrec.const 4)) (Primrec.const 4)
      (Primrec.ite (Primrec.nat_lt.comp hq (Primrec.const 3)) hinit htape))).of_eq
    fun _ ↦ rfl).to₂

/-- `encodeHeadMachine` is primitive recursive. -/
theorem primrec_encodeHeadMachine : Primrec encodeHeadMachine := by
  have hof : Primrec encodeHeadMachineOfList :=
    EncodedMachine.primrec_mkFromFn
      (Primrec.nat_add.comp (Primrec.const 5)
        (Primrec.nat_mul.comp (Primrec.const 3) (primrec_headBlock.comp Primrec.list_length)))
      (Primrec.const 3) (Primrec.const 1)
      Primrec.snd.to₂
      ((Primrec.eq.comp Primrec.snd (Primrec.const 3)).decide).to₂
      ((Primrec.eq.comp Primrec.snd (Primrec.const 4)).decide).to₂
      primrec_encodeHeadDelta
  have hmap : Primrec fun w : List UnivΓ ↦ w.map fun a ↦ (eUnivΓ a).val :=
    Primrec.list_map Primrec.id
      ((primrec_of_finite fun a : UnivΓ ↦ (eUnivΓ a).val).comp Primrec.snd).to₂
  exact (hof.comp hmap).of_eq fun _ ↦ rfl

private theorem encodeHeadDelta_lt (w : List UnivΓ) {q : ℕ} (hq : q < headNumQ w.length) (nc : ℕ) :
    encodeHeadDelta (w.map fun a ↦ (eUnivΓ a).val) (q, nc) < headNumQ w.length := by
  set L := w.length
  have hlen : (w.map fun a ↦ (eUnivΓ a).val).length = L := List.length_map _
  dsimp only [encodeHeadDelta]; rw [hlen]
  have hnum5 : 5 ≤ headNumQ L := by dsimp only [headNumQ]; omega
  have hb6 : 6 ≤ headBaseCode L := headBaseCode_ge_six L
  have hsym0 : 0 < nFoldSym := by have := two_lt_nFoldSym; omega
  have hnQ0 : 1 < nFoldQ L + 1 := by have := two_lt_nFoldQ L; omega
  by_cases h3 : q = 3
  · simp only [h3, ↓reduceIte]; omega
  · simp only [h3, ↓reduceIte]
    by_cases h4 : q = 4
    · simp only [h4, ↓reduceIte]; omega
    · simp only [h4, ↓reduceIte]
      by_cases hlt3 : q < 3
      · simp only [hlt3, ↓reduceIte]
        by_cases h0 : q = 0 ∧ nbhdDigit 1 nc 2 = 0
        · rw [ite_eq_left h0]; exact packTape_lt (by omega) hsym0 hnQ0 (by omega) (by omega)
        · rw [ite_eq_right h0]; exact packTape_lt hlt3 hsym0 (by omega) (by omega) (by omega)
      · simp only [hlt3, ↓reduceIte]
        by_cases ha : 0 < nbhdDigit 1 nc 3
        · simp only [ha, ↓reduceIte]; omega
        · simp only [ha, ↓reduceIte]
          by_cases hr : 0 < nbhdDigit 1 nc 4
          · simp only [hr, ↓reduceIte]; omega
          · simp only [hr, ↓reduceIte]
            by_cases hov : (q - 5) % headBlock L % 2 = 1 ∧
                anyTapeInBlock nc (5 + ((q - 5) / headBlock L + 1) % 3 * headBlock L)
                  (headBlock L) false = false
            · rw [ite_eq_left hov]; omega
            · rw [ite_eq_right hov]
              have hnlt : (q - 5) / headBlock L < 3 :=
                Nat.div_lt_of_lt_mul (by dsimp only [headNumQ] at hq; rw [Nat.mul_comm]; omega)
              have hsym_lt : ((q - 5) % headBlock L / 2 / headBaseCode L) / (nFoldQ L + 1) <
                  nFoldSym := by
                have hj : (q - 5) % headBlock L < headBlock L := Nat.mod_lt _ (headBlock_pos L)
                have hj1 : (q - 5) % headBlock L / 2 <
                    nFoldSym * (nFoldQ L + 1) * headBaseCode L := by
                  have hj' : (q - 5) % headBlock L <
                      2 * (nFoldSym * (nFoldQ L + 1) * headBaseCode L) := by
                    rw [Nat.mul_comm]; exact hj
                  exact Nat.div_lt_of_lt_mul hj'
                have hj2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hj1)
                exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hj2)
              have hd'_lt : ∀ inc : Prop, [Decidable inc] →
                  (if inc then if (q - 5) % headBlock L / 2 % headBaseCode L + 1 < headBaseCode L
                    then (q - 5) % headBlock L / 2 % headBaseCode L + 1 else 0
                   else (q - 5) % headBlock L / 2 % headBaseCode L) < headBaseCode L := by
                intro inc _; by_cases hi : inc
                · simp only [hi, ↓reduceIte]; split_ifs <;> omega
                · simp only [hi, ↓reduceIte]; exact Nat.mod_lt _ (by omega)
              have hc'_lt : ∀ inc : Prop, [Decidable inc] →
                  (if inc then if (q - 5) % headBlock L / 2 % headBaseCode L + 1 < headBaseCode L
                    then 0 else 1 else 0) < 2 := by
                intro inc _; by_cases hi : inc
                · simp only [hi, ↓reduceIte]; split_ifs <;> omega
                · simp only [hi, ↓reduceIte]; omega
              by_cases hhC : 0 < (q - 5) % headBlock L / 2 / headBaseCode L % (nFoldQ L + 1)
              · simp only [hhC, ↓reduceIte]
                have hq_lt : (q - 5) % headBlock L / 2 / headBaseCode L % (nFoldQ L + 1) - 1 <
                    nFoldQ L := by
                  have := Nat.mod_lt ((q - 5) % headBlock L / 2 / headBaseCode L)
                    (show 0 < nFoldQ L + 1 by omega); omega
                set del := foldedDeltaCode (w.map fun a ↦ (eUnivΓ a).val)
                  ((q - 5) % headBlock L / 2 / headBaseCode L % (nFoldQ L + 1) - 1)
                  ((q - 5) % headBlock L / 2 / headBaseCode L / (nFoldQ L + 1))
                by_cases hdel0 : del = 0
                · simp only [hdel0, ↓reduceIte]; omega
                · simp only [hdel0, ↓reduceIte]
                  have hbd := (foldedDeltaCode_bounds w hq_lt hsym_lt).resolve_left hdel0
                  by_cases hdir1 : (del - 1) % 2 = 1
                  · simp only [hdir1, ↓reduceIte]
                    by_cases hnx : anyTapeInBlock nc
                        (5 + ((q - 5) / headBlock L + 1) % 3 * headBlock L)
                        (headBlock L) false = false
                    · rw [ite_eq_left hnx]; omega
                    · rw [ite_eq_right hnx]
                      exact packTape_lt hnlt hbd.2 (Nat.succ_pos _) (hd'_lt _) (hc'_lt _)
                  · simp only [hdir1, ↓reduceIte]
                    by_cases hpr : anyTapeInBlock nc
                        (5 + ((q - 5) / headBlock L + 2) % 3 * headBlock L)
                        (headBlock L) false = false
                    · rw [ite_eq_left hpr]
                      exact packTape_lt hnlt hbd.2 (Nat.succ_lt_succ hbd.1) (hd'_lt _) (hc'_lt _)
                    · rw [ite_eq_right hpr]
                      exact packTape_lt hnlt hbd.2 (Nat.succ_pos _) (hd'_lt _) (hc'_lt _)
              · simp only [hhC, ↓reduceIte]
                by_cases hL : minIncomingInBlock (w.map fun a ↦ (eUnivΓ a).val) nc
                    (5 + ((q - 5) / headBlock L + 2) % 3 * headBlock L) 1 < nFoldQ L
                · simp only [hL, ↓reduceIte]
                  exact packTape_lt hnlt hsym_lt (Nat.succ_lt_succ hL) (hd'_lt _) (hc'_lt _)
                · simp only [hL, ↓reduceIte]
                  by_cases hR : minIncomingInBlock (w.map fun a ↦ (eUnivΓ a).val) nc
                      (5 + ((q - 5) / headBlock L + 1) % 3 * headBlock L) 0 < nFoldQ L
                  · simp only [hR, ↓reduceIte]
                    exact packTape_lt hnlt hsym_lt (Nat.succ_lt_succ hR) (hd'_lt _) (hc'_lt _)
                  · simp only [hR, ↓reduceIte]
                    exact packTape_lt hnlt hsym_lt (Nat.succ_pos _) (hd'_lt _) (hc'_lt _)

/-- Well-formedness of `encodeHeadMachine w`. -/
theorem encodeHeadMachine_wellFormed (w : List UnivΓ) :
    (encodeHeadMachine w).WellFormed where
  numQ_pos := by change 0 < headNumQ (w.map _).length; dsimp only [headNumQ]; omega
  beta_pos := by change 0 < 1; omega
  initTable_length := by
    simp only [encodeHeadMachine, encodeHeadMachineOfList, EncodedMachine.mkFromFn_initTable,
      EncodedMachine.mkFromFn_numΛ, List.length_map, List.length_range]
  initTable_lt x hx := by
    simp only [encodeHeadMachine, encodeHeadMachineOfList, EncodedMachine.mkFromFn_initTable,
      List.mem_map, List.mem_range] at hx
    rcases hx with ⟨l, hl, rfl⟩
    change l < headNumQ (w.map _).length; dsimp only [headNumQ]; omega
  acceptTable_length := by
    simp only [encodeHeadMachine, encodeHeadMachineOfList, EncodedMachine.mkFromFn_acceptTable,
      EncodedMachine.mkFromFn_numQ, List.length_map, List.length_range]
  rejectTable_length := by
    simp only [encodeHeadMachine, encodeHeadMachineOfList, EncodedMachine.mkFromFn_rejectTable,
      EncodedMachine.mkFromFn_numQ, List.length_map, List.length_range]
  disjoint_accept_reject q := by
    let n := headNumQ (w.map fun a ↦ (eUnivΓ a).val).length
    have hlt1 : q.val < ((List.range n).map fun x ↦ decide (x = 3)).length := by
      rw [List.length_map, List.length_range]; exact q.isLt
    have hlt2 : q.val < ((List.range n).map fun x ↦ decide (x = 4)).length := by
      rw [List.length_map, List.length_range]; exact q.isLt
    change ¬ (((List.range n).map fun x ↦ decide (x = 3)).getD q.val false = true ∧
      ((List.range n).map fun x ↦ decide (x = 4)).getD q.val false = true)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range, decide_eq_true_eq]
    omega
  deltaTable_length := by
    simp only [encodeHeadMachine, encodeHeadMachineOfList, EncodedMachine.mkFromFn_deltaTable,
      EncodedMachine.mkFromFn_numQ, List.length_map, List.length_range]
  deltaTable_spec row hrow := by
    simp only [encodeHeadMachine, encodeHeadMachineOfList, EncodedMachine.mkFromFn_deltaTable,
      List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨q, hq, rfl⟩
    refine ⟨by simp only [encodeHeadMachine, encodeHeadMachineOfList, EncodedMachine.mkFromFn_numQ,
      EncodedMachine.mkFromFn_beta, List.length_map, List.length_range], fun x hx ↦ ?_⟩
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨nc, _, rfl⟩
    have hlen : (w.map fun a ↦ (eUnivΓ a).val).length = w.length := List.length_map _
    change encodeHeadDelta (w.map fun a ↦ (eUnivΓ a).val) (q, nc) <
      headNumQ (w.map fun a ↦ (eUnivΓ a).val).length
    rw [hlen] at hq ⊢
    exact encodeHeadDelta_lt w hq nc

private theorem encodeNbhd_finCongr (β : ℕ) {n₁ n₂ : ℕ} (h : n₁ = n₂) (N : Fin n₂ → Fin (β + 1)) :
    encodeNbhd β N = encodeNbhd β (fun k : Fin n₁ ↦ N (finCongr h k)) := by
  subst h; rfl

private theorem encodeHeadMachine_numQ (w : List UnivΓ) :
    (encodeHeadMachine w).numQ = headNumQ w.length := by
  change headNumQ (w.map fun a ↦ (eUnivΓ a).val).length = headNumQ w.length
  rw [List.length_map]

private theorem encodeHeadMachine_mkFromFn_wf (w : List UnivΓ) :
    (EncodedMachine.mkFromFn
      (fun l : List ℕ ↦ headNumQ l.length) (fun _ ↦ 3) (fun _ ↦ 1) (fun _ l ↦ l)
      (fun _ q ↦ decide (q = 3)) (fun _ q ↦ decide (q = 4)) encodeHeadDelta
      (w.map fun a ↦ (eUnivΓ a).val)).WellFormed :=
  encodeHeadMachine_wellFormed w

/-- Canonical isomorphism between `detHeadMachine (foldedTM M₀' w) (foldedStateEquiv w.length)`
and `(encodeHeadMachine w).toMachine`. -/
noncomputable def encodeHeadMachine_iso (w : List UnivΓ) :
    (detHeadMachine (foldedTM Turing.TM0.Universal.M₀' w) (foldedStateEquiv w.length)).Iso
      ((encodeHeadMachine w).toMachine (encodeHeadMachine_wellFormed w)) where
  eΛ := zmod3EquivFin3
  eQ := (headStateEquiv w).trans (finCongr (encodeHeadMachine_numQ w).symm)
  map_beta := detHeadMachine_beta _ _
  map_init l := by
    apply Fin.ext
    refine Eq.trans ?_ (mkFromFn_toMachine_init_val (encodeHeadMachine_mkFromFn_wf w)
      (zmod3EquivFin3 l)).symm
    have hinit : (detHeadMachine (foldedTM Turing.TM0.Universal.M₀' w)
        (foldedStateEquiv w.length)).init l = .init l := detHeadMachine_init _ _ l
    rw [hinit]
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, zmod3EquivFin3_val]
    rfl
  map_delta s N₁ N₂ hN := by
    set wn := w.map fun a ↦ (eUnivΓ a).val
    have hlen : wn.length = w.length := List.length_map _
    let eFin : Fin (headNumQ w.length) ≃ Fin (encodeHeadMachine w).numQ :=
      finCongr (encodeHeadMachine_numQ w).symm
    let N₂' : Fin (headNumQ w.length) → Fin 2 := fun k ↦ N₂ (eFin k)
    have hN' : ∀ x, (N₁ x).val = (N₂' (headStateEquiv w x)).val := fun x ↦ hN x
    have henc : encodeNbhd 1 N₂ = encodeNbhd 1 N₂' :=
      encodeNbhd_finCongr 1 (encodeHeadMachine_numQ w).symm N₂
    apply Fin.ext
    refine Eq.trans ?_ (mkFromFn_toMachine_delta_val (encodeHeadMachine_mkFromFn_wf w) _ N₂).symm
    let N₁' : HeadState (foldedTM Turing.TM0.Universal.M₀' w) → Fin 2 :=
      fun x ↦ ⟨(N₁ x).val, Nat.lt_of_lt_of_eq (N₁ x).isLt
        (congrArg (· + 1) (detHeadMachine_beta _ _))⟩
    have hdel_eq : (detHeadMachine (foldedTM Turing.TM0.Universal.M₀' w)
        (foldedStateEquiv w.length)).delta s N₁ =
        detHeadDelta (foldedTM Turing.TM0.Universal.M₀' w) (foldedTMStateEquiv w) s N₁' :=
      detHeadMachine_delta _ _ s N₁ N₁' (fun _ ↦ rfl)
    have hN1' : ∀ x, (N₁' x).val = (N₂' (headStateEquiv w x)).val := fun x ↦ hN' x
    change (headStateEquiv w ((detHeadMachine _ _).delta s N₁)).val =
      encodeHeadDelta wn ((headStateEquiv w s).val, encodeNbhd 1 N₂)
    rw [hdel_eq, henc]
    clear hN' hN hdel_eq
    revert hN1'; generalize N₁' = N₁_f; clear N₁' N₁; revert N₁_f; intro N₁ hN'
    cases s with
    | accept =>
      rw [detHeadDelta_accept]
      dsimp only [headStateEquiv, Equiv.coe_fn_mk, encodeHeadDelta]
      simp only [↓reduceIte]
    | reject =>
      rw [detHeadDelta_reject]
      dsimp only [headStateEquiv, Equiv.coe_fn_mk, encodeHeadDelta]
      simp only [show (4 : ℕ) ≠ 3 by omega, ↓reduceIte]
    | init n =>
      have hnlt := ZMod.val_lt n
      rw [detHeadDelta_init]
      dsimp only [headStateEquiv, Equiv.coe_fn_mk, encodeHeadDelta]
      rw [hlen]
      simp only [show n.val ≠ 3 by omega, show n.val ≠ 4 by omega, hnlt, ↓reduceIte]
      have hd2 : nbhdDigit 1 (encodeNbhd 1 N₂') 2 = (N₁ (.init 2)).val := by
        rw [hN', nbhdDigit_encodeNbhd 1 N₂' ⟨2, by dsimp only [headNumQ]; omega⟩]; rfl
      rw [hd2]
      have hn0_iff : n = 0 ↔ n.val = 0 := by
        constructor
        · intro h; rw [h]; rfl
        · intro h; rw [← ZMod.natCast_zmod_val n, h]; rfl
      by_cases hc : n = 0 ∧ ¬ 0 < (N₁ (.init 2)).val
      · have hc' : n.val = 0 ∧ (N₁ (.init 2)).val = 0 := ⟨hn0_iff.mp hc.1, by omega⟩
        rw [ite_eq_left hc, ite_eq_left hc']
        change packTape w.length 0 (foldedSymEquiv .blank).val
            ((foldedStateEquiv w.length .start).val + 1) 0 0 =
          packTape w.length 0 0 1 0 0
        rw [foldedSymEquiv_blank_val, foldedStateEquiv_start_val]
      · have hc' : ¬ (n.val = 0 ∧ (N₁ (.init 2)).val = 0) :=
          fun h ↦ hc ⟨hn0_iff.mpr h.1, by omega⟩
        rw [ite_eq_right hc, ite_eq_right hc']
        change packTape w.length n.val (foldedSymEquiv .blank).val 0 0 0 =
          packTape w.length n.val 0 0 0 0
        rw [foldedSymEquiv_blank_val]
    | tape n sym head digit carry =>
      set hCode := headCode w head
      have hh_lt : hCode < nFoldQ w.length + 1 := headCode_lt head
      have hd_lt : digit.val < headBaseCode w.length := by
        rw [← headBase_foldedTM w]; exact digit.isLt
      have hc_lt : carry.toNat < 2 := by cases carry <;> simp
      have hinner := packTape_inner_lt (foldedTMSymEquiv w sym).isLt hh_lt hd_lt hc_lt
      set qIdx := packTape w.length n.val (foldedTMSymEquiv w sym).val hCode digit.val carry.toNat
      have hq_ge5 : 5 ≤ qIdx := by dsimp only [qIdx, packTape]; omega
      have hsub5 : qIdx - 5 = n.val * headBlock w.length +
          ((((foldedTMSymEquiv w sym).val * (nFoldQ w.length + 1) + hCode) *
            headBaseCode w.length + digit.val) * 2 + carry.toNat) := by
        dsimp only [qIdx, packTape]; omega
      have hdiv_blk : (qIdx - 5) / headBlock w.length = n.val := by
        rw [hsub5]; exact mul_right_add_div (headBlock_pos w.length) hinner
      have hmod_blk : (qIdx - 5) % headBlock w.length =
          (((foldedTMSymEquiv w sym).val * (nFoldQ w.length + 1) + hCode) *
            headBaseCode w.length + digit.val) * 2 + carry.toNat := by
        rw [hsub5]; exact mul_right_add_mod hinner
      have hbpos : 0 < headBaseCode w.length := by have := headBaseCode_ge_six w.length; omega
      have hcar_eq : ((qIdx - 5) % headBlock w.length) % 2 = carry.toNat := by
        rw [hmod_blk]; exact mul_right_add_mod hc_lt
      have hj1_eq : ((qIdx - 5) % headBlock w.length) / 2 =
          ((foldedTMSymEquiv w sym).val * (nFoldQ w.length + 1) + hCode) *
            headBaseCode w.length + digit.val := by
        rw [hmod_blk]; exact mul_right_add_div (by omega) hc_lt
      have hd_eq : (((qIdx - 5) % headBlock w.length) / 2) % headBaseCode w.length = digit.val := by
        rw [hj1_eq]; exact mul_right_add_mod hd_lt
      have hj2_eq : (((qIdx - 5) % headBlock w.length) / 2) / headBaseCode w.length =
          (foldedTMSymEquiv w sym).val * (nFoldQ w.length + 1) + hCode := by
        rw [hj1_eq]; exact mul_right_add_div hbpos hd_lt
      have hhC_eq : ((((qIdx - 5) % headBlock w.length) / 2) / headBaseCode w.length) %
          (nFoldQ w.length + 1) = hCode := by
        rw [hj2_eq]; exact mul_right_add_mod hh_lt
      have hsym_eq : ((((qIdx - 5) % headBlock w.length) / 2) / headBaseCode w.length) /
          (nFoldQ w.length + 1) = (foldedTMSymEquiv w sym).val := by
        rw [hj2_eq]; exact mul_right_add_div (Nat.succ_pos _) hh_lt
      have hd3 : nbhdDigit 1 (encodeNbhd 1 N₂') 3 = (N₁ .accept).val := by
        rw [hN', nbhdDigit_encodeNbhd 1 N₂' ⟨3, by dsimp only [headNumQ]; omega⟩]; rfl
      have hd4 : nbhdDigit 1 (encodeNbhd 1 N₂') 4 = (N₁ .reject).val := by
        rw [hN', nbhdDigit_encodeNbhd 1 N₂' ⟨4, by dsimp only [headNumQ]; omega⟩]; rfl
      have hnext_val : (n + 1).val = (n.val + 1) % 3 := by fin_cases n <;> decide
      have hprev_val : (n - 1).val = (n.val + 2) % 3 := by fin_cases n <;> decide
      have hhasNext_iff : anyTapeInBlock (encodeNbhd 1 N₂')
          (5 + ((n.val + 1) % 3) * headBlock w.length) (headBlock w.length) false = true ↔
          headHasNextTape (foldedTM Turing.TM0.Universal.M₀' w) N₁ n := by
        rw [← hnext_val, anyTapeInBlock_eq_true_iff w N₂' (n + 1) false, headHasNextTape_iff]
        constructor
        · rintro ⟨s', h', d', c', hp, _⟩; exact ⟨s', h', d', c', by rw [hN']; exact hp⟩
        · rintro ⟨s', h', d', c', hp⟩; exact ⟨s', h', d', c', by rwa [← hN'], fun h ↦ by cases h⟩
      have hhasPrev_iff : anyTapeInBlock (encodeNbhd 1 N₂')
          (5 + ((n.val + 2) % 3) * headBlock w.length) (headBlock w.length) false = true ↔
          headHasPrevTape (foldedTM Turing.TM0.Universal.M₀' w) N₁ n := by
        rw [← hprev_val, anyTapeInBlock_eq_true_iff w N₂' (n - 1) false, headHasPrevTape_iff]
        constructor
        · rintro ⟨s', h', d', c', hp, _⟩; exact ⟨s', h', d', c', by rw [hN']; exact hp⟩
        · rintro ⟨s', h', d', c', hp⟩; exact ⟨s', h', d', c', by rwa [← hN'], fun h ↦ by cases h⟩
      have hprevCar_iff : anyTapeInBlock (encodeNbhd 1 N₂')
          (5 + ((n.val + 2) % 3) * headBlock w.length) (headBlock w.length) true = true ↔
          headPrevCarry (foldedTM Turing.TM0.Universal.M₀' w) N₁ n := by
        rw [← hprev_val, anyTapeInBlock_eq_true_iff w N₂' (n - 1) true, headPrevCarry_iff]
        constructor
        · rintro ⟨s', h', d', c', hp, hc⟩
          rw [hc rfl] at hp; exact ⟨s', h', d', by rw [hN']; exact hp⟩
        · rintro ⟨s', h', d', hp⟩
          exact ⟨s', h', d', true, by rwa [← hN'], fun _ ↦ rfl⟩
      rw [detHeadDelta_tape]
      have hqIdx_eq : (headStateEquiv w (.tape n sym head digit carry)).val = qIdx := rfl
      rw [hqIdx_eq]
      dsimp only [encodeHeadDelta]
      rw [hlen]
      simp only [show qIdx ≠ 3 by omega, show qIdx ≠ 4 by omega, show ¬ qIdx < 3 by omega,
        ↓reduceIte, hd3, hd4]
      by_cases ha : 0 < (N₁ .accept).val
      · simp only [ha, ↓reduceIte]; rfl
      · simp only [ha, ↓reduceIte]
        by_cases hr : 0 < (N₁ .reject).val
        · simp only [hr, ↓reduceIte]; rfl
        · simp only [hr, ↓reduceIte, hdiv_blk, hcar_eq, hd_eq, hhC_eq, hsym_eq]
          have hov_iff : (carry.toNat = 1 ∧
              anyTapeInBlock (encodeNbhd 1 N₂') (5 + (n.val + 1) % 3 * headBlock w.length)
                (headBlock w.length) false = false) ↔
              (carry = true ∧ ¬ headHasNextTape (foldedTM Turing.TM0.Universal.M₀' w) N₁ n) := by
            rw [Bool.eq_false_iff, ne_eq, hhasNext_iff]
            cases carry <;> simp
          by_cases hov : carry = true ∧ ¬ headHasNextTape (foldedTM Turing.TM0.Universal.M₀' w) N₁ n
          · rw [ite_eq_left hov, ite_eq_left (hov_iff.mpr hov)]; rfl
          · rw [ite_eq_right hov, ite_eq_right (mt hov_iff.mp hov)]
            have hinc_iff : (anyTapeInBlock (encodeNbhd 1 N₂')
                (5 + (n.val + 2) % 3 * headBlock w.length) (headBlock w.length) false = false ∨
              anyTapeInBlock (encodeNbhd 1 N₂')
                (5 + (n.val + 2) % 3 * headBlock w.length) (headBlock w.length) true = true) ↔
              (¬ headHasPrevTape (foldedTM Turing.TM0.Universal.M₀' w) N₁ n ∨
                headPrevCarry (foldedTM Turing.TM0.Universal.M₀' w) N₁ n) := by
              rw [Bool.eq_false_iff, ne_eq, hhasPrev_iff, hprevCar_iff]
            set incP := ¬ headHasPrevTape (foldedTM Turing.TM0.Universal.M₀' w) N₁ n ∨
              headPrevCarry (foldedTM Turing.TM0.Universal.M₀' w) N₁ n
            classical
            have hd'_eq : (headTickDigit (foldedTM Turing.TM0.Universal.M₀' w) digit
                (decide incP)).1.val =
                if anyTapeInBlock (encodeNbhd 1 N₂') (5 + (n.val + 2) % 3 * headBlock w.length)
                    (headBlock w.length) false = false ∨
                  anyTapeInBlock (encodeNbhd 1 N₂') (5 + (n.val + 2) % 3 * headBlock w.length)
                    (headBlock w.length) true = true then
                  if digit.val + 1 < headBaseCode w.length then digit.val + 1 else 0
                else digit.val := by
              rw [headTickDigit_eq]
              by_cases hi : incP
              · simp only [hi, decide_true, hinc_iff.mpr hi, ↓reduceIte, headBase_foldedTM]
                split_ifs <;> rfl
              · simp only [hi, decide_false, Bool.false_eq_true, mt hinc_iff.mp hi, ↓reduceIte]
            have hc'_eq : (headTickDigit (foldedTM Turing.TM0.Universal.M₀' w) digit
                (decide incP)).2.toNat =
                if anyTapeInBlock (encodeNbhd 1 N₂') (5 + (n.val + 2) % 3 * headBlock w.length)
                    (headBlock w.length) false = false ∨
                  anyTapeInBlock (encodeNbhd 1 N₂') (5 + (n.val + 2) % 3 * headBlock w.length)
                    (headBlock w.length) true = true then
                  if digit.val + 1 < headBaseCode w.length then 0 else 1
                else 0 := by
              rw [headTickDigit_eq]
              by_cases hi : incP
              · simp only [hi, decide_true, hinc_iff.mpr hi, ↓reduceIte, headBase_foldedTM]
                split_ifs <;> rfl
              · simp only [hi, decide_false, Bool.false_eq_true, mt hinc_iff.mp hi, ↓reduceIte]; rfl
            dsimp only [incP] at hd'_eq hc'_eq
            cases head with
            | some st =>
              dsimp only [hCode, headCode]
              simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
              have hspec := foldedDeltaCode_tm_spec w st sym
              change foldedDeltaCode wn _ _ = _ at hspec
              rw [hspec]
              cases hdel : (foldedTM Turing.TM0.Universal.M₀' w).delta st sym with
              | none => dsimp only []; simp only [↓reduceIte]; rfl
              | some res =>
                rcases res with ⟨q', γ', dir⟩
                cases dir with
                | right =>
                  dsimp only []
                  have hpos_p := packDelta_pos (foldedTMStateEquiv w q').val
                    (foldedTMSymEquiv w γ').val 1
                  rw [ite_eq_right (Nat.ne_of_gt hpos_p)]
                  simp only [packDelta_dir _ _ _ (show (1 : ℕ) < 2 by decide),
                    packDelta_sym _ _ _ (show (1 : ℕ) < 2 by decide) (foldedTMSymEquiv w γ').isLt,
                    ↓reduceIte]
                  by_cases hnn : ¬ headHasNextTape (foldedTM Turing.TM0.Universal.M₀' w) N₁ n
                  · have hnn' : anyTapeInBlock (encodeNbhd 1 N₂')
                        (5 + (n.val + 1) % 3 * headBlock w.length)
                        (headBlock w.length) false = false :=
                      Bool.eq_false_iff.mpr (mt hhasNext_iff.mp hnn)
                    rw [ite_eq_left hnn, ite_eq_left hnn']; rfl
                  · have hnn' : ¬ anyTapeInBlock (encodeNbhd 1 N₂')
                        (5 + (n.val + 1) % 3 * headBlock w.length)
                        (headBlock w.length) false = false := by
                      rw [Bool.eq_false_iff, ne_eq, hhasNext_iff]; exact hnn
                    rw [ite_eq_right hnn, ite_eq_right hnn', headStateEquiv_tape_val]
                    dsimp only [headCode]
                    rw [hd'_eq, hc'_eq]
                | left =>
                  dsimp only []
                  have hpos_p := packDelta_pos (foldedTMStateEquiv w q').val
                    (foldedTMSymEquiv w γ').val 0
                  rw [ite_eq_right (Nat.ne_of_gt hpos_p)]
                  simp only [packDelta_dir _ _ _ (show (0 : ℕ) < 2 by decide),
                    packDelta_sym _ _ _ (show (0 : ℕ) < 2 by decide) (foldedTMSymEquiv w γ').isLt,
                    packDelta_state _ _ _ (show (0 : ℕ) < 2 by decide) (foldedTMSymEquiv w γ').isLt,
                    Nat.zero_ne_one, ↓reduceIte]
                  by_cases hnp : ¬ headHasPrevTape (foldedTM Turing.TM0.Universal.M₀' w) N₁ n
                  · have hnp' : anyTapeInBlock (encodeNbhd 1 N₂')
                        (5 + (n.val + 2) % 3 * headBlock w.length)
                        (headBlock w.length) false = false :=
                      Bool.eq_false_iff.mpr (mt hhasPrev_iff.mp hnp)
                    rw [ite_eq_left hnp, ite_eq_left hnp', headStateEquiv_tape_val]
                    dsimp only [headCode]
                    rw [hd'_eq, hc'_eq]
                  · have hnp' : ¬ anyTapeInBlock (encodeNbhd 1 N₂')
                        (5 + (n.val + 2) % 3 * headBlock w.length)
                        (headBlock w.length) false = false := by
                      rw [Bool.eq_false_iff, ne_eq, hhasPrev_iff]; exact hnp
                    rw [ite_eq_right hnp, ite_eq_right hnp', headStateEquiv_tape_val]
                    dsimp only [headCode]
                    rw [hd'_eq, hc'_eq]
            | none =>
              dsimp only [hCode, headCode]
              simp only [Nat.not_lt_zero, ↓reduceIte]
              have hminL := minIncomingInBlock_spec w N₂' n .right
              have hminR := minIncomingInBlock_spec w N₂' n .left
              dsimp only [] at hminL hminR
              have hpredL : (fun q' : (foldedTM Turing.TM0.Universal.M₀' w).Q ↦
                  ∃ sym' q d' c' γ',
                    0 < (N₂' (headStateEquiv w (.tape (n - 1) sym' (some q) d' c'))).val ∧
                    (foldedTM Turing.TM0.Universal.M₀' w).delta q sym' = some (q', γ', .right)) =
                  headIncomingLeft (foldedTM Turing.TM0.Universal.M₀' w) N₁ n := by
                funext q'; apply propext; rw [headIncomingLeft_iff]; simp only [hN']
              have hpredR : (fun q' : (foldedTM Turing.TM0.Universal.M₀' w).Q ↦
                  ∃ sym' q d' c' γ',
                    0 < (N₂' (headStateEquiv w (.tape (n + 1) sym' (some q) d' c'))).val ∧
                    (foldedTM Turing.TM0.Universal.M₀' w).delta q sym' = some (q', γ', .left)) =
                  headIncomingRight (foldedTM Turing.TM0.Universal.M₀' w) N₁ n := by
                funext q'; apply propext; rw [headIncomingRight_iff]; simp only [hN']
              rw [hprev_val, hpredL] at hminL
              rw [hnext_val, hpredR] at hminR
              change _ = if minIncomingInBlock wn (encodeNbhd 1 N₂')
                  (5 + (n.val + 2) % 3 * headBlock w.length) 1 < nFoldQ w.length then _ else _
              rw [hminL, hminR]
              cases hL : detFindMin (foldedTMStateEquiv w)
                  (headIncomingLeft (foldedTM Turing.TM0.Universal.M₀' w) N₁ n) with
              | some q' =>
                dsimp only []
                rw [ite_eq_left (foldedTMStateEquiv w q').isLt, headStateEquiv_tape_val]
                dsimp only [headCode]
                rw [hd'_eq, hc'_eq]
              | none =>
                dsimp only []
                simp only [Nat.lt_irrefl, ↓reduceIte]
                cases hR : detFindMin (foldedTMStateEquiv w)
                    (headIncomingRight (foldedTM Turing.TM0.Universal.M₀' w) N₁ n) with
                | some q' =>
                  dsimp only []
                  rw [ite_eq_left (foldedTMStateEquiv w q').isLt, headStateEquiv_tape_val]
                  dsimp only [headCode]
                  rw [hd'_eq, hc'_eq]
                | none =>
                  dsimp only []
                  simp only [Nat.lt_irrefl, ↓reduceIte]
                  rw [headStateEquiv_tape_val]
                  dsimp only [headCode]
                  rw [hd'_eq, hc'_eq]
  map_accept s := by
    refine Iff.trans (detHeadMachine_mem_accept_iff _ _ s)
      (Iff.trans ?_ (mkFromFn_toMachine_mem_accept_iff (encodeHeadMachine_mkFromFn_wf w) _).symm)
    change s = .accept ↔ decide ((headStateEquiv w s).val = 3) = true
    rw [decide_eq_true_eq]
    cases s with
    | init n =>
      have := ZMod.val_lt n; simp only [headStateEquiv, Equiv.coe_fn_mk]
      constructor <;> intro h <;> first | cases h | omega
    | accept => simp [headStateEquiv]
    | reject => simp [headStateEquiv]
    | tape n sym h d c =>
      have hge5 : 5 ≤ (headStateEquiv w (.tape n sym h d c)).val := by
        rw [headStateEquiv_tape_val]; dsimp only [packTape]; omega
      constructor <;> intro hc <;> first | cases hc | omega
  map_reject s := by
    refine Iff.trans (detHeadMachine_mem_reject_iff _ _ s)
      (Iff.trans ?_ (mkFromFn_toMachine_mem_reject_iff (encodeHeadMachine_mkFromFn_wf w) _).symm)
    change s = .reject ↔ decide ((headStateEquiv w s).val = 4) = true
    rw [decide_eq_true_eq]
    cases s with
    | init n =>
      have := ZMod.val_lt n; simp only [headStateEquiv, Equiv.coe_fn_mk]
      constructor <;> intro h <;> first | cases h | omega
    | accept => simp [headStateEquiv]
    | reject => simp [headStateEquiv]
    | tape n sym h d c =>
      have hge5 : 5 ≤ (headStateEquiv w (.tape n sym h d c)).val := by
        rw [headStateEquiv_tape_val]; dsimp only [packTape]; omega
      constructor <;> intro hc <;> first | cases hc | omega

/-- The label bijection of `encodeHeadMachine_iso w` agrees with `zmod3EquivFin3`. -/
theorem encodeHeadMachine_iso_eΛ (w : List UnivΓ) (z : ZMod 3) :
    ((encodeHeadMachine_iso w).eΛ z).val = (zmod3EquivFin3 z).val := by
  dsimp only [encodeHeadMachine_iso]; rfl

/-- `encodeHeadMachine w` has `numΛ = 3`. -/
theorem encodeHeadMachine_numΛ (w : List UnivΓ) : (encodeHeadMachine w).numΛ = 3 := by rfl

end

end Papers.arxiv_2504_07339
