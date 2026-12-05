module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.SourcesHardnessTM
public import Papers.arxiv_2504_04639.PatternBuilder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-!
# TFNP-Hardness of the 3D Super-Grid (`prop:3-grid` (1))

This module proves **Proposition `prop:3-grid` (1)** (`tfnpHard_sPCSP_superGrid`, `main.tex:1336`)
of Larrauri (`arXiv:2504.04639`), reducing the binary-input Turing-machine search family `{R_M}`
of `SourcesHardnessTM` to `{sPCSP(Γ^+, T)}` via finite 3D super-grid tiling structures with
binary floor indexing.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM Cslib.Complexity

section HardnessSuperGrid

/-! ### Shared Polynomial-Time Lookup and Tuple Helpers -/

private def lookupSuperTrans (M : BinNTM) (tbl : List (List Bool × M.Trans))
    (u : List Bool) : M.Trans :=
  match tbl with
  | [] => (M.q0, none, M.q0, none, .R)
  | (k, v) :: rest => if u = k then v else lookupSuperTrans M rest u

private theorem lookupSuperTrans_mem (M : BinNTM) {tbl : List (List Bool × M.Trans)}
    (hnodup : ∀ p₁ ∈ tbl, ∀ p₂ ∈ tbl, p₁.1 = p₂.1 → p₁.2 = p₂.2)
    {k : List Bool} {v : M.Trans} (hkv : (k, v) ∈ tbl) :
    lookupSuperTrans M tbl k = v := by
  induction tbl with
  | nil => cases hkv
  | cons hd tl ih =>
    rcases hd with ⟨k₀, v₀⟩
    simp only [lookupSuperTrans]
    by_cases heq : k = k₀
    · subst heq
      simp only [↓reduceIte]
      exact hnodup (k, v₀) List.mem_cons_self (k, v) hkv rfl
    · simp only [heq, ↓reduceIte]
      rcases List.mem_cons.mp hkv with h | h
      · exact (heq (congrArg Prod.fst h)).elim
      · exact ih (fun p₁ h₁ p₂ h₂ =>
          hnodup p₁ (List.mem_cons_of_mem _ h₁) p₂ (List.mem_cons_of_mem _ h₂)) h

private theorem computableInPolyTime_lookupSuperTrans (M : BinNTM)
    (tbl : List (List Bool × M.Trans)) :
    ComputableInPolyTime (lookupSuperTrans M tbl) encBits M.encTrans := by
  induction tbl with
  | nil => exact ComputableInPolyTime.const _
  | cons hd tl ih =>
    rcases hd with ⟨k₀, v₀⟩
    have heq : ComputableInPolyTime (fun u : List Bool => decide (u = k₀)) encBits encBool := by
      fun_prop
    exact (ComputableInPolyTime.ite' heq (ComputableInPolyTime.const v₀) ih).of_enc_eq fun u =>
      congrArg M.encTrans <| by by_cases h : u = k₀ <;> simp [lookupSuperTrans, h]

private theorem poly_pairNatListSuper {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => [f x, g x]) enc (encList encNat) :=
  ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hf)
    (ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hg)
      (ComputableInPolyTime.const []))

/-! ### Binary Floor Encoding and 3D Super-Grid Tiling -/

private def bitsToPos (x : List Bool) : ℕ :=
  x.foldr (fun b acc => 2 * acc + if b then 1 else 0) 1

private theorem bitsToPos_pos (x : List Bool) : 1 ≤ bitsToPos x := by
  induction x with
  | nil => decide
  | cons b rest ih =>
    cases b <;> simp only [bitsToPos, List.foldr_cons, ↓reduceIte, Bool.false_eq_true] at ih ⊢ <;>
      omega

private theorem bitsToPos_ge_pow (x : List Bool) : 2 ^ x.length ≤ bitsToPos x := by
  induction x with
  | nil => decide
  | cons b rest ih =>
    cases b <;>
      simp only [bitsToPos, List.foldr_cons, List.length_cons, pow_succ', ↓reduceIte,
        Bool.false_eq_true] at ih ⊢ <;> omega

private theorem bitsToPos_lt_pow (x : List Bool) : bitsToPos x < 2 ^ (x.length + 1) := by
  induction x with
  | nil => decide
  | cons b rest ih =>
    cases b <;>
      simp only [bitsToPos, List.foldr_cons, List.length_cons, pow_succ', ↓reduceIte,
        Bool.false_eq_true] at ih ⊢ <;> omega

private theorem nat_bits_bitsToPos (x : List Bool) : Nat.bits (bitsToPos x) = x ++ [true] := by
  induction x with
  | nil => simp [bitsToPos]
  | cons b rest ih =>
    have hne : bitsToPos rest ≠ 0 := by have := bitsToPos_pos rest; omega
    have hbit : bitsToPos (b :: rest) = Nat.bit b (bitsToPos rest) := by
      cases b <;> simp [bitsToPos, Nat.bit]
    rw [hbit, Nat.bits_append_bit _ _ (fun h => (hne h).elim), ih]
    rfl

private def wordOfPos (z : ℕ) : List Bool := (Nat.bits z).dropLast

private theorem nat_bits_ne_nil_of_ne_zero {m : ℕ} (hm : m ≠ 0) : Nat.bits m ≠ [] := by
  induction m using Nat.binaryRec with
  | zero => exact (hm rfl).elim
  | bit b k _ =>
    by_cases hk : k = 0
    · subst hk
      cases b
      · simp at hm
      · simp [Nat.bit]
    · rw [Nat.bits_append_bit k b (fun h => (hk h).elim)]
      exact List.cons_ne_nil _ _

private theorem bitsToPos_wordOfPos {z : ℕ} (hz : 1 ≤ z) : bitsToPos (wordOfPos z) = z := by
  induction z using Nat.binaryRec with
  | zero => omega
  | bit b m ih =>
    by_cases hm : m = 0
    · subst hm
      cases b
      · simp only [Nat.bit_false] at hz; omega
      · simp [Nat.bit, wordOfPos, bitsToPos]
    · have hmPos : 1 ≤ m := by omega
      have hneBits : Nat.bits m ≠ [] := nat_bits_ne_nil_of_ne_zero hm
      have hEq : Nat.bits (Nat.bit b m) = b :: Nat.bits m :=
        Nat.bits_append_bit m b (fun h => (hm h).elim)
      have hdrop : (b :: Nat.bits m).dropLast = b :: (Nat.bits m).dropLast := by
        cases hbm : Nat.bits m with
        | nil => exact (hneBits hbm).elim
        | cons _ _ => rfl
      rw [wordOfPos, hEq, hdrop]
      change 2 * bitsToPos (wordOfPos m) + (if b then 1 else 0) = Nat.bit b m
      rw [ih hmPos]
      cases b <;> simp [Nat.bit]

private theorem computableInPolyTime_bitsToPos :
    ComputableInPolyTime bitsToPos encBits encNat :=
  (ComputableInPolyTime.bitsAppend ComputableInPolyTime.id'
    (ComputableInPolyTime.const [true])).of_enc_eq fun x => by
      rw [encNat_apply, nat_bits_bitsToPos]; rfl

private def binDigit (z i : ℕ) : Option Bool :=
  if z / 2 ^ i = 0 then none else some ((z / 2 ^ i) % 2 == 1)

private def allOnesBefore (z i : ℕ) : Bool :=
  decide (z % 2 ^ i = 2 ^ i - 1)

private def incBinDigit (d : Option Bool) (carry : Bool) : Option Bool :=
  match d, carry with
  | d, false => d
  | none, true => some true
  | some false, true => some true
  | some true, true => some false

private def tapeSymFromBin (binCur binNext : Option Bool) : Option Bool :=
  if binNext.isNone then none else binCur

private theorem binDigit_one (i : ℕ) :
    binDigit 1 i = if i = 0 then some true else none := by
  cases i with
  | zero => simp [binDigit]
  | succ k =>
    have hgt : 1 < 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ']; omega
    simp [binDigit, Nat.div_eq_of_lt hgt]

private theorem binDigit_two_mul {z : ℕ} (hz : 1 ≤ z) (i : ℕ) :
    binDigit (2 * z) i = if i = 0 then some false else binDigit z (i - 1) := by
  cases i with
  | zero =>
    simp only [↓reduceIte, binDigit, pow_zero, Nat.div_one]
    have hne : 2 * z ≠ 0 := by omega
    simp [hne]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, binDigit, pow_succ',
      Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]

private theorem allOnesBefore_zero (z : ℕ) : allOnesBefore z 0 = true := by
  simp [allOnesBefore, Nat.mod_one]

private theorem allOnesBefore_succ (z i : ℕ) :
    allOnesBefore z (i + 1) = (allOnesBefore z i && (binDigit z i == some true)) := by
  have hpos : 0 < 2 ^ i := Nat.one_le_two_pow
  have hdiv : z % 2 ^ (i + 1) = (z / 2 ^ i % 2) * 2 ^ i + z % 2 ^ i := by
    have h1 := Nat.div_add_mod z (2 ^ i)
    have h2 := Nat.div_add_mod (z / 2 ^ i) 2
    have h3 : z = (z / 2 ^ i / 2) * 2 ^ (i + 1) + ((z / 2 ^ i % 2) * 2 ^ i + z % 2 ^ i) := by
      rw [pow_succ]; nlinarith
    have hlt : (z / 2 ^ i % 2) * 2 ^ i + z % 2 ^ i < 2 ^ (i + 1) := by
      have hlt1 := Nat.mod_lt z hpos
      have hlt2 := Nat.mod_lt (z / 2 ^ i) (by decide : 0 < 2)
      rw [pow_succ]; nlinarith
    conv_lhs => rw [h3]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
  simp only [allOnesBefore, binDigit]
  by_cases hq : z / 2 ^ i = 0
  · have hlt : z < 2 ^ i := (Nat.div_eq_zero_iff_lt hpos).mp hq
    have hne : ¬ z % 2 ^ (i + 1) = 2 ^ (i + 1) - 1 := by
      rw [Nat.mod_eq_of_lt (by rw [pow_succ']; omega)]; rw [pow_succ']; omega
    simp [hq, hne]
  · simp only [hq, ↓reduceIte]
    by_cases hr : z % 2 ^ i = 2 ^ i - 1
    · by_cases hb : z / 2 ^ i % 2 = 1
      · have heq : z % 2 ^ (i + 1) = 2 ^ (i + 1) - 1 := by rw [hdiv, hb, hr, pow_succ']; omega
        simp [hr, hb, heq]
      · have hb0 : z / 2 ^ i % 2 = 0 := by omega
        have hne : ¬ z % 2 ^ (i + 1) = 2 ^ (i + 1) - 1 := by rw [hdiv, hb0, hr, pow_succ']; omega
        simp [hr, hb0, hne]
    · have hne : ¬ z % 2 ^ (i + 1) = 2 ^ (i + 1) - 1 := by
        have hlt1 := Nat.mod_lt z hpos
        have hb : z / 2 ^ i % 2 = 0 ∨ z / 2 ^ i % 2 = 1 := by omega
        rcases hb with hb | hb <;> rw [hdiv, hb, pow_succ'] <;> omega
      simp [hr, hne]

private theorem binDigit_succ (z i : ℕ) :
    binDigit (z + 1) i = incBinDigit (binDigit z i) (allOnesBefore z i) := by
  have hpos : 0 < 2 ^ i := Nat.one_le_two_pow
  have hdm := Nat.div_add_mod z (2 ^ i)
  have hrm := Nat.mod_lt z hpos
  simp only [allOnesBefore, binDigit]
  by_cases hr : z % 2 ^ i = 2 ^ i - 1
  · have hz1 : z + 1 = 2 ^ i * (z / 2 ^ i + 1) := by
      rw [Nat.mul_add, mul_one]; omega
    have hdiv1 : (z + 1) / 2 ^ i = z / 2 ^ i + 1 := by
      rw [hz1, Nat.mul_div_right _ hpos]
    simp only [hr, decide_true, hdiv1, Nat.succ_ne_zero, ↓reduceIte]
    by_cases hq : z / 2 ^ i = 0
    · simp [hq, incBinDigit]
    · simp only [hq, ↓reduceIte]
      by_cases hb : z / 2 ^ i % 2 = 1
      · have hb1 : (z / 2 ^ i + 1) % 2 = 0 := by omega
        simp [hb, hb1, incBinDigit]
      · have hb0 : z / 2 ^ i % 2 = 0 := by omega
        have hb1 : (z / 2 ^ i + 1) % 2 = 1 := by omega
        simp [hb0, hb1, incBinDigit]
  · have hz1 : z + 1 = 2 ^ i * (z / 2 ^ i) + (z % 2 ^ i + 1) := by omega
    have hlt : z % 2 ^ i + 1 < 2 ^ i := by omega
    have hdiv1 : (z + 1) / 2 ^ i = z / 2 ^ i := by
      rw [hz1, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, add_zero]
    simp [hr, hdiv1, incBinDigit]

private theorem tapeSymFromBin_bitsToPos (x : List Bool) (i : ℕ) :
    tapeSymFromBin (binDigit (bitsToPos x) i) (binDigit (bitsToPos x) (i + 1)) = x[i]? := by
  induction x generalizing i with
  | nil =>
    cases i with
    | zero => simp [bitsToPos, binDigit, tapeSymFromBin]
    | succ k =>
      have hgt : 1 < 2 ^ (k + 2) := by
        have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; rw [pow_succ']; omega
      simp [bitsToPos, binDigit, tapeSymFromBin, Nat.div_eq_of_lt hgt]
  | cons b rest ih =>
    have hpos := bitsToPos_pos rest
    have hval : bitsToPos (b :: rest) = 2 * bitsToPos rest + if b then 1 else 0 := rfl
    have hdiv1 : bitsToPos (b :: rest) / 2 = bitsToPos rest := by
      rw [hval]; cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    cases i with
    | zero =>
      have hne0 : bitsToPos (b :: rest) ≠ 0 := by have := bitsToPos_pos (b :: rest); omega
      have hne1 : bitsToPos (b :: rest) / 2 ≠ 0 := by rw [hdiv1]; omega
      change tapeSymFromBin (binDigit (bitsToPos (b :: rest)) 0)
        (binDigit (bitsToPos (b :: rest)) 1) = some b
      simp only [tapeSymFromBin, binDigit, pow_zero, Nat.div_one, pow_one, hne0, hne1,
        ↓reduceIte, Option.isNone_some, Bool.false_eq_true]
      rw [hval]; cases b <;> simp
    | succ k =>
      have hdivk : ∀ m : ℕ, bitsToPos (b :: rest) / 2 ^ (m + 1) = bitsToPos rest / 2 ^ m := by
        intro m
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv1]
      have hd1 : binDigit (bitsToPos (b :: rest)) (k + 1) = binDigit (bitsToPos rest) k := by
        simp [binDigit, hdivk k]
      have hd2 : binDigit (bitsToPos (b :: rest)) (k + 2) = binDigit (bitsToPos rest) (k + 1) := by
        simp [binDigit, hdivk (k + 1)]
      rw [hd1, hd2, ih k, List.getElem?_cons_succ]

private theorem tapeSymFromBin_wordOfPos {z : ℕ} (hz : 1 ≤ z) (i : ℕ) :
    tapeSymFromBin (binDigit z i) (binDigit z (i + 1)) = (wordOfPos z)[i]? := by
  have h := tapeSymFromBin_bitsToPos (wordOfPos z) i
  rwa [bitsToPos_wordOfPos hz] at h

private structure SuperGridTile (M : BinNTM) where
  flr1 : Bool
  row0 : Bool
  col0 : Bool
  binPrev : Option Bool
  binCur : Option Bool
  binNext : Option Bool
  allOnesBefore : Bool
  sym : Option Bool
  headCur : Option M.Q
  headLeft : Option M.Q
  headRight : Option M.Q
  trans : M.Trans
  deriving DecidableEq

private def superGridTileEquiv (M : BinNTM) :
    SuperGridTile M ≃
      (Bool × Bool × Bool × Option Bool × Option Bool × Option Bool × Bool) ×
      (Option Bool × Option M.Q × Option M.Q × Option M.Q × M.Trans) where
  toFun t := ((t.flr1, t.row0, t.col0, t.binPrev, t.binCur, t.binNext, t.allOnesBefore),
    (t.sym, t.headCur, t.headLeft, t.headRight, t.trans))
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2.1, p.1.2.2.2.2.2.1,
    p.1.2.2.2.2.2.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv t := by cases t; rfl
  right_inv p := by rcases p with ⟨⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _⟩⟩; rfl

private noncomputable local instance instFintypeSuperGridTile (M : BinNTM) :
    Fintype (SuperGridTile M) :=
  Fintype.ofEquiv _ (superGridTileEquiv M).symm

private def superTileNextHead (M : BinNTM) (t : SuperGridTile M) : Option M.Q :=
  let (_, _, q', _, d) := t.trans
  match d with
  | .R => if t.headLeft.isSome then some q' else none
  | .L =>
    if t.col0 then
      if t.headCur.isSome || t.headRight.isSome then some q' else none
    else
      if t.headRight.isSome then some q' else none

private def superTileNextSym (M : BinNTM) (t : SuperGridTile M) : Option Bool :=
  let (_, _, _, a', _) := t.trans
  match t.headCur with
  | some _ => a'
  | none => t.sym

private def superTileOk (M : BinNTM) (t : SuperGridTile M) : Prop :=
  t.trans.2.2 ∈ M.trans t.trans.1 t.trans.2.1 ∧
  (∀ q, t.headCur = some q → q = t.trans.1 ∧ t.sym = t.trans.2.1) ∧
  (t.col0 = true → t.headLeft = none ∧ t.binPrev = some false ∧ t.allOnesBefore = true) ∧
  (t.row0 = true → t.sym = tapeSymFromBin t.binCur t.binNext)

private def superTileO (M : BinNTM) (t : SuperGridTile M) : Prop :=
  superTileOk M t ∧ t.flr1 = true ∧ t.row0 = true ∧ t.col0 = true ∧
  t.binPrev = some false ∧ t.binCur = some true ∧ t.allOnesBefore = true ∧
  t.headCur = some M.q0 ∧ t.headLeft = none

private def superTileE1 (M : BinNTM) (t t' : SuperGridTile M) : Prop :=
  superTileOk M t ∧ superTileOk M t' ∧
  t'.flr1 = t.flr1 ∧ t'.row0 = t.row0 ∧ t'.col0 = false ∧ t'.trans = t.trans ∧
  t'.headLeft = t.headCur ∧ t.headRight = t'.headCur ∧
  (t.row0 = true →
    t'.headCur = none ∧ t'.binPrev = t.binCur ∧ t.binNext = t'.binCur ∧
    t'.allOnesBefore = (t.allOnesBefore && (t.binCur == some true)) ∧
    (t.flr1 = true → t'.binCur = none))

private def superTileE2 (M : BinNTM) (t t' : SuperGridTile M) : Prop :=
  superTileOk M t ∧ superTileOk M t' ∧
  t'.row0 = false ∧ t'.col0 = t.col0 ∧
  t'.sym = superTileNextSym M t ∧ t'.headCur = superTileNextHead M t

private def superTileE3 (M : BinNTM) (t t' : SuperGridTile M) : Prop :=
  superTileOk M t ∧ superTileOk M t' ∧
  t'.flr1 = false ∧ t'.row0 = t.row0 ∧ t'.col0 = t.col0 ∧
  (t.row0 = true → t'.binCur = incBinDigit t.binCur t.allOnesBefore ∧ t'.headCur = t.headCur)

private def superTileEbb3 (M : BinNTM) (t t' : SuperGridTile M) : Prop :=
  superTileOk M t ∧ superTileOk M t' ∧
  t'.flr1 = false ∧ t'.row0 = t.row0 ∧ t'.col0 = t.col0 ∧
  (t.row0 = true → t'.binCur = t.binPrev ∧ t'.headCur = t.headCur)

private noncomputable def superGridTileStruct (M : BinNTM) : FinRelStruct superGridSig := by
  classical
  let e := Fintype.equivFin (SuperGridTile M)
  let allPairs : List (Fin (superGridSig.ar SuperGridSym.Ebb1) →
      Fin (Fintype.card (SuperGridTile M))) :=
    (Finset.univ : Finset (Fin _ × Fin _)).toList.map fun p k => if k.val = 0 then p.1 else p.2
  exact
    { size := Fintype.card (SuperGridTile M)
      rels
        | .O => (Finset.univ.filter fun i => superTileO M (e.symm i)).toList.map fun i _ => i
        | .E1 => (Finset.univ.filter fun p : Fin _ × Fin _ =>
            superTileE1 M (e.symm p.1) (e.symm p.2)).toList.map fun p k =>
              if k.val = 0 then p.1 else p.2
        | .E2 => (Finset.univ.filter fun p : Fin _ × Fin _ =>
            superTileE2 M (e.symm p.1) (e.symm p.2)).toList.map fun p k =>
              if k.val = 0 then p.1 else p.2
        | .E3 => (Finset.univ.filter fun p : Fin _ × Fin _ =>
            superTileE3 M (e.symm p.1) (e.symm p.2)).toList.map fun p k =>
              if k.val = 0 then p.1 else p.2
        | .Ebb1 => allPairs
        | .Ebb2 => allPairs
        | .Ebb3 => (Finset.univ.filter fun p : Fin _ × Fin _ =>
            superTileEbb3 M (e.symm p.1) (e.symm p.2)).toList.map fun p k =>
              if k.val = 0 then p.1 else p.2 }

private theorem superGridTileStruct_rel_O (M : BinNTM)
    (t : Fin (superGridSig.ar SuperGridSym.O) → Fin (superGridTileStruct M).size) :
    t ∈ (superGridTileStruct M).rels SuperGridSym.O ↔
      superTileO M ((Fintype.equivFin (SuperGridTile M)).symm (t 0)) := by
  classical
  constructor
  · intro ht
    obtain ⟨i, hi, hEq⟩ := List.mem_map.mp ht
    have h0 : t 0 = i := by rw [← hEq]
    rw [h0]
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
  · intro ht
    exact List.mem_map.mpr
      ⟨t 0, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩),
        funext fun k => by fin_cases k; rfl⟩

private theorem superGridTileStruct_rel_pair (M : BinNTM)
    (P : SuperGridTile M → SuperGridTile M → Prop) [DecidablePred (fun p :
      Fin (Fintype.card (SuperGridTile M)) × Fin (Fintype.card (SuperGridTile M)) =>
      P ((Fintype.equivFin (SuperGridTile M)).symm p.1)
        ((Fintype.equivFin (SuperGridTile M)).symm p.2))]
    (t : Fin (2 : ℕ+) → Fin (Fintype.card (SuperGridTile M))) :
    t ∈ ((Finset.univ.filter (fun p :
        Fin (Fintype.card (SuperGridTile M)) × Fin (Fintype.card (SuperGridTile M)) =>
        P ((Fintype.equivFin (SuperGridTile M)).symm p.1)
          ((Fintype.equivFin (SuperGridTile M)).symm p.2))).toList.map
      fun p => (fun k : Fin (2 : ℕ+) => if k.val = 0 then p.1 else p.2)) ↔
      P ((Fintype.equivFin (SuperGridTile M)).symm (t 0))
        ((Fintype.equivFin (SuperGridTile M)).symm (t 1)) := by
  constructor
  · intro ht
    obtain ⟨⟨a, b⟩, hab, hEq⟩ := List.mem_map.mp ht
    have h0 : t 0 = a := by rw [← hEq]; rfl
    have h1 : t 1 = b := by rw [← hEq]; rfl
    rw [h0, h1]
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hab)).2
  · intro ht
    exact List.mem_map.mpr
      ⟨(t 0, t 1), Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩),
        funext fun k => by fin_cases k <;> rfl⟩

private theorem superGridTileStruct_rel_E1 (M : BinNTM)
    (t : Fin (superGridSig.ar SuperGridSym.E1) → Fin (superGridTileStruct M).size) :
    t ∈ (superGridTileStruct M).rels SuperGridSym.E1 ↔
      superTileE1 M ((Fintype.equivFin (SuperGridTile M)).symm (t 0))
        ((Fintype.equivFin (SuperGridTile M)).symm (t 1)) := by
  classical
  exact superGridTileStruct_rel_pair M (superTileE1 M) t

private theorem superGridTileStruct_rel_E2 (M : BinNTM)
    (t : Fin (superGridSig.ar SuperGridSym.E2) → Fin (superGridTileStruct M).size) :
    t ∈ (superGridTileStruct M).rels SuperGridSym.E2 ↔
      superTileE2 M ((Fintype.equivFin (SuperGridTile M)).symm (t 0))
        ((Fintype.equivFin (SuperGridTile M)).symm (t 1)) := by
  classical
  exact superGridTileStruct_rel_pair M (superTileE2 M) t

private theorem superGridTileStruct_rel_E3 (M : BinNTM)
    (t : Fin (superGridSig.ar SuperGridSym.E3) → Fin (superGridTileStruct M).size) :
    t ∈ (superGridTileStruct M).rels SuperGridSym.E3 ↔
      superTileE3 M ((Fintype.equivFin (SuperGridTile M)).symm (t 0))
        ((Fintype.equivFin (SuperGridTile M)).symm (t 1)) := by
  classical
  exact superGridTileStruct_rel_pair M (superTileE3 M) t

private theorem superGridTileStruct_rel_Ebb3 (M : BinNTM)
    (t : Fin (superGridSig.ar SuperGridSym.Ebb3) → Fin (superGridTileStruct M).size) :
    t ∈ (superGridTileStruct M).rels SuperGridSym.Ebb3 ↔
      superTileEbb3 M ((Fintype.equivFin (SuperGridTile M)).symm (t 0))
        ((Fintype.equivFin (SuperGridTile M)).symm (t 1)) := by
  classical
  exact superGridTileStruct_rel_pair M (superTileEbb3 M) t

private theorem hasHom_superGrid_superGridTileStruct {M : BinNTM} (hImm : M.Immortal) :
    HasHom superGridStruct (superGridTileStruct M).toRelStruct := by
  let e := Fintype.equivFin (SuperGridTile M)
  let δ : ℕ → ℕ → M.Trans := fun z => (hImm (wordOfPos z)).choose
  have hδ : ∀ z n, M.ValidRun (wordOfPos z) ((List.range n).map (δ z)) :=
    fun z => (hImm (wordOfPos z)).choose_spec
  let cfg (z t : ℕ) : NTMCfg M := M.execCfg (M.initCfg (wordOfPos z)) ((List.range t).map (δ z))
  have hstepSpec : ∀ z t,
      (δ z t).1 = (cfg z t).state ∧ (δ z t).2.1 = (cfg z t).tape (cfg z t).head ∧
      (δ z t).2.2 ∈ M.trans (δ z t).1 (δ z t).2.1 ∧
      cfg z (t + 1) = M.stepCfg (cfg z t) (δ z t).2.2.1 (δ z t).2.2.2.1 (δ z t).2.2.2.2 := by
    intro z t
    have h1 := hδ z (t + 1)
    rw [List.range_succ, List.map_append, List.map_singleton, BinNTM.validRun_append] at h1
    rcases htr : δ z t with ⟨q, a, q', a', d⟩
    have hstep := h1.2
    rw [htr] at hstep
    obtain ⟨hq, ha, hmem, _⟩ := hstep
    refine ⟨hq, ha, hmem, ?_⟩
    dsimp only [cfg]
    rw [List.range_succ, List.map_append, List.map_singleton, BinNTM.execCfg_append, htr]
    rfl
  let tileOf (i t z : ℕ) : SuperGridTile M :=
    { flr1 := decide (z = 1)
      row0 := decide (t = 0)
      col0 := decide (i = 0)
      binPrev := if i = 0 then some false else binDigit z (i - 1)
      binCur := binDigit z i
      binNext := binDigit z (i + 1)
      allOnesBefore := allOnesBefore z i
      sym := (cfg z t).tape i
      headCur := if i = (cfg z t).head then some (cfg z t).state else none
      headLeft := if 0 < i ∧ i - 1 = (cfg z t).head then some (cfg z t).state else none
      headRight := if i + 1 = (cfg z t).head then some (cfg z t).state else none
      trans := δ z t }
  have hok : ∀ i t z, 1 ≤ z → superTileOk M (tileOf i t z) := by
    intro i t z hz
    obtain ⟨hq, ha, hmem, _⟩ := hstepSpec z t
    refine ⟨hmem, fun q hcur => ?_, fun hc0 => ?_, fun hr0 => ?_⟩
    · dsimp only [tileOf] at hcur ⊢
      split_ifs at hcur with hi
      · injection hcur with hq'; subst hq' hi; exact ⟨hq.symm, ha.symm⟩
    · dsimp only [tileOf] at hc0 ⊢
      have hi0 : i = 0 := of_decide_eq_true hc0
      subst hi0
      exact ⟨by simp, by simp, allOnesBefore_zero z⟩
    · dsimp only [tileOf] at hr0 ⊢
      have ht0 : t = 0 := of_decide_eq_true hr0
      subst ht0
      change ntmInitTape (wordOfPos z) i = tapeSymFromBin (binDigit z i) (binDigit z (i + 1))
      exact (tapeSymFromBin_wordOfPos hz i).symm
  refine ⟨⟨fun p => e (tileOf (p.fst.val - 1) (p.snd.val - 1) p.thd.val), fun R t ht => ?_⟩⟩
  cases R with
  | O =>
    refine (superGridTileStruct_rel_O M _).mpr ?_
    have hp : t 0 = ⟨1, 1, 1⟩ := ht
    change superTileO M (e.symm (e (tileOf ((t 0).fst.val - 1) ((t 0).snd.val - 1) (t 0).thd.val)))
    rw [e.symm_apply_apply, hp]
    refine ⟨hok 0 0 1 le_rfl, rfl, rfl, rfl, rfl, by simp [tileOf, binDigit],
      allOnesBefore_zero 1, ?_, rfl⟩
    change (if 0 = 0 then some M.q0 else none) = some M.q0; simp
  | E1 =>
    refine (superGridTileStruct_rel_E1 M _).mpr ?_
    have hE : t 1 = ⟨(t 0).fst + 1, (t 0).snd, (t 0).thd⟩ := ht
    change superTileE1 M
      (e.symm (e (tileOf ((t 0).fst.val - 1) ((t 0).snd.val - 1) (t 0).thd.val)))
      (e.symm (e (tileOf ((t 1).fst.val - 1) ((t 1).snd.val - 1) (t 1).thd.val)))
    rw [e.symm_apply_apply, e.symm_apply_apply, hE]
    set i := (t 0).fst.val - 1; set s := (t 0).snd.val - 1; set z := (t 0).thd.val
    have h1 : ((t 0).fst + 1).val - 1 = i + 1 := by
      have := (t 0).fst.pos; change (t 0).fst.val + 1 - 1 = _; omega
    rw [h1]
    have hzPos : 1 ≤ z := (t 0).thd.pos
    clear_value i s z
    refine ⟨hok i s z hzPos, hok (i + 1) s z hzPos, rfl, rfl, by simp [tileOf],
      rfl, by simp [tileOf], rfl, fun hr0 => ?_⟩
    have hs0 : s = 0 := of_decide_eq_true hr0
    subst hs0
    refine ⟨by change (if i + 1 = 0 then some M.q0 else none) = none; simp, by simp [tileOf], rfl,
      allOnesBefore_succ z i, fun hf1 => ?_⟩
    have hz1 : z = 1 := of_decide_eq_true hf1
    subst hz1
    simp [tileOf, binDigit_one]
  | E2 =>
    refine (superGridTileStruct_rel_E2 M _).mpr ?_
    have hE : t 1 = ⟨(t 0).fst, (t 0).snd + 1, (t 0).thd⟩ := ht
    change superTileE2 M
      (e.symm (e (tileOf ((t 0).fst.val - 1) ((t 0).snd.val - 1) (t 0).thd.val)))
      (e.symm (e (tileOf ((t 1).fst.val - 1) ((t 1).snd.val - 1) (t 1).thd.val)))
    rw [e.symm_apply_apply, e.symm_apply_apply, hE]
    set i := (t 0).fst.val - 1; set s := (t 0).snd.val - 1; set z := (t 0).thd.val
    have h2 : ((t 0).snd + 1).val - 1 = s + 1 := by
      have := (t 0).snd.pos; change (t 0).snd.val + 1 - 1 = _; omega
    rw [h2]
    have hzPos : 1 ≤ z := (t 0).thd.pos
    clear_value i s z
    obtain ⟨_, _, _, hcfg⟩ := hstepSpec z s
    rcases htr : δ z s with ⟨q, a, q', a', d⟩
    rw [htr] at hcfg
    refine ⟨hok i s z hzPos, hok i (s + 1) z hzPos, by simp [tileOf], rfl, ?_, ?_⟩
    · dsimp only [tileOf, superTileNextSym]; rw [hcfg, htr]; simp only [BinNTM.stepCfg_tape]
      split_ifs <;> rfl
    · dsimp only [tileOf, superTileNextHead]; rw [hcfg, htr]
      simp only [BinNTM.stepCfg_head, BinNTM.stepCfg_state]
      cases d with
      | R =>
        rw [NTMDir.apply_R]
        by_cases h : i = (cfg z s).head + 1
        · subst h; simp
        · have h0 : ¬ (0 < i ∧ i - 1 = (cfg z s).head) := by omega
          simp [h, h0]
      | L =>
        rw [NTMDir.apply_L]
        by_cases hi0 : i = 0
        · subst hi0
          by_cases hc : (cfg z s).head = 0 ∨ (cfg z s).head = 1
          · rcases hc with hc | hc <;> simp [hc]
          · have hne0 : (0 : ℕ) ≠ (cfg z s).head := by omega
            have hne1 : (1 : ℕ) ≠ (cfg z s).head := by omega
            have hneP : (0 : ℕ) ≠ (cfg z s).head - 1 := by omega
            simp [hne0, hne1, hneP]
        · have hiff : i = (cfg z s).head - 1 ↔ i + 1 = (cfg z s).head := by omega
          by_cases h : i + 1 = (cfg z s).head
          · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte, h, Option.isSome_some]
            change (if i = (cfg z s).head.pred then some q' else none) = some q'
            simp [Nat.pred_eq_sub_one, hiff.mpr h]
          · have hn : ¬ i = (cfg z s).head - 1 := fun hc => h (hiff.mp hc)
            simp [hi0, h, hn]
  | E3 =>
    refine (superGridTileStruct_rel_E3 M _).mpr ?_
    have hE : t 1 = ⟨(t 0).fst, (t 0).snd, (t 0).thd + 1⟩ := ht
    change superTileE3 M
      (e.symm (e (tileOf ((t 0).fst.val - 1) ((t 0).snd.val - 1) (t 0).thd.val)))
      (e.symm (e (tileOf ((t 1).fst.val - 1) ((t 1).snd.val - 1) (t 1).thd.val)))
    rw [e.symm_apply_apply, e.symm_apply_apply, hE]
    set i := (t 0).fst.val - 1; set s := (t 0).snd.val - 1; set z := (t 0).thd.val
    have h3 : ((t 0).thd + 1).val = z + 1 := rfl
    rw [h3]
    have hzPos : 1 ≤ z := (t 0).thd.pos
    clear_value i s z
    refine ⟨hok i s z hzPos, hok i s (z + 1) (by omega),
      by dsimp only [tileOf]; exact decide_eq_false (by omega), rfl, rfl, fun hr0 => ?_⟩
    have hs0 : s = 0 := of_decide_eq_true hr0
    subst hs0
    exact ⟨binDigit_succ z i, rfl⟩
  | Ebb1 =>
    exact List.mem_map.mpr ⟨(e (tileOf ((t 0).fst.val - 1) ((t 0).snd.val - 1) (t 0).thd.val),
      e (tileOf ((t 1).fst.val - 1) ((t 1).snd.val - 1) (t 1).thd.val)),
      Finset.mem_toList.mpr (Finset.mem_univ _),
      funext fun k => by fin_cases k <;> rfl⟩
  | Ebb2 =>
    exact List.mem_map.mpr ⟨(e (tileOf ((t 0).fst.val - 1) ((t 0).snd.val - 1) (t 0).thd.val),
      e (tileOf ((t 1).fst.val - 1) ((t 1).snd.val - 1) (t 1).thd.val)),
      Finset.mem_toList.mpr (Finset.mem_univ _),
      funext fun k => by fin_cases k <;> rfl⟩
  | Ebb3 =>
    refine (superGridTileStruct_rel_Ebb3 M _).mpr ?_
    have hE : t 1 = ⟨(t 0).fst, (t 0).snd, 2 * (t 0).thd⟩ := ht
    change superTileEbb3 M
      (e.symm (e (tileOf ((t 0).fst.val - 1) ((t 0).snd.val - 1) (t 0).thd.val)))
      (e.symm (e (tileOf ((t 1).fst.val - 1) ((t 1).snd.val - 1) (t 1).thd.val)))
    rw [e.symm_apply_apply, e.symm_apply_apply, hE]
    set i := (t 0).fst.val - 1; set s := (t 0).snd.val - 1; set z := (t 0).thd.val
    have h3 : (2 * (t 0).thd).val = 2 * z := rfl
    rw [h3]
    have hzPos : 1 ≤ z := (t 0).thd.pos
    clear_value i s z
    refine ⟨hok i s z hzPos, hok i s (2 * z) (by omega),
      by dsimp only [tileOf]; exact decide_eq_false (by omega), rfl, rfl, fun hr0 => ?_⟩
    have hs0 : s = 0 := of_decide_eq_true hr0
    subst hs0
    exact ⟨binDigit_two_mul hzPos i, rfl⟩

private def superInstW (p : List Bool × ℕ) : ℕ := 2 * p.2 + p.1.length + 3

private def superInstL (p : List Bool × ℕ) : ℕ := (binSteps (bitsToPos p.1)).length

private def superInst (p : List Bool × ℕ) : FinRelStruct superGridSig :=
  let steps := binSteps (bitsToPos p.1)
  let L := steps.length
  let W := superInstW p
  let R := L + p.2 + 1
  { size := R * W
    rels
      | .O => [fun _ => ⟨0, by dsimp only [R, W, superInstW]; nlinarith⟩]
      | .E1 =>
        (List.range R).attach.flatMap fun ⟨r, hr⟩ =>
          (List.range (W - 1)).attach.map fun ⟨i, hi⟩ =>
            fun k : Fin (superGridSig.ar SuperGridSym.E1) =>
              if k.val = 0 then
                ⟨r * W + i, by
                  have hr' : r + 1 ≤ R := List.mem_range.mp hr
                  have hi' : i + 1 < W := by
                    have := List.mem_range.mp hi; dsimp only [W, superInstW] at this ⊢; omega
                  have hm : (r + 1) * W ≤ R * W := Nat.mul_le_mul_right W hr'
                  rw [Nat.succ_mul] at hm; omega⟩
              else
                ⟨r * W + (i + 1), by
                  have hr' : r + 1 ≤ R := List.mem_range.mp hr
                  have hi' : i + 1 < W := by
                    have := List.mem_range.mp hi; dsimp only [W, superInstW] at this ⊢; omega
                  have hm : (r + 1) * W ≤ R * W := Nat.mul_le_mul_right W hr'
                  rw [Nat.succ_mul] at hm; omega⟩
      | .E2 =>
        (List.range p.2).attach.flatMap fun ⟨t, ht⟩ =>
          (List.range W).attach.map fun ⟨i, hi⟩ =>
            fun k : Fin (superGridSig.ar SuperGridSym.E2) =>
              if k.val = 0 then
                ⟨(L + t) * W + i, by
                  have ht' : L + t + 1 ≤ R := by
                    have := List.mem_range.mp ht; dsimp only [R]; omega
                  have hi' : i < W := List.mem_range.mp hi
                  have hm : (L + t + 1) * W ≤ R * W := Nat.mul_le_mul_right W ht'
                  rw [Nat.succ_mul] at hm; omega⟩
              else
                ⟨(L + t + 1) * W + i, by
                  have ht' : L + t + 2 ≤ R := by
                    have := List.mem_range.mp ht; dsimp only [R]; omega
                  have hi' : i < W := List.mem_range.mp hi
                  have hm : (L + t + 2) * W ≤ R * W := Nat.mul_le_mul_right W ht'
                  rw [Nat.succ_mul] at hm; omega⟩
      | .E3 =>
        (List.range L).attach.flatMap fun ⟨k, hk⟩ =>
          if steps.getD k false then
            (List.range W).attach.map fun ⟨i, hi⟩ =>
              fun j : Fin (superGridSig.ar SuperGridSym.E3) =>
                if j.val = 0 then
                  ⟨k * W + i, by
                    have hk' : k + 1 ≤ R := by
                      have := List.mem_range.mp hk; dsimp only [R]; omega
                    have hi' : i < W := List.mem_range.mp hi
                    have hm : (k + 1) * W ≤ R * W := Nat.mul_le_mul_right W hk'
                    rw [Nat.succ_mul] at hm; omega⟩
                else
                  ⟨(k + 1) * W + i, by
                    have hk' : k + 2 ≤ R := by
                      have := List.mem_range.mp hk; dsimp only [R]; omega
                    have hi' : i < W := List.mem_range.mp hi
                    have hm : (k + 2) * W ≤ R * W := Nat.mul_le_mul_right W hk'
                    rw [Nat.succ_mul] at hm; omega⟩
          else []
      | .Ebb1 => []
      | .Ebb2 => []
      | .Ebb3 =>
        (List.range L).attach.flatMap fun ⟨k, hk⟩ =>
          if !(steps.getD k false) then
            (List.range W).attach.map fun ⟨i, hi⟩ =>
              fun j : Fin (superGridSig.ar SuperGridSym.Ebb3) =>
                if j.val = 0 then
                  ⟨k * W + i, by
                    have hk' : k + 1 ≤ R := by
                      have := List.mem_range.mp hk; dsimp only [R]; omega
                    have hi' : i < W := List.mem_range.mp hi
                    have hm : (k + 1) * W ≤ R * W := Nat.mul_le_mul_right W hk'
                    rw [Nat.succ_mul] at hm; omega⟩
                else
                  ⟨(k + 1) * W + i, by
                    have hk' : k + 2 ≤ R := by
                      have := List.mem_range.mp hk; dsimp only [R]; omega
                    have hi' : i < W := List.mem_range.mp hi
                    have hm : (k + 2) * W ≤ R * W := Nat.mul_le_mul_right W hk'
                    rw [Nat.succ_mul] at hm; omega⟩
          else [] }

private theorem binStepsEval_pos (init : ℕ) (hinit : 1 ≤ init) (l : List Bool) :
    1 ≤ binStepsEval init l := by
  induction l generalizing init with
  | nil => exact hinit
  | cons b rest ih =>
    cases b <;> simp only [binStepsEval_cons, ↓reduceIte, Bool.false_eq_true] <;>
      exact ih _ (by omega)

private theorem superInst_hasHom (p : List Bool × ℕ) :
    HasHom (superInst p).toRelStruct superGridStruct := by
  let steps := binSteps (bitsToPos p.1)
  let L := steps.length
  let W := superInstW p
  have hWpos : 0 < W := by dsimp only [W, superInstW]; omega
  let zAt (k : ℕ) : ℕ := binStepsEval 1 (steps.take k)
  have hzPos : ∀ k, 1 ≤ zAt k := fun k => binStepsEval_pos 1 le_rfl _
  have hzStep : ∀ k, k < L →
      zAt (k + 1) = if steps.getD k false then zAt k + 1 else 2 * zAt k := by
    intro k hk
    have htake : steps.take (k + 1) = steps.take k ++ [steps[k]'hk] :=
      List.take_succ_eq_append_getElem hk
    dsimp only [zAt]
    rw [htake, binStepsEval_append, List.getD_eq_getElem _ _ hk]
    rfl
  let f (v : Fin (superInst p).size) : SuperGridPt :=
    let r := v.val / W
    let i := v.val % W
    if r ≤ L then ⟨⟨i + 1, Nat.succ_pos _⟩, 1, ⟨zAt r, hzPos r⟩⟩
    else ⟨⟨i + 1, Nat.succ_pos _⟩, ⟨r - L + 1, Nat.succ_pos _⟩, ⟨zAt L, hzPos L⟩⟩
  have hfRow : ∀ r i (hi : i < W) (hv : r * W + i < (superInst p).size),
      f ⟨r * W + i, hv⟩ =
        if r ≤ L then ⟨⟨i + 1, Nat.succ_pos _⟩, 1, ⟨zAt r, hzPos r⟩⟩
        else ⟨⟨i + 1, Nat.succ_pos _⟩, ⟨r - L + 1, Nat.succ_pos _⟩, ⟨zAt L, hzPos L⟩⟩ := by
    intro r i hi hv
    have hm : (r * W + i) % W = i := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    have hd : (r * W + i) / W = r := by
      rw [Nat.mul_comm, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hi, add_zero]
    simp only [f, hm, hd]
  refine ⟨⟨f, fun R tup htup => ?_⟩⟩
  cases R with
  | O =>
    have hEq : tup = fun _ => ⟨0, by dsimp only [superInst, superInstW]; nlinarith⟩ :=
      List.mem_singleton.mp htup
    subst hEq
    change f ⟨0, _⟩ = ⟨1, 1, 1⟩
    have h0 := hfRow 0 0 hWpos (by dsimp only [superInst, W, superInstW]; nlinarith)
    simpa [zAt] using h0
  | E1 =>
    obtain ⟨⟨r, hr⟩, _, hmem⟩ := List.mem_flatMap.mp htup
    obtain ⟨⟨i, hi⟩, _, rfl⟩ := List.mem_map.mp hmem
    have hr' : r + 1 ≤ L + p.2 + 1 := List.mem_range.mp hr
    have hi' : i < W - 1 := List.mem_range.mp hi
    have hiW : i + 1 < W := by omega
    have hb0 : r * W + i < (superInst p).size := by
      change _ < (L + p.2 + 1) * W; nlinarith
    have hb1 : r * W + (i + 1) < (superInst p).size := by
      change _ < (L + p.2 + 1) * W; nlinarith
    change f ⟨r * W + (i + 1), hb1⟩ = ⟨(f ⟨r * W + i, hb0⟩).fst + 1, (f ⟨r * W + i, hb0⟩).snd,
      (f ⟨r * W + i, hb0⟩).thd⟩
    rw [hfRow r (i + 1) (by omega) hb1, hfRow r i (by omega) hb0]
    split_ifs <;> (ext <;> [exact PNat.eq (by change i + 1 + 1 = i + 1 + 1; rfl); rfl; rfl])
  | E2 =>
    obtain ⟨⟨t, ht⟩, _, hmem⟩ := List.mem_flatMap.mp htup
    obtain ⟨⟨i, hi⟩, _, rfl⟩ := List.mem_map.mp hmem
    have ht' : t < p.2 := List.mem_range.mp ht
    have hi' : i < W := List.mem_range.mp hi
    have hb0 : (L + t) * W + i < (superInst p).size := by
      change _ < (L + p.2 + 1) * W; nlinarith
    have hb1 : (L + t + 1) * W + i < (superInst p).size := by
      change _ < (L + p.2 + 1) * W; nlinarith
    change f ⟨(L + t + 1) * W + i, hb1⟩ = ⟨(f ⟨(L + t) * W + i, hb0⟩).fst,
      (f ⟨(L + t) * W + i, hb0⟩).snd + 1, (f ⟨(L + t) * W + i, hb0⟩).thd⟩
    rw [hfRow (L + t + 1) i hi' hb1, hfRow (L + t) i hi' hb0]
    have hgt1 : ¬ L + t + 1 ≤ L := by omega
    simp only [hgt1, ↓reduceIte]
    split_ifs with hlt0
    · have ht0 : t = 0 := by omega
      subst ht0
      ext
      · rfl
      · exact PNat.eq (by change L + 0 + 1 - L + 1 = 1 + 1; omega)
      · rfl
    · ext
      · rfl
      · exact PNat.eq (by change L + t + 1 - L + 1 = (L + t - L + 1) + 1; omega)
      · rfl
  | E3 =>
    obtain ⟨⟨k, hk⟩, _, hmem⟩ := List.mem_flatMap.mp htup
    have hk' : k < L := List.mem_range.mp hk
    cases hst : steps.getD k false with
    | false =>
      change _ ∈ if steps.getD k false then _ else [] at hmem
      simp only [hst, Bool.false_eq_true, ↓reduceIte] at hmem
      exact (List.not_mem_nil hmem).elim
    | true =>
      change _ ∈ if steps.getD k false then _ else [] at hmem
      simp only [hst, ↓reduceIte] at hmem
      obtain ⟨⟨i, hi⟩, _, rfl⟩ := List.mem_map.mp hmem
      have hi' : i < W := List.mem_range.mp hi
      have hb0 : k * W + i < (superInst p).size := by
        change _ < (L + p.2 + 1) * W; nlinarith
      have hb1 : (k + 1) * W + i < (superInst p).size := by
        change _ < (L + p.2 + 1) * W; nlinarith
      change f ⟨(k + 1) * W + i, hb1⟩ = ⟨(f ⟨k * W + i, hb0⟩).fst, (f ⟨k * W + i, hb0⟩).snd,
        (f ⟨k * W + i, hb0⟩).thd + 1⟩
      rw [hfRow (k + 1) i hi' hb1, hfRow k i hi' hb0]
      have h1 : k + 1 ≤ L := by omega
      have h2 : k ≤ L := by omega
      simp only [h1, h2, ↓reduceIte]
      ext
      · rfl
      · rfl
      · exact PNat.eq (by
          change zAt (k + 1) = zAt k + 1
          rw [hzStep k hk', hst]; rfl)
  | Ebb1 => exact (List.not_mem_nil htup).elim
  | Ebb2 => exact (List.not_mem_nil htup).elim
  | Ebb3 =>
    obtain ⟨⟨k, hk⟩, _, hmem⟩ := List.mem_flatMap.mp htup
    have hk' : k < L := List.mem_range.mp hk
    cases hst : steps.getD k false with
    | true =>
      change _ ∈ if !(steps.getD k false) then _ else [] at hmem
      simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
      exact (List.not_mem_nil hmem).elim
    | false =>
      change _ ∈ if !(steps.getD k false) then _ else [] at hmem
      simp only [hst, Bool.not_false, ↓reduceIte] at hmem
      obtain ⟨⟨i, hi⟩, _, rfl⟩ := List.mem_map.mp hmem
      have hi' : i < W := List.mem_range.mp hi
      have hb0 : k * W + i < (superInst p).size := by
        change _ < (L + p.2 + 1) * W; nlinarith
      have hb1 : (k + 1) * W + i < (superInst p).size := by
        change _ < (L + p.2 + 1) * W; nlinarith
      change f ⟨(k + 1) * W + i, hb1⟩ = ⟨(f ⟨k * W + i, hb0⟩).fst, (f ⟨k * W + i, hb0⟩).snd,
        2 * (f ⟨k * W + i, hb0⟩).thd⟩
      rw [hfRow (k + 1) i hi' hb1, hfRow k i hi' hb0]
      have h1 : k + 1 ≤ L := by omega
      have h2 : k ≤ L := by omega
      simp only [h1, h2, ↓reduceIte]
      ext
      · rfl
      · rfl
      · exact PNat.eq (by
          change zAt (k + 1) = 2 * zAt k
          rw [hzStep k hk', hst]; rfl)

private theorem computableInPolyTime_superInst :
    ComputableInPolyTime superInst (encPair encBits encUnary) (encFinRelStruct superGridSig) := by
  let encIn := encPair encBits encUnary
  let relRaw (p : List Bool × ℕ) : SuperGridSym → List (List ℕ)
    | .O => [[0]]
    | .E1 =>
      let L := (binSteps (bitsToPos p.1)).length
      let W := superInstW p
      (List.range (L + p.2 + 1)).flatMap fun r =>
        (List.range (W - 1)).map fun i => [r * W + i, r * W + (i + 1)]
    | .E2 =>
      let L := (binSteps (bitsToPos p.1)).length
      let W := superInstW p
      (List.range p.2).flatMap fun t =>
        (List.range W).map fun i => [(L + t) * W + i, (L + t + 1) * W + i]
    | .E3 =>
      let steps := binSteps (bitsToPos p.1)
      let W := superInstW p
      (List.range steps.length).flatMap fun k =>
        if steps.getD k false then
          (List.range W).map fun i => [k * W + i, (k + 1) * W + i]
        else []
    | .Ebb1 => []
    | .Ebb2 => []
    | .Ebb3 =>
      let steps := binSteps (bitsToPos p.1)
      let W := superInstW p
      (List.range steps.length).flatMap fun k =>
        if steps.getD k false then []
        else (List.range W).map fun i => [k * W + i, (k + 1) * W + i]
  let rawFn (p : List Bool × ℕ) : ℕ × List (List (List ℕ)) :=
    (((binSteps (bitsToPos p.1)).length + p.2 + 1) * superInstW p,
      (List.finRange (FinEnum.card superGridSig.Sym)).map fun idx =>
        relRaw p ((FinEnum.equiv (α := superGridSig.Sym)).symm idx))
  have hfm : ∀ {α β : Type} (l : List α) (f : {x // x ∈ l} → List β) (g : α → List β),
      (∀ x hx, f ⟨x, hx⟩ = g x) → l.attach.flatMap f = l.flatMap g := by
    intro α β l f g hfg
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
      rw [hfg a List.mem_cons_self]
      congr 1
      exact ih (fun ⟨x, hx⟩ => f ⟨x, List.mem_cons_of_mem a hx⟩)
        (fun x hx => hfg x (List.mem_cons_of_mem a hx))
  have hrawEq : ∀ p, finRelStructToRaw (superInst p) = rawFn p := by
    intro p
    apply Prod.ext (finRelStructToRaw_fst _)
    rw [finRelStructToRaw_snd]
    dsimp only [rawFn]
    refine List.map_congr_left fun idx _ => ?_
    have h2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
    cases (FinEnum.equiv (α := superGridSig.Sym)).symm idx with
    | O => simp [superInst, relRaw, List.finRange]
    | E1 =>
      simp only [superInst, superGridSig_ar_E1, relRaw, List.map_flatMap, List.map_map]
      refine hfm _ _ _ fun r _ => ?_
      rw [← List.attach_map_val (l := List.range (superInstW p - 1)) (f := fun i =>
        [r * superInstW p + i, r * superInstW p + (i + 1)])]
      exact List.map_congr_left fun ⟨i, _⟩ _ => by simp [h2]
    | E2 =>
      simp only [superInst, superGridSig_ar_E2, relRaw, List.map_flatMap, List.map_map]
      refine hfm _ _ _ fun t _ => ?_
      rw [← List.attach_map_val (l := List.range (superInstW p)) (f := fun i =>
        [((binSteps (bitsToPos p.1)).length + t) * superInstW p + i,
         ((binSteps (bitsToPos p.1)).length + t + 1) * superInstW p + i])]
      exact List.map_congr_left fun ⟨i, _⟩ _ => by simp [h2]
    | E3 =>
      simp only [superInst, superGridSig_ar_E3, relRaw, List.map_flatMap]
      refine hfm _ _ _ fun k _ => ?_
      split_ifs
      · simp only [List.map_map]
        rw [← List.attach_map_val (l := List.range (superInstW p)) (f := fun i =>
          [k * superInstW p + i, (k + 1) * superInstW p + i])]
        exact List.map_congr_left fun ⟨i, _⟩ _ => by simp [h2]
      · rfl
    | Ebb1 => rfl
    | Ebb2 => rfl
    | Ebb3 =>
      simp only [superInst, superGridSig_ar_Ebb3, relRaw, List.map_flatMap]
      refine hfm _ _ _ fun k _ => ?_
      cases hst : (binSteps (bitsToPos p.1)).getD k false
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.map_map]
        rw [← List.attach_map_val (l := List.range (superInstW p)) (f := fun i =>
          [k * superInstW p + i, (k + 1) * superInstW p + i])]
        exact List.map_congr_left fun ⟨i, _⟩ _ => by simp [h2]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_nil]
  have hsteps : ComputableInPolyTime (fun p : List Bool × ℕ => binSteps (bitsToPos p.1))
      encIn (encList encBool) :=
    (computableInPolyTime_binSteps.comp computableInPolyTime_bitsToPos).comp
      (ComputableInPolyTime.fst encBits encUnary)
  have hL : ComputableInPolyTime (fun p : List Bool × ℕ => (binSteps (bitsToPos p.1)).length)
      encIn encUnary :=
    (ComputableInPolyTime.length (enc := encBool)).comp hsteps
  have hW : ComputableInPolyTime superInstW encIn encUnary := by
    unfold superInstW; fun_prop
  have hR : ComputableInPolyTime
      (fun p : List Bool × ℕ => (binSteps (bitsToPos p.1)).length + p.2 + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.snd encBits encUnary))
      (ComputableInPolyTime.const 1)
  have hrawPoly : ComputableInPolyTime rawFn encIn
      (encPair encUnary (encList (encList (encList encNat)))) := by
    have hsize := ComputableInPolyTime.unary_mul' hR hW
    have hE1 : ComputableInPolyTime (fun p : List Bool × ℕ => relRaw p .E1)
        encIn (encList (encList encNat)) := by
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hR) ?_
      have hW1 : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => superInstW q.1 - 1)
          (encPair encIn encUnary) encUnary := by
        unfold superInstW; fun_prop
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hW1) ?_
      have hW2 := hW.comp ((ComputableInPolyTime.fst encIn encUnary).comp
        (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary))
      have hr2 := (ComputableInPolyTime.snd encIn encUnary).comp
        (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)
      have hi2 := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
      refine poly_pairNatListSuper
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hr2 hW2) hi2)
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hr2 hW2)
          (ComputableInPolyTime.unary_add' hi2 (ComputableInPolyTime.const 1)))
    have hE2 : ComputableInPolyTime (fun p : List Bool × ℕ => relRaw p .E2)
        encIn (encList (encList encNat)) := by
      refine ComputableInPolyTime.flatMapWithInput
        (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encBits encUnary)) ?_
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp (hW.comp (ComputableInPolyTime.fst encIn encUnary))) ?_
      have hp2 := (ComputableInPolyTime.fst encIn encUnary).comp
        (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)
      have hL2 := hL.comp hp2
      have hW2 := hW.comp hp2
      have ht2 := (ComputableInPolyTime.snd encIn encUnary).comp
        (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)
      have hi2 := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
      have hLt := ComputableInPolyTime.unary_add' hL2 ht2
      refine poly_pairNatListSuper
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hLt hW2) hi2)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_add' hLt (ComputableInPolyTime.const 1)) hW2) hi2)
    have hEdgeStrip : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ =>
        (List.range (superInstW q.1)).map fun i =>
          [q.2 * superInstW q.1 + i, (q.2 + 1) * superInstW q.1 + i])
        (encPair encIn encUnary) (encList (encList encNat)) := by
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp (hW.comp (ComputableInPolyTime.fst encIn encUnary))) ?_
      have hW2 := hW.comp ((ComputableInPolyTime.fst encIn encUnary).comp
        (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary))
      have hk2 := (ComputableInPolyTime.snd encIn encUnary).comp
        (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)
      have hi2 := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
      refine poly_pairNatListSuper
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hk2 hW2) hi2)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_add' hk2 (ComputableInPolyTime.const 1)) hW2) hi2)
    have hCond : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ =>
        (binSteps (bitsToPos q.1.1)).getD q.2 false) (encPair encIn encUnary) encBool :=
      ComputableInPolyTime.listGetDWithInput
        (hsteps.comp (ComputableInPolyTime.fst encIn encUnary))
        (ComputableInPolyTime.snd encIn encUnary) false
    have hE3 : ComputableInPolyTime (fun p : List Bool × ℕ => relRaw p .E3)
        encIn (encList (encList encNat)) :=
      ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hL)
        (ComputableInPolyTime.ite' hCond hEdgeStrip (ComputableInPolyTime.const []))
    have hEbb3 : ComputableInPolyTime (fun p : List Bool × ℕ => relRaw p .Ebb3)
        encIn (encList (encList encNat)) :=
      ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hL)
        (ComputableInPolyTime.ite' hCond (ComputableInPolyTime.const []) hEdgeStrip)
    have hlist : ∀ l : List (Fin (FinEnum.card superGridSig.Sym)),
        ComputableInPolyTime (fun p : List Bool × ℕ => l.map fun idx =>
          relRaw p ((FinEnum.equiv (α := superGridSig.Sym)).symm idx))
          encIn (encList (encList (encList encNat))) := by
      intro l
      induction l with
      | nil => exact ComputableInPolyTime.const []
      | cons idx tl ih =>
        cases hsym : (FinEnum.equiv (α := superGridSig.Sym)).symm idx <;>
          simp only [List.map_cons, hsym]
        · exact ComputableInPolyTime.cons' (ComputableInPolyTime.const [[0]]) ih
        · exact ComputableInPolyTime.cons' hE1 ih
        · exact ComputableInPolyTime.cons' hE2 ih
        · exact ComputableInPolyTime.cons' hE3 ih
        · exact ComputableInPolyTime.cons' (ComputableInPolyTime.const []) ih
        · exact ComputableInPolyTime.cons' (ComputableInPolyTime.const []) ih
        · exact ComputableInPolyTime.cons' hEbb3 ih
    exact hsize.prod (hlist _)
  exact hrawPoly.of_enc_eq fun p => by rw [encFinRelStruct_apply, hrawEq p]

private theorem superInst_extract_validRun (M : BinNTM) (p : List Bool × ℕ)
    (H : RelHom (superInst p).toRelStruct (superGridTileStruct M).toRelStruct) :
    let e := Fintype.equivFin (SuperGridTile M)
    let L := superInstL p
    let W := superInstW p
    let deltas : List M.Trans := (List.range p.2).map fun t =>
      if h : (L + t) * W < (superInst p).size then
        (e.symm (H.toFun ⟨(L + t) * W, h⟩)).trans
      else (M.q0, none, M.q0, none, .R)
    deltas.length = p.2 ∧ M.ValidRun p.1 deltas := by
  let e := Fintype.equivFin (SuperGridTile M)
  let steps := binSteps (bitsToPos p.1)
  let L := steps.length
  let W := superInstW p
  let R := L + p.2 + 1
  let tile (r i : ℕ) (hr : r < R) (hi : i < W) : SuperGridTile M :=
    e.symm (H.toFun ⟨r * W + i, by have : r + 1 ≤ R := hr; change _ < R * W; nlinarith⟩)
  let deltas : List M.Trans := (List.range p.2).map fun t =>
    if h : (L + t) * W < (superInst p).size then
      (e.symm (H.toFun ⟨(L + t) * W, h⟩)).trans
    else (M.q0, none, M.q0, none, .R)
  have hO : superTileO M (tile 0 0 (by dsimp only [R]; omega)
      (by dsimp only [W, superInstW]; omega)) := by
    have hmem : (fun _ : Fin (superGridSig.ar SuperGridSym.O) =>
        (⟨0, by change _ < R * W; dsimp only [R, W, superInstW]; nlinarith⟩ :
          Fin (superInst p).size)) ∈ (superInst p).toRelStruct.Rel SuperGridSym.O :=
      List.mem_singleton_self _
    have hH := (superGridTileStruct_rel_O M _).mp (H.map_rel SuperGridSym.O _ hmem)
    simpa only [tile, e, Nat.zero_mul, Nat.add_zero] using
      (show superTileO M (e.symm (H.toFun ⟨0, by
        change 0 < R * W; dsimp only [R, W, superInstW]; nlinarith⟩)) from hH)
  have hE1 : ∀ r (hr : r < R) i (hi : i + 1 < W),
      superTileE1 M (tile r i hr (by omega)) (tile r (i + 1) hr hi) := by
    intro r hr i hi
    have hr1 : r + 1 ≤ R := hr
    have hmem : (fun k : Fin (superGridSig.ar SuperGridSym.E1) =>
        if k.val = 0 then (⟨r * W + i, by change _ < R * W; nlinarith⟩ : Fin (superInst p).size)
        else ⟨r * W + (i + 1), by change _ < R * W; nlinarith⟩) ∈
        (superInst p).toRelStruct.Rel SuperGridSym.E1 :=
      List.mem_flatMap.mpr ⟨⟨r, List.mem_range.mpr hr⟩, List.mem_attach _ _,
        List.mem_map.mpr ⟨⟨i, List.mem_range.mpr (by omega)⟩, List.mem_attach _ _, rfl⟩⟩
    exact (superGridTileStruct_rel_E1 M _).mp (H.map_rel SuperGridSym.E1 _ hmem)
  have hE2 : ∀ t (ht : t < p.2) i (hi : i < W),
      superTileE2 M (tile (L + t) i (by dsimp only [R]; omega) hi)
        (tile (L + t + 1) i (by dsimp only [R]; omega) hi) := by
    intro t ht i hi
    have ht1 : L + t + 2 ≤ R := by dsimp only [R]; omega
    have hmem : (fun k : Fin (superGridSig.ar SuperGridSym.E2) =>
        if k.val = 0 then (⟨(L + t) * W + i, by change _ < R * W; nlinarith⟩ :
          Fin (superInst p).size)
        else ⟨(L + t + 1) * W + i, by change _ < R * W; nlinarith⟩) ∈
        (superInst p).toRelStruct.Rel SuperGridSym.E2 :=
      List.mem_flatMap.mpr ⟨⟨t, List.mem_range.mpr ht⟩, List.mem_attach _ _,
        List.mem_map.mpr ⟨⟨i, List.mem_range.mpr hi⟩, List.mem_attach _ _, rfl⟩⟩
    exact (superGridTileStruct_rel_E2 M _).mp (H.map_rel SuperGridSym.E2 _ hmem)
  have hE3 : ∀ k (hk : k < L), steps.getD k false = true → ∀ i (hi : i < W),
      superTileE3 M (tile k i (by dsimp only [R]; omega) hi)
        (tile (k + 1) i (by dsimp only [R]; omega) hi) := by
    intro k hk hst i hi
    have hk1 : k + 2 ≤ R := by dsimp only [R]; omega
    have hmem : (fun j : Fin (superGridSig.ar SuperGridSym.E3) =>
        if j.val = 0 then (⟨k * W + i, by change _ < R * W; nlinarith⟩ :
          Fin (superInst p).size)
        else ⟨(k + 1) * W + i, by change _ < R * W; nlinarith⟩) ∈
        (superInst p).toRelStruct.Rel SuperGridSym.E3 := by
      refine List.mem_flatMap.mpr ⟨⟨k, List.mem_range.mpr hk⟩, List.mem_attach _ _, ?_⟩
      change _ ∈ if steps.getD k false then _ else []
      simp only [hst, ↓reduceIte]
      exact List.mem_map.mpr ⟨⟨i, List.mem_range.mpr hi⟩, List.mem_attach _ _, rfl⟩
    exact (superGridTileStruct_rel_E3 M _).mp (H.map_rel SuperGridSym.E3 _ hmem)
  have hEbb3 : ∀ k (hk : k < L), steps.getD k false = false → ∀ i (hi : i < W),
      superTileEbb3 M (tile k i (by dsimp only [R]; omega) hi)
        (tile (k + 1) i (by dsimp only [R]; omega) hi) := by
    intro k hk hst i hi
    have hk1 : k + 2 ≤ R := by dsimp only [R]; omega
    have hmem : (fun j : Fin (superGridSig.ar SuperGridSym.Ebb3) =>
        if j.val = 0 then (⟨k * W + i, by change _ < R * W; nlinarith⟩ :
          Fin (superInst p).size)
        else ⟨(k + 1) * W + i, by change _ < R * W; nlinarith⟩) ∈
        (superInst p).toRelStruct.Rel SuperGridSym.Ebb3 := by
      refine List.mem_flatMap.mpr ⟨⟨k, List.mem_range.mpr hk⟩, List.mem_attach _ _, ?_⟩
      change _ ∈ if !(steps.getD k false) then _ else []
      simp only [hst, Bool.not_false, ↓reduceIte]
      exact List.mem_map.mpr ⟨⟨i, List.mem_range.mpr hi⟩, List.mem_attach _ _, rfl⟩
    exact (superGridTileStruct_rel_Ebb3 M _).mp (H.map_rel SuperGridSym.Ebb3 _ hmem)
  -- Step 1: Climbing strips `k = 0 .. L` encode `zAt k = binStepsEval 1 (steps.take k)`.
  let zAt (k : ℕ) : ℕ := binStepsEval 1 (steps.take k)
  have hclimb : ∀ k (hk : k ≤ L) i (hi : i < W),
      let τ := tile k i (by dsimp only [R]; omega) hi
      τ.flr1 = decide (k = 0) ∧ τ.row0 = true ∧ τ.col0 = decide (i = 0) ∧
      τ.binCur = binDigit (zAt k) i ∧
      τ.binPrev = (if i = 0 then some false else binDigit (zAt k) (i - 1)) ∧
      τ.allOnesBefore = allOnesBefore (zAt k) i ∧
      τ.headCur = (if i = 0 then some M.q0 else none) := by
    intro k
    induction k with
    | zero =>
      intro _ i
      induction i with
      | zero =>
        intro _
        refine ⟨hO.2.1, hO.2.2.1, hO.2.2.2.1, ?_, hO.2.2.2.2.1, ?_, ?_⟩
        · simpa [zAt, binDigit] using hO.2.2.2.2.2.1
        · simpa [zAt, allOnesBefore] using hO.2.2.2.2.2.2.1
        · simpa using hO.2.2.2.2.2.2.2.1
      | succ i ih =>
        intro hi
        obtain ⟨hflr, hrow, _, hcur, _, haob, _⟩ := ih (by omega)
        have he := hE1 0 (by dsimp only [R]; omega) i hi
        have hstep := he.2.2.2.2.2.2.2.2 hrow
        have hnone := hstep.2.2.2.2 hflr
        refine ⟨he.2.2.1.trans hflr, he.2.2.2.1.trans hrow, he.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
        · rw [hnone]; change none = binDigit 1 (i + 1); simp [binDigit_one]
        · rw [hstep.2.1, hcur]; simp
        · rw [hstep.2.2.2.1, haob, hcur]; exact (allOnesBefore_succ (zAt 0) i).symm
        · simpa using hstep.1
    | succ k ih =>
      intro hk
      have hkLt : k < L := by omega
      have htake : steps.take (k + 1) = steps.take k ++ [steps[k]'hkLt] :=
        List.take_succ_eq_append_getElem hkLt
      have hzKPos : 1 ≤ zAt k := binStepsEval_pos 1 le_rfl _
      have hzNext : zAt (k + 1) = if steps.getD k false then zAt k + 1 else 2 * zAt k := by
        dsimp only [zAt]; rw [htake, binStepsEval_append, List.getD_eq_getElem _ _ hkLt]; rfl
      have hcell : ∀ i (hi : i < W),
          let τ := tile (k + 1) i (by dsimp only [R]; omega) hi
          τ.flr1 = false ∧ τ.row0 = true ∧ τ.col0 = decide (i = 0) ∧
          τ.binCur = binDigit (zAt (k + 1)) i ∧
          τ.headCur = (if i = 0 then some M.q0 else none) := by
        intro i hi
        obtain ⟨_, hrowK, hcolK, hcurK, hprevK, haobK, hheadK⟩ := ih (by omega) i hi
        cases hst : steps.getD k false with
        | true =>
          have he := hE3 k hkLt hst i hi
          have hr := he.2.2.2.2.2 hrowK
          refine ⟨he.2.2.1, he.2.2.2.1.trans hrowK, he.2.2.2.2.1.trans hcolK, ?_,
            hr.2.trans hheadK⟩
          rw [hr.1, hcurK, haobK, hzNext, hst]
          exact (binDigit_succ (zAt k) i).symm
        | false =>
          have he := hEbb3 k hkLt hst i hi
          have hr := he.2.2.2.2.2 hrowK
          refine ⟨he.2.2.1, he.2.2.2.1.trans hrowK, he.2.2.2.2.1.trans hcolK, ?_,
            hr.2.trans hheadK⟩
          rw [hr.1, hprevK, hzNext, hst]
          exact (binDigit_two_mul hzKPos i).symm
      intro i
      induction i with
      | zero =>
        intro hi
        obtain ⟨hflr, hrow, hcol, hcur, hhead⟩ := hcell 0 hi
        have hok0 : superTileOk M (tile (k + 1) 0 (by dsimp only [R]; omega) hi) :=
          (hE1 (k + 1) (by dsimp only [R]; omega) 0 (by dsimp only [W, superInstW]; omega)).1
        obtain ⟨_, hprev, haob⟩ := hok0.2.2.1 hcol
        exact ⟨hflr, hrow, hcol, hcur, by simpa using hprev,
          haob.trans (allOnesBefore_zero _).symm, hhead⟩
      | succ i ihI =>
        intro hi
        obtain ⟨hflr, hrow, hcol, hcur, hhead⟩ := hcell (i + 1) hi
        obtain ⟨_, hrowP, _, hcurP, _, haobP, _⟩ := ihI (by omega)
        have he := hE1 (k + 1) (by dsimp only [R]; omega) i hi
        have hstep := he.2.2.2.2.2.2.2.2 hrowP
        refine ⟨hflr, hrow, hcol, hcur, ?_, ?_, hhead⟩
        · rw [hstep.2.1, hcurP]; simp
        · rw [hstep.2.2.2.1, haobP, hcurP]; exact (allOnesBefore_succ (zAt (k + 1)) i).symm
  -- At floor `L`, `zAt L = bitsToPos p.1`, so `row0` holds the initial tape `p.1` on `i < W - 1`.
  have hzL : zAt L = bitsToPos p.1 := by
    dsimp only [zAt, L]
    rw [List.take_length]
    exact binStepsEval_binSteps (bitsToPos_pos p.1)
  have htransRow : ∀ t (ht : t ≤ p.2) i (hi : i < W),
      (tile (L + t) i (by dsimp only [R]; omega) hi).trans =
      (tile (L + t) 0 (by dsimp only [R]; omega) (by dsimp only [W, superInstW]; omega)).trans := by
    intro t ht i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      exact (hE1 (L + t) (by dsimp only [R]; omega) i hi).2.2.2.2.2.1.trans (ih (by omega))
  -- Step 2: Computation rows `t = 0 .. p.2` simulate `M` on input `p.1`.
  have hinv : ∀ t (ht : t ≤ p.2),
      M.ValidRun p.1 (deltas.take t) ∧
      (M.execCfg (M.initCfg p.1) (deltas.take t)).head ≤ t ∧
      ∀ i (hi : i < W - 1 - t),
        let τ := tile (L + t) i (by dsimp only [R]; omega) (by omega)
        let c := M.execCfg (M.initCfg p.1) (deltas.take t)
        τ.col0 = decide (i = 0) ∧
        τ.sym = c.tape i ∧
        τ.headCur = if i = c.head then some c.state else none := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨trivial, le_rfl, fun i hi => ?_⟩
      obtain ⟨_, hrowI, hcolI, hcurI, _, _, hheadI⟩ := hclimb L le_rfl i (by omega)
      obtain ⟨_, _, _, hcurI1, _, _, _⟩ := hclimb L le_rfl (i + 1) (by omega)
      have he := hE1 L (by dsimp only [R]; omega) i (by omega)
      have hnextI : (tile L i (by dsimp only [R]; omega) (by omega)).binNext =
          binDigit (bitsToPos p.1) (i + 1) := by
        rw [(he.2.2.2.2.2.2.2.2 hrowI).2.2.1, hcurI1, hzL]
      have hsymI : (tile L i (by dsimp only [R]; omega) (by omega)).sym = p.1[i]? := by
        rw [he.1.2.2.2 hrowI, hcurI, hzL, hnextI]
        exact tapeSymFromBin_bitsToPos p.1 i
      refine ⟨hcolI, ?_, ?_⟩
      · exact hsymI
      · simpa using hheadI
    | succ t ih =>
      intro ht
      obtain ⟨hvalT, hheadT, hrowT⟩ := ih (by omega)
      set c := M.execCfg (M.initCfg p.1) (deltas.take t)
      have hheadLt : c.head < W - 1 - t := by dsimp only [W, superInstW]; omega
      have hheadLt1 : c.head + 1 < W := by dsimp only [W, superInstW]; omega
      have hrowH := hrowT c.head hheadLt
      have hokH : superTileOk M (tile (L + t) c.head (by dsimp only [R]; omega) (by omega)) :=
        (hE1 (L + t) (by dsimp only [R]; omega) c.head hheadLt1).1
      have hcurH : (tile (L + t) c.head (by dsimp only [R]; omega) (by omega)).headCur =
          some c.state := by simpa using hrowH.2.2
      have htrEq : (tile (L + t) c.head (by dsimp only [R]; omega) (by omega)).trans =
          deltas[t]'(by simp [deltas]; omega) := by
        rw [htransRow t (by omega) c.head (by omega)]
        simp only [deltas, List.getElem_map, List.getElem_range]
        have hlt : (L + t) * W < (superInst p).size := by
          have : L + t + 1 ≤ R := by dsimp only [R]; omega
          change _ < R * W; dsimp only [W, superInstW]; nlinarith
        simp only [hlt, ↓reduceDIte]; rfl
      obtain ⟨hqEq, haEq⟩ := hokH.2.1 c.state hcurH
      have hmemTr := hokH.1
      rw [htrEq] at hqEq haEq hmemTr
      have htakeSucc : deltas.take (t + 1) =
          deltas.take t ++ [deltas[t]'(by simp [deltas]; omega)] :=
        List.take_succ_eq_append_getElem (by simp [deltas]; omega)
      rcases htr : deltas[t]'(by simp [deltas]; omega) with ⟨q, a, q', a', d⟩
      rw [htr] at hqEq haEq hmemTr htakeSucc htrEq
      have hvalS : M.ValidRun p.1 (deltas.take (t + 1)) := by
        rw [htakeSucc, BinNTM.validRun_append]
        exact ⟨hvalT, hqEq.symm, haEq.symm.trans hrowH.2.1, hmemTr, trivial⟩
      have hexecS : M.execCfg (M.initCfg p.1) (deltas.take (t + 1)) = M.stepCfg c q' a' d := by
        rw [htakeSucc, BinNTM.execCfg_append]; rfl
      have hheadS : (M.execCfg (M.initCfg p.1) (deltas.take (t + 1))).head ≤ t + 1 := by
        rw [hexecS]; cases d <;> simp <;> omega
      refine ⟨hvalS, hheadS, fun i hi => ?_⟩
      have he2 := hE2 t (by omega) i (by omega)
      have hrowI := hrowT i (by omega)
      have hrowI1 := hrowT (i + 1) (by omega)
      have he1R := hE1 (L + t) (by dsimp only [R]; omega) i (by omega)
      have htransI : (tile (L + t) i (by dsimp only [R]; omega) (by omega)).trans =
          (q, a, q', a', d) := by
        rw [htransRow t (by omega) i (by omega), ← htransRow t (by omega) c.head (by omega), htrEq]
      have hheadR : (tile (L + t) i (by dsimp only [R]; omega) (by omega)).headRight =
          if i + 1 = c.head then some c.state else none :=
        he1R.2.2.2.2.2.2.2.1.trans hrowI1.2.2
      have hheadL : (tile (L + t) i (by dsimp only [R]; omega) (by omega)).headLeft =
          if 0 < i ∧ i - 1 = c.head then some c.state else none := by
        cases i with
        | zero =>
          simp only [lt_self_iff_false, false_and, ↓reduceIte]
          exact (he2.1.2.2.1 hrowI.1).1
        | succ k =>
          have he1L := hE1 (L + t) (by dsimp only [R]; omega) k (by omega)
          have hrowK := hrowT k (by omega)
          simp only [Nat.succ_pos, Nat.add_sub_cancel, true_and]
          exact he1L.2.2.2.2.2.2.1.trans hrowK.2.2
      have hEqT : tile (L + (t + 1)) i (by dsimp only [R]; omega) (by omega) =
          tile (L + t + 1) i (by dsimp only [R]; omega) (by omega) := rfl
      rw [hEqT]
      refine ⟨he2.2.2.2.1.trans hrowI.1, ?_, ?_⟩
      · rw [hexecS, he2.2.2.2.2.1]
        simp only [superTileNextSym, htransI, hrowI.2.2, hrowI.2.1, BinNTM.stepCfg_tape]
        split_ifs <;> rfl
      · rw [hexecS, he2.2.2.2.2.2]
        simp only [superTileNextHead, htransI, hrowI.1, hrowI.2.2, hheadL, hheadR,
          BinNTM.stepCfg_head, BinNTM.stepCfg_state]
        cases d with
        | R =>
          rw [NTMDir.apply_R]
          by_cases h : i = c.head + 1
          · subst h; simp
          · have h0 : ¬ (0 < i ∧ i - 1 = c.head) := by omega
            simp [h, h0]
        | L =>
          rw [NTMDir.apply_L]
          by_cases hi0 : i = 0
          · subst hi0
            by_cases hc : c.head = 0 ∨ c.head = 1
            · rcases hc with hc | hc <;> simp [hc]
            · have hne0 : (0 : ℕ) ≠ c.head := by omega
              have hne1 : (1 : ℕ) ≠ c.head := by omega
              have hneP : (0 : ℕ) ≠ c.head - 1 := by omega
              simp [hne0, hne1, hneP]
          · have hiff : i = c.head - 1 ↔ i + 1 = c.head := by omega
            by_cases h : i + 1 = c.head
            · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte, h, Option.isSome_some]
              change some q' = if i = c.head.pred then some q' else none
              simp [Nat.pred_eq_sub_one, hiff.mpr h]
            · have hn : ¬ i = c.head - 1 := fun hc => h (hiff.mp hc)
              simp [hi0, h, hn]
  have hlen : deltas.length = p.2 := by simp [deltas]
  refine ⟨hlen, ?_⟩
  have hres := (hinv p.2 le_rfl).1
  rwa [← hlen, List.take_length] at hres

/-- **Proposition `prop:3-grid` (1)** (`main.tex:1336`): the family of search problems
`sPCSP(Γ^+, T)` over finite `Σ_{Γ^+}`-structures `T` with `Γ^+ → T` is `TFNP`-hard. -/
theorem tfnpHard_sPCSP_superGrid :
    TFNPHardFamily
      (ι := { T : FinRelStruct superGridSig // HasHom superGridStruct T.toRelStruct })
      (fun _ => FinRelStruct superGridSig)
      (fun _ => encFinRelStruct superGridSig)
      (fun T => sPCSP superGridStruct T.val) := by
  intro R hR
  obtain ⟨⟨M, hMImm⟩, hredTM⟩ := tfnpHard_tmRunSearch R hR
  let T : FinRelStruct superGridSig := superGridTileStruct M
  have hHomT : HasHom superGridStruct T.toRelStruct := hasHom_superGrid_superGridTileStruct hMImm
  let e := Fintype.equivFin (SuperGridTile M)
  let tbl : List (List Bool × M.Trans) :=
    (List.finRange (Fintype.card (SuperGridTile M))).map fun i => (encNat i.val, (e.symm i).trans)
  let g (q : (List Bool × ℕ) × List Bool) : List Bool :=
    encList M.encTrans ((List.range q.1.2).map fun t =>
      lookupSuperTrans M tbl ((frames q.2).getD ((superInstL q.1 + t) * superInstW q.1) []))
  have hg : ComputableInPolyTime g (encPair (encPair encBits encUnary) encBits) encBits := by
    let encIn := encPair (encPair encBits encUnary) encBits
    have hL : ComputableInPolyTime (fun p : List Bool × ℕ => superInstL p)
        (encPair encBits encUnary) encUnary :=
      (ComputableInPolyTime.length (enc := encBool)).comp
        ((computableInPolyTime_binSteps.comp computableInPolyTime_bitsToPos).comp
          (ComputableInPolyTime.fst encBits encUnary))
    have hW : ComputableInPolyTime superInstW (encPair encBits encUnary) encUnary := by
      unfold superInstW; fun_prop
    have hmap : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × List Bool => (List.range q.1.2).map fun t =>
          lookupSuperTrans M tbl ((frames q.2).getD ((superInstL q.1 + t) * superInstW q.1) []))
        encIn (encList M.encTrans) := by
      have hr : ComputableInPolyTime (fun q : (List Bool × ℕ) × List Bool => List.range q.1.2)
          encIn (encList encUnary) := by fun_prop
      refine ComputableInPolyTime.mapWithInput hr ?_
      have hfr : ComputableInPolyTime (fun z : ((List Bool × ℕ) × List Bool) × ℕ => frames z.1.2)
          (encPair encIn encUnary) (encList encBits) :=
        computableInPolyTime_frames.comp
          ((ComputableInPolyTime.snd (encPair encBits encUnary) encBits).comp
            (ComputableInPolyTime.fst encIn encUnary))
      have hp := (ComputableInPolyTime.fst (encPair encBits encUnary) encBits).comp
        (ComputableInPolyTime.fst encIn encUnary)
      have hidx : ComputableInPolyTime
          (fun z : ((List Bool × ℕ) × List Bool) × ℕ =>
            (superInstL z.1.1 + z.2) * superInstW z.1.1)
          (encPair encIn encUnary) encUnary :=
        ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_add' (hL.comp hp) (ComputableInPolyTime.snd encIn encUnary))
          (hW.comp hp)
      have hword : ComputableInPolyTime
          (fun z : ((List Bool × ℕ) × List Bool) × ℕ =>
            (frames z.1.2).getD ((superInstL z.1.1 + z.2) * superInstW z.1.1) [])
          (encPair encIn encUnary) encBits :=
        ComputableInPolyTime.listGetDWithInput hfr hidx []
      exact (computableInPolyTime_lookupSuperTrans M tbl).comp hword
    exact ComputableInPolyTime.encoding_comp hmap
  have hredSG : PolyPromiseSearchRed (encPair encBits encUnary) (encFinRelStruct superGridSig)
      (tmRunSearch M) (sPCSP superGridStruct T) := by
    refine ⟨superInst, g, computableInPolyTime_superInst, hg, fun p _ => superInst_hasHom p, ?_⟩
    rintro p w _ ⟨H, rfl⟩
    obtain ⟨hlen, hval⟩ := superInst_extract_validRun M p H
    let deltas : List M.Trans := (List.range p.2).map fun t =>
      if h : (superInstL p + t) * superInstW p < (superInst p).size then
        (e.symm (H.toFun ⟨(superInstL p + t) * superInstW p, h⟩)).trans
      else (M.q0, none, M.q0, none, .R)
    refine ⟨deltas, hlen, hval, ?_⟩
    dsimp only [g]
    congr 1
    refine List.ext_getElem (by simp [deltas]) fun t ht1 _ => ?_
    have htn : t < p.2 := by simpa using ht1
    have hlt : (superInstL p + t) * superInstW p < (superInst p).size := by
      have : superInstL p + t + 1 ≤ superInstL p + p.2 + 1 := by omega
      change _ < (superInstL p + p.2 + 1) * superInstW p; dsimp only [superInstW]; nlinarith
    simp only [deltas, List.getElem_map, List.getElem_range, hlt, ↓reduceDIte]
    have hget : (frames (encRelHom T H)).getD ((superInstL p + t) * superInstW p) [] =
        encNat (H.toFun ⟨(superInstL p + t) * superInstW p, hlt⟩).val := by
      rw [frames_encRelHom, List.getD_eq_getElem _ _ (by simp [hlt])]
      simp
    rw [hget]
    refine lookupSuperTrans_mem M (tbl := tbl) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [tbl, List.mem_map, List.mem_finRange, true_and] at hp₁ hp₂
      obtain ⟨i₁, rfl⟩ := hp₁
      obtain ⟨i₂, rfl⟩ := hp₂
      have hi : i₁ = i₂ := Fin.ext (encNat.injective heq)
      rw [hi]
    · simp only [tbl, List.mem_map, List.mem_finRange, true_and]
      exact ⟨H.toFun ⟨(superInstL p + t) * superInstW p, hlt⟩, rfl⟩
  exact ⟨⟨T, hHomT⟩, hredTM.trans hredSG⟩

end HardnessSuperGrid

end Papers.arxiv_2504_04639
