module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.ModelCheckingExtOps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slot Operations and Folded Built-In Subroutines (`ModelCheckingExtCall`)

This module provides:

1. Exact `ExtTape` slot push/increment/pop primitives (`pushZeroSlot`, `incLastSlot`, `popLastSlot`,
   `incSlotZero`) for quantifier loops and domain-size discovery.
2. `callBuiltIn`: builds `encodeArbInput K m a` at odd offsets right of `wEnd`, invokes the
   embedded `foldedKTMProg (subM p)`, restores `wEnd`, and copies the built-in result into `rDst`
   while preserving `xs`, active unary slots, and all other main registers.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section SlotMutations

variable {K : Type u} [CommSemiring K] {bo : BranchOrder K}
variable {σ : RelVocab} {subM : Fin σ.numRels × Bool → KTuringMachine K bo} {D : ℕ}

/-- Push a new `0`-valued unary slot onto the end of `vals`: overwrites `.workEnd` with `.sep`
and writes `.workEnd` at `wEnd + 1`. -/
def pushZeroSlot : ExtProg σ subM D :=
  (KTMProg.writeSym rDef .sep .left).seq (KTMProg.writeSym rDef .workEnd .stay)

private theorem runs_appendSym_extTape {xs : List K} {m m' : ℕ} {vals vals' : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T) (regs : ExtReg σ subM D → K)
    (sym : ExtSym σ subM) (hm' : 1 ≤ m')
    (hlistEq : slotsList (σ := σ) (subM := subM) m' vals' =
      slotsList (σ := σ) (subM := subM) m vals ++ [sym]) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    ∃ T' : ℤ → ExtSym σ subM ⊕ K,
      ExtTape xs m' vals' T' ∧
      ((KTMProg.writeSym (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) sym .left).seq
        (KTMProg.writeSym rDef .workEnd .stay)).Runs
          regs T wEnd regs T' (wEnd + 1) wEnd (wEnd + 1) 2 := by
  dsimp only
  set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
  set T1 := Function.update T wEnd (.inl sym)
  set T' := Function.update T1 (wEnd + 1) (.inl .workEnd)
  have hwEnd' : extWEnd (σ := σ) (subM := subM) xs m' vals' = wEnd + 1 := by
    rw [extWEnd_eq, hlistEq, List.length_append, List.length_singleton]
    have := extWEnd_eq (σ := σ) (subM := subM) xs m vals
    omega
  have h1 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) sym .left regs T wEnd).mono_band
    (lo' := wEnd) (hi' := wEnd + 1) (by simp) (by simp)
  simp only [KTMShift.delta_left] at h1
  have h2 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .workEnd .stay regs T1 (wEnd + 1)).mono_band
    (lo' := wEnd) (hi' := wEnd + 1) (by simp) (by simp)
  simp only [KTMShift.delta_stay, add_zero] at h2
  have hwGt := hT.wEnd_gt_inEnd
  have hT' : ExtTape xs m' vals' T' :=
    { hN := hT.hN
      hm := hm'
      hlt_neg1 := fun i hi => by
        dsimp only [T', T1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hT.hlt_neg1 i hi
      hat_neg1 := by
        dsimp only [T', T1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hT.hat_neg1
      hat_zero := by
        dsimp only [T', T1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hT.hat_zero
      hxs := fun k hk => by
        dsimp only [T', T1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hT.hxs k hk
      hat_inEnd := by
        dsimp only [T', T1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hT.hat_inEnd
      hslots := fun k hk => by
        dsimp only [T', T1]
        by_cases hlt : k < (slotsList (σ := σ) (subM := subM) m vals).length
        · have hwEq := extWEnd_eq (σ := σ) (subM := subM) xs m vals
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hT.hslots k hlt]
          simp only [hlistEq]
          rw [List.getElem_append_left hlt]
        · have hkEq : k = (slotsList (σ := σ) (subM := subM) m vals).length := by
            rw [hlistEq, List.length_append, List.length_singleton] at hk; omega
          subst hkEq
          have hpos : (xs.length : ℤ) + 2 +
              ((slotsList (σ := σ) (subM := subM) m vals).length : ℤ) = wEnd :=
            (extWEnd_eq (σ := σ) (subM := subM) xs m vals).symm
          rw [hpos, Function.update_of_ne (by omega), Function.update_self]
          simp only [hlistEq]
          rw [List.getElem_append_right (le_refl _)]; simp
      hat_wEnd := by rw [hwEnd']; exact Function.update_self _ _ _
      hgt_wEnd := fun i hi => by
        rw [hwEnd'] at hi
        dsimp only [T', T1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hT.hgt_wEnd i (by omega) }
  exact ⟨T', hT', h1.seq h2⟩

theorem runs_pushZeroSlot {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T) (regs : ExtReg σ subM D → K) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    ∃ T' : ℤ → ExtSym σ subM ⊕ K,
      ExtTape xs m (vals ++ [0]) T' ∧
      (pushZeroSlot (σ := σ) (subM := subM) (D := D)).Runs regs T wEnd regs T' (wEnd + 1)
        wEnd (wEnd + 1) 2 :=
  runs_appendSym_extTape hT regs .sep hT.hm (by rw [slotsList_append_singleton]; rfl)

/-- Increment the last active unary slot (`vals ++ [a] ↦ vals ++ [a + 1]`). -/
def incLastSlot : ExtProg σ subM D :=
  (KTMProg.writeSym rDef .uOne .left).seq (KTMProg.writeSym rDef .workEnd .stay)

theorem runs_incLastSlot {xs : List K} {m : ℕ} {vals : List ℕ} {a : ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m (vals ++ [a]) T)
    (regs : ExtReg σ subM D → K) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m (vals ++ [a])
    ∃ T' : ℤ → ExtSym σ subM ⊕ K,
      ExtTape xs m (vals ++ [a + 1]) T' ∧
      (incLastSlot (σ := σ) (subM := subM) (D := D)).Runs regs T wEnd regs T' (wEnd + 1)
        wEnd (wEnd + 1) 2 :=
  runs_appendSym_extTape hT regs .uOne hT.hm
    (by simp [slotsList_append_singleton, List.replicate_succ', List.append_assoc])

/-- Increment domain-size slot `m ↦ m + 1` when no variable slots are active (`vals = []`). -/
theorem runs_incSlotZero {xs : List K} {m : ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m [] T) (regs : ExtReg σ subM D → K) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m []
    ∃ T' : ℤ → ExtSym σ subM ⊕ K,
      ExtTape xs (m + 1) [] T' ∧
      (incLastSlot (σ := σ) (subM := subM) (D := D)).Runs regs T wEnd regs T' (wEnd + 1)
        wEnd (wEnd + 1) 2 :=
  runs_appendSym_extTape hT regs .uOne (by have := hT.hm; omega)
    (by simp [slotsList_nil, List.replicate_succ'])

/-- Pop the last active unary slot (`vals ++ [a] ↦ vals`), erasing its `.uOne`s and `.sep` and
placing `.workEnd` at `extWEnd xs m vals`. -/
def popLastSlot : ExtProg σ subM D :=
  (KTMProg.writeSym rDef .blank .right).seq <|
  (KTMProg.whileCell rDef (extIsSym .uOne) (KTMProg.writeSym rDef .blank .right)).seq <|
  KTMProg.writeSym rDef .workEnd .stay

theorem runs_popLastSlot {xs : List K} {m : ℕ} {vals : List ℕ} {a : ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m (vals ++ [a]) T)
    (regs : ExtReg σ subM D → K) :
    let wEndOld := extWEnd (σ := σ) (subM := subM) xs m (vals ++ [a])
    let wEndNew := extWEnd (σ := σ) (subM := subM) xs m vals
    ∃ T' : ℤ → ExtSym σ subM ⊕ K,
      ExtTape xs m vals T' ∧
      ∃ t : ℕ, (popLastSlot (σ := σ) (subM := subM) (D := D)).Runs regs T wEndOld regs T'
        wEndNew wEndNew wEndOld t := by
  dsimp only
  set wEndOld := extWEnd (σ := σ) (subM := subM) xs m (vals ++ [a])
  set wEndNew := extWEnd (σ := σ) (subM := subM) xs m vals
  have hsp : slotsList (σ := σ) (subM := subM) m (vals ++ [a]) =
      slotsList m vals ++ (.sep :: List.replicate a .uOne) :=
    slotsList_append_singleton m vals a
  have hwDiff : wEndOld = wEndNew + 1 + (a : ℤ) := by
    dsimp only [wEndOld, wEndNew, extWEnd_eq]; rw [hsp]; simp; omega
  have hAtSep : T wEndNew = .inl .sep := by
    have hk : (slotsList (σ := σ) (subM := subM) m vals).length <
        (slotsList (σ := σ) (subM := subM) m (vals ++ [a])).length := by rw [hsp]; simp
    have hget : (slotsList (σ := σ) (subM := subM) m (vals ++ [a]))[
        (slotsList (σ := σ) (subM := subM) m vals).length]'hk = .sep := by
      simp only [hsp]; rw [List.getElem_append_right (le_refl _)]; simp
    dsimp only [wEndNew, extWEnd_eq]
    rw [hT.hslots _ hk, hget]
  have hAtU : ∀ j : ℕ, j < a → T (wEndNew + 1 + (j : ℤ)) = .inl .uOne := fun j hj => by
    set off := (slotsList (σ := σ) (subM := subM) m vals).length
    have hk : off + 1 + j < (slotsList (σ := σ) (subM := subM) m (vals ++ [a])).length := by
      rw [hsp]; simp [off]; omega
    have hget : (slotsList (σ := σ) (subM := subM) m (vals ++ [a]))[off + 1 + j]'hk = .uOne := by
      simp only [hsp]; rw [List.getElem_append_right (by dsimp only [off]; omega)]
      simp only [off, show off + 1 + j - off = j + 1 by omega, List.getElem_cons_succ,
        List.getElem_replicate]
    dsimp only [wEndNew, extWEnd_eq]
    rw [show (xs.length : ℤ) + 2 + (off : ℤ) + 1 + (j : ℤ) =
        (xs.length : ℤ) + 2 + ((off + 1 + j : ℕ) : ℤ) by omega, hT.hslots _ hk, hget]
  -- Step 1: erase `wEndOld` and step left to `wEndNew + a`.
  let TSt : ℕ → (ℤ → ExtSym σ subM ⊕ K) := fun rem =>
    fun i => if wEndNew + (rem : ℤ) < i then .inl .blank else T i
  have h1Eq : Function.update T wEndOld (.inl .blank) = TSt a := by
    funext i; dsimp only [TSt]
    by_cases h1 : i = wEndOld
    · subst h1; rw [Function.update_self, ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
    · rw [Function.update_of_ne h1]
      split_ifs with hgt
      · exact hT.hgt_wEnd i (by omega)
      · rfl
  have h1 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .blank .right regs T wEndOld).mono_band
    (lo' := wEndNew) (hi' := wEndOld) (by simp; omega) (by simp)
  simp only [KTMShift.delta_right, h1Eq, show wEndOld + -1 = wEndNew + (a : ℤ) by omega] at h1
  -- Step 2: erase `a` `.uOne`s left back to `wEndNew`.
  have hLoop : ∀ rem : ℕ, rem ≤ a →
      ∃ t : ℕ, (KTMProg.whileCell (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne)
        (KTMProg.writeSym rDef .blank .right)).Runs
        regs (TSt rem) (wEndNew + (rem : ℤ)) regs (TSt 0) wEndNew wEndNew wEndOld t := by
    intro rem
    induction rem with
    | zero =>
      intro _
      have hAt0 : TSt 0 wEndNew = .inl .sep := by
        simp only [TSt, Nat.cast_zero, add_zero, lt_irrefl, ↓reduceIte, hAtSep]
      exact ⟨1, (KTMProg.runs_whileCell_stop (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne)
        (KTMProg.writeSym rDef .blank .right) regs (TSt 0) wEndNew
        (by rw [hAt0]; simp)).mono_band (lo' := wEndNew) (hi' := wEndOld)
        (le_refl _) (by omega)⟩
    | succ rem ih =>
      intro hra
      have hAtR : TSt (rem + 1) (wEndNew + ((rem + 1 : ℕ) : ℤ)) = .inl .uOne := by
        dsimp only [TSt]
        rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
          show wEndNew + ((rem + 1 : ℕ) : ℤ) = wEndNew + 1 + (rem : ℤ) by omega,
          hAtU rem (by omega)]
      have hUpd : Function.update (TSt (rem + 1)) (wEndNew + ((rem + 1 : ℕ) : ℤ)) (.inl .blank) =
          TSt rem := by
        funext i; dsimp only [TSt]
        by_cases h1 : i = wEndNew + ((rem + 1 : ℕ) : ℤ)
        · subst h1; rw [Function.update_self, ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
        · rw [Function.update_of_ne h1]
          split_ifs with ha1 ha2 <;> first | rfl | omega
      have hW := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .blank .right regs (TSt (rem + 1))
        (wEndNew + ((rem + 1 : ℕ) : ℤ))).mono_band (lo' := wEndNew) (hi' := wEndOld)
        (by simp only [KTMShift.delta_right]; omega) (by simp only [KTMShift.delta_right]; omega)
      simp only [KTMShift.delta_right, hUpd,
        show wEndNew + ((rem + 1 : ℕ) : ℤ) + -1 = wEndNew + (rem : ℤ) by omega] at hW
      obtain ⟨tR, hR⟩ := ih (by omega)
      have hStep := (KTMProg.runs_whileCell_step (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) _
        (by rw [hAtR]; simp) hW hR).mono_band (lo' := wEndNew) (hi' := wEndOld)
        (by simp; omega) (by simp; omega)
      exact ⟨_, hStep⟩
  obtain ⟨tL, hL⟩ := hLoop a (le_refl _)
  -- Step 3: write `.workEnd` at `wEndNew`.
  set T' := Function.update (TSt 0) wEndNew (.inl .workEnd)
  have h3 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .workEnd .stay regs (TSt 0) wEndNew).mono_band
    (lo' := wEndNew) (hi' := wEndOld) (by simp) (by simp; omega)
  simp only [KTMShift.delta_stay, add_zero] at h3
  have hwNewGt : (xs.length : ℤ) + 2 < wEndNew := by
    have hm := hT.hm
    simp only [wEndNew, extWEnd_eq, slotsList_eq, List.length_append, List.length_replicate]; omega
  have hT' : ExtTape xs m vals T' :=
    { hN := hT.hN
      hm := hT.hm
      hlt_neg1 := fun i hi => by
        dsimp only [T', TSt]
        rw [Function.update_of_ne (by omega), ite_eq_right_iff.mpr (fun h => by omega)]
        exact hT.hlt_neg1 i hi
      hat_neg1 := by
        dsimp only [T', TSt]
        rw [Function.update_of_ne (by omega), ite_eq_right_iff.mpr (fun h => by omega)]
        exact hT.hat_neg1
      hat_zero := by
        dsimp only [T', TSt]
        rw [Function.update_of_ne (by omega), ite_eq_right_iff.mpr (fun h => by omega)]
        exact hT.hat_zero
      hxs := fun k hk => by
        dsimp only [T', TSt]
        rw [Function.update_of_ne (by omega), ite_eq_right_iff.mpr (fun h => by omega)]
        exact hT.hxs k hk
      hat_inEnd := by
        dsimp only [T', TSt]
        rw [Function.update_of_ne (by omega), ite_eq_right_iff.mpr (fun h => by omega)]
        exact hT.hat_inEnd
      hslots := fun k hk => by
        dsimp only [T', TSt]
        rw [Function.update_of_ne (by dsimp only [wEndNew, extWEnd_eq]; omega),
          ite_eq_right_iff.mpr (fun h => by dsimp only [wEndNew, extWEnd_eq] at h; omega)]
        have hk' : k < (slotsList (σ := σ) (subM := subM) m (vals ++ [a])).length := by
          rw [hsp]; simp; omega
        rw [hT.hslots k hk']
        simp only [hsp]
        rw [List.getElem_append_left hk]
      hat_wEnd := Function.update_self _ _ _
      hgt_wEnd := fun i hi => by
        dsimp only [T', TSt]
        rw [Function.update_of_ne (by omega), ite_eq_left_iff.mpr (fun h => absurd (by omega) h)] }
  exact ⟨T', hT', _, h1.seq (hL.seq h3)⟩

end SlotMutations

/-! ### Part 2: Odd-Offset Built-In Input Marshalling & `callBuiltIn` -/

section BuiltInCaller

variable {K : Type u} [CommSemiring K] {bo : BranchOrder K}
variable {σ : RelVocab} {subM : Fin σ.numRels × Bool → KTuringMachine K bo} {D : ℕ}

/-- Map `FoldSym (subM p).Γ → ExtSym σ subM`, preserving `.blank ↦ .blank`. -/
@[expose] def extSubMapΓ (p : Fin σ.numRels × Bool) : FoldSym (subM p).Γ → ExtSym σ subM
  | .blank => .blank
  | g => .subSym p g

/-- Partial inverse `ExtSym σ subM → Option (FoldSym (subM p).Γ)` for `embedAlphaReg`. -/
@[expose] def extSubUnmapΓ (p : Fin σ.numRels × Bool) :
    ExtSym σ subM → Option (FoldSym (subM p).Γ)
  | .blank => some .blank
  | .subSym p' g => if h : p' = p then some (h ▸ g) else none
  | _ => none

theorem extSubUnmapΓ_extSubMapΓ (p : Fin σ.numRels × Bool) (g : FoldSym (subM p).Γ) :
    extSubUnmapΓ (subM := subM) p (extSubMapΓ (subM := subM) p g) = some g := by
  cases g <;> simp [extSubMapΓ, extSubUnmapΓ]

/-- Odd-offset list representation of a built-in input prefix `l : List K` followed by trailing
`.uMark2` at `wEnd + 2 * l.length + 2`, starting at `wEnd + 1`:
`[.blank, .blank, .inr l[0], .blank, .inr l[1], ..., .blank, .inr l[q-1], .inl .uMark2]`
(length `2 * q + 2`, so cell `wEnd + 2 * j + 3` holds `.inr l[j]` and `wEnd + 2 * q + 2` holds
`.inl .uMark2`). -/
@[expose] def oddPrefixList (l : List K) : List (ExtSym σ subM ⊕ K) :=
  (.inl .blank :: l.flatMap fun c => [.inl .blank, .inr c]) ++ [.inl .uMark2]

theorem oddPrefixList_length (l : List K) :
    (oddPrefixList (σ := σ) (subM := subM) l).length = 2 * l.length + 2 := by
  induction l with
  | nil => simp [oddPrefixList]
  | cons c tl ih =>
    simp only [oddPrefixList, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem oddPrefixList_append_one (l : List K) (c : K) :
    oddPrefixList (σ := σ) (subM := subM) (l ++ [c]) =
      (.inl .blank :: l.flatMap fun x => [.inl .blank, .inr x]) ++ [.inl .blank, .inr c,
        .inl .uMark2] := by
  simp [oddPrefixList, List.append_assoc]

theorem oddPrefixList_getElem_odd (l : List K) {j : ℕ} (hj : j < l.length) :
    (oddPrefixList (σ := σ) (subM := subM) l)[2 * j + 2]'(by rw [oddPrefixList_length]; omega) =
      .inr (l[j]'hj) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons c tl ih =>
    cases j with
    | zero => simp [oddPrefixList]
    | succ j' =>
      have hj' : j' < tl.length := by simp at hj; omega
      have h := ih hj'
      simpa [oddPrefixList, Nat.mul_succ, add_assoc] using h

private theorem oddPrefixHead_length (l : List K) :
    ((Sum.inl (ExtSym.blank (σ := σ) (subM := subM)) : ExtSym σ subM ⊕ K) ::
      l.flatMap fun c => [Sum.inl .blank, Sum.inr c]).length = 2 * l.length + 1 := by
  induction l with
  | nil => simp
  | cons _ tl ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append, List.length_nil] at ih ⊢
    omega

private theorem oddPrefixList_append_getElem_of_lt (l : List K) (c : K) {u : ℕ}
    (hu : u < 2 * l.length + 1) :
    (oddPrefixList (σ := σ) (subM := subM) l)[u]'(by rw [oddPrefixList_length]; omega) =
    (oddPrefixList (σ := σ) (subM := subM) (l ++ [c]))[u]'(by
      rw [oddPrefixList_length]; simp; omega) := by
  induction l generalizing u with
  | nil =>
    have hu0 : u = 0 := by simp at hu; omega
    subst hu0; simp [oddPrefixList]
  | cons x tl ih =>
    cases u with
    | zero => simp [oddPrefixList]
    | succ u1 =>
      cases u1 with
      | zero => simp [oddPrefixList]
      | succ u2 =>
        cases u2 with
        | zero => simp [oddPrefixList]
        | succ u3 =>
          have h := ih (u := u3 + 1) (by simp at hu; omega)
          simpa [oddPrefixList] using h

theorem oddPrefixList_getElem_mark (l : List K) :
    (oddPrefixList (σ := σ) (subM :=
      subM) l)[2 * l.length + 1]'(by rw [oddPrefixList_length]; omega) =
      .inl .uMark2 := by
  have hlen := oddPrefixHead_length (σ := σ) (subM := subM) l
  simp only [oddPrefixList]
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

theorem oddPrefixList_ne_uMark2_of_lt (l : List K) {u : ℕ} (hu : u < 2 * l.length + 1) :
    (oddPrefixList (σ := σ) (subM := subM) l)[u]'(by rw [oddPrefixList_length]; omega) ≠
      .inl .uMark2 := by
  have hlen := oddPrefixHead_length (σ := σ) (subM := subM) l
  simp only [oddPrefixList]
  rw [List.getElem_append_left (by omega)]
  have hmem := List.getElem_mem
    (l := ((Sum.inl (ExtSym.blank (σ := σ) (subM := subM)) : ExtSym σ subM ⊕ K) ::
      l.flatMap fun c => [Sum.inl .blank, Sum.inr c])) (n := u) (by omega)
  rcases List.mem_cons.mp hmem with h | h
  · rw [h]; simp
  · rw [List.mem_flatMap] at h
    rcases h with ⟨_, _, h1⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with h2 | h2 <;> (rw [h2]; simp)

theorem oddPrefixList_ne_uMark (l : List K) {u : ℕ} (hu : u < (oddPrefixList (σ := σ) (subM :=
    subM) l).length) :
    (oddPrefixList (σ := σ) (subM := subM) l)[u]'hu ≠ .inl .uMark := by
  intro hEq
  have hmem := List.getElem_mem hu
  rw [hEq] at hmem
  simp only [oddPrefixList, List.mem_append, List.mem_cons, List.mem_flatMap,
    List.not_mem_nil, or_false] at hmem
  rcases hmem with (h | ⟨_, _, h | h⟩) | h <;> cases h

theorem oddPrefixList_ne_workEnd (l : List K) {u : ℕ}
    (hu : u < (oddPrefixList (σ := σ) (subM := subM) l).length) :
    (oddPrefixList (σ := σ) (subM := subM) l)[u]'hu ≠ .inl .workEnd := by
  intro hEq
  have hmem := List.getElem_mem hu
  rw [hEq] at hmem
  simp only [oddPrefixList, List.mem_append, List.mem_cons, List.mem_flatMap,
    List.not_mem_nil, or_false] at hmem
  rcases hmem with (h | ⟨_, _, h | h⟩) | h <;> cases h

theorem oddPrefixList_getElem_blank_of_odd_lt (l : List K) {u : ℕ}
    (hu : u < 2 * l.length + 1) (hodd : ∀ j < l.length, u ≠ 2 * j + 2) :
    (oddPrefixList (σ := σ) (subM := subM) l)[u]'(by rw [oddPrefixList_length]; omega) =
      .inl .blank := by
  induction l generalizing u with
  | nil =>
    have hu0 : u = 0 := by simp at hu; omega
    subst hu0; simp [oddPrefixList]
  | cons c tl ih =>
    cases u with
    | zero => simp [oddPrefixList]
    | succ u1 =>
      cases u1 with
      | zero => simp [oddPrefixList]
      | succ u2 =>
        cases u2 with
        | zero => exact False.elim (hodd 0 (by simp) rfl)
        | succ u3 =>
          have h := ih (u := u3 + 1) (by simp at hu; omega) (fun j hj hEq =>
            hodd (j + 1) (by simp; omega) (by omega))
          simpa [oddPrefixList] using h

/-- Append a single constant `c : K` to the odd-offset prefix right of `wEnd` (starting at `wEnd`,
returning to `wEnd`). -/
def appendOddConst (c : K) : ExtProg σ subM D :=
  (KTMProg.scanRight rDef (extIsSym .uMark2)).seq <|
  (KTMProg.writeSym rDef .blank .left).seq <|
  (KTMProg.writeConst rDef c .left).seq <|
  (KTMProg.writeSym rDef .uMark2 .right).seq <|
  KTMProg.scanLeft rDef (extIsSym .workEnd)

private theorem runs_appendOddConst {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (l : List K) (c : K) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    ∃ t : ℕ, (appendOddConst (σ := σ) (subM := subM) (D := D) c).Runs
      regs (extPatch T (wEnd + 1) (oddPrefixList l)) wEnd
      regs (extPatch T (wEnd + 1) (oddPrefixList (l ++ [c]))) wEnd
      wEnd (wEnd + 2 * (l.length : ℤ) + 4) t := by
  dsimp only
  set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
  set T0 := extPatch T (wEnd + 1) (oddPrefixList (σ := σ) (subM := subM) l)
  set pM : ℤ := wEnd + 2 * (l.length : ℤ) + 2
  set hi : ℤ := wEnd + 2 * (l.length : ℤ) + 4
  have h1 : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2)).Runs
      regs T0 wEnd regs T0 pM wEnd hi (2 * l.length + 3) := by
    have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) regs T0 wEnd (2 * l.length + 2)
      (fun j hj => by
        cases j with
        | zero =>
          rw [Nat.cast_zero, add_zero]; dsimp only [T0]
          rw [extPatch_lt _ _ _ (by omega), hT.hat_wEnd]; simp
        | succ j' =>
          rw [show wEnd + ((j' + 1 : ℕ) : ℤ) = wEnd + 1 + (j' : ℤ) by omega]
          dsimp only [T0]
          rw [extPatch_mem _ _ _ (by rw [oddPrefixList_length]; omega)]
          have hne := oddPrefixList_ne_uMark2_of_lt (σ := σ) (subM := subM) l (u := j') (by omega)
          rcases hc : (oddPrefixList (σ := σ) (subM :=
            subM) l)[j']'(by rw [oddPrefixList_length]; omega) with g | a
          · simp only [extIsSym_inl_decide,
            decide_eq_false_iff_not]; intro he; exact hne (by rw [hc, he])
          · rfl)
      (by
        rw [show wEnd + ((2 * l.length + 2 : ℕ) : ℤ) =
          wEnd + 1 + ((2 * l.length + 1 : ℕ) : ℤ) by omega]
        dsimp only [T0]
        rw [extPatch_mem _ _ _ (by rw [oddPrefixList_length]; omega), oddPrefixList_getElem_mark]
        simp)
    rw [show wEnd + ((2 * l.length + 2 : ℕ) : ℤ) = pM by dsimp only [pM]; omega] at hsc
    exact hsc.mono_band (le_refl _) (by dsimp only [pM, hi]; omega)
  set T1 := Function.update T0 pM (.inl .blank)
  set T2 := Function.update T1 (pM + 1) (.inr c)
  set T3 := Function.update T2 (pM + 2) (.inl .uMark2)
  have hT3Eq : T3 = extPatch T (wEnd + 1) (oddPrefixList (l ++ [c])) := by
    funext i; dsimp only [T3, T2, T1, T0]
    by_cases hA : i = pM + 2
    · subst hA
      rw [Function.update_self,
        show pM + 2 = wEnd + 1 + ((2 * (l ++ [c]).length + 1 : ℕ) : ℤ) by simp [pM]; omega,
        extPatch_mem _ _ _ (by rw [oddPrefixList_length]; omega), oddPrefixList_getElem_mark]
    · rw [Function.update_of_ne hA]
      by_cases hB : i = pM + 1
      · subst hB
        rw [Function.update_self,
          show pM + 1 = wEnd + 1 + ((2 * l.length + 2 : ℕ) : ℤ) by dsimp only [pM]; omega,
          extPatch_mem _ _ _
            (by rw [oddPrefixList_length, List.length_append, List.length_singleton]; omega)]
        have hget := oddPrefixList_getElem_odd (σ := σ) (subM := subM) (l ++ [c]) (j :=
          l.length) (by simp)
        simpa using hget.symm
      · rw [Function.update_of_ne hB]
        by_cases hC : i = pM
        · subst hC
          rw [Function.update_self,
            show pM = wEnd + 1 + ((2 * l.length + 1 : ℕ) : ℤ) by dsimp only [pM]; omega,
            extPatch_mem _ _ _
              (by rw [oddPrefixList_length, List.length_append, List.length_singleton]; omega)]
          have hbl := oddPrefixList_getElem_blank_of_odd_lt (σ := σ) (subM := subM) (l ++ [c])
            (u := 2 * l.length + 1) (by simp) (fun j _ => by omega)
          exact hbl.symm
        · rw [Function.update_of_ne hC]
          by_cases hlt : i < wEnd + 1
          · rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt]
          · by_cases hmid : i < pM
            · set u := (i - (wEnd + 1)).toNat
              have hu1 : u < 2 * l.length + 1 := by dsimp only [pM] at hmid; omega
              rw [show i = wEnd + 1 + (u : ℤ) by omega,
                extPatch_mem _ _ _ (by rw [oddPrefixList_length]; omega),
                extPatch_mem _ _ _ (by rw [oddPrefixList_length]; simp; omega)]
              exact oddPrefixList_append_getElem_of_lt (σ := σ) (subM := subM) l c hu1
            · rw [extPatch_ge _ _ _ (by rw [oddPrefixList_length]; dsimp only [pM] at *; omega),
                extPatch_ge _ _ _ (by rw [oddPrefixList_length]; simp [pM] at *; omega)]
  have h2 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .blank .left regs T0 pM).mono_band
    (lo' := wEnd) (hi' :=
      hi) (by dsimp only [pM]; simp; omega) (by dsimp only [pM, hi]; simp; omega)
  simp only [KTMShift.delta_left] at h2
  have h3 := (KTMProg.runs_writeConst (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) c .left regs T1 (pM + 1)).mono_band
    (lo' := wEnd) (hi' :=
      hi) (by dsimp only [pM]; simp; omega) (by dsimp only [pM, hi]; simp; omega)
  simp only [KTMShift.delta_left, show pM + 1 + 1 = pM + 2 by omega] at h3
  have h4 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .uMark2 .right regs T2 (pM + 2)).mono_band
    (lo' := wEnd) (hi' :=
      hi) (by dsimp only [pM]; simp; omega) (by dsimp only [pM, hi]; simp; omega)
  simp only [KTMShift.delta_right, show pM + 2 + -1 = pM + 1 by omega] at h4
  dsimp only [T3] at hT3Eq
  rw [hT3Eq] at h4
  set TFin := extPatch T (wEnd + 1) (oddPrefixList (l ++ [c]))
  have h5 : (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd)).Runs
      regs TFin (pM + 1) regs TFin wEnd wEnd hi (2 * l.length + 4) := by
    have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd) regs TFin (pM + 1)
      (2 * l.length + 3)
      (fun j hj => by
        set u := 2 * l.length + 2 - j
        have hu : u < (oddPrefixList (σ := σ) (subM := subM) (l ++ [c])).length := by
          rw [oddPrefixList_length]; simp; omega
        rw [show pM + 1 - (j : ℤ) = wEnd + 1 + (u : ℤ) by dsimp only [pM, u]; omega]
        dsimp only [TFin]; rw [extPatch_mem _ _ _ hu]
        have hne := oddPrefixList_ne_workEnd (σ := σ) (subM := subM) (l ++ [c]) hu
        rcases hc : (oddPrefixList (σ := σ) (subM := subM) (l ++ [c]))[u]'hu with g | a
        · simp only [extIsSym_inl_eq_false]; intro he; exact hne (by rw [hc, he])
        · rfl)
      (by
        rw [show pM + 1 - ((2 * l.length + 3 : ℕ) : ℤ) = wEnd by dsimp only [pM]; omega]
        dsimp only [TFin]; rw [extPatch_lt _ _ _ (by omega), hT.hat_wEnd]; simp)
    rw [show pM + 1 - ((2 * l.length + 3 : ℕ) : ℤ) = wEnd by dsimp only [pM]; omega] at hsc
    exact hsc.mono_band (le_refl _) (by dsimp only [pM, hi]; omega)
  exact ⟨_, h1.seq (h2.seq (h3.seq (h4.seq h5)))⟩

/-- Append `1^{slotVal m vals k}, 0` to the odd-offset built-in input right of `wEnd` (starting
and ending at `wEnd`). -/
def appendOddSlot (d k : ℕ) : ExtProg σ subM D :=
  (gotoSlotFromEnd d k).seq <|
  (KTMProg.whileCell rDef (extIsSym .uOne) <|
    (KTMProg.writeSym rDef .uMark .left).seq <|
    (KTMProg.scanRight rDef (extIsSym .uMark2)).seq <|
    (KTMProg.writeSym rDef .blank .left).seq <|
    (KTMProg.writeConst rDef 1 .left).seq <|
    (KTMProg.writeSym rDef .uMark2 .right).seq <|
    (KTMProg.scanLeft rDef (extIsSym .uMark)).seq <|
    KTMProg.move rDef .left).seq <|
  (KTMProg.move rDef .right).seq <|
  (KTMProg.whileCell rDef (extIsSym .uMark) (KTMProg.writeSym rDef .uOne .right)).seq <|
  (KTMProg.scanRight rDef (extIsSym .workEnd)).seq <|
  appendOddConst 0

private theorem runs_appendOddSlot {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (k : ℕ) (hk : k ≤ vals.length) (l : List K) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    let v := slotVal m vals k
    ∃ t : ℕ, (appendOddSlot (σ := σ) (subM := subM) (D := D) vals.length k).Runs
      regs (extPatch T (wEnd + 1) (oddPrefixList l)) wEnd
      regs (extPatch T (wEnd + 1) (oddPrefixList (l ++ List.replicate v (1 : K) ++ [0]))) wEnd
      ((xs.length : ℤ) + 1) (wEnd + 2 * ((l.length + v : ℕ) : ℤ) + 4) t := by
  dsimp only
  set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
  set v := slotVal m vals k
  set pD := slotDelimPos (σ := σ) (subM := subM) xs m vals k
  set lo : ℤ := (xs.length : ℤ) + 1
  set hi : ℤ := wEnd + 2 * ((l.length + v : ℕ) : ℤ) + 4
  obtain ⟨hpD_ne, hSlotU, hSlotEnd, hpEnd_le⟩ := slot_cells_spec hT hk
  have hpD_ge : lo ≤ pD := by
    cases k with
    | zero => dsimp only [pD, lo]; rw [slotDelimPos_zero]
    | succ k => dsimp only [pD, lo]; rw [slotDelimPos_succ]; omega
  -- Step 1: `gotoSlotFromEnd` via `congr_tape`.
  obtain ⟨tGo, hGo⟩ := runs_gotoSlotFromEnd (D := D) hT regs k hk
  have hGo' : (gotoSlotFromEnd (σ := σ) (subM := subM) (D := D) vals.length k).Runs
      regs (extPatch T (wEnd + 1) (oddPrefixList l)) wEnd
      regs (extPatch T (wEnd + 1) (oddPrefixList l)) (pD + 1) lo hi tGo := by
    have hC := hGo.congr_tape (T₂ := extPatch T (wEnd + 1) (oddPrefixList l))
      fun i _ hi2 => extPatch_lt T (wEnd + 1) _ (by omega)
    have hEq : (fun i => if lo ≤ i ∧ i ≤ wEnd then T i
        else extPatch T (wEnd + 1) (oddPrefixList l) i) =
        extPatch T (wEnd + 1) (oddPrefixList l) := by
      funext i; split_ifs with hb
      · exact (extPatch_lt T (wEnd + 1) _ (by omega)).symm
      · rfl
    rw [hEq] at hC
    exact hC.mono_band (le_refl _) (by dsimp only [hi]; omega)
  -- Step 2: loop `v` times appending `(1 : K)` at odd offsets.
  let TSt : ℕ → (ℤ → ExtSym σ subM ⊕ K) := fun done =>
    extPatch (extPatch T (pD + 1) (List.replicate done (.inl .uMark)))
      (wEnd + 1) (oddPrefixList (l ++ List.replicate done (1 : K)))
  have hTSt0 : TSt 0 = extPatch T (wEnd + 1) (oddPrefixList l) := by
    simp [TSt, extPatch_nil]
  have hCopyLoop : ∀ rem done : ℕ, done + rem = v →
      ∃ t : ℕ, (KTMProg.whileCell (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne)
        ((KTMProg.writeSym rDef .uMark .left).seq <|
         (KTMProg.scanRight rDef (extIsSym .uMark2)).seq <|
         (KTMProg.writeSym rDef .blank .left).seq <|
         (KTMProg.writeConst rDef 1 .left).seq <|
         (KTMProg.writeSym rDef .uMark2 .right).seq <|
         (KTMProg.scanLeft rDef (extIsSym .uMark)).seq <|
         KTMProg.move rDef .left)).Runs
        regs (TSt done) (pD + 1 + (done : ℤ)) regs (TSt v) (pD + 1 + (v : ℤ)) lo hi t := by
    intro rem
    induction rem with
    | zero =>
      intro done hdv
      have hd : done = v := by omega
      rw [hd]
      have hNotU : TSt v (pD + 1 + (v : ℤ)) ≠ .inl .uOne := by
        dsimp only [TSt]
        rw [extPatch_lt _ _ _ (by omega),
          extPatch_ge _ _ _ (by simp only [List.length_replicate]; omega)]
        exact hSlotEnd
      exact ⟨1, (KTMProg.runs_whileCell_stop (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne)
        ((KTMProg.writeSym rDef .uMark .left).seq <|
         (KTMProg.scanRight rDef (extIsSym .uMark2)).seq <|
         (KTMProg.writeSym rDef .blank .left).seq <|
         (KTMProg.writeConst rDef 1 .left).seq <|
         (KTMProg.writeSym rDef .uMark2 .right).seq <|
         (KTMProg.scanLeft rDef (extIsSym .uMark)).seq <|
         KTMProg.move rDef .left) regs (TSt v) (pD + 1 + (v : ℤ))
        (by
          rcases hc : TSt v (pD + 1 + (v : ℤ)) with g | a
          · simp only [extIsSym_inl_decide,
            decide_eq_false_iff_not]; intro he; exact hNotU (by rw [hc, he])
          · rfl)).mono_band (lo' := lo) (hi' := hi) (by omega)
        (by dsimp only [hi]; omega)⟩
    | succ rem ih =>
      intro done hdv
      have hdl : done < v := by omega
      have hAtDone : TSt done (pD + 1 + (done : ℤ)) = .inl .uOne := by
        dsimp only [TSt]
        rw [extPatch_lt _ _ _ (by omega),
          extPatch_ge _ _ _ (by simp only [List.length_replicate]; omega)]
        exact hSlotU done hdl
      set lD := l ++ List.replicate done (1 : K)
      have hlD : lD.length = l.length + done := by simp [lD]
      set T1 := Function.update (TSt done) (pD + 1 + (done : ℤ)) (.inl .uMark)
      have h1 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .uMark .left regs (TSt done)
        (pD + 1 + (done : ℤ))).mono_band (lo' := lo) (hi' := hi) (by simp; omega)
        (by dsimp only [hi]; simp; omega)
      simp only [KTMShift.delta_left] at h1
      set pM : ℤ := wEnd + 2 * (lD.length : ℤ) + 2
      set dR : ℕ := (pM - (pD + 1 + (done : ℤ) + 1)).toNat
      have hdR : pD + 1 + (done : ℤ) + 1 + (dR : ℤ) = pM := by dsimp only [dR, pM]; omega
      have h2 : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2)).Runs
          regs T1 (pD + 1 + (done : ℤ) + 1) regs T1 pM lo hi (dR + 1) := by
        have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) regs T1
          (pD + 1 + (done : ℤ) + 1) dR
          (fun j hj => by
            set pos := pD + 1 + (done : ℤ) + 1 + (j : ℤ)
            dsimp only [T1]; rw [Function.update_of_ne (by dsimp only [pos]; omega)]
            dsimp only [TSt]
            by_cases hleW : pos ≤ wEnd
            · rw [extPatch_lt _ _ _ (by omega),
                extPatch_ge _ _ _ (by simp only [List.length_replicate]; dsimp only [pos]; omega)]
              have hnm := hT.ne_uMark2 pos
              rcases hc : T pos with g | a
              · simp only [extIsSym_inl_decide,
                decide_eq_false_iff_not]; intro he; exact hnm (by rw [hc, he])
              · rfl
            · set u := (pos - (wEnd + 1)).toNat
              have hu : u < 2 * lD.length + 1 := by dsimp only [pos, pM, dR] at *; omega
              rw [show pos = wEnd + 1 + (u : ℤ) by omega,
                extPatch_mem _ _ _ (by rw [oddPrefixList_length]; dsimp only [lD] at hu; omega)]
              have hne := oddPrefixList_ne_uMark2_of_lt (σ := σ) (subM := subM) lD hu
              rcases hc : (oddPrefixList (σ := σ) (subM :=
                subM) lD)[u]'(by rw [oddPrefixList_length]; omega) with g | a
              · simp only [extIsSym_inl_decide,
                decide_eq_false_iff_not]; intro he; exact hne (by rw [hc, he])
              · rfl)
          (by
            rw [hdR]; dsimp only [T1]
            rw [Function.update_of_ne (by dsimp only [pM]; omega)]; dsimp only [TSt]
            rw [show pM = wEnd + 1 + ((2 * lD.length + 1 : ℕ) : ℤ) by dsimp only [pM]; omega,
              extPatch_mem _ _ _ (by rw [oddPrefixList_length]; dsimp only [lD]; omega),
              oddPrefixList_getElem_mark]
            simp)
        rw [hdR] at hsc
        exact hsc.mono_band (by omega) (by dsimp only [pM, hi]; omega)
      set T2 := Function.update T1 pM (.inl .blank)
      set T3 := Function.update T2 (pM + 1) (.inr (1 : K))
      set T4 := Function.update T3 (pM + 2) (.inl .uMark2)
      have hlD1 : l ++ List.replicate (done + 1) (1 : K) = lD ++ [1] := by
        simp [lD, List.replicate_succ', List.append_assoc]
      have hT4Eq : T4 = TSt (done + 1) := by
        funext i; dsimp only [T4, T3, T2, T1, TSt]; rw [hlD1]
        by_cases hA : i = pM + 2
        · subst hA
          rw [Function.update_self,
            show pM + 2 = wEnd + 1 + ((2 * (lD ++ [1]).length + 1 : ℕ) : ℤ) by simp [pM]; omega,
            extPatch_mem _ _ _ (by rw [oddPrefixList_length]; omega),
            oddPrefixList_getElem_mark]
        · rw [Function.update_of_ne hA]
          by_cases hB : i = pM + 1
          · subst hB
            rw [Function.update_self,
              show pM + 1 = wEnd + 1 + ((2 * lD.length + 2 : ℕ) : ℤ) by dsimp only [pM]; omega,
              extPatch_mem _ _ _ (by rw [oddPrefixList_length, List.length_append]; simp; omega)]
            have hget := oddPrefixList_getElem_odd (σ := σ) (subM := subM) (lD ++ [1])
              (j := lD.length) (by simp)
            simpa using hget.symm
          · rw [Function.update_of_ne hB]
            by_cases hC : i = pM
            · subst hC
              rw [Function.update_self,
                show pM = wEnd + 1 + ((2 * lD.length + 1 : ℕ) : ℤ) by dsimp only [pM]; omega,
                extPatch_mem _ _ _ (by rw [oddPrefixList_length, List.length_append]; simp; omega)]
              have hbl := oddPrefixList_getElem_blank_of_odd_lt (σ := σ) (subM := subM) (lD ++ [1])
                (u := 2 * lD.length + 1) (by simp) (fun j _ => by omega)
              exact hbl.symm
            · rw [Function.update_of_ne hC]
              by_cases hD : i = pD + 1 + (done : ℤ)
              · subst hD
                rw [Function.update_self, extPatch_lt _ _ _ (by omega)]
                have hmem := extPatch_mem T (pD + 1) (List.replicate (done + 1) (.inl .uMark))
                  (k := done) (by simp)
                simpa using hmem.symm
              · rw [Function.update_of_ne hD]
                by_cases hltW : i < wEnd + 1
                · rw [extPatch_lt _ _ _ hltW, extPatch_lt _ _ _ hltW]
                  by_cases hM : pD + 1 ≤ i ∧ i < pD + 1 + (done : ℤ)
                  · set u := (i - (pD + 1)).toNat
                    rw [show i = pD + 1 + (u : ℤ) by omega,
                      extPatch_mem _ _ _ (by simp; omega), extPatch_mem _ _ _ (by simp; omega)]
                    simp
                  · by_cases hltP : i < pD + 1
                    · rw [extPatch_lt _ _ _ hltP, extPatch_lt _ _ _ hltP]
                    · rw [extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega)]
                · by_cases hmid : i < pM
                  · set u := (i - (wEnd + 1)).toNat
                    have hu1 : u < 2 * lD.length + 1 := by dsimp only [pM] at hmid; omega
                    rw [show i = wEnd + 1 + (u : ℤ) by omega,
                      extPatch_mem _ _ _
                        (by rw [oddPrefixList_length]; dsimp only [lD] at hu1; omega),
                      extPatch_mem _ _ _ (by rw [oddPrefixList_length]; simp; omega)]
                    exact oddPrefixList_append_getElem_of_lt (σ := σ) (subM := subM) lD 1 hu1
                  · rw [extPatch_ge _ (wEnd + 1) _
                        (by rw [oddPrefixList_length]; dsimp only [pM, lD] at *; omega),
                      extPatch_ge _ (wEnd + 1) _
                        (by rw [oddPrefixList_length]; simp [pM] at *; omega),
                      extPatch_ge _ (pD + 1) _ (by simp only [List.length_replicate]; omega),
                      extPatch_ge _ (pD + 1) _ (by simp only [List.length_replicate]; omega)]
      have h3 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .blank .left regs T1 pM).mono_band
        (lo' := lo) (hi' :=
          hi) (by dsimp only [pM]; simp; omega) (by dsimp only [pM, hi]; simp; omega)
      simp only [KTMShift.delta_left] at h3
      have h4 := (KTMProg.runs_writeConst (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (1 : K) .left regs T2 (pM + 1)).mono_band
        (lo' := lo) (hi' :=
          hi) (by dsimp only [pM]; simp; omega) (by dsimp only [pM, hi]; simp; omega)
      simp only [KTMShift.delta_left, show pM + 1 + 1 = pM + 2 by omega] at h4
      have h5 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .uMark2 .right regs T3 (pM + 2)).mono_band
        (lo' := lo) (hi' :=
          hi) (by dsimp only [pM]; simp; omega) (by dsimp only [pM, hi]; simp; omega)
      simp only [KTMShift.delta_right, show pM + 2 + -1 = pM + 1 by omega] at h5
      dsimp only [T4] at hT4Eq
      rw [hT4Eq] at h5
      set dL : ℕ := (pM + 1 - (pD + 1 + (done : ℤ))).toNat
      have hdL : pM + 1 - (dL : ℤ) = pD + 1 + (done : ℤ) := by dsimp only [dL, pM]; omega
      have h6 : (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark)).Runs
          regs (TSt (done + 1)) (pM + 1) regs (TSt (done + 1)) (pD + 1 + (done : ℤ))
          lo hi (dL + 1) := by
        have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark) regs (TSt (done + 1))
          (pM + 1) dL
          (fun j hj => by
            set pos := pM + 1 - (j : ℤ)
            dsimp only [TSt]
            by_cases hleW : pos ≤ wEnd
            · rw [extPatch_lt _ _ _ (by omega),
                extPatch_ge _ _ _ (by simp; dsimp only [pos, dL, pM] at *; omega)]
              have hnm := hT.ne_uMark pos
              rcases hc : T pos with g | a
              · simp only [extIsSym_inl_decide,
                decide_eq_false_iff_not]; intro he; exact hnm (by rw [hc, he])
              · rfl
            · set u := (pos - (wEnd + 1)).toNat
              have hu : u < (oddPrefixList (σ := σ) (subM := subM)
                  (l ++ List.replicate (done + 1) (1 : K))).length := by
                rw [oddPrefixList_length]; simp only [List.length_append, List.length_replicate]
                dsimp only [pos, pM] at *; omega
              rw [show pos = wEnd + 1 + (u : ℤ) by omega, extPatch_mem _ _ _ hu]
              have hne := oddPrefixList_ne_uMark (σ := σ) (subM := subM) _ hu
              rcases hc : (oddPrefixList (σ := σ) (subM := subM)
                  (l ++ List.replicate (done + 1) (1 : K)))[u]'hu with g | a
              · simp only [extIsSym_inl_decide,
                decide_eq_false_iff_not]; intro he; exact hne (by rw [hc, he])
              · rfl)
          (by
            rw [hdL]; dsimp only [TSt]
            rw [extPatch_lt _ _ _ (by omega), extPatch_mem _ _ _ (by simp)]
            simp)
        rw [hdL] at hsc
        exact hsc.mono_band (by omega) (by dsimp only [pM, hi]; omega)
      have h7 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .left regs (TSt (done + 1))
        (pD + 1 + (done : ℤ))).mono_band (lo' := lo) (hi' := hi) (by simp; omega)
        (by dsimp only [hi]; simp; omega)
      simp only [KTMShift.delta_left,
        show pD + 1 + (done : ℤ) + 1 = pD + 1 + ((done + 1 : ℕ) : ℤ) by omega] at h7
      obtain ⟨tRest, hRest⟩ := ih (done + 1) (by omega)
      have hBody := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq h7)))))
      exact ⟨_, (KTMProg.runs_whileCell_step (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) _
        (by rw [hAtDone]; simp) hBody hRest).mono_band (lo' := lo) (hi' := hi)
        (by simp; omega) (by dsimp only [hi]; simp; omega)⟩
  obtain ⟨tCopy, hCopy⟩ := hCopyLoop v 0 (zero_add v)
  rw [hTSt0, Nat.cast_zero, add_zero] at hCopy
  -- Step 3: step left `-1`, restore `v` `.uMark` cells back to `.uOne`.
  have hStepL := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .right regs (TSt v) (pD + 1 + (v : ℤ))).mono_band
    (lo' := lo) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
  simp only [KTMShift.delta_right, show pD + 1 + (v : ℤ) + -1 = pD + (v : ℤ) by omega] at hStepL
  let TRest : ℕ → (ℤ → ExtSym σ subM ⊕ K) := fun rem =>
    extPatch (extPatch T (pD + 1) (List.replicate rem (.inl .uMark)))
      (wEnd + 1) (oddPrefixList (l ++ List.replicate v (1 : K)))
  have hRestoreLoop : ∀ rem : ℕ, rem ≤ v →
      ∃ t : ℕ, (KTMProg.whileCell (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark)
        (KTMProg.writeSym rDef .uOne .right)).Runs
        regs (TRest rem) (pD + (rem : ℤ)) regs (TRest 0) pD lo hi t := by
    intro rem
    induction rem with
    | zero =>
      intro _
      simp only [Nat.cast_zero, add_zero]
      have hNotM : TRest 0 pD ≠ .inl .uMark := by
        dsimp only [TRest]
        rw [extPatch_lt _ _ _ (by omega), extPatch_lt _ _ _ (by omega)]
        exact hpD_ne
      exact ⟨1, (KTMProg.runs_whileCell_stop (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark)
        (KTMProg.writeSym rDef .uOne .right) regs (TRest 0) pD
        (by
          rcases hc : TRest 0 pD with g | a
          · simp only [extIsSym_inl_decide,
            decide_eq_false_iff_not]; intro he; exact hNotM (by rw [hc, he])
          · rfl)).mono_band (lo' := lo) (hi' := hi) (by omega)
        (by dsimp only [hi]; omega)⟩
    | succ rem ih =>
      intro hrv
      have hAtM : TRest (rem + 1) (pD + ((rem + 1 : ℕ) : ℤ)) = .inl .uMark := by
        dsimp only [TRest]
        rw [extPatch_lt _ _ _ (by omega),
          show pD + ((rem + 1 : ℕ) : ℤ) = pD + 1 + (rem : ℤ) by omega,
          extPatch_mem _ _ _ (by simp)]
        simp
      have hUpd : Function.update (TRest (rem + 1)) (pD + ((rem + 1 : ℕ) : ℤ)) (.inl .uOne) =
          TRest rem := by
        funext i; dsimp only [TRest]
        by_cases h1 : i = pD + ((rem + 1 : ℕ) : ℤ)
        · subst h1
          rw [Function.update_self, extPatch_lt _ _ _ (by omega),
            extPatch_ge _ _ _ (by simp; omega),
            show pD + ((rem + 1 : ℕ) : ℤ) = pD + 1 + (rem : ℤ) by omega,
            hSlotU rem (by omega)]
        · rw [Function.update_of_ne h1]
          by_cases hltW : i < wEnd + 1
          · rw [extPatch_lt _ _ _ hltW, extPatch_lt _ _ _ hltW]
            by_cases hM : pD + 1 ≤ i ∧ i < pD + 1 + (rem : ℤ)
            · set u := (i - (pD + 1)).toNat
              rw [show i = pD + 1 + (u : ℤ) by omega,
                extPatch_mem _ _ _ (by simp; omega), extPatch_mem _ _ _ (by simp; omega)]
              simp
            · by_cases hltP : i < pD + 1
              · rw [extPatch_lt _ _ _ hltP, extPatch_lt _ _ _ hltP]
              · rw [extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega)]
          · by_cases hS : i < wEnd + 1 + ((oddPrefixList (σ := σ) (subM := subM)
                (l ++ List.replicate v (1 : K))).length : ℤ)
            · set u := (i - (wEnd + 1)).toNat
              rw [show i = wEnd + 1 + (u : ℤ) by omega,
                extPatch_mem _ _ _ (by omega), extPatch_mem _ _ _ (by omega)]
            · rw [extPatch_ge _ (wEnd + 1) _ (by omega), extPatch_ge _ (wEnd + 1) _ (by omega),
                extPatch_ge _ (pD + 1) _ (by simp only [List.length_replicate]; omega),
                extPatch_ge _ (pD + 1) _ (by simp only [List.length_replicate]; omega)]
      have hW := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .uOne .right regs (TRest (rem + 1))
        (pD + ((rem + 1 : ℕ) : ℤ))).mono_band (lo' := lo) (hi' := hi) (by simp; omega)
        (by dsimp only [hi]; simp; omega)
      simp only [KTMShift.delta_right, hUpd,
        show pD + ((rem + 1 : ℕ) : ℤ) + -1 = pD + (rem : ℤ) by omega] at hW
      obtain ⟨tR, hR⟩ := ih (by omega)
      exact ⟨_, (KTMProg.runs_whileCell_step (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark) _
        (by rw [hAtM]; simp) hW hR).mono_band (lo' := lo) (hi' := hi)
        (by simp; omega) (by dsimp only [hi]; simp; omega)⟩
  obtain ⟨tRest, hRest⟩ := hRestoreLoop v (le_refl _)
  have hTRest0 : TRest 0 =
    extPatch T (wEnd + 1) (oddPrefixList (l ++ List.replicate v (1 : K))) := by
    simp [TRest, extPatch_nil]
  rw [hTRest0] at hRest
  -- Step 4: scan right back to `wEnd`.
  set TMid := extPatch T (wEnd + 1) (oddPrefixList (l ++ List.replicate v (1 : K)))
  have hScanW : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd)).Runs
      regs TMid pD regs TMid wEnd lo hi ((wEnd - pD).toNat + 1) := by
    have hsc := (scanR_wEnd_runs (D := D) hT regs (h := pD) (by omega)).congr_tape (T₂ := TMid)
      (fun i _ hi2 => extPatch_lt T (wEnd + 1) _ (by omega))
    have hEq : (fun i => if pD ≤ i ∧ i ≤ wEnd then T i else TMid i) = TMid := by
      funext i; split_ifs with hb
      · exact (extPatch_lt T (wEnd + 1) _ (by omega)).symm
      · rfl
    rw [hEq] at hsc
    exact hsc.mono_band (by omega) (by dsimp only [hi]; omega)
  -- Step 5: append `(0 : K)` via `appendOddConst 0`.
  obtain ⟨tZ, hZ⟩ := runs_appendOddConst (D := D) hT regs (l ++ List.replicate v (1 : K)) 0
  have hZ' := hZ.mono_band (lo' := lo) (hi' := hi) (by omega) (by simp [hi]; omega)
  exact ⟨_, hGo'.seq (hCopy.seq (hStepL.seq (hRest.seq (hScanW.seq hZ'))))⟩

/-- Append all slot arguments in `argSlots : List ℕ` into the odd-offset built-in input. -/
def appendOddSlots (d : ℕ) : List ℕ → ExtProg σ subM D
  | [] => KTMProg.nop
  | k :: ks => (appendOddSlot d k).seq (appendOddSlots d ks)

/-- Invoke built-in subroutine `subM p` on `encodeArbInput K m (slotVal m vals ∘ argSlots)` and
store its output in `rDst`, preserving `ExtTape` and all other `ExtReg.inl` registers. -/
def callBuiltIn (p : Fin σ.numRels × Bool) (d : ℕ) (argSlots : List ℕ)
    (rDst : ExtReg σ subM D) : ExtProg σ subM D :=
  (KTMProg.move rDef .left).seq <|
  (KTMProg.move rDef .left).seq <|
  (KTMProg.writeSym rDef .uMark2 .right).seq <|
  (KTMProg.move rDef .right).seq <|
  (appendOddSlot d 0).seq <|
  (appendOddSlots d argSlots).seq <|
  (KTMProg.scanRight rDef (extIsSym .uMark2)).seq <|
  (KTMProg.writeSym rDef .blank .left).seq <|
  (KTMProg.move rDef .left).seq <|
  (KTMProg.writeSym rDef (.subSym p .rightEnd) .right).seq <|
  (KTMProg.scanLeft rDef (extIsSym .workEnd)).seq <|
  (KTMProg.writeSym rDef (.subSym p .origin) .stay).seq <|
  (KTMProg.embedAlphaReg (blank₂ := ExtSym.blank) (extSubMapΓ p) (extSubUnmapΓ p)
    (fun r => .inr ⟨p, r⟩) (foldedKTMProg (subM p))).seq <|
  (KTMProg.writeSym rDef .workEnd .stay).seq <|
  extCopyReg (.inr ⟨p, none⟩) rDst

theorem runs_callBuiltIn {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (p : Fin σ.numRels × Bool)
    (argSlots : Fin (σ.arity p.1) → ℕ)
    (hSlotsLe : ∀ i, argSlots i ≤ vals.length)
    (hSlotsLtM : ∀ i, slotVal m vals (argSlots i) < m)
    (rDst : ExtReg σ subM D) (y : K) (tSub : ℕ)
    (hHalt : (subM p).HaltsWith
      (encodeArbInput K m (fun i => ⟨slotVal m vals (argSlots i), hSlotsLtM i⟩)) [y] tSub) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    let a : Fin (σ.arity p.1) → Fin m := fun i => ⟨slotVal m vals (argSlots i), hSlotsLtM i⟩
    let sp := (subM p).spaceUsed (encodeArbInput K m a) tSub
    let hi := wEnd + (max (2 * sp + 4) (2 * ((σ.arity p.1 + 1) * (m + 1)) + 5) : ℤ)
    ∃ (regsFin : ExtReg σ subM D → K) (t : ℕ),
      regsFin rDst = y ∧
      (∀ j : Fin (D + 2), .inl j ≠ rDst → regsFin (.inl j) = regs (.inl j)) ∧
      (callBuiltIn p vals.length (List.ofFn argSlots) rDst).Runs
        regs T wEnd regsFin T wEnd (-1) hi t := by
  dsimp only
  set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
  set a : Fin (σ.arity p.1) → Fin m := fun i => ⟨slotVal m vals (argSlots i), hSlotsLtM i⟩
  set inL : List K := encodeArbInput K m a
  set sp := (subM p).spaceUsed inL tSub
  set hi : ℤ := wEnd + (max (2 * sp + 4) (2 * ((σ.arity p.1 + 1) * (m + 1)) + 5) : ℤ)
  have hhi_in : wEnd + 2 * (((σ.arity p.1 + 1) * (m + 1) : ℕ) : ℤ) + 5 ≤ hi := by
    dsimp only [hi]
    have hle := le_max_right (2 * (sp : ℤ) + 4) (2 * (((σ.arity p.1 : ℤ) + 1) * ((m : ℤ) + 1)) + 5)
    push_cast; linarith
  have hinLen : inL.length ≤ (σ.arity p.1 + 1) * (m + 1) := encodeArbInput_length_le K m a
  have hwGt := hT.wEnd_gt_inEnd
  -- Step 1: place initial `.uMark2` at `wEnd + 2`, producing `oddPrefixList []`.
  have hInitEq : Function.update T (wEnd + 2) (.inl .uMark2) =
      extPatch T (wEnd + 1) (oddPrefixList []) := by
    funext i
    by_cases h1 : i = wEnd + 2
    · subst h1
      rw [Function.update_self, show wEnd + 2 = wEnd + 1 + ((1 : ℕ) : ℤ) by omega,
        extPatch_mem _ _ _ (by simp [oddPrefixList])]
      simp [oddPrefixList]
    · rw [Function.update_of_ne h1]
      by_cases h2 : i = wEnd + 1
      · subst h2
        have h0 := extPatch_mem T (wEnd + 1)
          (oddPrefixList (σ := σ) (subM := subM) []) (k := 0) (by simp [oddPrefixList])
        simp only [Nat.cast_zero, add_zero] at h0
        rw [h0, hT.hgt_wEnd _ (by omega)]; simp [oddPrefixList]
      · by_cases hlt : i < wEnd + 1
        · rw [extPatch_lt _ _ _ hlt]
        · rw [extPatch_ge _ _ _ (by simp [oddPrefixList]; omega)]
  have hm1 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .left regs T wEnd).mono_band
    (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
  simp only [KTMShift.delta_left] at hm1
  have hm2 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .left regs T (wEnd + 1)).mono_band
    (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
  simp only [KTMShift.delta_left, show wEnd + 1 + 1 = wEnd + 2 by omega] at hm2
  have hwInit := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .uMark2 .right regs T (wEnd + 2)).mono_band
    (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
  simp only [KTMShift.delta_right, hInitEq, show wEnd + 2 + -1 = wEnd + 1 by omega] at hwInit
  have hm3 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .right regs
    (extPatch T (wEnd + 1) (oddPrefixList [])) (wEnd + 1)).mono_band
    (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
  simp only [KTMShift.delta_right, show wEnd + 1 + -1 = wEnd by omega] at hm3
  -- Step 2: append slot `0` (`m`) giving `List.replicate m 1 ++ [0]`.
  obtain ⟨tS0, hS0⟩ := runs_appendOddSlot (D := D) hT regs 0 (Nat.zero_le _) []
  simp only [slotVal_zero, List.nil_append] at hS0
  have hS0' := hS0.mono_band (lo' := -1) (hi' := hi) (by omega)
    (by
      have : m + 1 ≤ (σ.arity p.1 + 1) * (m + 1) := Nat.le_mul_of_pos_left _ (by omega)
      simp only [List.length_nil, zero_add]; omega)
  -- Step 3: append all argument slots `List.ofFn argSlots`.
  have hAppList : ∀ (ks : List ℕ) (l0 : List K),
      (∀ k ∈ ks, k ≤ vals.length) →
      l0.length + (ks.flatMap fun k => List.replicate (slotVal m vals k) (1 : K) ++ [0]).length ≤
        (σ.arity p.1 + 1) * (m + 1) →
      ∃ t : ℕ, (appendOddSlots (σ := σ) (subM := subM) (D := D) vals.length ks).Runs
        regs (extPatch T (wEnd + 1) (oddPrefixList l0)) wEnd
        regs (extPatch T (wEnd + 1) (oddPrefixList (l0 ++
          ks.flatMap fun k => List.replicate (slotVal m vals k) (1 : K) ++ [0]))) wEnd
        (-1) hi t := by
    intro ks
    induction ks with
    | nil =>
      intro l0 _ _
      simp only [appendOddSlots, List.flatMap_nil, List.append_nil]
      exact ⟨0, (KTMProg.runs_nop regs _ wEnd).mono_band (by omega) (by dsimp only [hi]; omega)⟩
    | cons k tl ih =>
      intro l0 hks hlenB
      have hkLe : k ≤ vals.length := hks k List.mem_cons_self
      obtain ⟨tK, hK⟩ := runs_appendOddSlot (D := D) hT regs k hkLe l0
      have hlenStep : l0.length + slotVal m vals k + 1 ≤ (σ.arity p.1 + 1) * (m + 1) := by
        simp only [List.flatMap_cons, List.length_append, List.length_replicate, List.length_cons,
          List.length_nil] at hlenB
        omega
      have hK' := hK.mono_band (lo' := -1) (hi' := hi) (by omega) (by omega)
      have hlenNext : (l0 ++ List.replicate (slotVal m vals k) (1 : K) ++ [0]).length +
          (tl.flatMap fun j => List.replicate (slotVal m vals j) (1 : K) ++ [0]).length ≤
          (σ.arity p.1 + 1) * (m + 1) := by
        simp only [List.flatMap_cons, List.length_append, List.length_replicate, List.length_cons,
          List.length_nil] at hlenB ⊢
        omega
      obtain ⟨tTl, hTl⟩ := ih (l0 ++ List.replicate (slotVal m vals k) (1 : K) ++ [0])
        (fun j hj => hks j (List.mem_cons_of_mem k hj)) hlenNext
      have hComb := hK'.seq hTl
      simpa only [appendOddSlots, List.flatMap_cons, List.append_assoc] using (⟨_, hComb⟩ : ∃ t, _)
  have hInEq : (List.replicate m (1 : K) ++ [0]) ++
      ((List.ofFn argSlots).flatMap fun k => List.replicate (slotVal m vals k) (1 : K) ++ [0]) =
      inL := by
    simp only [inL, encodeArbInput_eq, List.ofFn_eq_map, List.flatMap_map, a,
      List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨tArgs, hArgs⟩ := hAppList (List.ofFn argSlots) (List.replicate m (1 : K) ++ [0])
    (fun k hk => by
      rw [List.mem_ofFn] at hk; rcases hk with ⟨i, rfl⟩; exact hSlotsLe i)
    (by
      have hl : (List.replicate m (1 : K) ++ [0]).length +
          ((List.ofFn argSlots).flatMap fun k =>
            List.replicate (slotVal m vals k) (1 : K) ++ [0]).length = inL.length := by
        rw [← List.length_append, hInEq]
      omega)
  rw [hInEq] at hArgs
  -- Step 4: replace trailing `.uMark2` at `wEnd + 2 * inL.length + 2` with `.blank`, write
  -- `.subSym p .rightEnd` at `wEnd + 2 * inL.length + 4`, return to `wEnd`, write `.subSym p
  -- .origin`.
  set TPre := extPatch T (wEnd + 1) (oddPrefixList inL)
  set pM : ℤ := wEnd + 2 * (inL.length : ℤ) + 2
  have hScM : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2)).Runs
      regs TPre wEnd regs TPre pM (-1) hi (2 * inL.length + 3) := by
    have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) regs TPre wEnd
      (2 * inL.length + 2)
      (fun j hj => by
        cases j with
        | zero =>
          rw [Nat.cast_zero, add_zero]; dsimp only [TPre]
          rw [extPatch_lt _ _ _ (by omega), hT.hat_wEnd]; simp
        | succ j' =>
          rw [show wEnd + ((j' + 1 : ℕ) : ℤ) = wEnd + 1 + (j' : ℤ) by omega]
          dsimp only [TPre]
          rw [extPatch_mem _ _ _ (by rw [oddPrefixList_length]; omega)]
          have hne := oddPrefixList_ne_uMark2_of_lt (σ := σ) (subM := subM) inL (u := j') (by omega)
          rcases hc : (oddPrefixList (σ := σ) (subM :=
            subM) inL)[j']'(by rw [oddPrefixList_length]; omega) with g | v
          · simp only [extIsSym_inl_decide,
            decide_eq_false_iff_not]; intro he; exact hne (by rw [hc, he])
          · rfl)
      (by
        rw [show wEnd + ((2 * inL.length + 2 : ℕ) : ℤ) =
          wEnd + 1 + ((2 * inL.length + 1 : ℕ) : ℤ) by omega]
        dsimp only [TPre]
        rw [extPatch_mem _ _ _ (by rw [oddPrefixList_length]; omega), oddPrefixList_getElem_mark]
        simp)
    rw [show wEnd + ((2 * inL.length + 2 : ℕ) : ℤ) = pM by dsimp only [pM]; omega] at hsc
    exact hsc.mono_band (by omega) (by dsimp only [pM]; omega)
  set TPre1 := Function.update TPre pM (.inl .blank)
  set TPre2 := Function.update TPre1 (pM + 2) (.inl (.subSym p .rightEnd))
  set TReady := Function.update TPre2 wEnd (.inl (.subSym p .origin))
  have hWBl := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .blank .left regs TPre pM).mono_band
    (lo' := -1) (hi' := hi) (by dsimp only [pM]; simp; omega) (by dsimp only [pM]; simp; omega)
  simp only [KTMShift.delta_left] at hWBl
  have hMvR := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .left regs TPre1 (pM + 1)).mono_band
    (lo' := -1) (hi' := hi) (by dsimp only [pM]; simp; omega) (by dsimp only [pM]; simp; omega)
  simp only [KTMShift.delta_left, show pM + 1 + 1 = pM + 2 by omega] at hMvR
  have hWRend := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) (.subSym p .rightEnd) .right regs TPre1
    (pM + 2)).mono_band (lo' := -1) (hi' := hi) (by dsimp only [pM]; simp; omega)
    (by dsimp only [pM]; simp; omega)
  simp only [KTMShift.delta_right, show pM + 2 + -1 = pM + 1 by omega] at hWRend
  have hScBack : (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd)).Runs
      regs TPre2 (pM + 1) regs TPre2 wEnd (-1) hi (2 * inL.length + 4) := by
    have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd) regs TPre2 (pM + 1)
      (2 * inL.length + 3)
      (fun j hj => by
        set pos := pM + 1 - (j : ℤ)
        dsimp only [TPre2, TPre1, TPre]
        rw [Function.update_of_ne (by dsimp only [pos, pM]; omega)]
        by_cases h0 : j = 0
        · subst h0
          rw [Function.update_of_ne (by dsimp only [pos, pM]; omega),
            extPatch_ge _ _ _ (by rw [oddPrefixList_length]; dsimp only [pos, pM]; omega),
            hT.hgt_wEnd _ (by dsimp only [pos, pM]; omega)]
          simp
        · by_cases h1 : j = 1
          · subst h1
            rw [show pos = pM by dsimp only [pos, pM]; omega, Function.update_self]; simp
          · rw [Function.update_of_ne (by dsimp only [pos, pM]; omega)]
            set u := (pos - (wEnd + 1)).toNat
            have hu : u < (oddPrefixList (σ := σ) (subM := subM) inL).length := by
              rw [oddPrefixList_length]; dsimp only [u, pos, pM]; omega
            rw [show pos = wEnd + 1 + (u : ℤ) by dsimp only [pos, pM]; omega, extPatch_mem _ _ _ hu]
            have hne := oddPrefixList_ne_workEnd (σ := σ) (subM := subM) inL hu
            rcases hc : (oddPrefixList (σ := σ) (subM := subM) inL)[u]'hu with g | v
            · simp only [extIsSym_inl_decide,
              decide_eq_false_iff_not]; intro he; exact hne (by rw [hc, he])
            · rfl)
      (by
        rw [show pM + 1 - ((2 * inL.length + 3 : ℕ) : ℤ) = wEnd by dsimp only [pM]; omega]
        dsimp only [TPre2, TPre1, TPre]
        rw [Function.update_of_ne (by dsimp only [pM]; omega),
          Function.update_of_ne (by dsimp only [pM]; omega),
          extPatch_lt _ _ _ (by omega), hT.hat_wEnd]
        simp)
    rw [show pM + 1 - ((2 * inL.length + 3 : ℕ) : ℤ) = wEnd by dsimp only [pM]; omega] at hsc
    exact hsc.mono_band (by omega) (by dsimp only [pM]; omega)
  have hWOrig := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) (.subSym p .origin) .stay regs TPre2 wEnd).mono_band
    (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
  simp only [KTMShift.delta_stay, add_zero] at hWOrig
  -- Step 5: run embedded `foldedKTMProg (subM p)` on `[wEnd, wEnd + 2 * sp + 4]`.
  let TFold : ℤ → FoldSym (subM p).Γ ⊕ K := fun i =>
    if i = wEnd then .inl .origin
    else if i = wEnd + ((2 * inL.length + 4 : ℕ) : ℤ) then .inl .rightEnd
    else if h : ∃ j : ℕ, j < inL.length ∧ i = wEnd + ((2 * j + 3 : ℕ) : ℤ) then
      .inr (inL[h.choose]'h.choose_spec.1)
    else .inl .blank
  have hTF_orig : TFold wEnd = .inl .origin := by simp [TFold]
  have hTF_rend : TFold (wEnd + ((2 * inL.length + 4 : ℕ) : ℤ)) = .inl .rightEnd := by
    dsimp only [TFold]
    have h1 : wEnd + ((2 * inL.length + 4 : ℕ) : ℤ) ≠ wEnd := by omega
    simp only [h1, ↓reduceIte]
  have hTF_xs : ∀ j : ℕ, (hj : j < inL.length) →
      TFold (wEnd + ((2 * j + 3 : ℕ) : ℤ)) = .inr (inL[j]'hj) := fun j hj => by
    dsimp only [TFold]
    split_ifs with h1 h2 h3
    · omega
    · omega
    · have hjEq : h3.choose = j := by have := h3.choose_spec.2; omega
      have hfin : (⟨h3.choose, h3.choose_spec.1⟩ : Fin inL.length) = ⟨j, hj⟩ := Fin.ext hjEq
      exact congrArg (fun k : Fin inL.length => Sum.inr (inL[k.1]'k.2)) hfin
    · exact False.elim (h3 ⟨j, hj, rfl⟩)
  have hTF_bl : ∀ k : ℕ, 1 ≤ k → k ≠ 2 * inL.length + 4 → (∀ j < inL.length, k ≠ 2 * j + 3) →
      TFold (wEnd + (k : ℤ)) = .inl .blank := fun k hk1 hk2 hk3 => by
    dsimp only [TFold]
    have h1 : wEnd + (k : ℤ) ≠ wEnd := by omega
    have h2 : wEnd + (k : ℤ) ≠ wEnd + ((2 * inL.length + 4 : ℕ) : ℤ) := by omega
    have h3 : ¬ ∃ j : ℕ, j < inL.length ∧ wEnd + (k : ℤ) = wEnd + ((2 * j + 3 : ℕ) : ℤ) := by
      rintro ⟨j, hj, hEq⟩; exact hk3 j hj (by omega)
    simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
  have hTReady_match : ∀ i : ℤ, wEnd ≤ i → i ≤ wEnd + ((2 * sp + 4 : ℕ) : ℤ) →
      TReady i = (TFold i).map (extSubMapΓ p) id := by
    intro i hi1 _
    by_cases h0 : i = wEnd
    · subst h0; rw [hTF_orig]; simp [TReady, extSubMapΓ]
    · set k := (i - wEnd).toNat
      have hk1 : 1 ≤ k := by omega
      have hik : i = wEnd + (k : ℤ) := by omega
      rw [hik]
      by_cases hrend : k = 2 * inL.length + 4
      · rw [hrend, hTF_rend]
        dsimp only [TReady, TPre2]
        rw [Function.update_of_ne (by omega),
          show wEnd + ((2 * inL.length + 4 : ℕ) : ℤ) = pM + 2 by dsimp only [pM]; omega,
          Function.update_self]
        rfl
      · by_cases hodd : ∃ j : ℕ, j < inL.length ∧ k = 2 * j + 3
        · rcases hodd with ⟨j, hj, hkj⟩
          rw [hkj, hTF_xs j hj]
          dsimp only [TReady, TPre2, TPre1, TPre]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by dsimp only [pM]; omega),
            Function.update_of_ne (by dsimp only [pM]; omega),
            show wEnd + ((2 * j + 3 : ℕ) : ℤ) = wEnd + 1 + ((2 * j + 2 : ℕ) : ℤ) by omega,
            extPatch_mem _ _ _ (by rw [oddPrefixList_length]; omega),
            oddPrefixList_getElem_odd inL hj]
          rfl
        · have hnot : ∀ j < inL.length, k ≠ 2 * j + 3 := fun j hj hEq => hodd ⟨j, hj, hEq⟩
          rw [hTF_bl k hk1 hrend hnot]
          dsimp only [TReady, TPre2, TPre1, TPre]
          rw [Function.update_of_ne (by omega),
            Function.update_of_ne (by dsimp only [pM]; omega)]
          by_cases hpM : wEnd + (k : ℤ) = pM
          · rw [hpM, Function.update_self]; rfl
          · rw [Function.update_of_ne hpM]
            by_cases hltM : k < 2 * inL.length + 2
            · set u := k - 1
              rw [show wEnd + (k : ℤ) = wEnd + 1 + (u : ℤ) by omega,
                extPatch_mem _ _ _ (by rw [oddPrefixList_length]; omega),
                oddPrefixList_getElem_blank_of_odd_lt inL (by omega) (fun j hj => by
                  have := hnot j hj; omega)]
              rfl
            · rw [extPatch_ge _ _ _ (by rw [oddPrefixList_length]; dsimp only [pM] at hpM; omega),
                hT.hgt_wEnd _ (by omega)]
              rfl
  obtain ⟨rSubF, TFoldF, tFold, hFoldRun, hFoldOut, hFoldL, hFoldA⟩ :=
    runs_foldedKTMProg (subM p) inL y tSub hHalt wEnd (fun r => regs (.inr ⟨p, r⟩)) TFold
      hTF_orig hTF_xs hTF_rend hTF_bl
  obtain ⟨regsMid, TMid, hEmbRun, hEmbSub, hEmbOther, hEmbIn, hEmbOut⟩ :=
    KTMProg.runs_embedAlphaReg (blank₂ := ExtSym.blank) (extSubMapΓ p) (extSubUnmapΓ p)
      (fun r => (Sum.inr ⟨p, r⟩ : ExtReg σ subM D)) (extSubUnmapΓ_extSubMapΓ p)
      (fun r₁ r₂ h => by cases h; rfl)
      (foldedKTMProg (subM p)) hFoldRun regs TReady (fun _ => rfl) hTReady_match
  have hEmbRun' := hEmbRun.mono_band (lo' := -1) (hi' := hi) (by omega)
    (by dsimp only [hi, sp]; omega)
  -- Step 6: overwrite `.subSym p .origin` at `wEnd` back to `.workEnd`, restoring `T`!
  have hRestT : Function.update TMid wEnd (.inl .workEnd) = T := by
    funext i
    by_cases h0 : i = wEnd
    · subst h0; rw [Function.update_self, hT.hat_wEnd]
    · rw [Function.update_of_ne h0]
      by_cases hlt : i < wEnd
      · rw [hEmbOut i (Or.inl hlt)]
        dsimp only [TReady, TPre2, TPre1, TPre]
        rw [Function.update_of_ne h0, Function.update_of_ne (by dsimp only [pM]; omega),
          Function.update_of_ne (by dsimp only [pM]; omega), extPatch_lt _ _ _ (by omega)]
      · by_cases hle : i ≤ wEnd + ((2 * sp + 4 : ℕ) : ℤ)
        · rw [hEmbIn i (by omega) hle, hFoldA i (by omega), hT.hgt_wEnd i (by omega)]; rfl
        · rw [hEmbOut i (Or.inr (by omega))]
          have hxsLeSp : inL.length ≤ sp := by
            obtain ⟨loM, hiM, _, _, hInSub, _, _, hSpEq⟩ := (subM p).exists_Icc_usedCells inL tSub
            by_cases h0L : inL.length = 0
            · omega
            · have hmem : (inL.length : ℤ) ∈ Finset.Icc loM hiM :=
                hInSub (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
              simp only [Finset.mem_Icc] at hmem; dsimp only [sp]; omega
          dsimp only [TReady, TPre2, TPre1, TPre]
          rw [Function.update_of_ne h0, Function.update_of_ne (by dsimp only [pM]; omega),
            Function.update_of_ne (by dsimp only [pM]; omega),
            extPatch_ge _ _ _ (by rw [oddPrefixList_length]; omega)]
  have hWRest := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .workEnd .stay regsMid TMid wEnd).mono_band
    (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
  simp only [KTMShift.delta_stay, add_zero, hRestT] at hWRest
  -- Step 7: copy `.inr ⟨p, none⟩` (= `y`) to `rDst`.
  obtain ⟨tCp, hCp⟩ := runs_extCopyReg (D := D) hT regsMid (.inr ⟨p, none⟩) rDst
  have hCp' := hCp.mono_band (lo' := -1) (hi' := hi) (le_refl _) (by dsimp only [hi]; omega)
  refine ⟨Function.update regsMid rDst (regsMid (.inr ⟨p, none⟩)), _, ?_, ?_,
    hm1.seq <| hm2.seq <| hwInit.seq <| hm3.seq <| hS0'.seq <| hArgs.seq <| hScM.seq <|
      hWBl.seq <| hMvR.seq <| hWRend.seq <| hScBack.seq <| hWOrig.seq <| hEmbRun'.seq <|
        hWRest.seq hCp'⟩
  · rw [Function.update_self, hEmbSub none, hFoldOut]
  · intro j hj
    rw [Function.update_of_ne hj]
    exact hEmbOther (.inl j) (fun _ h => by cases h)

end BuiltInCaller

end Papers.arxiv_2502_12939
