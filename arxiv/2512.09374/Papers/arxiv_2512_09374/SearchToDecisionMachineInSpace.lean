module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.SearchToDecisionMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith

/-!
# Linear-Space Computability of `pspaceSearchMachine`

Proves `pspaceSrchSt_toQParams_inSpace` and `pspaceSearchMachine_parts_inSpace`: all eight
components of the general `PSPACE` catalytic search-to-decision machine `pspaceSearchMachine`
are computable in linear space.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity

/-! ### 3. Linear-Space Computability of `pspaceSearchMachine` -/

section PspaceMachineInSpace

private theorem budget_pspaceSt_field {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {g : α → PspaceSrchSt} (hg : ComputableInSpace g encIn encPspaceSrchSt Bs) (k : Fin 30) :
    ComputableInSpace (fun x => (g x).toList.getD k.val 0) encIn encNat Bs := by
  have hl : ComputableInSpace (fun x => (g x).toList) encIn (encList encNat) Bs :=
    hg.of_enc_eq fun _ => rfl
  exact ComputableInSpace.budget_getD_const 0 k.val hl

private theorem budget_pspaceSt_mk {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    (f : Fin 30 → α → ℕ) (hf : ∀ i, ComputableInSpace (f i) encIn encNat Bs) :
    ComputableInSpace (fun x => PspaceSrchSt.mk
      (f 0 x) (f 1 x) (f 2 x) (f 3 x) (f 4 x) (f 5 x) (f 6 x) (f 7 x) (f 8 x) (f 9 x)
      (f 10 x) (f 11 x) (f 12 x) (f 13 x) (f 14 x) (f 15 x) (f 16 x) (f 17 x) (f 18 x) (f 19 x)
      (f 20 x) (f 21 x) (f 22 x) (f 23 x) (f 24 x) (f 25 x) (f 26 x) (f 27 x) (f 28 x) (f 29 x))
      encIn encPspaceSrchSt Bs := by
  have hl := ComputableInSpace.budget_listOfFn (enc := encNat) (m := 30) f hf
  exact hl.of_enc_eq fun x => by
    change encList encNat (List.ofFn fun i : Fin 30 => f i x) = _
    rfl

private theorem budget_sqp_mk {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    (f : Fin 9 → α → ℕ) (hf : ∀ i, ComputableInSpace (f i) encIn encNat Bs) :
    ComputableInSpace (fun x => SearchQParams.mk
      (f 0 x) (f 1 x) (f 2 x) (f 3 x) (f 4 x) (f 5 x) (f 6 x) (f 7 x) (f 8 x))
      encIn encSearchQParams Bs := by
  have hl := ComputableInSpace.budget_listOfFn (enc := encNat) (m := 9) f hf
  exact hl.of_enc_eq fun x => by
    change encList encNat (List.ofFn fun i : Fin 9 => f i x) = _
    rfl

theorem pspaceSrchSt_toQParams_inSpace :
    ComputableInSpace PspaceSrchSt.toQParams encPspaceSrchSt encSearchQParams
      (fun s => (encPspaceSrchSt s).length) := by
  let Bs : PspaceSrchSt → ℕ := fun s => (encPspaceSrchSt s).length
  have hid : ComputableInSpace (id : PspaceSrchSt → PspaceSrchSt)
      encPspaceSrchSt encPspaceSrchSt Bs :=
    ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
  have r := fun i : Fin 30 => budget_pspaceSt_field hid i
  have hph : ComputableInSpace (fun s : PspaceSrchSt => s.phase) encPspaceSrchSt encNat Bs :=
    (r 0).of_enc_eq fun _ => rfl
  have hn : ComputableInSpace (fun s : PspaceSrchSt => s.n) encPspaceSrchSt encNat Bs :=
    (r 1).of_enc_eq fun _ => rfl
  have hm : ComputableInSpace (fun s : PspaceSrchSt => s.m) encPspaceSrchSt encNat Bs :=
    (r 2).of_enc_eq fun _ => rfl
  have hbIn : ComputableInSpace (fun s : PspaceSrchSt => s.bIn) encPspaceSrchSt encNat Bs :=
    (r 3).of_enc_eq fun _ => rfl
  have hbStep : ComputableInSpace (fun s : PspaceSrchSt => s.bStep) encPspaceSrchSt encNat Bs :=
    (r 7).of_enc_eq fun _ => rfl
  have hblk : ComputableInSpace (fun s : PspaceSrchSt => s.blk) encPspaceSrchSt encNat Bs :=
    (r 8).of_enc_eq fun _ => rfl
  have he : ComputableInSpace (fun s : PspaceSrchSt => s.e) encPspaceSrchSt encNat Bs :=
    (r 9).of_enc_eq fun _ => rfl
  have hlo : ComputableInSpace (fun s : PspaceSrchSt => s.lo) encPspaceSrchSt encNat Bs :=
    (r 10).of_enc_eq fun _ => rfl
  have hhi : ComputableInSpace (fun s : PspaceSrchSt => s.hi) encPspaceSrchSt encNat Bs :=
    (r 11).of_enc_eq fun _ => rfl
  have hw0 : ComputableInSpace (fun s : PspaceSrchSt => s.w0) encPspaceSrchSt encNat Bs :=
    (r 12).of_enc_eq fun _ => rfl
  have hacc : ComputableInSpace (fun s : PspaceSrchSt => s.acc) encPspaceSrchSt encNat Bs :=
    (r 14).of_enc_eq fun _ => rfl
  have hqm : ComputableInSpace (fun s : PspaceSrchSt => s.qMode) encPspaceSrchSt encNat Bs :=
    (r 17).of_enc_eq fun _ => rfl
  have mkP : ∀ (f3 f4 f5 f6 f7 f8 : PspaceSrchSt → ℕ),
      ComputableInSpace f3 encPspaceSrchSt encNat Bs →
      ComputableInSpace f4 encPspaceSrchSt encNat Bs →
      ComputableInSpace f5 encPspaceSrchSt encNat Bs →
      ComputableInSpace f6 encPspaceSrchSt encNat Bs →
      ComputableInSpace f7 encPspaceSrchSt encNat Bs →
      ComputableInSpace f8 encPspaceSrchSt encNat Bs →
      ComputableInSpace (fun s => SearchQParams.mk s.n s.m s.bIn (f3 s) (f4 s) (f5 s) (f6 s)
        (f7 s) (f8 s)) encPspaceSrchSt encSearchQParams Bs :=
    fun f3 f4 f5 f6 f7 f8 h3 h4 h5 h6 h7 h8 =>
      budget_sqp_mk
        (fun i => match i.val with
          | 0 => fun s => s.n | 1 => fun s => s.m | 2 => fun s => s.bIn
          | 3 => f3 | 4 => f4 | 5 => f5 | 6 => f6 | 7 => f7 | _ => f8)
        (fun ⟨i, hi⟩ => match i, hi with
          | 0, _ => hn | 1, _ => hm | 2, _ => hbIn | 3, _ => h3 | 4, _ => h4
          | 5, _ => h5 | 6, _ => h6 | 7, _ => h7 | 8, _ => h8)
  have cN := fun v : ℕ => budget_const (encIn := encPspaceSrchSt) (encB := encNat) (Bs := Bs) v
  have h2 := mkP _ _ _ _ _ _ (cN 0) (cN 0) (cN 4) (cN 0) (cN 0) hbStep
  have hisC := budget_ite (encB := encNat)
    (budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 || q.2)
      (budget_prod (budget_natEq hqm (cN 2)) (budget_natEq hqm (cN 3))))
    (cN 1) (cN 0)
  have hmid := budget_natDiv (budget_natAdd hlo hhi) (cN 2)
  have h4 := mkP _ _ _ _ _ _ hblk hisC hqm he hw0 hmid
  have h6 := mkP _ _ _ _ _ _ hblk (cN 0) (cN 1) he hw0 hw0
  have h9 := mkP _ _ _ _ _ _ hblk (cN 0) (cN 2) he hw0 (budget_natSub hw0 hacc)
  have hdef := mkP _ _ _ _ _ _ (cN 0) (cN 0) (cN 4) (cN 0) (cN 0) (cN 0)
  have h6or13 := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 || q.2)
    (budget_prod (budget_natEq hph (cN 6)) (budget_natEq hph (cN 13)))
  exact (budget_ite (budget_natEq hph (cN 2)) h2
    (budget_ite (budget_natEq hph (cN 4)) h4
      (budget_ite h6or13 h6
        (budget_ite (budget_natEq hph (cN 9)) h9 hdef)))).of_enc_eq fun s => by
    dsimp only [PspaceSrchSt.toQParams_eq]
    simp only [Bool.or_eq_true, decide_eq_true_eq]

private theorem pspaceStepOp_lo_inSpace {k : ℕ} {spec : PspaceTmSpec k} {mFn bInFn sFn : ℕ → ℕ}
    {bitPos : ℕ × ℕ × ℕ → Option ℕ}
    (hbp : ComputableInSpace bitPos (encPair encNat (encPair encNat encNat))
      (encOption encNat) (fun p => (encPair encNat (encPair encNat encNat) p).length)) :
    let Bs := fun s : PspaceSrchSt => (encPspaceSrchSt s).length
    ComputableInSpace (fun s : PspaceSrchSt =>
      let bIdx := srchBIdx s.m; let bCat := srchBCat s.m; let blkLen := srchBlockLen s.m
      if s.phase = 0 then some (CatOp.readInput s.n)
      else if s.phase = 2 then none
      else if s.phase = 4 then if s.lo < s.hi then none else some .nop
      else if s.phase = 6 then if s.e < s.m then none else some (.emitBit true)
      else if s.phase = 7 then
        if s.idx < bCat then some (.readCat (s.blk * blkLen + s.e * bCat + s.idx)) else some .nop
      else if s.phase = 8 then
        if s.idx < s.bIn then
          match bitPos (s.n, s.e, s.idx) with
          | some addr => some (.readInput addr) | none => some .nop
        else some .nop
      else if s.phase = 9 then none
      else if s.phase = 10 then
        if s.e < s.m - 1 ∧ s.idx < bCat then
          some (.readCat (s.blk * blkLen + (s.m - 1) * bCat + s.idx)) else some .nop
      else if s.phase = 11 then
        some (.writeCat (s.blk * blkLen + s.e * bCat + s.idx) (decide (s.lo = 1)))
      else if s.phase = 12 then
        if s.idx < bIdx then
          some (.writeCat (s.blk * blkLen + (s.m - 1) * bCat + s.idx) (decide (s.acc % 2 = 1)))
        else some (.writeCat (srchVramPos s.m s.blk) false)
      else if s.phase = 13 then if s.e < s.m then none else some .nop
      else if s.phase = 14 then some (.emitBit (decide (s.lo = 1)))
      else if s.phase = 16 then
        if s.idx < bIdx then some (.readCat (s.blk * blkLen + (s.m - 1) * bCat + s.idx))
        else some .nop
      else if s.phase = 19 then
        if s.e < s.m - 1 ∧ s.idx < bCat then
          some (.readCat (s.blk * blkLen + s.e * bCat + s.idx)) else some .nop
      else if s.phase = 40 then
        some (.writeCat (s.blk * blkLen + (s.m - 1) * bCat + s.idx) (decide (s.lo = 1)))
      else if s.phase = 41 then
        if s.idx < bCat then
          some (.writeCat (s.blk * blkLen + s.e * bCat + s.idx) (decide (s.acc % 2 = 1)))
        else some .nop
      else if s.phase = 25 then some (.emitBit true)
      else some .nop) encPspaceSrchSt (encOption encCatOp) Bs := by
  let _ := (k, spec, mFn, bInFn, sFn)
  let Bs : PspaceSrchSt → ℕ := fun s => (encPspaceSrchSt s).length
  have hid : ComputableInSpace (id : PspaceSrchSt → PspaceSrchSt)
      encPspaceSrchSt encPspaceSrchSt Bs :=
    ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
  have f := fun i : Fin 30 => budget_pspaceSt_field hid i
  have hph : ComputableInSpace (fun s : PspaceSrchSt => s.phase) encPspaceSrchSt encNat Bs :=
    (f 0).of_enc_eq fun _ => rfl
  have hn : ComputableInSpace (fun s : PspaceSrchSt => s.n) encPspaceSrchSt encNat Bs :=
    (f 1).of_enc_eq fun _ => rfl
  have hm : ComputableInSpace (fun s : PspaceSrchSt => s.m) encPspaceSrchSt encNat Bs :=
    (f 2).of_enc_eq fun _ => rfl
  have hbIn : ComputableInSpace (fun s : PspaceSrchSt => s.bIn) encPspaceSrchSt encNat Bs :=
    (f 3).of_enc_eq fun _ => rfl
  have hblk : ComputableInSpace (fun s : PspaceSrchSt => s.blk) encPspaceSrchSt encNat Bs :=
    (f 8).of_enc_eq fun _ => rfl
  have he : ComputableInSpace (fun s : PspaceSrchSt => s.e) encPspaceSrchSt encNat Bs :=
    (f 9).of_enc_eq fun _ => rfl
  have hlo : ComputableInSpace (fun s : PspaceSrchSt => s.lo) encPspaceSrchSt encNat Bs :=
    (f 10).of_enc_eq fun _ => rfl
  have hhi : ComputableInSpace (fun s : PspaceSrchSt => s.hi) encPspaceSrchSt encNat Bs :=
    (f 11).of_enc_eq fun _ => rfl
  have hidx : ComputableInSpace (fun s : PspaceSrchSt => s.idx) encPspaceSrchSt encNat Bs :=
    (f 13).of_enc_eq fun _ => rfl
  have hacc : ComputableInSpace (fun s : PspaceSrchSt => s.acc) encPspaceSrchSt encNat Bs :=
    (f 14).of_enc_eq fun _ => rfl
  have cN := fun v : ℕ => budget_const (encIn := encPspaceSrchSt) (encB := encNat) (Bs := Bs) v
  have hbIdx := budget_natSucc (ComputableInSpace.budget_natLog2 (budget_natSucc hm))
  have hbCat := budget_natSucc hbIdx
  have hblkLen := budget_natMul hm hbCat
  have hbaseE := budget_natAdd (budget_natAdd (budget_natMul hblk hblkLen)
    (budget_natMul he hbCat)) hidx
  have hbaseM := budget_natAdd (budget_natAdd (budget_natMul hblk hblkLen)
    (budget_natMul (budget_natPred hm) hbCat)) hidx
  have hvramBlk := budget_natAdd (budget_natAdd (budget_natMul hblk hblkLen)
    (budget_natMul (budget_natPred hm) hbCat)) hbIdx
  have hnop : ComputableInSpace (fun _ : PspaceSrchSt => some CatOp.nop)
      encPspaceSrchSt (encOption encCatOp) Bs := budget_const (some CatOp.nop)
  have hnone : ComputableInSpace (fun _ : PspaceSrchSt => (none : Option CatOp))
      encPspaceSrchSt (encOption encCatOp) Bs := budget_const none
  have hbp1 := budget_comp_linear hbp (budget_prod hn (budget_prod he hidx))
  have hop8 := budget_ite (budget_natLt hidx hbIn)
    (budget_ite (budget_optionIsSome hbp1)
      (budget_optionSome (ComputableInSpace.budget_catOp_readInput (budget_optionGetD 0 hbp1)))
      hnop) hnop
  have hcond10 := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 && q.2)
    (budget_prod (budget_natLt he (budget_natPred hm)) (budget_natLt hidx hbCat))
  have hloB := budget_natEq hlo (cN 1)
  have haccB := budget_natEq (budget_natMod hacc (cN 2)) (cN 1)
  have hbr :=
    budget_ite (budget_natEq hph (cN 0))
      (budget_optionSome (ComputableInSpace.budget_catOp_readInput hn))
    (budget_ite (budget_natEq hph (cN 2)) hnone
    (budget_ite (budget_natEq hph (cN 4)) (budget_ite (budget_natLt hlo hhi) hnone hnop)
    (budget_ite (budget_natEq hph (cN 6))
      (budget_ite (budget_natLt he hm) hnone (budget_const (some (.emitBit true))))
    (budget_ite (budget_natEq hph (cN 7))
      (budget_ite (budget_natLt hidx hbCat)
        (budget_optionSome (ComputableInSpace.budget_catOp_readCat hbaseE)) hnop)
    (budget_ite (budget_natEq hph (cN 8)) hop8
    (budget_ite (budget_natEq hph (cN 9)) hnone
    (budget_ite (budget_natEq hph (cN 10))
      (budget_ite hcond10
        (budget_optionSome (ComputableInSpace.budget_catOp_readCat hbaseM)) hnop)
    (budget_ite (budget_natEq hph (cN 11))
      (budget_optionSome (ComputableInSpace.budget_catOp_writeCat hbaseE hloB))
    (budget_ite (budget_natEq hph (cN 12))
      (budget_ite (budget_natLt hidx hbIdx)
        (budget_optionSome (ComputableInSpace.budget_catOp_writeCat hbaseM haccB))
        (budget_optionSome
          (ComputableInSpace.budget_catOp_writeCat hvramBlk (budget_const false))))
    (budget_ite (budget_natEq hph (cN 13)) (budget_ite (budget_natLt he hm) hnone hnop)
    (budget_ite (budget_natEq hph (cN 14))
      (budget_optionSome (ComputableInSpace.budget_catOp_emitBit hloB))
    (budget_ite (budget_natEq hph (cN 16))
      (budget_ite (budget_natLt hidx hbIdx)
        (budget_optionSome (ComputableInSpace.budget_catOp_readCat hbaseM)) hnop)
    (budget_ite (budget_natEq hph (cN 19))
      (budget_ite hcond10
        (budget_optionSome (ComputableInSpace.budget_catOp_readCat hbaseE)) hnop)
    (budget_ite (budget_natEq hph (cN 40))
      (budget_optionSome (ComputableInSpace.budget_catOp_writeCat hbaseM hloB))
    (budget_ite (budget_natEq hph (cN 41))
      (budget_ite (budget_natLt hidx hbCat)
        (budget_optionSome (ComputableInSpace.budget_catOp_writeCat hbaseE haccB)) hnop)
    (budget_ite (budget_natEq hph (cN 25)) (budget_const (some (.emitBit true)))
      hnop))))))))))))))))
  refine hbr.of_enc_eq fun s => ?_
  dsimp only [srchVramPos_eq, srchBlockLen_eq, srchBCat_eq, srchBIdx_eq]
  have h8 : (if s.idx < s.bIn then
        match bitPos (s.n, s.e, s.idx) with
        | some addr => some (CatOp.readInput addr) | none => some CatOp.nop
      else some CatOp.nop) =
      (if decide (s.idx < s.bIn) = true then
        if (bitPos (s.n, s.e, s.idx)).isSome = true then
          some (CatOp.readInput ((bitPos (s.n, s.e, s.idx)).getD 0))
        else some CatOp.nop
      else some CatOp.nop) := by cases bitPos (s.n, s.e, s.idx) <;> simp
  simp only [Bool.and_eq_true, decide_eq_true_eq, h8]

private theorem pspaceStepOp_hi_inSpace {k : ℕ} {spec : PspaceTmSpec k}
    {bitPos : ℕ × ℕ × ℕ → Option ℕ}
    (hbp : ComputableInSpace bitPos (encPair encNat (encPair encNat encNat))
      (encOption encNat) (fun p => (encPair encNat (encPair encNat encNat) p).length)) :
    let Bs := fun s : PspaceSrchSt => (encPspaceSrchSt s).length
    ComputableInSpace (fun s : PspaceSrchSt =>
      let W := 2 * s.sVal + 1
      if s.phase = 20 then
        if s.idx < 2 * k * W then some (CatOp.writeCat (srchVramPos s.m (2 * s.m + s.idx)) false)
        else some .nop
      else if s.phase = 22 then
        if s.tmSt = spec.nSt then some .nop
        else if s.tmInPos = 0 ∨ 2 * s.n + 2 + s.m ≤ s.tmInPos then some .nop
        else
          let p := s.tmInPos - 1
          if p < 2 * s.n then if p % 2 = 0 then some .nop else some (.readInput (p / 2))
          else if p = 2 * s.n then some .nop
          else some (.readCat (srchVramPos s.m (p - (2 * s.n + 1))))
      else if s.phase = 23 then
        if s.tIdx < k then
          let pos := (s.headPack / s.powW) % W
          some (.readCat (srchVramPos s.m (2 * s.m + 2 * (s.tIdx * W + pos))))
        else some .nop
      else if s.phase = 24 then
        let pos := (s.headPack / s.powW) % W
        some (.readCat (srchVramPos s.m (2 * s.m + 2 * (s.tIdx * W + pos) + 1)))
      else if s.phase = 28 then
        if s.tIdx < k then
          let wc := s.wPack % 4; let pos := (s.headPack / s.powW) % W
          if wc = 0 then some .nop
          else some (.writeCat (srchVramPos s.m (2 * s.m + 2 * (s.tIdx * W + pos)))
            (decide (2 ≤ wc)))
        else some .nop
      else if s.phase = 29 then
        let wc := s.wPack % 4; let pos := (s.headPack / s.powW) % W
        if wc = 0 then some .nop
        else some (.writeCat (srchVramPos s.m (2 * s.m + 2 * (s.tIdx * W + pos) + 1))
          (decide (wc = 3)))
      else if s.phase = 31 then
        if s.e < s.m then some (.readCat (srchVramPos s.m s.e)) else some .nop
      else if s.phase = 32 then
        if s.idx < s.bIn then
          match bitPos (s.n, s.e, s.idx) with
          | some addr => some (.readInput addr) | none => some .nop
        else some .nop
      else if s.phase = 33 then
        if s.idx < s.m then some (.readCat (srchVramPos s.m s.idx)) else some .nop
      else if s.phase = 34 then some (.writeCat (srchVramPos s.m (s.m + s.idx)) (decide (s.lo = 1)))
      else if s.phase = 35 then
        if s.idx < s.m then some (.readCat (srchVramPos s.m s.idx)) else some .nop
      else if s.phase = 36 then some (.writeCat (srchVramPos s.m s.idx) (decide (s.lo = 0)))
      else if s.phase = 37 then some (.emitBit true)
      else if s.phase = 38 then
        if s.idx < s.m then some (.readCat (srchVramPos s.m (s.m + s.idx))) else some .nop
      else if s.phase = 39 then some (.emitBit (decide (s.lo = 1)))
      else some .nop) encPspaceSrchSt (encOption encCatOp) Bs := by
  let Bs : PspaceSrchSt → ℕ := fun s => (encPspaceSrchSt s).length
  have hid : ComputableInSpace (id : PspaceSrchSt → PspaceSrchSt)
      encPspaceSrchSt encPspaceSrchSt Bs :=
    ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
  have f := fun i : Fin 30 => budget_pspaceSt_field hid i
  have hph : ComputableInSpace (fun s : PspaceSrchSt => s.phase) encPspaceSrchSt encNat Bs :=
    (f 0).of_enc_eq fun _ => rfl
  have hn : ComputableInSpace (fun s : PspaceSrchSt => s.n) encPspaceSrchSt encNat Bs :=
    (f 1).of_enc_eq fun _ => rfl
  have hm : ComputableInSpace (fun s : PspaceSrchSt => s.m) encPspaceSrchSt encNat Bs :=
    (f 2).of_enc_eq fun _ => rfl
  have hbIn : ComputableInSpace (fun s : PspaceSrchSt => s.bIn) encPspaceSrchSt encNat Bs :=
    (f 3).of_enc_eq fun _ => rfl
  have hsVal : ComputableInSpace (fun s : PspaceSrchSt => s.sVal) encPspaceSrchSt encNat Bs :=
    (f 4).of_enc_eq fun _ => rfl
  have he : ComputableInSpace (fun s : PspaceSrchSt => s.e) encPspaceSrchSt encNat Bs :=
    (f 9).of_enc_eq fun _ => rfl
  have hlo : ComputableInSpace (fun s : PspaceSrchSt => s.lo) encPspaceSrchSt encNat Bs :=
    (f 10).of_enc_eq fun _ => rfl
  have hidx : ComputableInSpace (fun s : PspaceSrchSt => s.idx) encPspaceSrchSt encNat Bs :=
    (f 13).of_enc_eq fun _ => rfl
  have htmSt : ComputableInSpace (fun s : PspaceSrchSt => s.tmSt) encPspaceSrchSt encNat Bs :=
    (f 20).of_enc_eq fun _ => rfl
  have htmIn : ComputableInSpace (fun s : PspaceSrchSt => s.tmInPos) encPspaceSrchSt encNat Bs :=
    (f 21).of_enc_eq fun _ => rfl
  have hhp : ComputableInSpace (fun s : PspaceSrchSt => s.headPack) encPspaceSrchSt encNat Bs :=
    (f 24).of_enc_eq fun _ => rfl
  have hwp : ComputableInSpace (fun s : PspaceSrchSt => s.wPack) encPspaceSrchSt encNat Bs :=
    (f 26).of_enc_eq fun _ => rfl
  have hpowW : ComputableInSpace (fun s : PspaceSrchSt => s.powW) encPspaceSrchSt encNat Bs :=
    (f 28).of_enc_eq fun _ => rfl
  have htIdx : ComputableInSpace (fun s : PspaceSrchSt => s.tIdx) encPspaceSrchSt encNat Bs :=
    (f 29).of_enc_eq fun _ => rfl
  have cN := fun v : ℕ => budget_const (encIn := encPspaceSrchSt) (encB := encNat) (Bs := Bs) v
  have hnop : ComputableInSpace (fun _ : PspaceSrchSt => some CatOp.nop)
      encPspaceSrchSt (encOption encCatOp) Bs := budget_const (some CatOp.nop)
  have hbIdx := budget_natSucc (ComputableInSpace.budget_natLog2 (budget_natSucc hm))
  have hbCat := budget_natSucc hbIdx
  have hblkLen := budget_natMul hm hbCat
  have hvram : ∀ (g : PspaceSrchSt → ℕ), ComputableInSpace g encPspaceSrchSt encNat Bs →
      ComputableInSpace (fun s => srchVramPos s.m (g s)) encPspaceSrchSt encNat Bs :=
    fun g hg => (budget_natAdd (budget_natAdd (budget_natMul hg hblkLen)
      (budget_natMul (budget_natPred hm) hbCat)) hbIdx).of_enc_eq fun _ => rfl
  have hW := budget_natSucc (budget_natMul (cN 2) hsVal)
  have hpos := budget_natMod (budget_natDiv hhp hpowW) hW
  have hcell0 := budget_natAdd (budget_natMul (cN 2) hm)
    (budget_natMul (cN 2) (budget_natAdd (budget_natMul htIdx hW) hpos))
  have hcell1 := budget_natSucc hcell0
  have hwc := budget_natMod hwp (cN 4)
  have h2n := budget_natMul (cN 2) hn
  have hlim22 := budget_natAdd (budget_natAdd h2n (cN 2)) hm
  have hbound22 := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 || q.2)
    (budget_prod (budget_natEq htmIn (cN 0)) (budget_natLt hlim22 (budget_natSucc htmIn)))
  have hp22 := budget_natPred htmIn
  have hop22 := budget_ite (budget_natEq htmSt (cN spec.nSt)) hnop
    (budget_ite hbound22 hnop
      (budget_ite (budget_natLt hp22 h2n)
        (budget_ite (budget_natEq (budget_natMod hp22 (cN 2)) (cN 0)) hnop
          (budget_optionSome (ComputableInSpace.budget_catOp_readInput
            (budget_natDiv hp22 (cN 2)))))
        (budget_ite (budget_natEq hp22 h2n) hnop
          (budget_optionSome (ComputableInSpace.budget_catOp_readCat
            (hvram _ (budget_natSub hp22 (budget_natSucc h2n))))))))
  have hbp1 := budget_comp_linear hbp (budget_prod hn (budget_prod he hidx))
  have hop32 := budget_ite (budget_natLt hidx hbIn)
    (budget_ite (budget_optionIsSome hbp1)
      (budget_optionSome (ComputableInSpace.budget_catOp_readInput (budget_optionGetD 0 hbp1)))
      hnop) hnop
  have hbr :=
    budget_ite (budget_natEq hph (cN 20))
      (budget_ite (budget_natLt hidx (budget_natMul (cN (2 * k)) hW))
        (budget_optionSome (ComputableInSpace.budget_catOp_writeCat
          (hvram _ (budget_natAdd (budget_natMul (cN 2) hm) hidx)) (budget_const false))) hnop)
    (budget_ite (budget_natEq hph (cN 22)) hop22
    (budget_ite (budget_natEq hph (cN 23))
      (budget_ite (budget_natLt htIdx (cN k))
        (budget_optionSome (ComputableInSpace.budget_catOp_readCat (hvram _ hcell0))) hnop)
    (budget_ite (budget_natEq hph (cN 24))
      (budget_optionSome (ComputableInSpace.budget_catOp_readCat (hvram _ hcell1)))
    (budget_ite (budget_natEq hph (cN 28))
      (budget_ite (budget_natLt htIdx (cN k))
        (budget_ite (budget_natEq hwc (cN 0)) hnop
          (budget_optionSome (ComputableInSpace.budget_catOp_writeCat (hvram _ hcell0)
            (budget_natLt (cN 2) (budget_natSucc hwc)))))
        hnop)
    (budget_ite (budget_natEq hph (cN 29))
      (budget_ite (budget_natEq hwc (cN 0)) hnop
        (budget_optionSome (ComputableInSpace.budget_catOp_writeCat (hvram _ hcell1)
          (budget_natEq hwc (cN 3)))))
    (budget_ite (budget_natEq hph (cN 31))
      (budget_ite (budget_natLt he hm)
        (budget_optionSome (ComputableInSpace.budget_catOp_readCat (hvram _ he))) hnop)
    (budget_ite (budget_natEq hph (cN 32)) hop32
    (budget_ite (budget_natEq hph (cN 33))
      (budget_ite (budget_natLt hidx hm)
        (budget_optionSome (ComputableInSpace.budget_catOp_readCat (hvram _ hidx))) hnop)
    (budget_ite (budget_natEq hph (cN 34))
      (budget_optionSome (ComputableInSpace.budget_catOp_writeCat
        (hvram _ (budget_natAdd hm hidx)) (budget_natEq hlo (cN 1))))
    (budget_ite (budget_natEq hph (cN 35))
      (budget_ite (budget_natLt hidx hm)
        (budget_optionSome (ComputableInSpace.budget_catOp_readCat (hvram _ hidx))) hnop)
    (budget_ite (budget_natEq hph (cN 36))
      (budget_optionSome (ComputableInSpace.budget_catOp_writeCat
        (hvram _ hidx) (budget_natEq hlo (cN 0))))
    (budget_ite (budget_natEq hph (cN 37)) (budget_const (some (.emitBit true)))
    (budget_ite (budget_natEq hph (cN 38))
      (budget_ite (budget_natLt hidx hm)
        (budget_optionSome (ComputableInSpace.budget_catOp_readCat
          (hvram _ (budget_natAdd hm hidx)))) hnop)
    (budget_ite (budget_natEq hph (cN 39))
      (budget_optionSome (ComputableInSpace.budget_catOp_emitBit (budget_natEq hlo (cN 1))))
      hnop))))))))))))))
  refine hbr.of_enc_eq fun s => ?_
  have h32 : (if s.idx < s.bIn then
        match bitPos (s.n, s.e, s.idx) with
        | some addr => some (CatOp.readInput addr) | none => some CatOp.nop
      else some CatOp.nop) =
      (if decide (s.idx < s.bIn) = true then
        if (bitPos (s.n, s.e, s.idx)).isSome = true then
          some (CatOp.readInput ((bitPos (s.n, s.e, s.idx)).getD 0))
        else some CatOp.nop
      else some CatOp.nop) := by cases bitPos (s.n, s.e, s.idx) <;> simp
  simp only [Bool.or_eq_true, decide_eq_true_eq, Nat.lt_succ_iff, h32]

private def pspaceNextBranch (k : ℕ) (spec : PspaceTmSpec k) (mFn bInFn sFn : ℕ → ℕ) (ph : ℕ)
    (arg : PspaceSrchSt × Option Bool) : PspaceSrchSt :=
  let s := arg.1; let rb : ℕ := if arg.2.getD false then 1 else 0
  let bIdx := srchBIdx s.m; let bCat := srchBCat s.m
  let bShift := srchBShift s.m; let eHi := srchEHi s.m s.bIn
  let W := 2 * s.sVal + 1; let nBlks := pspaceNBlks k s.m s.sVal
  match ph with
  | 0 => if arg.2.isSome then { s with n := s.n + 1 }
         else { s with phase := 1, m := mFn s.n, bIn := bInFn s.n, sVal := sFn s.n,
                       mhi := 1, bShiftPow := 1, bStep := 1, idx := 0 }
  | 1 => if s.idx < eHi then
           { s with idx := s.idx + 1, mhi := 2 * s.mhi,
                    bShiftPow := if s.idx < bShift then 2 * s.bShiftPow else s.bShiftPow,
                    bStep := if s.idx < s.bIn + bIdx then 2 * s.bStep else s.bStep }
         else { s with phase := 2 }
  | 2 => if rb = 1 then
           if s.m = 0 then { s with phase := 25 } else { s with phase := 3, blk := 0 }
         else { s with phase := 99 }
  | 3 => { s with phase := 4, lo := 0, hi := s.mhi - 1, qMode := 0, retPhase := 5 }
  | 4 => if s.lo < s.hi then
           let mid := (s.lo + s.hi) / 2
           if rb = 1 then { s with hi := mid } else { s with lo := mid + 1 }
         else { s with phase := s.retPhase }
  | 5 => { s with phase := 6, w0 := s.lo, e := 0 }
  | 6 => if s.e < s.m then
           if rb = 1 then { s with phase := 7, idx := 0, acc := 0, pow2 := 1 }
           else { s with e := s.e + 1 }
         else { s with phase := 13, e := 0 }
  | 7 => if s.idx < bCat then
           { s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }
         else { s with phase := 8, idx := 0, acc := s.acc + 1, pow2 := s.bShiftPow }
  | 8 => if s.idx < s.bIn then
           { s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }
         else if s.acc ≤ s.w0 then { s with phase := 9 }
         else { s with phase := 6, e := s.e + 1 }
  | 9 => if rb = 1 then { s with phase := 10, idx := 0 } else { s with phase := 6, e := s.e + 1 }
  | 10 => if s.e < s.m - 1 ∧ s.idx < bCat then { s with phase := 11, lo := rb }
          else { s with phase := 12, idx := 0, acc := s.e }
  | 11 => { s with phase := 10, idx := s.idx + 1 }
  | 12 => if s.idx < bIdx then { s with idx := s.idx + 1, acc := s.acc / 2 }
          else if s.blk + 1 < nBlks then { s with phase := 3, blk := s.blk + 1 }
          else { s with phase := 20, blk := s.blk + 1, hasBest := 0, bestW := 0, idx := 0 }
  | 13 => if s.e < s.m then { s with phase := 14, lo := if rb = 1 then 0 else 1 }
          else { s with phase := 15 }
  | 14 => { s with phase := 13, e := s.e + 1 }
  | 15 => if s.blk = 0 then { s with phase := 99 }
          else { s with phase := 16, blk := s.blk - 1, idx := 0, acc := 0, pow2 := 1 }
  | 16 => if s.idx < bIdx then
            { s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }
          else { s with phase := 4, e := s.acc, lo := 0, hi := s.mhi - 1, qMode := 3,
                        retPhase := 17 }
  | 17 => { s with phase := 4, w0 := s.lo, lo := 0, hi := s.mhi - 1, qMode := 2, retPhase := 18 }
  | 18 => { s with phase := 19, acc := (s.w0 - s.lo) % s.bShiftPow - 1, idx := 0 }
  | 19 => if s.e < s.m - 1 ∧ s.idx < bCat then { s with phase := 40, lo := rb }
          else { s with phase := 41, idx := 0 }
  | 40 => { s with phase := 19, idx := s.idx + 1 }
  | 41 => if s.idx < bCat then { s with idx := s.idx + 1, acc := s.acc / 2 }
          else { s with phase := 15 }
  | 25 => { s with phase := 99 }
  | 20 => if s.idx < 2 * k * W then { s with idx := s.idx + 1 }
          else { s with phase := 21, tIdx := 0, headPack := 0 }
  | 21 => if s.tIdx < k then { s with headPack := s.headPack * W + s.sVal, tIdx := s.tIdx + 1 }
          else { s with phase := 22, tmSt := spec.q0, tmInPos := 1, tmOut := 0 }
  | 22 => if s.tmSt = spec.nSt then { s with phase := 30, e := 0, acc := 0 }
          else
            let inSym' : ℕ :=
              if s.tmInPos = 0 ∨ 2 * s.n + 2 + s.m ≤ s.tmInPos then 0
              else
                let p := s.tmInPos - 1
                if p < 2 * s.n then if p % 2 = 0 then 2 else if rb = 1 then 2 else 1
                else if p = 2 * s.n then 1
                else if rb = 1 then 2 else 1
            { s with phase := 23, inSym := inSym', tIdx := 0, symPack := 0, pow2 := 1, powW := 1 }
  | 23 => if s.tIdx < k then { s with phase := 24, lo := rb }
          else
            let key := (s.tmSt * 3 + s.inSym) * 3 ^ k + s.symPack
            { s with phase := 28, tmSt := spec.trNextSt key,
                     tmInPos := moveInPosNat (2 * s.n + 1 + s.m) s.tmInPos (spec.trInDir key),
                     tmOut := updateTmOut s.tmOut (spec.trOut key),
                     wPack := spec.trWritePack key, dPack := spec.trDirPack key,
                     tIdx := 0, powW := 1 }
  | 24 => let cellSym := if s.lo = 0 then 0 else if rb = 0 then 1 else 2
          { s with phase := 23, symPack := s.symPack + cellSym * s.pow2, tIdx := s.tIdx + 1,
                   pow2 := 3 * s.pow2, powW := s.powW * W }
  | 28 => if s.tIdx < k then { s with phase := 29 } else { s with phase := 22 }
  | 29 => let pos := (s.headPack / s.powW) % W
          let dc := s.dPack % 3
          let newPos := if dc = 0 then pos - 1 else if dc = 2 then pos + 1 else pos
          { s with phase := 28, headPack := s.headPack - pos * s.powW + newPos * s.powW,
                   wPack := s.wPack / 4, dPack := s.dPack / 3, tIdx := s.tIdx + 1,
                   powW := s.powW * W }
  | 30 => if s.tmOut = 2 then { s with phase := 31, e := 0, acc := 0 }
          else { s with phase := 35, idx := 0 }
  | 31 => if s.e < s.m then
            if rb = 1 then { s with phase := 32, idx := 0, pow2 := 1 } else { s with e := s.e + 1 }
          else if s.hasBest = 0 ∨ s.acc < s.bestW then
            { s with phase := 33, hasBest := 1, bestW := s.acc, idx := 0 }
          else { s with phase := 35, idx := 0 }
  | 32 => if s.idx < s.bIn then
            { s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }
          else { s with phase := 31, e := s.e + 1 }
  | 33 => if s.idx < s.m then { s with phase := 34, lo := rb }
          else { s with phase := 35, idx := 0 }
  | 34 => { s with phase := 33, idx := s.idx + 1 }
  | 35 => if s.idx < s.m then { s with phase := 36, lo := rb } else { s with phase := 37 }
  | 36 => if s.lo = 1 then { s with phase := 35, idx := s.idx + 1 }
          else { s with phase := 20, idx := 0 }
  | 37 => { s with phase := 38, idx := 0 }
  | 38 => if s.idx < s.m then { s with phase := 39, lo := rb } else { s with phase := 15 }
  | 39 => { s with phase := 38, idx := s.idx + 1 }
  | _ => s

private theorem mkPspaceSt_inSpace
    (u : Fin 30 → PspaceSrchSt × Option Bool → ℕ)
    (hu : ∀ i, ComputableInSpace (u i) (encPair encPspaceSrchSt (encOption encBool)) encNat
      (fun p => (encPair encPspaceSrchSt (encOption encBool) p).length)) :
    ComputableInSpace (fun p => PspaceSrchSt.mk
      (u 0 p) (u 1 p) (u 2 p) (u 3 p) (u 4 p) (u 5 p) (u 6 p) (u 7 p) (u 8 p) (u 9 p)
      (u 10 p) (u 11 p) (u 12 p) (u 13 p) (u 14 p) (u 15 p) (u 16 p) (u 17 p) (u 18 p) (u 19 p)
      (u 20 p) (u 21 p) (u 22 p) (u 23 p) (u 24 p) (u 25 p) (u 26 p) (u 27 p) (u 28 p) (u 29 p))
      (encPair encPspaceSrchSt (encOption encBool)) encPspaceSrchSt
      (fun p => (encPair encPspaceSrchSt (encOption encBool) p).length) :=
  budget_pspaceSt_mk u hu

private structure FieldUpd where
  idx : Fin 30
  fn : PspaceSrchSt × Option Bool → ℕ
  inSpace : ComputableInSpace fn (encPair encPspaceSrchSt (encOption encBool)) encNat
    (fun p => (encPair encPspaceSrchSt (encOption encBool) p).length)

private def applyUpds (u : List FieldUpd) (i : Fin 30) (p : PspaceSrchSt × Option Bool) : ℕ :=
  match u with
  | [] => p.1.toList.getD i.val 0
  | x :: xs => if i.val == x.idx.val then x.fn p else applyUpds xs i p

private theorem applyUpds_inSpace
    (hs : ComputableInSpace (Prod.fst : PspaceSrchSt × Option Bool → PspaceSrchSt)
      (encPair encPspaceSrchSt (encOption encBool)) encPspaceSrchSt
      (fun p => (encPair encPspaceSrchSt (encOption encBool) p).length))
    (u : List FieldUpd) (i : Fin 30) :
    ComputableInSpace (applyUpds u i) (encPair encPspaceSrchSt (encOption encBool)) encNat
      (fun p => (encPair encPspaceSrchSt (encOption encBool) p).length) := by
  induction u with
  | nil => exact budget_pspaceSt_field hs i
  | cons x xs ih =>
    cases h : (i.val == x.idx.val)
    · simp only [applyUpds, h, Bool.false_eq_true, ↓reduceIte]; exact ih
    · simp only [applyUpds, h, ↓reduceIte]; exact x.inSpace

private theorem mkPspacePatch
    (hs : ComputableInSpace (Prod.fst : PspaceSrchSt × Option Bool → PspaceSrchSt)
      (encPair encPspaceSrchSt (encOption encBool)) encPspaceSrchSt
      (fun p => (encPair encPspaceSrchSt (encOption encBool) p).length))
    (u : List FieldUpd) :
    ComputableInSpace (fun p => PspaceSrchSt.mk
      (applyUpds u 0 p) (applyUpds u 1 p) (applyUpds u 2 p) (applyUpds u 3 p)
      (applyUpds u 4 p) (applyUpds u 5 p) (applyUpds u 6 p) (applyUpds u 7 p)
      (applyUpds u 8 p) (applyUpds u 9 p) (applyUpds u 10 p) (applyUpds u 11 p)
      (applyUpds u 12 p) (applyUpds u 13 p) (applyUpds u 14 p) (applyUpds u 15 p)
      (applyUpds u 16 p) (applyUpds u 17 p) (applyUpds u 18 p) (applyUpds u 19 p)
      (applyUpds u 20 p) (applyUpds u 21 p) (applyUpds u 22 p) (applyUpds u 23 p)
      (applyUpds u 24 p) (applyUpds u 25 p) (applyUpds u 26 p) (applyUpds u 27 p)
      (applyUpds u 28 p) (applyUpds u 29 p))
      (encPair encPspaceSrchSt (encOption encBool)) encPspaceSrchSt
      (fun p => (encPair encPspaceSrchSt (encOption encBool) p).length) :=
  mkPspaceSt_inSpace (applyUpds u) (applyUpds_inSpace hs u)

private theorem pspaceNext_base_inSpace :
    let enc2 := encPair encPspaceSrchSt (encOption encBool)
    let Bs2 : PspaceSrchSt × Option Bool → ℕ := fun p => (enc2 p).length
    ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1) enc2 encPspaceSrchSt Bs2 ∧
    ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.2) enc2 (encOption encBool) Bs2 ∧
    ComputableInSpace (fun p : PspaceSrchSt × Option Bool =>
      if p.2.getD false then (1 : ℕ) else 0) enc2 encNat Bs2 ∧
    (∀ i : Fin 30, ComputableInSpace
      (fun p : PspaceSrchSt × Option Bool => p.1.toList.getD i.val 0) enc2 encNat Bs2) ∧
    ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.idx) enc2 encNat Bs2 ∧
    ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.acc) enc2 encNat Bs2 ∧
    ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.pow2) enc2 encNat Bs2 := by
  let enc2 := encPair encPspaceSrchSt (encOption encBool)
  let Bs2 : PspaceSrchSt × Option Bool → ℕ := fun p => (enc2 p).length
  have hs := ComputableInSpace.fst encPspaceSrchSt (encOption encBool)
  have hrep := ComputableInSpace.snd encPspaceSrchSt (encOption encBool)
  have cN := fun v : ℕ => budget_const (encIn := enc2) (encB := encNat) (Bs := Bs2) v
  have g := fun i : Fin 30 => budget_pspaceSt_field hs i
  exact ⟨hs, hrep, budget_ite (encB := encNat) (budget_optionGetD false hrep) (cN 1) (cN 0),
    g, (g 13).of_enc_eq fun _ => rfl, (g 14).of_enc_eq fun _ => rfl,
    (g 15).of_enc_eq fun _ => rfl⟩

private theorem pspaceNextBranch_0_9_inSpace {k : ℕ} {spec : PspaceTmSpec k} {mFn bInFn sFn : ℕ → ℕ}
    (hmFn : ComputableInSpace mFn encNat encNat (fun n => (encNat n).length))
    (hbInFn : ComputableInSpace bInFn encNat encNat (fun n => (encNat n).length))
    (hsFn : ComputableInSpace sFn encNat encNat (fun n => (encNat n).length))
    (ph : ℕ) (hph : ph < 10) :
    ComputableInSpace (pspaceNextBranch k spec mFn bInFn sFn ph)
      (encPair encPspaceSrchSt (encOption encBool)) encPspaceSrchSt
      (fun p => (encPair encPspaceSrchSt (encOption encBool) p).length) := by
  let enc2 := encPair encPspaceSrchSt (encOption encBool)
  let Bs2 : PspaceSrchSt × Option Bool → ℕ := fun p => (enc2 p).length
  obtain ⟨hs, hrep, hrb, g, g13, g14, g15⟩ := pspaceNext_base_inSpace
  have cN := fun v : ℕ => budget_const (encIn := enc2) (encB := encNat) (Bs := Bs2) v
  have hsome := budget_optionIsSome hrep
  have g1 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.n) enc2 encNat Bs2 :=
    (g 1).of_enc_eq fun _ => rfl
  have g2 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.m) enc2 encNat Bs2 :=
    (g 2).of_enc_eq fun _ => rfl
  have g3 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.bIn) enc2 encNat Bs2 :=
    (g 3).of_enc_eq fun _ => rfl
  have g5 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.mhi) enc2 encNat Bs2 :=
    (g 5).of_enc_eq fun _ => rfl
  have g6 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.bShiftPow)
      enc2 encNat Bs2 := (g 6).of_enc_eq fun _ => rfl
  have g7 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.bStep) enc2 encNat Bs2 :=
    (g 7).of_enc_eq fun _ => rfl
  have g9 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.e) enc2 encNat Bs2 :=
    (g 9).of_enc_eq fun _ => rfl
  have g10 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.lo) enc2 encNat Bs2 :=
    (g 10).of_enc_eq fun _ => rfl
  have g11 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.hi) enc2 encNat Bs2 :=
    (g 11).of_enc_eq fun _ => rfl
  have g12 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.w0) enc2 encNat Bs2 :=
    (g 12).of_enc_eq fun _ => rfl
  have g16 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.retPhase)
      enc2 encNat Bs2 := (g 16).of_enc_eq fun _ => rfl
  have hbIdx := budget_natSucc (ComputableInSpace.budget_natLog2 (budget_natSucc g2))
  have hbCat := budget_natSucc hbIdx
  have hbShift := budget_natSucc (budget_natAdd hbCat hbIdx)
  have heHi := budget_natAdd (budget_natAdd hbIdx g3) hbShift
  let patch := mkPspacePatch hs
  match ph with
  | 0 =>
    have hT := patch [⟨1, _, budget_natSucc g1⟩]
    have hF := patch [⟨0, _, cN 1⟩, ⟨2, _, budget_comp_linear hmFn g1⟩,
      ⟨3, _, budget_comp_linear hbInFn g1⟩, ⟨4, _, budget_comp_linear hsFn g1⟩,
      ⟨5, _, cN 1⟩, ⟨6, _, cN 1⟩, ⟨7, _, cN 1⟩, ⟨13, _, cN 0⟩]
    exact (budget_ite hsome hT hF).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch]; cases p.2 <;> rfl
  | 1 =>
    have hSh := budget_ite (budget_natLt g13 hbShift) (budget_natMul (cN 2) g6) g6
    have hSt := budget_ite (budget_natLt g13 (budget_natAdd g3 hbIdx)) (budget_natMul (cN 2) g7) g7
    have hT := patch [⟨5, _, budget_natMul (cN 2) g5⟩, ⟨6, _, hSh⟩, ⟨7, _, hSt⟩,
      ⟨13, _, budget_natSucc g13⟩]
    have hF := patch [⟨0, _, cN 2⟩]
    exact (budget_ite (budget_natLt g13 heHi) hT hF).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch, srchEHi_eq, srchBShift_eq, srchBCat_eq, srchBIdx_eq]
      by_cases h1 : p.1.idx < Nat.log2 (p.1.m + 1) + 1 + p.1.bIn +
          (Nat.log2 (p.1.m + 1) + 1 + 1 + (Nat.log2 (p.1.m + 1) + 1) + 1)
      · simp only [h1, decide_true, ↓reduceIte]
        by_cases h2 : p.1.idx < Nat.log2 (p.1.m + 1) + 1 + 1 + (Nat.log2 (p.1.m + 1) + 1) + 1 <;>
          by_cases h3 : p.1.idx < p.1.bIn + (Nat.log2 (p.1.m + 1) + 1) <;>
          simp [h2, h3, applyUpds, PspaceSrchSt.toList_eq]
      · simp [h1, applyUpds, PspaceSrchSt.toList_eq]
  | 2 =>
    have h25 := patch [⟨0, _, cN 25⟩]
    have h3 := patch [⟨0, _, cN 3⟩, ⟨8, _, cN 0⟩]
    have h99 := patch [⟨0, _, cN 99⟩]
    exact (budget_ite (budget_natEq hrb (cN 1))
      (budget_ite (budget_natEq g2 (cN 0)) h25 h3) h99).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch]
      cases p.2 with
      | none => simp [applyUpds, PspaceSrchSt.toList_eq]
      | some b => cases b <;> by_cases hm0 : p.1.m = 0 <;>
          simp [hm0, applyUpds, PspaceSrchSt.toList_eq]
  | 3 =>
    exact (patch [⟨0, _, cN 4⟩, ⟨10, _, cN 0⟩, ⟨11, _, budget_natPred g5⟩,
      ⟨16, _, cN 5⟩, ⟨17, _, cN 0⟩]).of_enc_eq fun _ => rfl
  | 4 =>
    have hmid := budget_natDiv (budget_natAdd g10 g11) (cN 2)
    have hT := budget_ite (budget_natEq hrb (cN 1))
      (patch [⟨11, _, hmid⟩]) (patch [⟨10, _, budget_natSucc hmid⟩])
    have hF := patch [⟨0, _, g16⟩]
    exact (budget_ite (budget_natLt g10 g11) hT hF).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch]
      by_cases h1 : p.1.lo < p.1.hi
      · simp only [h1, decide_true, ↓reduceIte]; cases p.2 with
        | none => simp [applyUpds, PspaceSrchSt.toList_eq]
        | some b => cases b <;> simp [applyUpds, PspaceSrchSt.toList_eq]
      · simp [h1, applyUpds, PspaceSrchSt.toList_eq]
  | 5 =>
    exact (patch [⟨0, _, cN 6⟩, ⟨9, _, cN 0⟩, ⟨12, _, g10⟩]).of_enc_eq fun _ => rfl
  | 6 =>
    have h7 := patch [⟨0, _, cN 7⟩, ⟨13, _, cN 0⟩, ⟨14, _, cN 0⟩, ⟨15, _, cN 1⟩]
    have he1 := patch [⟨9, _, budget_natSucc g9⟩]
    have h13 := patch [⟨0, _, cN 13⟩, ⟨9, _, cN 0⟩]
    exact (budget_ite (budget_natLt g9 g2) (budget_ite (budget_natEq hrb (cN 1)) h7 he1)
      h13).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch]
      by_cases h1 : p.1.e < p.1.m
      · simp only [h1, decide_true, ↓reduceIte]; cases p.2 with
        | none => simp [applyUpds, PspaceSrchSt.toList_eq]
        | some b => cases b <;> simp [applyUpds, PspaceSrchSt.toList_eq]
      · simp [h1, applyUpds, PspaceSrchSt.toList_eq]
  | 7 =>
    have hT := patch [⟨13, _, budget_natSucc g13⟩,
      ⟨14, _, budget_natAdd g14 (budget_natMul hrb g15)⟩, ⟨15, _, budget_natMul (cN 2) g15⟩]
    have hF := patch [⟨0, _, cN 8⟩, ⟨13, _, cN 0⟩, ⟨14, _, budget_natSucc g14⟩, ⟨15, _, g6⟩]
    exact (budget_ite (budget_natLt g13 hbCat) hT hF).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch, srchBCat_eq, srchBIdx_eq]
      by_cases h1 : p.1.idx < Nat.log2 (p.1.m + 1) + 1 + 1 <;>
        simp [h1, applyUpds, PspaceSrchSt.toList_eq]
  | 8 =>
    have hT := patch [⟨13, _, budget_natSucc g13⟩,
      ⟨14, _, budget_natAdd g14 (budget_natMul hrb g15)⟩, ⟨15, _, budget_natMul (cN 2) g15⟩]
    have h9 := patch [⟨0, _, cN 9⟩]
    have h6 := patch [⟨0, _, cN 6⟩, ⟨9, _, budget_natSucc g9⟩]
    exact (budget_ite (budget_natLt g13 g3) hT
      (budget_ite (budget_natLt g14 (budget_natSucc g12)) h9 h6)).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch]
      by_cases h1 : p.1.idx < p.1.bIn
      · simp [h1, applyUpds, PspaceSrchSt.toList_eq]
      · by_cases h2 : p.1.acc ≤ p.1.w0 <;>
          simp [h1, h2, Nat.lt_succ_iff, applyUpds, PspaceSrchSt.toList_eq]
  | 9 =>
    have h10 := patch [⟨0, _, cN 10⟩, ⟨13, _, cN 0⟩]
    have h6 := patch [⟨0, _, cN 6⟩, ⟨9, _, budget_natSucc g9⟩]
    exact (budget_ite (budget_natEq hrb (cN 1)) h10 h6).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch]; cases p.2 with
      | none => simp [applyUpds, PspaceSrchSt.toList_eq]
      | some b => cases b <;> simp [applyUpds, PspaceSrchSt.toList_eq]
  | _ + 10 => exact absurd hph (by omega)

private theorem pspaceNextBranch_10_19_inSpace {k : ℕ} {spec : PspaceTmSpec k}
    {mFn bInFn sFn : ℕ → ℕ} (ph : ℕ) (hph1 : 10 ≤ ph) (hph2 : ph < 20) :
    ComputableInSpace (pspaceNextBranch k spec mFn bInFn sFn ph)
      (encPair encPspaceSrchSt (encOption encBool)) encPspaceSrchSt
      (fun p => (encPair encPspaceSrchSt (encOption encBool) p).length) := by
  let enc2 := encPair encPspaceSrchSt (encOption encBool)
  let Bs2 : PspaceSrchSt × Option Bool → ℕ := fun p => (enc2 p).length
  obtain ⟨hs, hrep, hrb, g, g13, g14, g15⟩ := pspaceNext_base_inSpace
  have cN := fun v : ℕ => budget_const (encIn := enc2) (encB := encNat) (Bs := Bs2) v
  have g2 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.m) enc2 encNat Bs2 :=
    (g 2).of_enc_eq fun _ => rfl
  have g4 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.sVal) enc2 encNat Bs2 :=
    (g 4).of_enc_eq fun _ => rfl
  have g5 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.mhi) enc2 encNat Bs2 :=
    (g 5).of_enc_eq fun _ => rfl
  have g6 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.bShiftPow)
      enc2 encNat Bs2 := (g 6).of_enc_eq fun _ => rfl
  have g8 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.blk) enc2 encNat Bs2 :=
    (g 8).of_enc_eq fun _ => rfl
  have g9 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.e) enc2 encNat Bs2 :=
    (g 9).of_enc_eq fun _ => rfl
  have g10 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.lo) enc2 encNat Bs2 :=
    (g 10).of_enc_eq fun _ => rfl
  have g12 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.w0) enc2 encNat Bs2 :=
    (g 12).of_enc_eq fun _ => rfl
  have hbIdx := budget_natSucc (ComputableInSpace.budget_natLog2 (budget_natSucc g2))
  have hbCat := budget_natSucc hbIdx
  have hW := budget_natSucc (budget_natMul (cN 2) g4)
  have hnBlks := budget_natAdd (budget_natMul (cN 2) g2) (budget_natMul (cN (2 * k)) hW)
  let patch := mkPspacePatch hs
  match ph with
  | 10 =>
    have hc10 := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 && q.2)
      (budget_prod (budget_natLt g9 (budget_natPred g2)) (budget_natLt g13 hbCat))
    have h11 := patch [⟨0, _, cN 11⟩, ⟨10, _, hrb⟩]
    have h12 := patch [⟨0, _, cN 12⟩, ⟨13, _, cN 0⟩, ⟨14, _, g9⟩]
    exact (budget_ite hc10 h11 h12).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch, srchBCat_eq, srchBIdx_eq]
      by_cases h1 : p.1.e < p.1.m - 1 <;>
        by_cases h2 : p.1.idx < Nat.log2 (p.1.m + 1) + 1 + 1 <;>
        simp [h1, h2, applyUpds, PspaceSrchSt.toList_eq]
  | 11 =>
    exact (patch [⟨0, _, cN 10⟩, ⟨13, _, budget_natSucc g13⟩]).of_enc_eq fun _ => rfl
  | 12 =>
    have hL := patch [⟨13, _, budget_natSucc g13⟩, ⟨14, _, budget_natDiv g14 (cN 2)⟩]
    have h3 := patch [⟨0, _, cN 3⟩, ⟨8, _, budget_natSucc g8⟩]
    have h20 := patch [⟨0, _, cN 20⟩, ⟨8, _, budget_natSucc g8⟩, ⟨13, _, cN 0⟩,
      ⟨18, _, cN 0⟩, ⟨19, _, cN 0⟩]
    exact (budget_ite (budget_natLt g13 hbIdx) hL
      (budget_ite (budget_natLt (budget_natSucc g8) hnBlks) h3 h20)).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch, pspaceNBlks_eq, srchBIdx_eq]
      by_cases h1 : p.1.idx < Nat.log2 (p.1.m + 1) + 1
      · simp [h1, applyUpds, PspaceSrchSt.toList_eq]
      · by_cases h2 : p.1.blk + 1 < 2 * p.1.m + 2 * k * (2 * p.1.sVal + 1) <;>
          simp [h1, h2, applyUpds, PspaceSrchSt.toList_eq]
  | 13 =>
    have hlo14 := budget_ite (budget_natEq hrb (cN 1)) (cN 0) (cN 1)
    have h14 := patch [⟨0, _, cN 14⟩, ⟨10, _, hlo14⟩]
    have h15 := patch [⟨0, _, cN 15⟩]
    exact (budget_ite (budget_natLt g9 g2) h14 h15).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch]
      by_cases h1 : p.1.e < p.1.m
      · simp only [h1, decide_true, ↓reduceIte]; cases hp2 : p.2 with
        | none => simp [hp2, applyUpds, PspaceSrchSt.toList_eq]
        | some b => cases b <;> simp [hp2, applyUpds, PspaceSrchSt.toList_eq]
      · simp [h1, applyUpds, PspaceSrchSt.toList_eq]
  | 14 =>
    exact (patch [⟨0, _, cN 13⟩, ⟨9, _, budget_natSucc g9⟩]).of_enc_eq fun _ => rfl
  | 15 =>
    have h99 := patch [⟨0, _, cN 99⟩]
    have h16 := patch [⟨0, _, cN 16⟩, ⟨8, _, budget_natPred g8⟩, ⟨13, _, cN 0⟩,
      ⟨14, _, cN 0⟩, ⟨15, _, cN 1⟩]
    exact (budget_ite (budget_natEq g8 (cN 0)) h99 h16).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch]
      by_cases h1 : p.1.blk = 0 <;> simp [h1, applyUpds, PspaceSrchSt.toList_eq]
  | 16 =>
    have hL := patch [⟨13, _, budget_natSucc g13⟩,
      ⟨14, _, budget_natAdd g14 (budget_natMul hrb g15)⟩, ⟨15, _, budget_natMul (cN 2) g15⟩]
    have h4 := patch [⟨0, _, cN 4⟩, ⟨9, _, g14⟩, ⟨10, _, cN 0⟩, ⟨11, _, budget_natPred g5⟩,
      ⟨16, _, cN 17⟩, ⟨17, _, cN 3⟩]
    exact (budget_ite (budget_natLt g13 hbIdx) hL h4).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch, srchBIdx_eq]
      by_cases h1 : p.1.idx < Nat.log2 (p.1.m + 1) + 1 <;>
        simp [h1, applyUpds, PspaceSrchSt.toList_eq]
  | 17 =>
    exact (patch [⟨0, _, cN 4⟩, ⟨10, _, cN 0⟩, ⟨11, _, budget_natPred g5⟩, ⟨12, _, g10⟩,
      ⟨16, _, cN 18⟩, ⟨17, _, cN 2⟩]).of_enc_eq fun _ => rfl
  | 18 =>
    exact (patch [⟨0, _, cN 19⟩, ⟨13, _, cN 0⟩,
      ⟨14, _, budget_natPred (budget_natMod (budget_natSub g12 g10) g6)⟩]).of_enc_eq fun _ => rfl
  | 19 =>
    have hc19 := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 && q.2)
      (budget_prod (budget_natLt g9 (budget_natPred g2)) (budget_natLt g13 hbCat))
    have h40 := patch [⟨0, _, cN 40⟩, ⟨10, _, hrb⟩]
    have h41 := patch [⟨0, _, cN 41⟩, ⟨13, _, cN 0⟩]
    exact (budget_ite hc19 h40 h41).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch, srchBCat_eq, srchBIdx_eq]
      by_cases h1 : p.1.e < p.1.m - 1 <;>
        by_cases h2 : p.1.idx < Nat.log2 (p.1.m + 1) + 1 + 1 <;>
        simp [h1, h2, applyUpds, PspaceSrchSt.toList_eq]
  | _ + 20 => exact absurd hph2 (by omega)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => exact absurd hph1 (by omega)

private theorem pspaceNextBranch_20_30_inSpace {k : ℕ} {spec : PspaceTmSpec k}
    {mFn bInFn sFn : ℕ → ℕ}
    (htr1 : ComputableInSpace spec.trNextSt encNat encNat (fun n => (encNat n).length))
    (htr2 : ComputableInSpace spec.trInDir encNat encNat (fun n => (encNat n).length))
    (htr3 : ComputableInSpace spec.trOut encNat encNat (fun n => (encNat n).length))
    (htr4 : ComputableInSpace spec.trWritePack encNat encNat (fun n => (encNat n).length))
    (htr5 : ComputableInSpace spec.trDirPack encNat encNat (fun n => (encNat n).length))
    (ph : ℕ) (hph1 : 20 ≤ ph) (hph2 : ph < 31) :
    ComputableInSpace (pspaceNextBranch k spec mFn bInFn sFn ph)
      (encPair encPspaceSrchSt (encOption encBool)) encPspaceSrchSt
      (fun p => (encPair encPspaceSrchSt (encOption encBool) p).length) := by
  let enc2 := encPair encPspaceSrchSt (encOption encBool)
  let Bs2 : PspaceSrchSt × Option Bool → ℕ := fun p => (enc2 p).length
  obtain ⟨hs, hrep, hrb, g, g13, _, g15⟩ := pspaceNext_base_inSpace
  have cN := fun v : ℕ => budget_const (encIn := enc2) (encB := encNat) (Bs := Bs2) v
  have g1 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.n) enc2 encNat Bs2 :=
    (g 1).of_enc_eq fun _ => rfl
  have g2 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.m) enc2 encNat Bs2 :=
    (g 2).of_enc_eq fun _ => rfl
  have g4 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.sVal) enc2 encNat Bs2 :=
    (g 4).of_enc_eq fun _ => rfl
  have g10 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.lo) enc2 encNat Bs2 :=
    (g 10).of_enc_eq fun _ => rfl
  have g20 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.tmSt) enc2 encNat Bs2 :=
    (g 20).of_enc_eq fun _ => rfl
  have g21 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.tmInPos)
      enc2 encNat Bs2 := (g 21).of_enc_eq fun _ => rfl
  have g22 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.tmOut) enc2 encNat Bs2 :=
    (g 22).of_enc_eq fun _ => rfl
  have g23 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.inSym) enc2 encNat Bs2 :=
    (g 23).of_enc_eq fun _ => rfl
  have g24 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.headPack)
      enc2 encNat Bs2 := (g 24).of_enc_eq fun _ => rfl
  have g25 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.symPack)
      enc2 encNat Bs2 := (g 25).of_enc_eq fun _ => rfl
  have g26 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.wPack) enc2 encNat Bs2 :=
    (g 26).of_enc_eq fun _ => rfl
  have g27 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.dPack) enc2 encNat Bs2 :=
    (g 27).of_enc_eq fun _ => rfl
  have g28 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.powW) enc2 encNat Bs2 :=
    (g 28).of_enc_eq fun _ => rfl
  have g29 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.tIdx) enc2 encNat Bs2 :=
    (g 29).of_enc_eq fun _ => rfl
  have hW := budget_natSucc (budget_natMul (cN 2) g4)
  let patch := mkPspacePatch hs
  match ph with
  | 20 =>
    have hL := patch [⟨13, _, budget_natSucc g13⟩]
    have hE := patch [⟨0, _, cN 21⟩, ⟨24, _, cN 0⟩, ⟨29, _, cN 0⟩]
    exact (budget_ite (budget_natLt g13 (budget_natMul (cN (2 * k)) hW)) hL hE).of_enc_eq
      fun p => by
      dsimp only [pspaceNextBranch]
      by_cases h1 : p.1.idx < 2 * k * (2 * p.1.sVal + 1) <;>
        simp [h1, applyUpds, PspaceSrchSt.toList_eq]
  | 21 =>
    have hL := patch [⟨24, _, budget_natAdd (budget_natMul g24 hW) g4⟩, ⟨29, _, budget_natSucc g29⟩]
    have hE := patch [⟨0, _, cN 22⟩, ⟨20, _, cN spec.q0⟩, ⟨21, _, cN 1⟩, ⟨22, _, cN 0⟩]
    exact (budget_ite (budget_natLt g29 (cN k)) hL hE).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch]
      by_cases h1 : p.1.tIdx < k <;> simp [h1, applyUpds, PspaceSrchSt.toList_eq]
  | 22 =>
    have hH := patch [⟨0, _, cN 30⟩, ⟨9, _, cN 0⟩, ⟨14, _, cN 0⟩]
    have h2n := budget_natMul (cN 2) g1
    have hlim := budget_natAdd (budget_natAdd h2n (cN 2)) g2
    have hbd := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 || q.2)
      (budget_prod (budget_natEq g21 (cN 0)) (budget_natLt hlim (budget_natSucc g21)))
    have hbd' : ComputableInSpace
        (fun p : PspaceSrchSt × Option Bool =>
          decide (p.1.tmInPos = 0 ∨ 2 * p.1.n + 2 + p.1.m ≤ p.1.tmInPos)) enc2 encBool Bs2 :=
      hbd.of_enc_eq fun p => by simp
    have hp := budget_natPred g21
    have hrb21 := budget_ite (budget_natEq hrb (cN 1)) (cN 2) (cN 1)
    have hinS := budget_ite hbd' (cN 0)
      (budget_ite (budget_natLt hp h2n)
        (budget_ite (budget_natEq (budget_natMod hp (cN 2)) (cN 0)) (cN 2) hrb21)
        (budget_ite (budget_natEq hp h2n) (cN 1) hrb21))
    have hN := patch [⟨0, _, cN 23⟩, ⟨15, _, cN 1⟩, ⟨23, _, hinS⟩,
      ⟨25, _, cN 0⟩, ⟨28, _, cN 1⟩, ⟨29, _, cN 0⟩]
    exact (budget_ite (budget_natEq g20 (cN spec.nSt)) hH hN).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch]
      by_cases h1 : p.1.tmSt = spec.nSt
      · simp [h1, applyUpds, PspaceSrchSt.toList_eq]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : p.1.tmInPos = 0 ∨ 2 * p.1.n + 2 + p.1.m ≤ p.1.tmInPos
        · simp [h2, applyUpds, PspaceSrchSt.toList_eq]
        · by_cases h3 : p.1.tmInPos - 1 < 2 * p.1.n
          · by_cases h4 : (p.1.tmInPos - 1) % 2 = 0
            · simp [h2, h3, h4, applyUpds, PspaceSrchSt.toList_eq]
            · cases hp2 : p.2 with
              | none => simp [h2, h3, h4, hp2, applyUpds, PspaceSrchSt.toList_eq]
              | some b => cases b <;> simp [h2, h3, h4, hp2, applyUpds, PspaceSrchSt.toList_eq]
          · by_cases h4 : p.1.tmInPos - 1 = 2 * p.1.n
            · simp [h2, h4, applyUpds, PspaceSrchSt.toList_eq]
            · cases hp2 : p.2 with
              | none => simp [h2, h3, h4, hp2, applyUpds, PspaceSrchSt.toList_eq]
              | some b => cases b <;> simp [h2, h3, h4, hp2, applyUpds, PspaceSrchSt.toList_eq]
  | 23 =>
    have hL := patch [⟨0, _, cN 24⟩, ⟨10, _, hrb⟩]
    have hkey := budget_natAdd (budget_natMul (budget_natAdd (budget_natMul g20 (cN 3)) g23)
      (cN (3 ^ k))) g25
    have hdir := budget_comp_linear htr2 hkey
    have hinLen := budget_natAdd (budget_natSucc (budget_natMul (cN 2) g1)) g2
    have hmv := budget_ite (budget_natEq hdir (cN 0))
      (budget_ite (budget_natLt (cN 0) g21) (budget_natPred g21) (cN 0))
      (budget_ite (budget_natEq hdir (cN 2))
        (budget_ite (budget_natLt g21 (budget_natSucc hinLen)) (budget_natSucc g21)
          (budget_natSucc hinLen))
        g21)
    have houtC := budget_comp_linear htr3 hkey
    have hout := budget_ite (budget_natEq houtC (cN 0)) g22
      (budget_ite (budget_natEq g22 (cN 0)) houtC (cN 3))
    let keyFn : PspaceSrchSt × Option Bool → ℕ :=
      fun p => (p.1.tmSt * 3 + p.1.inSym) * 3 ^ k + p.1.symPack
    let mvFn : PspaceSrchSt × Option Bool → ℕ := fun p =>
      moveInPosNat (2 * p.1.n + 1 + p.1.m) p.1.tmInPos (spec.trInDir (keyFn p))
    let outFn : PspaceSrchSt × Option Bool → ℕ := fun p =>
      updateTmOut p.1.tmOut (spec.trOut (keyFn p))
    have hmv' : ComputableInSpace mvFn enc2 encNat Bs2 := hmv.of_enc_eq fun p => by
      dsimp only [mvFn, keyFn, moveInPosNat_apply]; simp only [decide_eq_true_eq]
    have hout' : ComputableInSpace outFn enc2 encNat Bs2 := hout.of_enc_eq fun p => by
      dsimp only [outFn, keyFn, updateTmOut_apply]; simp only [decide_eq_true_eq]
    have hE := patch [⟨0, _, cN 28⟩, ⟨20, _, budget_comp_linear htr1 hkey⟩, ⟨21, _, hmv'⟩,
      ⟨22, _, hout'⟩, ⟨26, _, budget_comp_linear htr4 hkey⟩,
      ⟨27, _, budget_comp_linear htr5 hkey⟩, ⟨28, _, cN 1⟩, ⟨29, _, cN 0⟩]
    exact (budget_ite (budget_natLt g29 (cN k)) hL hE).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch, keyFn, mvFn, outFn]
      by_cases h1 : p.1.tIdx < k <;> simp [h1, applyUpds, PspaceSrchSt.toList_eq]
  | 24 =>
    have hcs := budget_ite (budget_natEq g10 (cN 0)) (cN 0)
      (budget_ite (budget_natEq hrb (cN 0)) (cN 1) (cN 2))
    let csFn : PspaceSrchSt × Option Bool → ℕ := fun p =>
      if p.1.lo = 0 then 0 else if (if p.2.getD false then 1 else 0) = 0 then 1 else 2
    have hcs' : ComputableInSpace csFn enc2 encNat Bs2 := hcs.of_enc_eq fun p => by
      dsimp only [csFn]; simp only [decide_eq_true_eq]
    exact (patch [⟨0, _, cN 23⟩, ⟨15, _, budget_natMul (cN 3) g15⟩,
      ⟨25, _, budget_natAdd g25 (budget_natMul hcs' g15)⟩,
      ⟨28, _, budget_natMul g28 hW⟩, ⟨29, _, budget_natSucc g29⟩]).of_enc_eq fun _ => rfl
  | 25 => exact (patch [⟨0, _, cN 99⟩]).of_enc_eq fun _ => rfl
  | 26 | 27 => exact hs.of_enc_eq fun _ => rfl
  | 28 =>
    exact (budget_ite (budget_natLt g29 (cN k))
      (patch [⟨0, _, cN 29⟩]) (patch [⟨0, _, cN 22⟩])).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch]
      by_cases h1 : p.1.tIdx < k <;> simp [h1, applyUpds, PspaceSrchSt.toList_eq]
  | 29 =>
    have hpos := budget_natMod (budget_natDiv g24 g28) hW
    have hdc := budget_natMod g27 (cN 3)
    have hnp := budget_ite (budget_natEq hdc (cN 0)) (budget_natPred hpos)
      (budget_ite (budget_natEq hdc (cN 2)) (budget_natSucc hpos) hpos)
    have hhp' := budget_natAdd (budget_natSub g24 (budget_natMul hpos g28))
      (budget_natMul hnp g28)
    let hpFn : PspaceSrchSt × Option Bool → ℕ := fun p =>
      let W := 2 * p.1.sVal + 1
      let pos := p.1.headPack / p.1.powW % W
      let dc := p.1.dPack % 3
      let newPos := if dc = 0 then pos - 1 else if dc = 2 then pos + 1 else pos
      p.1.headPack - pos * p.1.powW + newPos * p.1.powW
    have hhp'' : ComputableInSpace hpFn enc2 encNat Bs2 := hhp'.of_enc_eq fun p => by
      dsimp only [hpFn]; simp only [decide_eq_true_eq]
    exact (patch [⟨0, _, cN 28⟩, ⟨24, _, hhp''⟩, ⟨26, _, budget_natDiv g26 (cN 4)⟩,
      ⟨27, _, budget_natDiv g27 (cN 3)⟩, ⟨28, _, budget_natMul g28 hW⟩,
      ⟨29, _, budget_natSucc g29⟩]).of_enc_eq fun _ => rfl
  | 30 =>
    have h31 := patch [⟨0, _, cN 31⟩, ⟨9, _, cN 0⟩, ⟨14, _, cN 0⟩]
    have h35 := patch [⟨0, _, cN 35⟩, ⟨13, _, cN 0⟩]
    exact (budget_ite (budget_natEq g22 (cN 2)) h31 h35).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch]
      by_cases h1 : p.1.tmOut = 2 <;> simp [h1, applyUpds, PspaceSrchSt.toList_eq]
  | _ + 31 => exact absurd hph2 (by omega)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 =>
    exact absurd hph1 (by omega)

private theorem pspaceNextBranch_31_41_inSpace {k : ℕ} {spec : PspaceTmSpec k}
    {mFn bInFn sFn : ℕ → ℕ} (ph : ℕ) (hph1 : 31 ≤ ph) (hph2 : ph < 42) :
    ComputableInSpace (pspaceNextBranch k spec mFn bInFn sFn ph)
      (encPair encPspaceSrchSt (encOption encBool)) encPspaceSrchSt
      (fun p => (encPair encPspaceSrchSt (encOption encBool) p).length) := by
  let enc2 := encPair encPspaceSrchSt (encOption encBool)
  let Bs2 : PspaceSrchSt × Option Bool → ℕ := fun p => (enc2 p).length
  obtain ⟨hs, hrep, hrb, g, g13, g14, g15⟩ := pspaceNext_base_inSpace
  have cN := fun v : ℕ => budget_const (encIn := enc2) (encB := encNat) (Bs := Bs2) v
  have g2 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.m) enc2 encNat Bs2 :=
    (g 2).of_enc_eq fun _ => rfl
  have g3 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.bIn) enc2 encNat Bs2 :=
    (g 3).of_enc_eq fun _ => rfl
  have g9 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.e) enc2 encNat Bs2 :=
    (g 9).of_enc_eq fun _ => rfl
  have g10 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.lo) enc2 encNat Bs2 :=
    (g 10).of_enc_eq fun _ => rfl
  have g18 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.hasBest)
      enc2 encNat Bs2 := (g 18).of_enc_eq fun _ => rfl
  have g19 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.bestW) enc2 encNat Bs2 :=
    (g 19).of_enc_eq fun _ => rfl
  have hbCat :=
    budget_natSucc (budget_natSucc (ComputableInSpace.budget_natLog2 (budget_natSucc g2)))
  let patch := mkPspacePatch hs
  match ph with
  | 31 =>
    have h32 := patch [⟨0, _, cN 32⟩, ⟨13, _, cN 0⟩, ⟨15, _, cN 1⟩]
    have he1 := patch [⟨9, _, budget_natSucc g9⟩]
    have hlt := budget_ite (budget_natEq hrb (cN 1)) h32 he1
    have hbetter := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 || q.2)
      (budget_prod (budget_natEq g18 (cN 0)) (budget_natLt g14 g19))
    have h33 := patch [⟨0, _, cN 33⟩, ⟨13, _, cN 0⟩, ⟨18, _, cN 1⟩, ⟨19, _, g14⟩]
    have h35 := patch [⟨0, _, cN 35⟩, ⟨13, _, cN 0⟩]
    exact (budget_ite (budget_natLt g9 g2) hlt (budget_ite hbetter h33 h35)).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch]
      by_cases h1 : p.1.e < p.1.m
      · simp only [h1, decide_true, ↓reduceIte]; cases p.2 with
        | none => simp [applyUpds, PspaceSrchSt.toList_eq]
        | some b => cases b <;> simp [applyUpds, PspaceSrchSt.toList_eq]
      · by_cases h2 : p.1.hasBest = 0 ∨ p.1.acc < p.1.bestW <;>
          simp [h1, h2, applyUpds, PspaceSrchSt.toList_eq]
  | 32 =>
    have hL := patch [⟨13, _, budget_natSucc g13⟩,
      ⟨14, _, budget_natAdd g14 (budget_natMul hrb g15)⟩, ⟨15, _, budget_natMul (cN 2) g15⟩]
    have hE := patch [⟨0, _, cN 31⟩, ⟨9, _, budget_natSucc g9⟩]
    exact (budget_ite (budget_natLt g13 g3) hL hE).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch]
      by_cases h1 : p.1.idx < p.1.bIn <;> simp [h1, applyUpds, PspaceSrchSt.toList_eq]
  | 33 =>
    have h34 := patch [⟨0, _, cN 34⟩, ⟨10, _, hrb⟩]
    have h35 := patch [⟨0, _, cN 35⟩, ⟨13, _, cN 0⟩]
    exact (budget_ite (budget_natLt g13 g2) h34 h35).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch]
      by_cases h1 : p.1.idx < p.1.m <;> simp [h1, applyUpds, PspaceSrchSt.toList_eq]
  | 34 =>
    exact (patch [⟨0, _, cN 33⟩, ⟨13, _, budget_natSucc g13⟩]).of_enc_eq fun _ => rfl
  | 35 =>
    have h36 := patch [⟨0, _, cN 36⟩, ⟨10, _, hrb⟩]
    have h37 := patch [⟨0, _, cN 37⟩]
    exact (budget_ite (budget_natLt g13 g2) h36 h37).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch]
      by_cases h1 : p.1.idx < p.1.m <;> simp [h1, applyUpds, PspaceSrchSt.toList_eq]
  | 36 =>
    have h35 := patch [⟨0, _, cN 35⟩, ⟨13, _, budget_natSucc g13⟩]
    have h20 := patch [⟨0, _, cN 20⟩, ⟨13, _, cN 0⟩]
    exact (budget_ite (budget_natEq g10 (cN 1)) h35 h20).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch]
      by_cases h1 : p.1.lo = 1 <;> simp [h1, applyUpds, PspaceSrchSt.toList_eq]
  | 37 =>
    exact (patch [⟨0, _, cN 38⟩, ⟨13, _, cN 0⟩]).of_enc_eq fun _ => rfl
  | 38 =>
    have h39 := patch [⟨0, _, cN 39⟩, ⟨10, _, hrb⟩]
    have h15 := patch [⟨0, _, cN 15⟩]
    exact (budget_ite (budget_natLt g13 g2) h39 h15).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch]
      by_cases h1 : p.1.idx < p.1.m <;> simp [h1, applyUpds, PspaceSrchSt.toList_eq]
  | 39 =>
    exact (patch [⟨0, _, cN 38⟩, ⟨13, _, budget_natSucc g13⟩]).of_enc_eq fun _ => rfl
  | 40 =>
    exact (patch [⟨0, _, cN 19⟩, ⟨13, _, budget_natSucc g13⟩]).of_enc_eq fun _ => rfl
  | 41 =>
    have hL := patch [⟨13, _, budget_natSucc g13⟩, ⟨14, _, budget_natDiv g14 (cN 2)⟩]
    have h15 := patch [⟨0, _, cN 15⟩]
    exact (budget_ite (budget_natLt g13 hbCat) hL h15).of_enc_eq fun p => by
      dsimp only [pspaceNextBranch, srchBCat_eq, srchBIdx_eq]
      by_cases h1 : p.1.idx < Nat.log2 (p.1.m + 1) + 1 + 1 <;>
        simp [h1, applyUpds, PspaceSrchSt.toList_eq]
  | _ + 42 => exact absurd hph2 (by omega)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 =>
    exact absurd hph1 (by omega)

/-- All eight components of `pspaceSearchMachine` are computable in linear space. -/
theorem pspaceSearchMachine_parts_inSpace {k : ℕ} {spec : PspaceTmSpec k} {mFn bInFn sFn : ℕ → ℕ}
    {bitPos : ℕ × ℕ × ℕ → Option ℕ}
    (hmFn : ComputableInSpace mFn encNat encNat (fun n => (encNat n).length))
    (hbInFn : ComputableInSpace bInFn encNat encNat (fun n => (encNat n).length))
    (hsFn : ComputableInSpace sFn encNat encNat (fun n => (encNat n).length))
    (hbp : ComputableInSpace bitPos (encPair encNat (encPair encNat encNat))
      (encOption encNat) (fun p => (encPair encNat (encPair encNat encNat) p).length))
    (htr1 : ComputableInSpace spec.trNextSt encNat encNat (fun n => (encNat n).length))
    (htr2 : ComputableInSpace spec.trInDir encNat encNat (fun n => (encNat n).length))
    (htr3 : ComputableInSpace spec.trOut encNat encNat (fun n => (encNat n).length))
    (htr4 : ComputableInSpace spec.trWritePack encNat encNat (fun n => (encNat n).length))
    (htr5 : ComputableInSpace spec.trDirPack encNat encNat (fun n => (encNat n).length)) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    ComputableInSpace M.stepOp encPspaceSrchSt (encOption encCatOp)
      (fun s => (encPspaceSrchSt s).length) ∧
    ComputableInSpace M.next (encPair encPspaceSrchSt (encOption encBool)) encPspaceSrchSt
      (fun p => (encPair encPspaceSrchSt (encOption encBool) p).length) ∧
    ComputableInSpace M.halted encPspaceSrchSt encBool (fun s => (encPspaceSrchSt s).length) ∧
    ComputableInSpace M.qInit (encPair encPspaceSrchSt encNat) encSearchQSt
      (fun p => (encPair encPspaceSrchSt encNat p).length) ∧
    ComputableInSpace M.qMachine.action encSearchQSt encCatOp (fun r => (encSearchQSt r).length) ∧
    ComputableInSpace M.qMachine.next (encPair encSearchQSt (encOption encBool)) encSearchQSt
      (fun p => (encPair encSearchQSt (encOption encBool) p).length) ∧
    ComputableInSpace M.qMachine.halted encSearchQSt encBool (fun r => (encSearchQSt r).length) ∧
    ComputableInSpace M.qOut encSearchQSt (encOption encBool)
      (fun r => (encSearchQSt r).length) := by
  let Bs1 : PspaceSrchSt → ℕ := fun s => (encPspaceSrchSt s).length
  have hid1 : ComputableInSpace (id : PspaceSrchSt → PspaceSrchSt)
      encPspaceSrchSt encPspaceSrchSt Bs1 :=
    ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
  have hph1 : ComputableInSpace (fun s : PspaceSrchSt => s.phase) encPspaceSrchSt encNat Bs1 :=
    (budget_pspaceSt_field hid1 0).of_enc_eq fun _ => rfl
  have cN1 := fun v : ℕ => budget_const (encIn := encPspaceSrchSt) (encB := encNat) (Bs := Bs1) v
  have hhalt : ComputableInSpace (pspaceSearchMachine k spec mFn bInFn sFn bitPos).halted
      encPspaceSrchSt encBool Bs1 :=
    (budget_natEq hph1 (cN1 99)).of_enc_eq fun _ => rfl
  have hstepOp : ComputableInSpace (pspaceSearchMachine k spec mFn bInFn sFn bitPos).stepOp
      encPspaceSrchSt (encOption encCatOp) Bs1 := by
    have hlo := pspaceStepOp_lo_inSpace (k := k) (spec := spec) (mFn := mFn) (bInFn := bInFn)
      (sFn := sFn) hbp
    have hhi := pspaceStepOp_hi_inSpace (k := k) (spec := spec) hbp
    have hisLo := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 || q.2)
      (budget_prod (budget_natLt hph1 (cN1 20))
        (budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 || q.2)
          (budget_prod (budget_natEq hph1 (cN1 25))
            (budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 || q.2)
              (budget_prod (budget_natEq hph1 (cN1 40)) (budget_natEq hph1 (cN1 41)))))))
    refine (budget_ite hisLo hlo hhi).of_enc_eq fun s => congrArg (encOption encCatOp) ?_
    rw [pspaceSearchMachine_stepOp]
    by_cases h : s.phase < 20 ∨ s.phase = 25 ∨ s.phase = 40 ∨ s.phase = 41
    · simp only [Bool.or_eq_true, decide_eq_true_eq, h, ↓reduceIte]
      rcases h with hlt | h25 | h40 | h41
      · have hne : s.phase ≠ 20 ∧ s.phase ≠ 22 ∧ s.phase ≠ 23 ∧ s.phase ≠ 24 ∧ s.phase ≠ 25 ∧
            s.phase ≠ 28 ∧ s.phase ≠ 29 ∧ s.phase ≠ 31 ∧ s.phase ≠ 32 ∧ s.phase ≠ 33 ∧
            s.phase ≠ 34 ∧ s.phase ≠ 35 ∧ s.phase ≠ 36 ∧ s.phase ≠ 37 ∧ s.phase ≠ 38 ∧
            s.phase ≠ 39 ∧ s.phase ≠ 40 ∧ s.phase ≠ 41 := by omega
        simp only [hne, ↓reduceIte]; rfl
      · simp [h25]
      · simp [h40]
      · simp [h41]
    · simp only [Bool.or_eq_true, decide_eq_true_eq, h, ↓reduceIte]
      have hne : s.phase ≠ 0 ∧ s.phase ≠ 2 ∧ s.phase ≠ 4 ∧ s.phase ≠ 6 ∧ s.phase ≠ 7 ∧
          s.phase ≠ 8 ∧ s.phase ≠ 9 ∧ s.phase ≠ 10 ∧ s.phase ≠ 11 ∧ s.phase ≠ 12 ∧
          s.phase ≠ 13 ∧ s.phase ≠ 14 ∧ s.phase ≠ 16 ∧ s.phase ≠ 19 ∧ s.phase ≠ 25 ∧
          s.phase ≠ 40 ∧ s.phase ≠ 41 := by omega
      simp only [hne, ↓reduceIte]; rfl
  have hnext : ComputableInSpace (pspaceSearchMachine k spec mFn bInFn sFn bitPos).next
      (encPair encPspaceSrchSt (encOption encBool)) encPspaceSrchSt
      (fun p => (encPair encPspaceSrchSt (encOption encBool) p).length) := by
    let enc2 := encPair encPspaceSrchSt (encOption encBool)
    let Bs2 : PspaceSrchSt × Option Bool → ℕ := fun p => (enc2 p).length
    have hs := ComputableInSpace.fst encPspaceSrchSt (encOption encBool)
    have g0 : ComputableInSpace (fun p : PspaceSrchSt × Option Bool => p.1.phase)
        enc2 encNat Bs2 := (budget_pspaceSt_field hs 0).of_enc_eq fun _ => rfl
    have hbr : ∀ ph < 42, ComputableInSpace (pspaceNextBranch k spec mFn bInFn sFn ph)
        enc2 encPspaceSrchSt Bs2 := fun ph hph => by
      by_cases h10 : ph < 10
      · exact pspaceNextBranch_0_9_inSpace hmFn hbInFn hsFn ph h10
      · by_cases h20 : ph < 20
        · exact pspaceNextBranch_10_19_inSpace ph (by omega) h20
        · by_cases h31 : ph < 31
          · exact pspaceNextBranch_20_30_inSpace htr1 htr2 htr3 htr4 htr5 ph (by omega) h31
          · exact pspaceNextBranch_31_41_inSpace ph (by omega) hph
    have hchain : ∀ m ≤ 42,
        ComputableInSpace (fun p : PspaceSrchSt × Option Bool =>
          if p.1.phase < m then pspaceNextBranch k spec mFn bInFn sFn p.1.phase p else p.1)
          enc2 encPspaceSrchSt Bs2 := by
      intro m hm
      induction m with
      | zero => exact hs.of_enc_eq fun p => by simp
      | succ m ih =>
        refine (budget_ite (budget_natEq g0 (budget_const m)) (hbr m (by omega))
          (ih (by omega))).of_enc_eq fun p => congrArg encPspaceSrchSt ?_
        by_cases heq : p.1.phase = m
        · simp [heq]
        · have hiff : p.1.phase < m + 1 ↔ p.1.phase < m := by omega
          simp [heq, hiff]
    refine (hchain 42 le_rfl).of_enc_eq fun p => congrArg encPspaceSrchSt ?_
    unfold pspaceNextBranch; rw [pspaceSearchMachine_next]
    by_cases hlt : p.1.phase < 42
    · simp only [hlt, ↓reduceIte]
      have hcases : p.1.phase = 0 ∨ p.1.phase = 1 ∨ p.1.phase = 2 ∨ p.1.phase = 3 ∨
          p.1.phase = 4 ∨ p.1.phase = 5 ∨ p.1.phase = 6 ∨ p.1.phase = 7 ∨ p.1.phase = 8 ∨
          p.1.phase = 9 ∨ p.1.phase = 10 ∨ p.1.phase = 11 ∨ p.1.phase = 12 ∨ p.1.phase = 13 ∨
          p.1.phase = 14 ∨ p.1.phase = 15 ∨ p.1.phase = 16 ∨ p.1.phase = 17 ∨ p.1.phase = 18 ∨
          p.1.phase = 19 ∨ p.1.phase = 20 ∨ p.1.phase = 21 ∨ p.1.phase = 22 ∨ p.1.phase = 23 ∨
          p.1.phase = 24 ∨ p.1.phase = 25 ∨ p.1.phase = 26 ∨ p.1.phase = 27 ∨ p.1.phase = 28 ∨
          p.1.phase = 29 ∨ p.1.phase = 30 ∨ p.1.phase = 31 ∨ p.1.phase = 32 ∨ p.1.phase = 33 ∨
          p.1.phase = 34 ∨ p.1.phase = 35 ∨ p.1.phase = 36 ∨ p.1.phase = 37 ∨ p.1.phase = 38 ∨
          p.1.phase = 39 ∨ p.1.phase = 40 ∨ p.1.phase = 41 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h <;> simp [h]
    · simp only [hlt, ↓reduceIte]
      have hne : p.1.phase ≠ 0 ∧ p.1.phase ≠ 1 ∧ p.1.phase ≠ 2 ∧ p.1.phase ≠ 3 ∧
          p.1.phase ≠ 4 ∧ p.1.phase ≠ 5 ∧ p.1.phase ≠ 6 ∧ p.1.phase ≠ 7 ∧ p.1.phase ≠ 8 ∧
          p.1.phase ≠ 9 ∧ p.1.phase ≠ 10 ∧ p.1.phase ≠ 11 ∧ p.1.phase ≠ 12 ∧ p.1.phase ≠ 13 ∧
          p.1.phase ≠ 14 ∧ p.1.phase ≠ 15 ∧ p.1.phase ≠ 16 ∧ p.1.phase ≠ 17 ∧ p.1.phase ≠ 18 ∧
          p.1.phase ≠ 19 ∧ p.1.phase ≠ 20 ∧ p.1.phase ≠ 21 ∧ p.1.phase ≠ 22 ∧ p.1.phase ≠ 23 ∧
          p.1.phase ≠ 24 ∧ p.1.phase ≠ 25 ∧ p.1.phase ≠ 28 ∧ p.1.phase ≠ 29 ∧ p.1.phase ≠ 30 ∧
          p.1.phase ≠ 31 ∧ p.1.phase ≠ 32 ∧ p.1.phase ≠ 33 ∧ p.1.phase ≠ 34 ∧ p.1.phase ≠ 35 ∧
          p.1.phase ≠ 36 ∧ p.1.phase ≠ 37 ∧ p.1.phase ≠ 38 ∧ p.1.phase ≠ 39 ∧ p.1.phase ≠ 40 ∧
          p.1.phase ≠ 41 := by omega
      simp [hne]
  have hqInit : ComputableInSpace (pspaceSearchMachine k spec mFn bInFn sFn bitPos).qInit
      (encPair encPspaceSrchSt encNat) encSearchQSt
      (fun p => (encPair encPspaceSrchSt encNat p).length) := by
    have h1 := budget_comp_linear pspaceSrchSt_toQParams_inSpace
      (ComputableInSpace.fst encPspaceSrchSt encNat)
    have h2 := ComputableInSpace.snd encPspaceSrchSt encNat
    exact (budget_comp_linear (searchQInit_inSpace hbp) (budget_prod h1 h2)).of_enc_eq fun _ => rfl
  obtain ⟨hqAct, hqNext, hqHalt, hqOut⟩ := searchQMachine_parts_inSpace
  exact ⟨hstepOp, hnext, hhalt, hqInit, hqAct, hqNext, hqHalt, hqOut⟩

end PspaceMachineInSpace


end Papers.arxiv_2512_09374
