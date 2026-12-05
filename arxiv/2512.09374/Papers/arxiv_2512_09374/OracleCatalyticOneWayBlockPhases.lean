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

public import Papers.arxiv_2512_09374.OracleCatalyticOneWayBlock
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Phase Execution Proofs for the Universal Block-Operation `1way-inplaceFL` Machine

Verifies the four post-load execution phases (`blk_run_insFifo`, `blk_run_phaseA`, `blk_run_del`,
`blk_run_ins`) of `oneWayBlockOpTM` from `OracleCatalyticOneWayBlock`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity


/-- Helper: tape 2 FIFO shift (`insFifoStart` → `.cntScan true true`) when `readPos = writePos + 1`
and `writePos < p`, popping front of `l2` and pushing `z[writePos]` at the back. -/
theorem blk_run_insFifo {aux : List Bool} {p : ℕ}
    (cfg : OneWayInPlaceCfg 3 BlockOpState aux p) (l2 : List Bool) (cap : ℕ)
    (hst : cfg.state = some .insFifoStart)
    (hwp_lt : cfg.writePos.val < p)
    (hrp : cfg.readPos.val = cfg.writePos.val + 1)
    (ht2 : cfg.workTapes 2 = tapeSeg l2)
    (hp2 : cfg.workTapePos 2 = 1)
    (hcap_l2 : l2.length + 1 ≤ cap)
    (hcap : ∀ i : Fin 3, 0 ≤ cfg.workTapePos i ∧ cfg.workTapePos i ≤ cap) :
    let bIn := cfg.ioTape ⟨cfg.writePos.val, hwp_lt⟩
    let bOut := l2.headD bIn
    let l2' := if l2.isEmpty then [] else l2.tail ++ [bIn]
    ∃ t ≤ 2 * l2.length + 3,
      let c := oneWayBlockOpTM.runFrom cfg t
      c.state = some (.cntScan true true) ∧
      c.auxPos = cfg.auxPos ∧
      c.ioTape = Function.update cfg.ioTape ⟨cfg.writePos.val, hwp_lt⟩ bOut ∧
      c.writePos.val = cfg.writePos.val + 1 ∧
      c.readPos.val = cfg.writePos.val + 2 ∧
      c.workTapes = Function.update cfg.workTapes 2 (tapeSeg l2') ∧
      c.workTapePos = cfg.workTapePos ∧
      BlkHeadsIn aux cfg t cap := by
  set bIn := cfg.ioTape ⟨cfg.writePos.val, hwp_lt⟩
  have hrs : cfg.readSymbol = some bIn := by
    dsimp only [OneWayInPlaceCfg.readSymbol_eq]
    have h1 : ¬ cfg.readPos.val ≤ cfg.writePos.val := by omega
    have h2 : cfg.readPos.val ≠ p + 1 := by omega
    simp only [h1, h2, ↓reduceDIte]
    congr 2; ext; dsimp; omega
  cases l2 with
  | nil =>
    refine ⟨1, by omega, ?_⟩
    have h1 : oneWayBlockOpTM.runFrom cfg 1 =
        { cfg with
          state := some (.cntScan true true),
          ioTape := Function.update cfg.ioTape ⟨cfg.writePos.val, hwp_lt⟩ bIn,
          writePos := ⟨cfg.writePos.val + 1, by omega⟩,
          readPos := ⟨cfg.writePos.val + 2, by omega⟩ } := by
      change oneWayBlockOpTM.step cfg = _
      dsimp only [OneWayInPlaceTM.step_eq]; simp only [hst, oneWayBlockOpTM_tr, hrs, ht2, hp2]
      have hnil : tapeSeg ([] : List Bool) 1 = none := by simpa using tapeSeg_end ([] : List Bool)
      rw [hnil]
      dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkNop_eq]
      refine OneWayInPlaceCfg.ext rfl (by simp) (by simp [hwp_lt]) (by ext; simp [hwp_lt])
        (by ext; simp [OneWayInPlaceCfg.clampReadPos_val, hwp_lt, hrp]) rfl
        (by funext i; simp)
    refine ⟨by rw [h1], by rw [h1], by rw [h1]; rfl, by rw [h1], by rw [h1], ?_, by rw [h1], ?_⟩
    · rw [h1]; funext i
      by_cases hi : i = 2
      · subst hi; simp [ht2]
      · simp [Function.update_of_ne hi]
    · exact blkHeadsIn_of_const hcap fun r hr => by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
        · rfl
        · rw [h1]
  | cons b0 tl =>
    -- Step 1: pop `b0`, write `b0` to `ioTape`, advance `readPos`, move tape 2 to `2`.
    set cfg1 : OneWayInPlaceCfg 3 BlockOpState aux p :=
      { cfg with
        state := some (.insFifoGoRight bIn),
        ioTape := Function.update cfg.ioTape ⟨cfg.writePos.val, hwp_lt⟩ b0,
        writePos := ⟨cfg.writePos.val + 1, by omega⟩,
        readPos := ⟨cfg.writePos.val + 2, by omega⟩,
        workTapePos := Function.update cfg.workTapePos 2 2 }
    have hstep1 : oneWayBlockOpTM.runFrom cfg 1 = cfg1 := by
      change oneWayBlockOpTM.step cfg = _
      dsimp only [OneWayInPlaceTM.step_eq]; simp only [hst, oneWayBlockOpTM_tr, hrs, ht2, hp2]
      have hsym : tapeSeg (b0 :: tl) 1 = some b0 := by
        have h := tapeSeg_inner (l := b0 :: tl) (i := 0) (by simp)
        simpa using h
      rw [hsym]
      dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkOne_eq]
      refine OneWayInPlaceCfg.ext rfl (by simp [cfg1]) (by simp [cfg1, hwp_lt])
        (by ext; simp [cfg1, hwp_lt])
        (by ext; simp [cfg1, OneWayInPlaceCfg.clampReadPos_val, hwp_lt, hrp])
        (funext fun i => by dsimp only [cfg1]; split_ifs <;> rfl) (funext fun i => ?_)
      dsimp only [cfg1]
      by_cases hi : i = 2
      · subst hi; simp [hp2]
      · simp [hi]
    -- Step 2: walk right from pos `2` to pos `tl.length + 2`, hit `none`, enter `.insFifoShiftLeft
    -- bIn` at `tl.length + 1`.
    have hgo : ∀ k (hk : k ≤ tl.length),
        oneWayBlockOpTM.runFrom cfg1 k =
          { cfg1 with workTapePos := Function.update cfg.workTapePos 2 ((k : ℤ) + 2) } := by
      intro k hk
      induction k with
      | zero =>
        rw [OneWayInPlaceTM.runFrom_eq, Function.iterate_zero_apply]
        refine OneWayInPlaceCfg.ext rfl rfl rfl rfl rfl rfl (funext fun i => ?_)
        dsimp only [cfg1]
        by_cases hi : i = 2 <;> simp [hi, Function.update_of_ne]
      | succ k ih =>
        rw [OneWayInPlaceTM.runFrom_succ, ih (by omega)]
        dsimp only [OneWayInPlaceTM.step_eq]
        simp only [cfg1, oneWayBlockOpTM_tr]
        have hsym : cfg.workTapes 2 (Function.update cfg.workTapePos 2 ((k : ℤ) + 2) 2) =
            some (tl[k]'(by omega)) := by
          rw [Function.update_self, ht2]
          have h := tapeSeg_inner (l := b0 :: tl) (i := k + 1) (by simp; omega)
          have heq : (((k + 1 : ℕ) : ℤ) + 1) = (k : ℤ) + 2 := by omega
          rw [← heq]
          simpa [List.getElem_cons_succ] using h
        rw [hsym]
        dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkOne_eq]
        refine OneWayInPlaceCfg.ext rfl (by simp) rfl rfl
          (by ext; simp [OneWayInPlaceCfg.clampReadPos_val]; omega)
          (funext fun i => by dsimp only; split_ifs <;> rfl) (funext fun i => ?_)
        dsimp only
        by_cases hi : i = 2
        · subst hi; simp; omega
        · simp [hi]
    set cfg2 : OneWayInPlaceCfg 3 BlockOpState aux p :=
      { cfg1 with
        state := some (.insFifoShiftLeft bIn),
        workTapePos := Function.update cfg.workTapePos 2 ((tl.length : ℤ) + 1) }
    have hstep2 : oneWayBlockOpTM.runFrom cfg1 (tl.length + 1) = cfg2 := by
      rw [OneWayInPlaceTM.runFrom_succ, hgo tl.length le_rfl]
      dsimp only [OneWayInPlaceTM.step_eq]
      simp only [cfg1, oneWayBlockOpTM_tr]
      have hsym : cfg.workTapes 2 (Function.update cfg.workTapePos 2 ((tl.length : ℤ) + 2) 2) =
          none := by
        rw [Function.update_self, ht2]
        have h := tapeSeg_end (b0 :: tl)
        have heq : (((b0 :: tl).length : ℤ) + 1) = (tl.length : ℤ) + 2 := by simp; omega
        rw [← heq]; exact h
      rw [hsym]
      dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkOne_eq]
      refine OneWayInPlaceCfg.ext rfl (by simp [cfg2, cfg1]) rfl rfl
        (by ext; simp [cfg2, cfg1, OneWayInPlaceCfg.clampReadPos_val]; omega)
        (funext fun i => by dsimp only [cfg2, cfg1]; split_ifs <;> rfl) (funext fun i => ?_)
      dsimp only [cfg2, cfg1]
      by_cases hi : i = 2
      · subst hi; simp; omega
      · simp [hi]
    -- Step 3: shift left from `tl.length + 1` down to `1` carrying `bIn`.
    set fullL := b0 :: tl
    set shiftL := tl ++ [bIn]
    have hshift : ∀ r (hr : r ≤ fullL.length),
        let idx := fullL.length - r
        let carry := if h : idx < fullL.length then fullL[idx]'h else bIn
        let curL := fullL.take idx ++ shiftL.drop idx
        oneWayBlockOpTM.runFrom cfg2 r =
          { cfg1 with
            state := some (.insFifoShiftLeft carry),
            workTapes := Function.update cfg.workTapes 2 (tapeSeg curL),
            workTapePos := Function.update cfg.workTapePos 2 (idx : ℤ) } := by
      intro r hr
      induction r with
      | zero =>
        rw [OneWayInPlaceTM.runFrom_eq, Function.iterate_zero_apply]
        have hlen_s : shiftL.length = fullL.length := by simp [shiftL, fullL]
        refine OneWayInPlaceCfg.ext (by simp [cfg2]) rfl rfl rfl rfl (funext fun i => ?_)
          (funext fun i => ?_)
        · dsimp only [cfg2, cfg1]
          by_cases hi : i = 2
          · subst hi
            simp only [Function.update_self, ht2, Nat.sub_zero, List.take_length]
            rw [← hlen_s, List.drop_length, List.append_nil]
          · simp [Function.update_of_ne hi]
        · dsimp only [cfg2]
          by_cases hi : i = 2
          · subst hi; simp [fullL]
          · simp [Function.update_of_ne hi]
      | succ r ih =>
        rw [OneWayInPlaceTM.runFrom_succ, ih (by omega)]
        set idx := fullL.length - r
        set idx' := fullL.length - (r + 1)
        have hidx'_lt : idx' < fullL.length := by
          simp only [idx', fullL, List.length_cons] at hr ⊢; omega
        have hidx_eq : idx = idx' + 1 := by
          simp only [idx, idx', fullL, List.length_cons] at hr ⊢; omega
        set curL := fullL.take idx ++ shiftL.drop idx
        have hcurLen : curL.length = fullL.length := by
          simp [curL, shiftL, fullL, List.length_take, List.length_drop]; omega
        have hcur_elt : curL[idx']'(by omega) = fullL[idx']'hidx'_lt := by
          have htk : idx' < (fullL.take idx).length := by simp [List.length_take]; omega
          have hltC : idx' < (fullL.take idx ++ shiftL.drop idx).length := by
            simpa [curL] using (by omega : idx' < curL.length)
          change (fullL.take idx ++ shiftL.drop idx)[idx']'hltC = fullL[idx']'hidx'_lt
          rw [List.getElem_append_left htk, List.getElem_take]
        dsimp only [OneWayInPlaceTM.step_eq]
        simp only [cfg1, oneWayBlockOpTM_tr]
        have hsym : Function.update cfg.workTapes 2 (tapeSeg curL) 2
            (Function.update cfg.workTapePos 2 (idx : ℤ) 2) = some (fullL[idx']'hidx'_lt) := by
          rw [Function.update_self, Function.update_self, hidx_eq]
          simpa [hcur_elt] using tapeSeg_inner (l := curL) (i := idx') (by omega)
        rw [hsym]
        dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkOne_eq]
        have hidx'_s : idx' < shiftL.length := by simp [shiftL, fullL] at hidx'_lt ⊢; omega
        have hcarry_eq : (if h : idx < fullL.length then fullL[idx]'h else bIn) =
            shiftL[idx']'hidx'_s := by
          by_cases hlt : idx < fullL.length
          · simp only [hlt, ↓reduceDIte]
            have hlt_tl : idx' < tl.length := by simp [fullL] at hlt; omega
            simp only [shiftL, List.getElem_append_left hlt_tl, fullL, hidx_eq,
              List.getElem_cons_succ]
          · have heq : idx' = tl.length := by simp [fullL] at hlt hidx'_lt; omega
            simp only [hlt, ↓reduceDIte, shiftL, heq,
              List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        refine OneWayInPlaceCfg.ext (by simp [hidx'_lt]) (by simp) rfl rfl
          (by ext; simp [OneWayInPlaceCfg.clampReadPos_val]; omega) (funext fun i => ?_)
          (funext fun i => ?_)
        · dsimp only
          by_cases hi : i = 2
          · subst hi
            rw [hcarry_eq]
            simp only [↓reduceIte, Function.update_self, hidx_eq, Nat.cast_add, Nat.cast_one]
            rw [tapeSeg_update_inner (l := curL) (i := idx') (by omega)]
            congr 1
            have htk_len : (fullL.take idx).length = idx := by simp [List.length_take]; omega
            have hcur_tk : curL.take idx' = fullL.take idx' := by
              rw [show curL = fullL.take idx ++ shiftL.drop idx from rfl,
                List.take_append_of_le_length (by omega), List.take_take,
                Nat.min_eq_left (by omega)]
            have hcur_dr : curL.drop (idx' + 1) = shiftL.drop (idx' + 1) := by
              rw [show curL = fullL.take idx ++ shiftL.drop idx from rfl, ← hidx_eq,
                List.drop_append, List.drop_of_length_le htk_len.le, htk_len, Nat.sub_self,
                List.nil_append, List.drop_zero]
            rw [hcur_tk, hcur_dr, List.append_assoc]
            congr 1
            rw [List.singleton_append, ← List.drop_eq_getElem_cons hidx'_s]
          · simp [hi]
        · dsimp only
          by_cases hi : i = 2
          · subst hi; simp; omega
          · simp [hi]
    -- Final step from pos `0` (`none`) back to pos `1`, state `.cntScan true true`.
    have hstep3 : oneWayBlockOpTM.runFrom cfg2 (fullL.length + 1) =
        { cfg1 with
          state := some (.cntScan true true),
          workTapes := Function.update cfg.workTapes 2 (tapeSeg shiftL),
          workTapePos := cfg.workTapePos } := by
      rw [OneWayInPlaceTM.runFrom_succ, hshift fullL.length le_rfl]
      dsimp only [OneWayInPlaceTM.step_eq]
      simp only [cfg1, oneWayBlockOpTM_tr, Nat.sub_self, Nat.cast_zero, List.take_zero,
        List.drop_zero, List.nil_append]
      have hsym : Function.update cfg.workTapes 2 (tapeSeg shiftL) 2
          (Function.update cfg.workTapePos 2 0 2) = none := by
        rw [Function.update_self, Function.update_self, tapeSeg_zero]
      rw [hsym]
      dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkOne_eq]
      refine OneWayInPlaceCfg.ext rfl (by simp) rfl rfl
        (by ext; simp [OneWayInPlaceCfg.clampReadPos_val]; omega)
        (funext fun i => by dsimp only; split_ifs <;> rfl) (funext fun i => ?_)
      dsimp only
      by_cases hi : i = 2
      · subst hi; simp [hp2]
      · simp [hi]
    have hbd1 : BlkHeadsIn aux cfg 1 cap := by
      intro r hr i
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
      · exact hcap i
      · rw [hstep1]; dsimp only [cfg1]
        by_cases hi : i = 2
        · subst hi; simp only [Function.update_self, fullL, List.length_cons] at hcap_l2 ⊢; omega
        · rw [Function.update_of_ne hi]; exact hcap i
    have hbd2 : BlkHeadsIn aux cfg1 (tl.length + 1) cap := by
      intro r hr i
      by_cases hle : r ≤ tl.length
      · rw [hgo r hle]; dsimp only
        by_cases hi : i = 2
        · subst hi; simp only [Function.update_self, fullL, List.length_cons] at hcap_l2 ⊢; omega
        · rw [Function.update_of_ne hi]; exact hcap i
      · have : r = tl.length + 1 := by omega
        subst this; rw [hstep2]; dsimp only [cfg2]
        by_cases hi : i = 2
        · subst hi; simp only [Function.update_self, fullL, List.length_cons] at hcap_l2 ⊢; omega
        · rw [Function.update_of_ne hi]; exact hcap i
    have hbd3 : BlkHeadsIn aux cfg2 (fullL.length + 1) cap := by
      intro r hr i
      by_cases hle : r ≤ fullL.length
      · rw [hshift r hle]; dsimp only
        by_cases hi : i = 2
        · subst hi; simp [fullL] at hcap_l2 ⊢; omega
        · rw [Function.update_of_ne hi]; exact hcap i
      · have : r = fullL.length + 1 := by omega
        subst this; rw [hstep3]; exact hcap i
    set tTot := 1 + ((tl.length + 1) + (fullL.length + 1))
    have hrun : oneWayBlockOpTM.runFrom cfg tTot =
        oneWayBlockOpTM.runFrom cfg2 (fullL.length + 1) := by
      have h12 : oneWayBlockOpTM.runFrom cfg (1 + (tl.length + 1)) = cfg2 := by
        dsimp only [OneWayInPlaceTM.runFrom_eq] at hstep1 hstep2 ⊢
        rw [Nat.add_comm 1 (tl.length + 1), Function.iterate_add_apply, hstep1, hstep2]
      have : tTot = (1 + (tl.length + 1)) + (fullL.length + 1) := by omega
      rw [this]; dsimp only [OneWayInPlaceTM.runFrom_eq] at h12 ⊢
      rw [Nat.add_comm (1 + (tl.length + 1)) (fullL.length + 1), Function.iterate_add_apply, h12]
    refine ⟨tTot, by simp [tTot, fullL]; omega, ?_⟩
    rw [hrun, hstep3]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    have hbd23 : BlkHeadsIn aux cfg1 ((tl.length + 1) + (fullL.length + 1)) cap :=
      blkHeadsIn_trans hbd2 (hstep2 ▸ hbd3)
    exact blkHeadsIn_trans hbd1 (hstep1 ▸ hbd23)

/-- Phase A (`copyA` loop): copy `min (lsbVal l0) p` prefix bits unchanged from `writePos = 0`.
If `lsbVal l0 ≤ p`, lands cleanly in `.delSkip` (`mode = false`) or `.insSwap` (`mode = true`)
at `writePos = lsbVal l0`, `readPos = lsbVal l0 + 1`; otherwise halts cleanly with `writePos =
  p`. -/
theorem blk_run_phaseA {aux : List Bool} {p : ℕ} (z : Fin p → Bool)
    (mode : Bool) (l0 l1 l2 : List Bool) (cap : ℕ)
    (cfg : OneWayInPlaceCfg 3 BlockOpState aux p)
    (hst : cfg.state = some (.cntScan mode false))
    (hio : cfg.ioTape = z)
    (hwp : cfg.writePos.val = 0)
    (hrp : cfg.readPos.val = 1)
    (ht0 : cfg.workTapes 0 = tapeSeg l0)
    (ht1 : cfg.workTapes 1 = tapeSeg l1)
    (ht2 : cfg.workTapes 2 = tapeSeg l2)
    (hp : ∀ i : Fin 3, cfg.workTapePos i = 1)
    (hcap0 : l0.length + 1 ≤ cap)
    (hcap1 : 1 ≤ cap) :
    if lsbVal l0 ≤ p then
      ∃ t ≤ (lsbVal l0 + 1) * (4 * l0.length + 7),
        let c := oneWayBlockOpTM.runFrom cfg t
        c.state = some (if !mode then .delSkip else .insSwap) ∧
        c.ioTape = z ∧
        c.writePos.val = lsbVal l0 ∧
        c.readPos.val = lsbVal l0 + 1 ∧
        c.workTapes 1 = tapeSeg l1 ∧
        c.workTapes 2 = tapeSeg l2 ∧
        (∀ i : Fin 3, c.workTapePos i = 1) ∧
        BlkHeadsIn aux cfg t cap
    else
      ∃ t ≤ (p + 1) * (4 * l0.length + 7),
        let c := oneWayBlockOpTM.runFrom cfg t
        c.state = none ∧ c.writePos.val = p ∧ BlkHeadsIn aux cfg t cap := by
  have hcap_all : ∀ c : OneWayInPlaceCfg 3 BlockOpState aux p,
      (∀ i : Fin 3, c.workTapePos i = 1) →
      ∀ i : Fin 3, 0 ≤ c.workTapePos i ∧ c.workTapePos i ≤ cap := by
    intro c hc i; rw [hc i]; omega
  -- Generalize over remaining count `rem = lsbVal l` and current `writePos = w`.
  have hgen : ∀ (rem : ℕ) (l : List Bool) (w : ℕ) (hw : w ≤ p)
      (c0 : OneWayInPlaceCfg 3 BlockOpState aux p),
      lsbVal l = rem → l.length = l0.length →
      c0.state = some (.cntScan mode false) →
      c0.ioTape = z → c0.writePos.val = w → c0.readPos.val = w + 1 →
      c0.workTapes 0 = tapeSeg l → c0.workTapes 1 = tapeSeg l1 → c0.workTapes 2 = tapeSeg l2 →
      (∀ i : Fin 3, c0.workTapePos i = 1) →
      if w + rem ≤ p then
        ∃ t ≤ (rem + 1) * (4 * l0.length + 7),
          let c := oneWayBlockOpTM.runFrom c0 t
          c.state = some (if !mode then .delSkip else .insSwap) ∧
          c.ioTape = z ∧
          c.writePos.val = w + rem ∧
          c.readPos.val = w + rem + 1 ∧
          c.workTapes 1 = tapeSeg l1 ∧
          c.workTapes 2 = tapeSeg l2 ∧
          (∀ i : Fin 3, c.workTapePos i = 1) ∧
          BlkHeadsIn aux c0 t cap
      else
        ∃ t ≤ (p - w + 1) * (4 * l0.length + 7),
          let c := oneWayBlockOpTM.runFrom c0 t
          c.state = none ∧ c.writePos.val = p ∧ BlkHeadsIn aux c0 t cap := by
    intro rem
    induction rem with
    | zero =>
      intro l w hw c0 hrem hlen hs0 hio0 hw0 hr0 h0 h1 h2 hp0
      have hle : w + 0 ≤ p := by omega
      rw [ite_eq_left_iff.mpr fun h => (h hle).elim, add_zero]
      have hcnt := blk_run_cnt c0 mode false l cap hs0 (by omega) h0 (hp0 0) (by omega)
        (hcap_all c0 hp0)
      simp only [hrem, ↓reduceIte, Bool.not_false] at hcnt
      obtain ⟨t, ht, hs, -, hio', hw', hr', hwt', hwp', hbd⟩ := hcnt
      exact ⟨t, by omega, hs, hio'.trans hio0, by rw [hw', hw0], by rw [hr', hr0],
        by rw [hwt', h1], by rw [hwt', h2], fun i => by rw [hwp', hp0 i], hbd⟩
    | succ rem ih =>
      intro l w hw c0 hrem hlen hs0 hio0 hw0 hr0 h0 h1 h2 hp0
      have hcnt := blk_run_cnt c0 mode false l cap hs0 (by omega) h0 (hp0 0) (by omega)
        (hcap_all c0 hp0)
      have hne0 : lsbVal l ≠ 0 := by omega
      simp only [hne0, ↓reduceIte, Bool.not_false] at hcnt
      obtain ⟨t1, ht1, hs1, -, hio1, hw1, hr1, hwt1, hwp1, hbd1⟩ := hcnt
      set c1 := oneWayBlockOpTM.runFrom c0 t1
      by_cases hwp_lt : w < p
      · -- Execute 1 `.copyA` step (`writePos` advances from `w` to `w + 1`).
        set c2 := oneWayBlockOpTM.step c1
        have hrs1 : c1.readSymbol = some (z ⟨w, hwp_lt⟩) := by
          dsimp only [OneWayInPlaceCfg.readSymbol_eq]
          have ha : ¬ c1.readPos.val ≤ c1.writePos.val := by rw [hw1, hr1, hw0, hr0]; omega
          have hb : c1.readPos.val ≠ p + 1 := by rw [hr1, hr0]; omega
          simp only [ha, hb, ↓reduceDIte, hio1, hio0]
          congr 2; ext; dsimp; rw [hr1, hr0]; omega
        have hc2_spec : c2.state = some (.cntScan mode false) ∧
            c2.ioTape = z ∧ c2.writePos.val = w + 1 ∧ c2.readPos.val = w + 2 ∧
            c2.workTapes = c1.workTapes ∧ c2.workTapePos = c1.workTapePos := by
          unfold c2; dsimp only [OneWayInPlaceTM.step_eq]; simp only [hs1, oneWayBlockOpTM_tr, hrs1]
          dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkNop_eq]
          have hlt1 : c1.writePos.val < p := by rw [hw1, hw0]; exact hwp_lt
          have hwp2 : (if h : c1.writePos.val < p then (⟨c1.writePos.val + 1, by omega⟩ :
              Fin (p + 1)) else c1.writePos).val = w + 1 := by
            simp only [hlt1, ↓reduceDIte]; rw [hw1, hw0]
          have hrp2 : (OneWayInPlaceCfg.clampReadPos
              (if h : c1.writePos.val < p then ⟨c1.writePos.val + 1, by omega⟩ else c1.writePos)
              c1.readPos 1).val = w + 2 := by
            rw [OneWayInPlaceCfg.clampReadPos_val]; simp only [hlt1, ↓reduceDIte]
            rw [hw1, hw0, hr1, hr0]; omega
          refine ⟨trivial, ?_, hwp2, hrp2, trivial, by funext i; simp⟩
          simp only [hlt1, ↓reduceDIte, hio1, hio0]
          funext idx
          by_cases he : idx = ⟨c1.writePos.val, hlt1⟩
          · subst he; rw [Function.update_self]; congr 1; ext; dsimp; rw [hw1, hw0]
          · rw [Function.update_of_ne he]
        have hbd2 : BlkHeadsIn aux c0 (t1 + 1) cap := by
          refine blkHeadsIn_trans hbd1 ?_
          intro r hr i
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
          · exact hbd1 t1 le_rfl i
          · change 0 ≤ c2.workTapePos i ∧ c2.workTapePos i ≤ cap
            rw [hc2_spec.2.2.2.2.2]; exact hbd1 t1 le_rfl i
        have hdec_val : lsbVal (lsbDec l) = rem := by
          have := lsbVal_lsbDec (l := l) (by omega); omega
        have hrec := ih (lsbDec l) (w + 1) (by omega) c2 hdec_val
          ((length_lsbDec l).trans hlen) hc2_spec.1 hc2_spec.2.1 hc2_spec.2.2.1 hc2_spec.2.2.2.1
          (by rw [hc2_spec.2.2.2.2.1, hwt1]; simp)
          (by rw [hc2_spec.2.2.2.2.1, hwt1, Function.update_of_ne (by decide)]; exact h1)
          (by rw [hc2_spec.2.2.2.2.1, hwt1, Function.update_of_ne (by decide)]; exact h2)
          (fun i => by rw [hc2_spec.2.2.2.2.2, hwp1, hp0 i])
        by_cases hle : w + 1 + rem ≤ p
        · rw [ite_eq_left_iff.mpr fun h => (h hle).elim] at hrec
          rw [ite_eq_left_iff.mpr fun h => (h (by omega)).elim]
          obtain ⟨t2, ht2, hs', hio', hw', hr', ht1', ht2', hp', hbd'⟩ := hrec
          refine ⟨(t1 + 1) + t2, by nlinarith, ?_⟩
          have hrun : oneWayBlockOpTM.runFrom c0 ((t1 + 1) + t2) =
            oneWayBlockOpTM.runFrom c2 t2 := by
            unfold c2 c1; dsimp only [OneWayInPlaceTM.runFrom_eq]
            rw [Nat.add_comm (t1 + 1) t2, Function.iterate_add_apply,
              Function.iterate_succ_apply']
          rw [hrun]
          exact ⟨hs', hio', by omega, by omega, ht1', ht2', hp', blkHeadsIn_trans hbd2 (by
            have : oneWayBlockOpTM.runFrom c0 (t1 + 1) = c2 := by
              unfold c2 c1; exact OneWayInPlaceTM.runFrom_succ _ _ _
            rw [this]; exact hbd')⟩
        · rw [ite_eq_right_iff.mpr fun h => (hle h).elim] at hrec
          rw [ite_eq_right_iff.mpr fun h => (hle (by omega)).elim]
          obtain ⟨t2, ht2, hs', hw', hbd'⟩ := hrec
          refine ⟨(t1 + 1) + t2, by
            have : p - w = p - (w + 1) + 1 := by omega
            nlinarith, ?_⟩
          have hrun : oneWayBlockOpTM.runFrom c0 ((t1 + 1) + t2) =
            oneWayBlockOpTM.runFrom c2 t2 := by
            unfold c2 c1; dsimp only [OneWayInPlaceTM.runFrom_eq]
            rw [Nat.add_comm (t1 + 1) t2, Function.iterate_add_apply,
              Function.iterate_succ_apply']
          rw [hrun]
          exact ⟨hs', hw', blkHeadsIn_trans hbd2 (by
            have : oneWayBlockOpTM.runFrom c0 (t1 + 1) = c2 := by
              unfold c2 c1; exact OneWayInPlaceTM.runFrom_succ _ _ _
            rw [this]; exact hbd')⟩
      · -- `w = p`: `.copyA` sees `readSymbol = none` and halts immediately!
        have hweq : w = p := by omega
        rw [ite_eq_right_iff.mpr fun h => by omega]
        have hrs1 : c1.readSymbol = none := by
          dsimp only [OneWayInPlaceCfg.readSymbol_eq]
          have : c1.readPos.val = p + 1 := by rw [hr1, hr0, hweq]
          simp [this]
        have hfin : oneWayBlockOpTM.runFrom c0 (t1 + 1) = { c1 with state := none } := by
          rw [OneWayInPlaceTM.runFrom_succ]; change oneWayBlockOpTM.step c1 = _
          dsimp only [OneWayInPlaceTM.step_eq]; simp only [hs1, oneWayBlockOpTM_tr, hrs1]
          dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkNop_eq]
          refine OneWayInPlaceCfg.ext rfl (by simp) rfl rfl
            (by ext; simp [OneWayInPlaceCfg.clampReadPos_val, hw1, hr1, hw0, hr0, hweq])
            rfl (by funext i; simp)
        refine ⟨t1 + 1, by nlinarith, by rw [hfin], by rw [hfin, hw1, hw0, hweq], ?_⟩
        refine blkHeadsIn_trans hbd1 ?_
        intro r hr i
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
        · exact hbd1 t1 le_rfl i
        · have : oneWayBlockOpTM.runFrom c1 1 = oneWayBlockOpTM.runFrom c0 (t1 + 1) := by
            unfold c1; exact (OneWayInPlaceTM.runFrom_succ _ _ _).symm
          rw [this, hfin]; exact hbd1 t1 le_rfl i
  simpa using hgen (lsbVal l0) l0 0 (Nat.zero_le p) cfg rfl rfl hst hio hwp hrp ht0 ht1 ht2 hp

private theorem list_delWindow_ofFn_eq {p w k : ℕ} (z ft : Fin p → Bool) (l2 : List Bool)
    (hk : w + k + l2.length ≤ p)
    (hft : ∀ idx : Fin p, ft idx =
      if h1 : w ≤ idx.val ∧ idx.val < w + k then z ⟨idx.val + l2.length, by omega⟩
      else if h2 : w + k ≤ idx.val ∧ idx.val < w + k + l2.length then
        l2[idx.val - (w + k)]'(by omega)
      else z idx) :
    List.ofFn ft = applyBlockCmd (.delWindow w k l2) (List.ofFn z) := by
  have hok : w + k + l2.length ≤ (List.ofFn z).length := by simp; omega
  rw [applyBlockCmd_delWindow]
  simp only [hok, ↓reduceIte]
  have hlenG : (List.ofFn ft).length =
      ((List.ofFn z).take w ++ ((List.ofFn z).drop (w + l2.length)).take k ++ l2 ++
        (List.ofFn z).drop (w + k + l2.length)).length := by
    simp only [List.length_ofFn, List.length_append, List.length_take, List.length_drop]
    omega
  refine List.ext_getElem hlenG fun idx h1' h2' => ?_
  rw [List.length_ofFn] at h1'
  rw [List.getElem_ofFn, hft ⟨idx, h1'⟩]
  have hlt1 : ((List.ofFn z).take w).length = w := by simp [List.length_take]; omega
  have hlt2 : (((List.ofFn z).drop (w + l2.length)).take k).length = k := by
    simp [List.length_take, List.length_drop]; omega
  by_cases ha : idx < w
  · have hno1 : ¬ (w ≤ idx ∧ idx < w + k) := by omega
    have hno2 : ¬ (w + k ≤ idx ∧ idx < w + k + l2.length) := by omega
    simp only [hno1, hno2, ↓reduceDIte]
    rw [List.getElem_append_left (by simp [hlt1, hlt2]; omega),
      List.getElem_append_left (by simp [hlt1, hlt2]; omega),
      List.getElem_append_left (by omega), List.getElem_take, List.getElem_ofFn]
  · by_cases hb : idx < w + k
    · have hy1 : w ≤ idx ∧ idx < w + k := by omega
      simp only [hy1]
      rw [List.getElem_append_left (by simp [hlt1, hlt2]; omega),
        List.getElem_append_left (by simp [hlt1, hlt2]; omega),
        List.getElem_append_right (by omega), List.getElem_take, List.getElem_drop,
        List.getElem_ofFn]
      exact congrArg z (Fin.ext (by dsimp; omega))
    · by_cases hc : idx < w + k + l2.length
      · have hno1 : ¬ (w ≤ idx ∧ idx < w + k) := by omega
        have hy2 : w + k ≤ idx ∧ idx < w + k + l2.length := by omega
        simp only [hno1, hy2, ↓reduceDIte]
        rw [List.getElem_append_left (by simp [hlt1, hlt2]; omega),
          List.getElem_append_right (by simp [hlt1, hlt2]; omega)]
        simp [hlt1, hlt2]
      · have hno1 : ¬ (w ≤ idx ∧ idx < w + k) := by omega
        have hno2 : ¬ (w + k ≤ idx ∧ idx < w + k + l2.length) := by omega
        simp only [hno1, hno2, ↓reduceDIte]
        rw [List.getElem_append_right (by simp [hlt1, hlt2]; omega), List.getElem_drop,
          List.getElem_ofFn]
        congr 1; simp [hlt1, hlt2]; omega

private theorem list_insWindow_ofFn_eq {p w k : ℕ} (z ft : Fin p → Bool) (l2 : List Bool)
    (hk : w + k + l2.length ≤ p)
    (hft : ∀ idx : Fin p, ft idx =
      if h1 : w ≤ idx.val ∧ idx.val < w + l2.length then l2[idx.val - w]'(by omega)
      else if h2 : w + l2.length ≤ idx.val ∧ idx.val < w + l2.length + k then
        z ⟨idx.val - l2.length, by omega⟩
      else z idx) :
    List.ofFn ft = applyBlockCmd (.insWindow w k l2) (List.ofFn z) := by
  have hok : w + k + l2.length ≤ (List.ofFn z).length := by simp; omega
  rw [applyBlockCmd_insWindow]
  simp only [hok, ↓reduceIte]
  have hlenG : (List.ofFn ft).length =
      ((List.ofFn z).take w ++ l2 ++ ((List.ofFn z).drop w).take k ++
        (List.ofFn z).drop (w + k + l2.length)).length := by
    simp only [List.length_ofFn, List.length_append, List.length_take, List.length_drop]
    omega
  refine List.ext_getElem hlenG fun idx h1' h2' => ?_
  rw [List.length_ofFn] at h1'
  rw [List.getElem_ofFn, hft ⟨idx, h1'⟩]
  have hlt1 : ((List.ofFn z).take w).length = w := by simp [List.length_take]; omega
  have hlt3 : (((List.ofFn z).drop w).take k).length = k := by
    simp [List.length_take, List.length_drop]; omega
  by_cases ha : idx < w
  · have hno1 : ¬ (w ≤ idx ∧ idx < w + l2.length) := by omega
    have hno2 : ¬ (w + l2.length ≤ idx ∧ idx < w + l2.length + k) := by omega
    simp only [hno1, hno2, ↓reduceDIte]
    rw [List.getElem_append_left (by simp [hlt1, hlt3]; omega),
      List.getElem_append_left (by simp [hlt1]; omega),
      List.getElem_append_left (by omega), List.getElem_take, List.getElem_ofFn]
  · by_cases hb : idx < w + l2.length
    · have hy1 : w ≤ idx ∧ idx < w + l2.length := by omega
      simp only [hy1]
      rw [List.getElem_append_left (by simp [hlt1, hlt3]; omega),
        List.getElem_append_left (by simp [hlt1]; omega),
        List.getElem_append_right (by omega)]
      simp [hlt1]
    · by_cases hc : idx < w + l2.length + k
      · have hno1 : ¬ (w ≤ idx ∧ idx < w + l2.length) := by omega
        have hy2 : w + l2.length ≤ idx ∧ idx < w + l2.length + k := by omega
        simp only [hno1, hy2, ↓reduceDIte]
        rw [List.getElem_append_left (by simp [hlt1, hlt3]; omega),
          List.getElem_append_right (by simp [hlt1]; omega),
          List.getElem_take, List.getElem_drop, List.getElem_ofFn]
        exact congrArg z (Fin.ext (by simp [hlt1]; omega))
      · have hno1 : ¬ (w ≤ idx ∧ idx < w + l2.length) := by omega
        have hno2 : ¬ (w + l2.length ≤ idx ∧ idx < w + l2.length + k) := by omega
        simp only [hno1, hno2, ↓reduceDIte]
        rw [List.getElem_append_right (by simp [hlt1, hlt3]; omega), List.getElem_drop,
          List.getElem_ofFn]
        congr 1; simp [hlt1, hlt3]; omega

private theorem blk_run_del_loop {aux : List Bool} {p : ℕ} (z : Fin p → Bool) (w : ℕ)
    (l1 l2 : List Bool) (cap : ℕ) (hcap1 : l1.length + 1 ≤ cap) (hcap2 : l2.length + 1 ≤ cap) :
    ∀ (rem : ℕ) (l : List Bool) (k : ℕ) (hk : w + k + l2.length ≤ p)
      (c0 : OneWayInPlaceCfg 3 BlockOpState aux p),
      lsbVal l = rem → l.length = l1.length →
      c0.state = some (.cntScan false true) →
      (∀ idx : Fin p, c0.ioTape idx =
        if h : w ≤ idx.val ∧ idx.val < w + k then z ⟨idx.val + l2.length, by omega⟩
        else z idx) →
      c0.writePos.val = w + k → c0.readPos.val = w + k + l2.length + 1 →
      c0.workTapes 1 = tapeSeg l → c0.workTapes 2 = tapeSeg l2 →
      (∀ i : Fin 3, c0.workTapePos i = 1) →
      ∃ t ≤ (p - (w + k) + 2) * (4 * l1.length + 10) + 2 * l2.length + 8,
        let fin := oneWayBlockOpTM.runFrom c0 t
        fin.state = none ∧ fin.writePos.val = p ∧ BlkHeadsIn aux c0 t cap ∧
        (w + (k + rem) + l2.length ≤ p →
          List.ofFn fin.ioTape = applyBlockCmd (.delWindow w (k + rem) l2) (List.ofFn z)) := by
  have hcap_all : ∀ c : OneWayInPlaceCfg 3 BlockOpState aux p,
      (∀ i : Fin 3, c.workTapePos i = 1) →
      ∀ i : Fin 3, 0 ≤ c.workTapePos i ∧ c.workTapePos i ≤ cap := by
    intro c hc i; rw [hc i]; omega
  intro rem
  induction rem with
  | zero =>
    intro l k hk c0 hrem hlen hs0 hio0 hw0 hr0 h1 h2 hp0
    have hcnt := blk_run_cnt c0 false true l cap hs0 (by omega) h1 (hp0 1) (by omega)
      (hcap_all c0 hp0)
    simp only [hrem, ↓reduceIte, Bool.not_true, Bool.not_false] at hcnt
    obtain ⟨t1, ht1, hs1, -, hio1, hw1, hr1, hwt1, hwp1, hbd1⟩ := hcnt
    set c1 := oneWayBlockOpTM.runFrom c0 t1
    have hemit : ∀ r (hr : r ≤ l2.length),
        let c := oneWayBlockOpTM.runFrom c1 r
        c.state = some .delEmit ∧ c.writePos.val = w + k + r ∧
        c.readPos.val = w + k + l2.length + 1 ∧ c.workTapes 2 = tapeSeg l2 ∧
        c.workTapePos = Function.update c1.workTapePos 2 ((r : ℤ) + 1) ∧
        ∀ idx : Fin p, c.ioTape idx =
          if h1 : w ≤ idx.val ∧ idx.val < w + k then z ⟨idx.val + l2.length, by omega⟩
          else if h2 : w + k ≤ idx.val ∧ idx.val < w + k + r then
            l2[idx.val - (w + k)]'(by omega)
          else z idx := by
      intro r hr
      induction r with
      | zero =>
        simp only [OneWayInPlaceTM.runFrom_eq, Function.iterate_zero_apply]
        refine ⟨hs1, by rw [hw1, hw0]; omega, by rw [hr1, hr0], by rw [hwt1, h2], ?_, ?_⟩
        · funext i; by_cases hi : i = 2 <;> simp [hi, hwp1, hp0 2, Function.update_of_ne]
        · intro idx; rw [hio1, hio0 idx]; split_ifs <;> first | rfl | omega
      | succ r ihr =>
        obtain ⟨hsr, hwr, hrr, ht2r, hwpr, hior⟩ := ihr (by omega)
        rw [OneWayInPlaceTM.runFrom_succ]
        set cr := oneWayBlockOpTM.runFrom c1 r
        have hsym2 : cr.workTapes 2 (cr.workTapePos 2) = some (l2[r]'(by omega)) := by
          rw [ht2r, hwpr, Function.update_self, tapeSeg_inner (by omega)]
        dsimp only [OneWayInPlaceTM.step_eq]
        rw [hsr]; dsimp only
        rw [oneWayBlockOpTM_tr]; dsimp only
        rw [hsym2]
        dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkOne_eq]
        have hlt : cr.writePos.val < p := by omega
        have hwp' : (if h : cr.writePos.val < p then
            (⟨cr.writePos.val + 1, by omega⟩ : Fin (p + 1)) else cr.writePos).val =
            w + k + (r + 1) := by
          simp only [hlt, ↓reduceDIte]; omega
        have hrp' : (OneWayInPlaceCfg.clampReadPos
            (if h : cr.writePos.val < p then ⟨cr.writePos.val + 1, by omega⟩ else cr.writePos)
            cr.readPos 0).val = w + k + l2.length + 1 := by
          rw [OneWayInPlaceCfg.clampReadPos_val]; simp only [hlt, ↓reduceDIte]; omega
        refine ⟨trivial, hwp', hrp', by simp [ht2r], ?_, ?_⟩
        · funext i
          by_cases hi : i = 2
          · subst hi; simp [hwpr]
          · simp [hi, hwpr]
        · intro idx
          simp only [hlt, ↓reduceDIte]
          by_cases he : idx = ⟨cr.writePos.val, hlt⟩
          · subst he; rw [Function.update_self]
            have hno1 : ¬ (w ≤ w + k + r ∧ w + k + r < w + k) := by omega
            have hy2 : w + k ≤ w + k + r ∧ w + k + r < w + k + (r + 1) := by omega
            simp only [hwr, hno1, hy2, ↓reduceDIte]
            congr 1; omega
          · rw [Function.update_of_ne he, hior idx]
            have hne : idx.val ≠ w + k + r := fun h => he (Fin.ext (by dsimp; omega))
            split_ifs <;> first | rfl | omega
    have hemit_end := hemit l2.length le_rfl
    set c2 := oneWayBlockOpTM.runFrom c1 (l2.length + 1)
    have hc2_eq :
        c2 = { oneWayBlockOpTM.runFrom c1 l2.length with state := some .copyRest } := by
      unfold c2; rw [OneWayInPlaceTM.runFrom_succ]
      set ce := oneWayBlockOpTM.runFrom c1 l2.length
      have hsym2 : ce.workTapes 2 (ce.workTapePos 2) = none := by
        rw [hemit_end.2.2.2.1, hemit_end.2.2.2.2.1, Function.update_self, tapeSeg_end]
      dsimp only [OneWayInPlaceTM.step_eq]
      rw [hemit_end.1]; dsimp only
      rw [oneWayBlockOpTM_tr]; dsimp only
      rw [hsym2]
      dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkNop_eq]
      refine OneWayInPlaceCfg.ext rfl (by simp) rfl rfl
        (by
          ext
          simp [OneWayInPlaceCfg.clampReadPos_val, hemit_end.2.1, hemit_end.2.2.1]
          omega)
        rfl (by funext i; simp)
    have hbdD : BlkHeadsIn aux c1 (l2.length + 1) cap := by
      intro r hr i
      by_cases hle : r ≤ l2.length
      · rw [(hemit r hle).2.2.2.2.1]
        by_cases hi : i = 2
        · subst hi; simp; omega
        · rw [Function.update_of_ne hi, hwp1, hp0 i]; omega
      · have : r = l2.length + 1 := by omega
        subst this; change 0 ≤ c2.workTapePos i ∧ c2.workTapePos i ≤ cap
        rw [hc2_eq, hemit_end.2.2.2.2.1]
        by_cases hi : i = 2
        · subst hi; simp; omega
        · rw [Function.update_of_ne hi, hwp1, hp0 i]; omega
    have hrest := blk_run_copyRest z c2 cap (by rw [hc2_eq])
      (by rw [hc2_eq, hemit_end.2.1, hemit_end.2.2.1])
      (fun idx hidx => by
        rw [hc2_eq] at hidx ⊢
        rw [hemit_end.2.1] at hidx
        rw [hemit_end.2.2.2.2.2 idx]
        have h1' : ¬ (w ≤ idx.val ∧ idx.val < w + k) := by omega
        have h2' : ¬ (w + k ≤ idx.val ∧ idx.val < w + k + l2.length) := by omega
        simp [h1', h2'])
      (hbdD _ le_rfl)
    set tE := p - c2.writePos.val + 1
    refine ⟨t1 + ((l2.length + 1) + tE), by
      have htE : tE = p - (w + k + l2.length) + 1 := by simp [tE, hc2_eq, hemit_end.2.1]
      have hleE : p - (w + k + l2.length) ≤ p - (w + k) := by omega
      rw [hlen] at ht1
      nlinarith, ?_⟩
    have hrun : oneWayBlockOpTM.runFrom c0 (t1 + ((l2.length + 1) + tE)) =
        oneWayBlockOpTM.runFrom c2 tE := by
      unfold c2 c1; dsimp only [OneWayInPlaceTM.runFrom_eq]
      rw [Nat.add_comm t1, Function.iterate_add_apply,
        Nat.add_comm (l2.length + 1) tE, Function.iterate_add_apply]
    rw [hrun]
    refine ⟨hrest.1, hrest.2.1, blkHeadsIn_trans hbd1 (blkHeadsIn_trans hbdD hrest.2.2.2),
      fun _ => ?_⟩
    rw [hrest.2.2.1, hc2_eq]
    simp only [add_zero]
    exact list_delWindow_ofFn_eq z _ l2 hk hemit_end.2.2.2.2.2
  | succ rem ih =>
    intro l k hk c0 hrem hlen hs0 hio0 hw0 hr0 h1 h2 hp0
    have hcnt := blk_run_cnt c0 false true l cap hs0 (by omega) h1 (hp0 1) (by omega)
      (hcap_all c0 hp0)
    have hne0 : lsbVal l ≠ 0 := by omega
    simp only [hne0, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true] at hcnt
    obtain ⟨t1, ht1, hs1, -, hio1, hw1, hr1, hwt1, hwp1, hbd1⟩ := hcnt
    set c1 := oneWayBlockOpTM.runFrom c0 t1
    by_cases hlt_p : w + k + l2.length < p
    · set c2 := oneWayBlockOpTM.step c1
      have hrs1 : c1.readSymbol = some (z ⟨w + k + l2.length, hlt_p⟩) := by
        dsimp only [OneWayInPlaceCfg.readSymbol_eq]
        have ha : ¬ c1.readPos.val ≤ c1.writePos.val := by rw [hw1, hr1, hw0, hr0]; omega
        have hb : c1.readPos.val ≠ p + 1 := by rw [hr1, hr0]; omega
        simp only [ha, hb, ↓reduceDIte, hio1, hio0]
        have hno : ¬ (w ≤ c1.readPos.val - 1 ∧ c1.readPos.val - 1 < w + k) := by
          rw [hr1, hr0]; omega
        simp only [hno, ↓reduceDIte]
        congr 2; ext; dsimp; rw [hr1, hr0]; omega
      have hc2_spec : c2.state = some (.cntScan false true) ∧
          c2.writePos.val = w + (k + 1) ∧ c2.readPos.val = w + (k + 1) + l2.length + 1 ∧
          c2.workTapes = c1.workTapes ∧ c2.workTapePos = c1.workTapePos ∧
          ∀ idx : Fin p, c2.ioTape idx =
            if h : w ≤ idx.val ∧ idx.val < w + (k + 1) then z ⟨idx.val + l2.length, by omega⟩
            else z idx := by
        unfold c2; dsimp only [OneWayInPlaceTM.step_eq]
        rw [hs1]; dsimp only
        rw [oneWayBlockOpTM_tr]; dsimp only
        rw [hrs1]
        dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkNop_eq]
        have hlt1 : c1.writePos.val < p := by rw [hw1, hw0]; omega
        have hwp2 : (if h : c1.writePos.val < p then (⟨c1.writePos.val + 1, by omega⟩ :
            Fin (p + 1)) else c1.writePos).val = w + (k + 1) := by
          simp only [hlt1, ↓reduceDIte]; rw [hw1, hw0]; omega
        have hrp2 : (OneWayInPlaceCfg.clampReadPos
            (if h : c1.writePos.val < p then ⟨c1.writePos.val + 1, by omega⟩ else c1.writePos)
            c1.readPos 1).val = w + (k + 1) + l2.length + 1 := by
          rw [OneWayInPlaceCfg.clampReadPos_val]; simp only [hlt1, ↓reduceDIte]
          rw [hw1, hw0, hr1, hr0]; omega
        refine ⟨trivial, hwp2, hrp2, trivial, by funext i; simp, fun idx => ?_⟩
        simp only [hlt1, ↓reduceDIte]
        by_cases he : idx = ⟨c1.writePos.val, hlt1⟩
        · subst he; rw [Function.update_self]
          have hy : w ≤ c1.writePos.val ∧ c1.writePos.val < w + (k + 1) := by rw [hw1, hw0]; omega
          simp only [hy]
          exact congrArg z (Fin.ext (by dsimp; rw [hw1, hw0]))
        · rw [Function.update_of_ne he, hio1, hio0 idx]
          have hne : idx.val ≠ w + k := fun h => he (Fin.ext (by dsimp; rw [hw1, hw0]; exact h))
          split_ifs <;> first | rfl | omega
      have hbd2 : BlkHeadsIn aux c0 (t1 + 1) cap := by
        refine blkHeadsIn_trans hbd1 ?_
        intro r hr i
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
        · exact hbd1 t1 le_rfl i
        · change 0 ≤ c2.workTapePos i ∧ c2.workTapePos i ≤ cap
          rw [hc2_spec.2.2.2.2.1]; exact hbd1 t1 le_rfl i
      have hdec_val : lsbVal (lsbDec l) = rem := by
        have := lsbVal_lsbDec (l := l) (by omega); omega
      have hrec := ih (lsbDec l) (k + 1) (by omega) c2 hdec_val
        ((length_lsbDec l).trans hlen) hc2_spec.1 hc2_spec.2.2.2.2.2
        hc2_spec.2.1 hc2_spec.2.2.1
        (by rw [hc2_spec.2.2.2.1, hwt1]; simp)
        (by rw [hc2_spec.2.2.2.1, hwt1, Function.update_of_ne (by decide)]; exact h2)
        (fun i => by rw [hc2_spec.2.2.2.2.1, hwp1, hp0 i])
      obtain ⟨t2, ht2, hfin, hwp_fin, hbd', hout⟩ := hrec
      refine ⟨(t1 + 1) + t2, by
        have : p - (w + k) = p - (w + (k + 1)) + 1 := by omega
        nlinarith, ?_⟩
      have hrun : oneWayBlockOpTM.runFrom c0 ((t1 + 1) + t2) = oneWayBlockOpTM.runFrom c2 t2 := by
        unfold c2 c1; dsimp only [OneWayInPlaceTM.runFrom_eq]
        rw [Nat.add_comm (t1 + 1) t2, Function.iterate_add_apply, Function.iterate_succ_apply']
      rw [hrun]
      refine ⟨hfin, hwp_fin, blkHeadsIn_trans hbd2 (by
        have : oneWayBlockOpTM.runFrom c0 (t1 + 1) = c2 := by
          unfold c2 c1; exact OneWayInPlaceTM.runFrom_succ _ _ _
        rw [this]; exact hbd'), fun hle => ?_⟩
      have hkeq : k + 1 + rem = k + (rem + 1) := by omega
      simpa only [hkeq] using hout (by omega)
    · have hr_top : c1.readPos.val = p + 1 := by rw [hr1, hr0]; omega
      have hrs1 : c1.readSymbol = none := by
        dsimp only [OneWayInPlaceCfg.readSymbol_eq]; simp [hr_top]
      set c2 := oneWayBlockOpTM.step c1
      have hc2_eq : c2 = { c1 with state := some .abortCheck } := by
        unfold c2; dsimp only [OneWayInPlaceTM.step_eq]
        rw [hs1]; dsimp only
        rw [oneWayBlockOpTM_tr]; dsimp only
        rw [hrs1]
        dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkNop_eq]
        have hltw := c1.writePos.isLt
        refine OneWayInPlaceCfg.ext rfl (by simp) rfl rfl
          (by ext; simp [OneWayInPlaceCfg.clampReadPos_val, hr_top]) rfl (by funext i; simp)
      have hbd2 : BlkHeadsIn aux c0 (t1 + 1) cap := by
        refine blkHeadsIn_trans hbd1 ?_
        intro r hr i
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
        · exact hbd1 t1 le_rfl i
        · change 0 ≤ c2.workTapePos i ∧ c2.workTapePos i ≤ cap
          rw [hc2_eq]; exact hbd1 t1 le_rfl i
      have hc2_run : oneWayBlockOpTM.runFrom c0 (t1 + 1) = c2 := by
        unfold c2 c1; exact OneWayInPlaceTM.runFrom_succ _ _ _
      have hc2_bd : ∀ i : Fin 3, 0 ≤ c2.workTapePos i ∧ c2.workTapePos i ≤ cap := by
        rw [← hc2_run]; exact hbd2 (t1 + 1) le_rfl
      have hab := blk_run_abortCheck c2 cap (by rw [hc2_eq]) (by rw [hc2_eq]; exact hr_top) hc2_bd
      set tA := p - c2.writePos.val + 2
      set c3 := oneWayBlockOpTM.runFrom c2 tA
      have hrest := blk_run_copyRest c3.ioTape c3 cap hab.1
        (by rw [hab.2.1]; exact hab.2.2.1) (fun _ _ => rfl)
        (by intro i; rw [hab.2.2.2.2.1]; exact hc2_bd i)
      set tR := p - c3.writePos.val + 1
      refine ⟨(t1 + 1) + (tA + tR), by
        have hc2w : c2.writePos.val = w + k := by rw [hc2_eq, hw1, hw0]
        have hc3w : c3.writePos.val = w + k := by rw [hab.2.1, hc2w]
        have htA : tA = p - (w + k) + 2 := by simp [tA, hc2w]
        have htR : tR = p - (w + k) + 1 := by simp [tR, hc3w]
        rw [hlen] at ht1
        nlinarith, ?_⟩
      have hrun : oneWayBlockOpTM.runFrom c0 ((t1 + 1) + (tA + tR)) =
          oneWayBlockOpTM.runFrom c3 tR := by
        unfold c3; dsimp only [OneWayInPlaceTM.runFrom_eq]
        rw [Nat.add_comm (t1 + 1) (tA + tR), Function.iterate_add_apply,
          Nat.add_comm tA tR, Function.iterate_add_apply]
        exact congrArg (fun x => oneWayBlockOpTM.step^[tR] (oneWayBlockOpTM.step^[tA] x)) hc2_run
      rw [hrun]
      refine ⟨hrest.1, hrest.2.1, blkHeadsIn_trans hbd2 (by
        have : oneWayBlockOpTM.runFrom c0 (t1 + 1) = c2 := by
          unfold c2 c1; exact OneWayInPlaceTM.runFrom_succ _ _ _
        rw [this]; exact blkHeadsIn_trans hab.2.2.2.2.2 hrest.2.2.2), fun hle => by omega⟩

/-- Execute the `delWindow` phases (B: `delSkip`, C: `delCopyD`, D: `delEmit`, E: `copyRest`)
from `.delSkip` at `writePos = w`, `readPos = w + 1`, `ioTape = z`. -/
theorem blk_run_del {aux : List Bool} {p : ℕ} (z : Fin p → Bool)
    (w : ℕ) (hw : w ≤ p) (l1 l2 : List Bool) (cap : ℕ)
    (cfg : OneWayInPlaceCfg 3 BlockOpState aux p)
    (hst : cfg.state = some .delSkip)
    (hio : cfg.ioTape = z)
    (hwp : cfg.writePos.val = w)
    (hrp : cfg.readPos.val = w + 1)
    (ht1 : cfg.workTapes 1 = tapeSeg l1)
    (ht2 : cfg.workTapes 2 = tapeSeg l2)
    (hp : ∀ i : Fin 3, cfg.workTapePos i = 1)
    (hcap1 : l1.length + 1 ≤ cap)
    (hcap2 : l2.length + 1 ≤ cap) :
    ∃ t ≤ (p + 2) * (4 * l1.length + 10) + 4 * l2.length + 20,
      let fin := oneWayBlockOpTM.runFrom cfg t
      fin.state = none ∧ fin.writePos.val = p ∧ BlkHeadsIn aux cfg t cap ∧
      (w + lsbVal l1 + l2.length ≤ p →
        List.ofFn fin.ioTape = applyBlockCmd (.delWindow w (lsbVal l1) l2) (List.ofFn z)) := by
  have hcap_all : ∀ c : OneWayInPlaceCfg 3 BlockOpState aux p,
      (∀ i : Fin 3, c.workTapePos i = 1) →
      ∀ i : Fin 3, 0 ≤ c.workTapePos i ∧ c.workTapePos i ≤ cap := by
    intro c hc i; rw [hc i]; omega
  -- Phase B (`delSkip`): advance `readPos` by `min l2.length (p - w)`.
  have hskip : ∀ k (hk : k ≤ l2.length) (hkp : w + k ≤ p),
      oneWayBlockOpTM.runFrom cfg k =
        { cfg with
          readPos := ⟨w + k + 1, by omega⟩,
          workTapePos := Function.update cfg.workTapePos 2 ((k : ℤ) + 1) } := by
    intro k hk hkp
    induction k with
    | zero =>
      rw [OneWayInPlaceTM.runFrom_eq, Function.iterate_zero_apply]
      refine OneWayInPlaceCfg.ext rfl rfl rfl rfl (by ext; simp [hrp]) rfl (funext fun i => ?_)
      by_cases hi : i = 2 <;> simp [hi, hp 2, Function.update_of_ne]
    | succ k ih =>
      rw [OneWayInPlaceTM.runFrom_succ, ih (by omega) (by omega)]
      let cfgK : OneWayInPlaceCfg 3 BlockOpState aux p :=
        { cfg with
          readPos := ⟨w + k + 1, by omega⟩,
          workTapePos := Function.update cfg.workTapePos 2 ((k : ℤ) + 1) }
      have hrs : cfgK.readSymbol = some (cfg.ioTape ⟨w + k, by omega⟩) := by
        dsimp only [OneWayInPlaceCfg.readSymbol_eq]
        have ha : ¬ w + k + 1 ≤ cfg.writePos.val := by omega
        simp [cfgK, ha]; omega
      have hsym2 : cfgK.workTapes 2 (cfgK.workTapePos 2) = some (l2[k]'(by omega)) := by
        dsimp only [cfgK]; rw [Function.update_self, ht2, tapeSeg_inner (by omega)]
      change oneWayBlockOpTM.step cfgK = _
      dsimp only [OneWayInPlaceTM.step_eq]
      have hstK : cfgK.state = some .delSkip := hst
      simp only [hstK, oneWayBlockOpTM_tr, hsym2, hrs]
      dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkOne_eq]
      refine OneWayInPlaceCfg.ext hst.symm (by simp [cfgK]) rfl rfl
        (by ext; simp [cfgK, OneWayInPlaceCfg.clampReadPos_val, hwp]; omega)
        (funext fun i => by dsimp only [cfgK]; split_ifs <;> rfl) (funext fun i => ?_)
      dsimp only [cfgK]
      by_cases hi : i = 2
      · subst hi; simp
      · simp [hi]
  by_cases hlen_ok : w + l2.length ≤ p
  · -- Phase B succeeds: hit `none` on tape 2, rewind tape 2 to `1` → `.cntScan false true`.
    set cfgB1 := oneWayBlockOpTM.runFrom cfg (l2.length + 1)
    have hcfgB1 : cfgB1 =
        { cfg with
          state := some .delSkipRew,
          readPos := ⟨w + l2.length + 1, by omega⟩,
          workTapePos := Function.update cfg.workTapePos 2 (l2.length : ℤ) } := by
      unfold cfgB1; rw [OneWayInPlaceTM.runFrom_succ, hskip l2.length le_rfl hlen_ok]
      dsimp only [OneWayInPlaceTM.step_eq]
      simp only [hst, oneWayBlockOpTM_tr]
      have hsym2 : cfg.workTapes 2 (Function.update cfg.workTapePos 2 ((l2.length : ℤ) + 1) 2) =
          none := by rw [Function.update_self, ht2, tapeSeg_end]
      rw [hsym2]
      dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkOne_eq]
      refine OneWayInPlaceCfg.ext rfl (by simp) rfl rfl
        (by ext; simp [OneWayInPlaceCfg.clampReadPos_val, hwp]; omega)
        (funext fun i => by dsimp only; split_ifs <;> rfl) (funext fun i => ?_)
      dsimp only
      by_cases hi : i = 2
      · subst hi; simp
      · simp [hi]
    have hbdB1 : BlkHeadsIn aux cfg (l2.length + 1) cap := by
      intro r hr i
      by_cases hle : r ≤ l2.length
      · rw [hskip r hle (by omega)]; dsimp only
        by_cases hi : i = 2
        · subst hi; simp; omega
        · rw [Function.update_of_ne hi]; exact hcap_all cfg hp i
      · have : r = l2.length + 1 := by omega
        subst this; change 0 ≤ cfgB1.workTapePos i ∧ cfgB1.workTapePos i ≤ cap
        rw [hcfgB1]; dsimp only
        by_cases hi : i = 2
        · subst hi; simp; omega
        · rw [Function.update_of_ne hi]; exact hcap_all cfg hp i
    have hrewB := blk_run_rewTape cfgB1 .delSkipRew (.cntScan false true) 2 l2 l2.length cap
      (by rw [hcfgB1]) (by rw [hcfgB1]; dsimp only; omega) (by rw [hcfgB1]; exact ht2)
      (by rw [hcfgB1]; simp) le_rfl hcap2
      (hbdB1 _ le_rfl)
      (fun _ _ wS b hb => by rw [oneWayBlockOpTM_tr]; dsimp only; rw [hb])
      (fun _ _ wS hb => by rw [oneWayBlockOpTM_tr]; dsimp only; rw [hb])
    set tB := (l2.length + 1) + (l2.length + 1)
    set cfgC0 := oneWayBlockOpTM.runFrom cfg tB
    have hcfgC0 : cfgC0 =
        { cfg with
          state := some (.cntScan false true),
          readPos := ⟨w + l2.length + 1, by omega⟩ } := by
      have hrun : cfgC0 = oneWayBlockOpTM.runFrom cfgB1 (l2.length + 1) := by
        unfold cfgC0 cfgB1 tB; dsimp only [OneWayInPlaceTM.runFrom_eq]
        rw [← Function.iterate_add_apply, add_comm]
      rw [hrun]
      refine OneWayInPlaceCfg.ext hrewB.1 (by rw [hrewB.2.1, hcfgB1])
        (by rw [hrewB.2.2.1, hcfgB1]) (by rw [hrewB.2.2.2.1, hcfgB1])
        (by rw [hrewB.2.2.2.2.1, hcfgB1]) (by rw [hrewB.2.2.2.2.2.1, hcfgB1])
        (funext fun i => ?_)
      rw [hrewB.2.2.2.2.2.2.1, hcfgB1]
      dsimp only
      by_cases hi : i = 2
      · subst hi; simp [hp 2]
      · simp [Function.update_of_ne hi]
    have hbdB : BlkHeadsIn aux cfg tB cap := blkHeadsIn_trans hbdB1 hrewB.2.2.2.2.2.2.2
    have hC := blk_run_del_loop z w l1 l2 cap hcap1 hcap2 (lsbVal l1) l1 0 hlen_ok cfgC0 rfl rfl
      (by rw [hcfgC0]) (fun idx => by rw [hcfgC0, hio]; simp) (by rw [hcfgC0, hwp]; omega)
      (by rw [hcfgC0]; simp) (by rw [hcfgC0]; exact ht1) (by rw [hcfgC0]; exact ht2)
      (fun i => by rw [hcfgC0]; exact hp i)
    obtain ⟨tC, htC, hfin, hwp_fin, hbdC, hout⟩ := hC
    refine ⟨tB + tC, by have : p - (w + 0) ≤ p := Nat.sub_le _ _; dsimp [tB]; nlinarith, ?_⟩
    have hrun : oneWayBlockOpTM.runFrom cfg (tB + tC) = oneWayBlockOpTM.runFrom cfgC0 tC := by
      unfold cfgC0; dsimp only [OneWayInPlaceTM.runFrom_eq]; rw [← Function.iterate_add_apply,
        add_comm]
    rw [hrun]
    exact ⟨hfin, hwp_fin, blkHeadsIn_trans hbdB hbdC, fun hle => by simpa using hout (by omega)⟩
  · -- `p < w + l2.length`: Phase B hits `readSymbol = none` at step `p - w` → abort → `.copyRest`.
    set k0 := p - w
    have hk0_lt : k0 < l2.length := by omega
    set c1 := oneWayBlockOpTM.runFrom cfg (k0 + 1)
    have hc1 : c1 =
        { cfg with
          state := some .abortCheck,
          readPos := ⟨p + 1, by omega⟩,
          workTapePos := Function.update cfg.workTapePos 2 ((k0 : ℤ) + 1) } := by
      unfold c1; rw [OneWayInPlaceTM.runFrom_succ, hskip k0 hk0_lt.le (by omega)]
      let cfgK0 : OneWayInPlaceCfg 3 BlockOpState aux p :=
        { cfg with
          readPos := ⟨w + k0 + 1, by omega⟩,
          workTapePos := Function.update cfg.workTapePos 2 ((k0 : ℤ) + 1) }
      have hsym2 : cfgK0.workTapes 2 (cfgK0.workTapePos 2) = some (l2[k0]'hk0_lt) := by
        dsimp only [cfgK0]; rw [Function.update_self, ht2, tapeSeg_inner hk0_lt]
      have hrs : cfgK0.readSymbol = none := by
        dsimp only [OneWayInPlaceCfg.readSymbol_eq]
        simp [cfgK0, show w + k0 + 1 = p + 1 by omega]
      change oneWayBlockOpTM.step cfgK0 = _
      dsimp only [OneWayInPlaceTM.step_eq]
      have hstK0 : cfgK0.state = some .delSkip := hst
      simp only [hstK0, oneWayBlockOpTM_tr, hsym2, hrs]
      dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkNop_eq]
      refine OneWayInPlaceCfg.ext rfl (by simp [cfgK0]) rfl rfl
        (by ext; simp [cfgK0, OneWayInPlaceCfg.clampReadPos_val, hwp]; omega)
        rfl (by funext i; simp [cfgK0])
    have hbd1 : BlkHeadsIn aux cfg (k0 + 1) cap := by
      intro r hr i
      by_cases hle : r ≤ k0
      · rw [hskip r (by omega) (by omega)]; dsimp only
        by_cases hi : i = 2
        · subst hi; simp; omega
        · rw [Function.update_of_ne hi]; exact hcap_all cfg hp i
      · have : r = k0 + 1 := by omega
        subst this; change 0 ≤ c1.workTapePos i ∧ c1.workTapePos i ≤ cap
        rw [hc1]; dsimp only
        by_cases hi : i = 2
        · subst hi; simp; omega
        · rw [Function.update_of_ne hi]; exact hcap_all cfg hp i
    have hab := blk_run_abortCheck c1 cap (by rw [hc1]) (by rw [hc1]) (hbd1 _ le_rfl)
    set tA := p - c1.writePos.val + 2
    set c2 := oneWayBlockOpTM.runFrom c1 tA
    have hrest := blk_run_copyRest c2.ioTape c2 cap hab.1 (by rw [hab.2.1]; exact hab.2.2.1)
      (fun _ _ => rfl) (by intro i; rw [hab.2.2.2.2.1]; exact hbd1 _ le_rfl i)
    set tR := p - c2.writePos.val + 1
    refine ⟨(k0 + 1) + (tA + tR), by
      have hc1w : c1.writePos.val = w := by rw [hc1, hwp]
      have hc2w : c2.writePos.val = w := by rw [hab.2.1, hc1w]
      have htA : tA = p - w + 2 := by simp [tA, hc1w]
      have htR : tR = p - w + 1 := by simp [tR, hc2w]
      have hk0 : k0 = p - w := rfl
      nlinarith, ?_⟩
    have hrun : oneWayBlockOpTM.runFrom cfg ((k0 + 1) + (tA + tR)) =
      oneWayBlockOpTM.runFrom c2 tR := by
      unfold c2 c1; dsimp only [OneWayInPlaceTM.runFrom_eq]
      rw [Nat.add_comm (k0 + 1), Function.iterate_add_apply,
        Nat.add_comm tA tR, Function.iterate_add_apply]
    rw [hrun]
    exact ⟨hrest.1, hrest.2.1, blkHeadsIn_trans hbd1 (blkHeadsIn_trans hab.2.2.2.2.2 hrest.2.2.2),
      fun hle => by omega⟩

private theorem list_insFifo_shift_eq {p w k m : ℕ} (z : Fin p → Bool) (hlt : w + m + k < p) :
    let qk := ((List.ofFn z).drop (w + k)).take m
    (if qk.isEmpty then [] else qk.tail ++ [z ⟨w + m + k, hlt⟩]) =
      ((List.ofFn z).drop (w + (k + 1))).take m := by
  intro qk
  have hqk_len : qk.length = m := by simp [qk, List.length_take, List.length_drop]; omega
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hqnil : qk = [] := List.eq_nil_of_length_eq_zero hqk_len
    simp [hqnil]
  · have hne : qk.isEmpty = false := by
      cases hq : qk with
      | nil => simp [hq] at hqk_len; omega
      | cons _ _ => rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine List.ext_getElem (by
      simp [List.length_tail, hqk_len, List.length_take, List.length_drop]; omega)
      fun idx h1' h2' => ?_
    have htail_len : qk.tail.length = m - 1 := by simp [List.length_tail, hqk_len]
    by_cases hltm : idx < m - 1
    · rw [List.getElem_append_left (by omega), List.getElem_tail,
        List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      exact congrArg z (Fin.ext (by dsimp; omega))
    · have heq : idx = m - 1 := by simp [List.length_take, List.length_drop] at h2'; omega
      subst heq
      simp only [List.getElem_append_right (by omega : qk.tail.length ≤ m - 1), htail_len,
        Nat.sub_self, List.getElem_singleton, List.getElem_take, List.getElem_drop,
        List.getElem_ofFn]
      exact congrArg z (Fin.ext (by dsimp; omega))

private theorem blk_run_ins_loop {aux : List Bool} {p : ℕ} (z : Fin p → Bool) (w : ℕ)
    (l1 l2 : List Bool) (cap : ℕ) (hcap1 : l1.length + 1 ≤ cap) (hcap2 : l2.length + 1 ≤ cap) :
    ∀ (rem : ℕ) (l : List Bool) (k : ℕ) (hk : w + k + l2.length ≤ p)
      (c0 : OneWayInPlaceCfg 3 BlockOpState aux p),
      lsbVal l = rem → l.length = l1.length →
      c0.state = some (.cntScan true true) →
      c0.writePos.val = w + l2.length + k → c0.readPos.val = w + l2.length + k + 1 →
      c0.workTapes 1 = tapeSeg l →
      c0.workTapes 2 = tapeSeg (((List.ofFn z).drop (w + k)).take l2.length) →
      (∀ i : Fin 3, c0.workTapePos i = 1) →
      (∀ idx : Fin p, c0.ioTape idx =
        if h1 : w ≤ idx.val ∧ idx.val < w + l2.length then l2[idx.val - w]'(by omega)
        else if h2 : w + l2.length ≤ idx.val ∧ idx.val < w + l2.length + k then
          z ⟨idx.val - l2.length, by omega⟩
        else z idx) →
      ∃ t ≤ (p - (w + l2.length + k) + 2) * (4 * l1.length + 2 * l2.length + 12),
        let fin := oneWayBlockOpTM.runFrom c0 t
        fin.state = none ∧ fin.writePos.val = p ∧ BlkHeadsIn aux c0 t cap ∧
        (w + (k + rem) + l2.length ≤ p →
          List.ofFn fin.ioTape = applyBlockCmd (.insWindow w (k + rem) l2) (List.ofFn z)) := by
  have hcap_all : ∀ c : OneWayInPlaceCfg 3 BlockOpState aux p,
      (∀ i : Fin 3, c.workTapePos i = 1) →
      ∀ i : Fin 3, 0 ≤ c.workTapePos i ∧ c.workTapePos i ≤ cap := by
    intro c hc i; rw [hc i]; omega
  intro rem
  induction rem with
  | zero =>
    intro l k hk c0 hrem hlen hs0 hw0 hr0 h1 h2 hp0 hio0
    have hcnt := blk_run_cnt c0 true true l cap hs0 (by omega) h1 (hp0 1) (by omega)
      (hcap_all c0 hp0)
    simp only [hrem, ↓reduceIte, Bool.not_true] at hcnt
    obtain ⟨t1, ht1, hs1, -, hio1, hw1, hr1, _, hwp1, hbd1⟩ := hcnt
    set c1 := oneWayBlockOpTM.runFrom c0 t1
    have hrest := blk_run_copyRest z c1 cap hs1 (by rw [hw1, hr1, hw0, hr0])
      (fun idx hidx => by
        rw [hw1, hw0] at hidx
        rw [hio1, hio0 idx]
        have h1' : ¬ (w ≤ idx.val ∧ idx.val < w + l2.length) := by omega
        have h2' : ¬ (w + l2.length ≤ idx.val ∧ idx.val < w + l2.length + k) := by omega
        simp [h1', h2'])
      (hbd1 _ le_rfl)
    set tR := p - c1.writePos.val + 1
    refine ⟨t1 + tR, by
      have htR : tR = p - (w + l2.length + k) + 1 := by simp [tR, hw1, hw0]
      rw [hlen] at ht1
      nlinarith, ?_⟩
    have hrun : oneWayBlockOpTM.runFrom c0 (t1 + tR) = oneWayBlockOpTM.runFrom c1 tR := by
      unfold c1; dsimp only [OneWayInPlaceTM.runFrom_eq]; rw [← Function.iterate_add_apply,
        add_comm]
    rw [hrun]
    refine ⟨hrest.1, hrest.2.1, blkHeadsIn_trans hbd1 hrest.2.2.2, fun _ => ?_⟩
    rw [hrest.2.2.1, hio1]
    simp only [add_zero]
    exact list_insWindow_ofFn_eq z c0.ioTape l2 hk hio0
  | succ rem ih =>
    intro l k hk c0 hrem hlen hs0 hw0 hr0 h1 h2 hp0 hio0
    have hcnt := blk_run_cnt c0 true true l cap hs0 (by omega) h1 (hp0 1) (by omega)
      (hcap_all c0 hp0)
    have hne0 : lsbVal l ≠ 0 := by omega
    simp only [hne0, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hcnt
    obtain ⟨t1, ht1, hs1, -, hio1, hw1, hr1, hwt1, hwp1, hbd1⟩ := hcnt
    set c1 := oneWayBlockOpTM.runFrom c0 t1
    by_cases hlt_p : w + l2.length + k < p
    · set qk := ((List.ofFn z).drop (w + k)).take l2.length
      have hqk_len : qk.length = l2.length := by
        simp [qk, List.length_take, List.length_drop]; omega
      have hfifo := blk_run_insFifo c1 qk cap hs1 (by rw [hw1, hw0]; exact hlt_p)
        (by rw [hw1, hr1, hw0, hr0])
        (by rw [hwt1, Function.update_of_ne (by decide)]; exact h2)
        (by rw [hwp1, hp0 2]) (by omega) (hbd1 _ le_rfl)
      obtain ⟨t2, ht2, hs2, -, hio2, hw2, hr2, hwt2, hwp2, hbd2⟩ := hfifo
      set c2 := oneWayBlockOpTM.runFrom c1 t2
      have hbIn_eq : c1.ioTape ⟨c1.writePos.val, by rw [hw1, hw0]; exact hlt_p⟩ =
          z ⟨w + l2.length + k, hlt_p⟩ := by
        rw [hio1, hio0]
        have h1' : ¬ (w ≤ c1.writePos.val ∧ c1.writePos.val < w + l2.length) := by
          rw [hw1, hw0]; omega
        have h2' : ¬ (w + l2.length ≤ c1.writePos.val ∧
            c1.writePos.val < w + l2.length + k) := by rw [hw1, hw0]; omega
        simp only [h1', h2', ↓reduceDIte]
        exact congrArg z (Fin.ext (by dsimp; rw [hw1, hw0]))
      have hbOut_eq : qk.headD (c1.ioTape ⟨c1.writePos.val, by rw [hw1, hw0]; exact hlt_p⟩) =
          z ⟨w + k, by omega⟩ := by
        rcases Nat.eq_zero_or_pos l2.length with hl2z | hl2pos
        · have hqnil : qk = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hqnil, List.headD_nil, hbIn_eq]
          exact congrArg z (Fin.ext (by dsimp; omega))
        · have hq0_eq : qk[0]'(by omega) = z ⟨w + k, by omega⟩ := by
            simp [qk, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
          cases hq : qk with
          | nil => simp [hq] at hqk_len; omega
          | cons a tl => simp only [List.headD_cons]; simpa [hq] using hq0_eq
      have hqNext_eq : (if qk.isEmpty then [] else qk.tail ++
            [c1.ioTape ⟨c1.writePos.val, by rw [hw1, hw0]; exact hlt_p⟩]) =
          ((List.ofFn z).drop (w + (k + 1))).take l2.length := by
        rw [hbIn_eq]; exact list_insFifo_shift_eq z hlt_p
      have hdec_val : lsbVal (lsbDec l) = rem := by
        have := lsbVal_lsbDec (l := l) (by omega); omega
      have hrec := ih (lsbDec l) (k + 1) (by omega) c2 hdec_val
        ((length_lsbDec l).trans hlen) hs2 (by rw [hw2, hw1, hw0]; omega)
        (by rw [hr2, hw1, hw0]; omega)
        (by rw [hwt2, Function.update_of_ne (by decide), hwt1]; simp)
        (by rw [hwt2, Function.update_self, hqNext_eq])
        (fun i => by rw [hwp2, hwp1, hp0 i])
        (fun idx => by
          rw [hio2]
          have hc1w : c1.writePos.val = w + l2.length + k := (congrArg Fin.val hw1).trans hw0
          by_cases he : idx = ⟨c1.writePos.val, by rw [hc1w]; exact hlt_p⟩
          · subst he; rw [Function.update_self, hbOut_eq]
            have hno1 : ¬ (w ≤ c1.writePos.val ∧ c1.writePos.val < w + l2.length) := by omega
            have hy2 : w + l2.length ≤ c1.writePos.val ∧
                c1.writePos.val < w + l2.length + (k + 1) := by omega
            simp only [hno1, hy2, ↓reduceDIte]
            exact congrArg z (Fin.ext (by dsimp; omega))
          · rw [Function.update_of_ne he, hio1, hio0 idx]
            have hne : idx.val ≠ w + l2.length + k := fun h =>
              he (Fin.ext (by rw [hc1w]; exact h))
            split_ifs <;> first | rfl | omega)
      obtain ⟨t3, ht3, hfin, hwp_fin, hbd3, hout⟩ := hrec
      refine ⟨(t1 + t2) + t3, by
        have : p - (w + l2.length + k) = p - (w + l2.length + (k + 1)) + 1 := by omega
        nlinarith, ?_⟩
      have hrun : oneWayBlockOpTM.runFrom c0 ((t1 + t2) + t3) = oneWayBlockOpTM.runFrom c2 t3 := by
        unfold c2 c1; dsimp only [OneWayInPlaceTM.runFrom_eq]
        rw [Nat.add_comm (t1 + t2) t3, Function.iterate_add_apply,
          Nat.add_comm t1 t2, Function.iterate_add_apply]
      rw [hrun]
      refine ⟨hfin, hwp_fin, blkHeadsIn_trans (blkHeadsIn_trans hbd1 hbd2) (by
        have : oneWayBlockOpTM.runFrom c0 (t1 + t2) = c2 := by
          unfold c2 c1; dsimp only [OneWayInPlaceTM.runFrom_eq]; rw [← Function.iterate_add_apply,
            add_comm]
        rw [this]; exact hbd3), fun hle => ?_⟩
      have hkeq : k + 1 + rem = k + (rem + 1) := by omega
      simpa only [hkeq] using hout (by omega)
    · have hweq : c1.writePos.val = p := by rw [hw1, hw0]; omega
      have hreq : c1.readPos.val = p + 1 := by rw [hr1, hr0]; omega
      have hrs1 : c1.readSymbol = none := by
        dsimp only [OneWayInPlaceCfg.readSymbol_eq]; simp [hreq]
      have hfin : oneWayBlockOpTM.runFrom c0 (t1 + 1) = { c1 with state := none } := by
        rw [OneWayInPlaceTM.runFrom_succ]; change oneWayBlockOpTM.step c1 = _
        dsimp only [OneWayInPlaceTM.step_eq]; rw [hs1]; dsimp only
        rw [oneWayBlockOpTM_tr]; dsimp only; rw [hrs1]
        dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkNop_eq]
        refine OneWayInPlaceCfg.ext rfl (by simp) rfl rfl
          (by ext; simp [OneWayInPlaceCfg.clampReadPos_val, hweq, hreq]) rfl (by funext i; simp)
      refine ⟨t1 + 1, by nlinarith, by rw [hfin], by rw [hfin, hweq], ?_, fun hle => by omega⟩
      refine blkHeadsIn_trans hbd1 ?_
      intro r hr i
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
      · exact hbd1 t1 le_rfl i
      · have : oneWayBlockOpTM.runFrom c1 1 = oneWayBlockOpTM.runFrom c0 (t1 + 1) := by
          unfold c1; exact (OneWayInPlaceTM.runFrom_succ _ _ _).symm
        rw [this, hfin]; exact hbd1 t1 le_rfl i

/-- Execute the `insWindow` phases (B: `insSwap`, C: `insFifo` loop, D: `copyRest`) from
`.insSwap` at `writePos = w`, `readPos = w + 1`, `ioTape = z`. -/
theorem blk_run_ins {aux : List Bool} {p : ℕ} (z : Fin p → Bool)
    (w : ℕ) (hw : w ≤ p) (l1 l2 : List Bool) (cap : ℕ)
    (cfg : OneWayInPlaceCfg 3 BlockOpState aux p)
    (hst : cfg.state = some .insSwap)
    (hio : cfg.ioTape = z)
    (hwp : cfg.writePos.val = w)
    (hrp : cfg.readPos.val = w + 1)
    (ht1 : cfg.workTapes 1 = tapeSeg l1)
    (ht2 : cfg.workTapes 2 = tapeSeg l2)
    (hp : ∀ i : Fin 3, cfg.workTapePos i = 1)
    (hcap1 : l1.length + 1 ≤ cap)
    (hcap2 : l2.length + 1 ≤ cap) :
    ∃ t ≤ (p + 2) * (4 * l1.length + 2 * l2.length + 12) + 4 * l2.length + 20,
      let fin := oneWayBlockOpTM.runFrom cfg t
      fin.state = none ∧ fin.writePos.val = p ∧ BlkHeadsIn aux cfg t cap ∧
      (w + lsbVal l1 + l2.length ≤ p →
        List.ofFn fin.ioTape = applyBlockCmd (.insWindow w (lsbVal l1) l2) (List.ofFn z)) := by
  have hcap_all : ∀ c : OneWayInPlaceCfg 3 BlockOpState aux p,
      (∀ i : Fin 3, c.workTapePos i = 1) →
      ∀ i : Fin 3, 0 ≤ c.workTapePos i ∧ c.workTapePos i ≤ cap := by
    intro c hc i; rw [hc i]; omega
  -- Phase B (`insSwap`): write `l2[0..k-1]` into `ioTape[w..w+k-1]`, swap `z[w..w+k-1]` into tape
  -- 2.
  have hswap : ∀ k (hk : k ≤ l2.length) (hkp : w + k ≤ p),
      let c := oneWayBlockOpTM.runFrom cfg k
      c.state = some .insSwap ∧
      c.writePos.val = w + k ∧
      c.readPos.val = w + k + 1 ∧
      c.workTapes = Function.update cfg.workTapes 2
        (tapeSeg (((List.ofFn z).drop w).take k ++ l2.drop k)) ∧
      c.workTapePos = Function.update cfg.workTapePos 2 ((k : ℤ) + 1) ∧
      ∀ idx : Fin p, c.ioTape idx =
        if h : w ≤ idx.val ∧ idx.val < w + k then l2[idx.val - w]'(by omega) else z idx := by
    intro k hk hkp
    induction k with
    | zero =>
      simp only [OneWayInPlaceTM.runFrom_eq, Function.iterate_zero_apply]
      refine ⟨hst, by simp [hwp], by simp [hrp], ?_, ?_, fun idx => by rw [hio]; simp⟩
      · funext i; by_cases hi : i = 2 <;> simp [hi, ht2, Function.update_of_ne]
      · funext i; by_cases hi : i = 2 <;> simp [hi, hp 2, Function.update_of_ne]
    | succ k ih =>
      obtain ⟨hsk, hwk, hrk, hwtk, hwpk, hiok⟩ := ih (by omega) (by omega)
      rw [OneWayInPlaceTM.runFrom_succ]
      set ck := oneWayBlockOpTM.runFrom cfg k
      set curL := ((List.ofFn z).drop w).take k ++ l2.drop k
      have htk_len : (((List.ofFn z).drop w).take k).length = k := by
        simp [List.length_take, List.length_drop]; omega
      have hcurLen : curL.length = l2.length := by simp [curL, htk_len]; omega
      have hcur_k : curL[k]'(by omega) = l2[k]'(by omega) := by
        simp only [curL,
          List.getElem_append_right (by omega : (((List.ofFn z).drop w).take k).length ≤ k),
          htk_len, Nat.sub_self, List.getElem_drop, add_zero]
      have hsym2 : ck.workTapes 2 (ck.workTapePos 2) = some (l2[k]'(by omega)) := by
        rw [hwtk, hwpk, Function.update_self, Function.update_self,
          tapeSeg_inner (by omega : k < curL.length), hcur_k]
      have hrs : ck.readSymbol = some (z ⟨w + k, by omega⟩) := by
        dsimp only [OneWayInPlaceCfg.readSymbol_eq]
        have ha : ¬ ck.readPos.val ≤ ck.writePos.val := by omega
        have hb : ck.readPos.val ≠ p + 1 := by omega
        simp only [ha, hb, ↓reduceDIte, hiok]
        have hno : ¬ (w ≤ ck.readPos.val - 1 ∧ ck.readPos.val - 1 < w + k) := by omega
        simp only [hno, ↓reduceDIte]
        congr 2; ext; dsimp; omega
      dsimp only [OneWayInPlaceTM.step_eq]
      rw [hsk]; dsimp only
      rw [oneWayBlockOpTM_tr]; dsimp only
      rw [hsym2, hrs]
      dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkOne_eq]
      have hlt : ck.writePos.val < p := by omega
      have hwp' : (if h : ck.writePos.val < p then (⟨ck.writePos.val + 1, by omega⟩ : Fin (p + 1))
          else ck.writePos).val = w + (k + 1) := by
        simp only [hlt, ↓reduceDIte]; omega
      have hrp' : (OneWayInPlaceCfg.clampReadPos
          (if h : ck.writePos.val < p then ⟨ck.writePos.val + 1, by omega⟩ else ck.writePos)
          ck.readPos 1).val = w + (k + 1) + 1 := by
        rw [OneWayInPlaceCfg.clampReadPos_val]; simp only [hlt, ↓reduceDIte]; omega
      refine ⟨trivial, hwp', hrp', ?_, ?_, fun idx => ?_⟩
      · funext i
        by_cases hi : i = 2
        · subst hi
          simp only [↓reduceIte, Function.update_self, hwtk, hwpk]
          rw [tapeSeg_update_inner (l := curL) (i := k) (by omega)]
          congr 1
          have ht1' : curL.take k = ((List.ofFn z).drop w).take k := by
            simp [curL, List.take_append_of_le_length htk_len.ge, htk_len]
          have hd1' : curL.drop (k + 1) = l2.drop (k + 1) := by
            rw [show curL = ((List.ofFn z).drop w).take k ++ l2.drop k from rfl,
              List.drop_append, List.drop_of_length_le (by rw [htk_len]; omega), htk_len]
            simp
          rw [ht1', hd1']
          congr 1
          rw [List.take_succ_eq_append_getElem (by simp [List.length_drop]; omega)]
          simp [List.getElem_drop, List.getElem_ofFn]
        · simp [hi, hwtk]
      · funext i
        by_cases hi : i = 2
        · subst hi; simp [hwpk]
        · simp [hi, hwpk]
      · simp only [hlt, ↓reduceDIte]
        by_cases he : idx = ⟨ck.writePos.val, hlt⟩
        · subst he; rw [Function.update_self]
          have hy : w ≤ ck.writePos.val ∧ ck.writePos.val < w + (k + 1) := by omega
          simp only [hy]
          congr 1; omega
        · rw [Function.update_of_ne he, hiok idx]
          have hne : idx.val ≠ w + k := fun h => he (Fin.ext (by dsimp; omega))
          split_ifs <;> first | rfl | omega
  by_cases hlen_ok : w + l2.length ≤ p
  · -- Phase B succeeds: rewind tape 2 back to `1` → `.cntScan true true`.
    set q0 := ((List.ofFn z).drop w).take l2.length
    have hq0_len : q0.length = l2.length := by simp [q0, List.length_take, List.length_drop]; omega
    have hsw_end := hswap l2.length le_rfl hlen_ok
    set cfgB1 := oneWayBlockOpTM.runFrom cfg (l2.length + 1)
    have hcfgB1_spec : cfgB1.state = some .insSwapRew ∧
        cfgB1.writePos.val = w + l2.length ∧ cfgB1.readPos.val = w + l2.length + 1 ∧
        cfgB1.workTapes 1 = tapeSeg l1 ∧ cfgB1.workTapes 2 = tapeSeg q0 ∧
        cfgB1.workTapePos = Function.update cfg.workTapePos 2 (l2.length : ℤ) ∧
        (∀ idx : Fin p, cfgB1.ioTape idx =
          if h : w ≤ idx.val ∧ idx.val < w + l2.length then l2[idx.val - w]'(by omega)
          else z idx) := by
      unfold cfgB1; rw [OneWayInPlaceTM.runFrom_succ]
      set ce := oneWayBlockOpTM.runFrom cfg l2.length
      have hsym2 : ce.workTapes 2 (ce.workTapePos 2) = none := by
        rw [hsw_end.2.2.2.1, hsw_end.2.2.2.2.1, Function.update_self, Function.update_self,
          List.drop_length, List.append_nil]
        change tapeSeg q0 ((l2.length : ℤ) + 1) = none
        rw [← hq0_len]; exact tapeSeg_end q0
      dsimp only [OneWayInPlaceTM.step_eq]
      rw [hsw_end.1]; dsimp only
      rw [oneWayBlockOpTM_tr]; dsimp only
      rw [hsym2]
      dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkOne_eq]
      refine ⟨trivial, hsw_end.2.1,
        by simp [OneWayInPlaceCfg.clampReadPos_val, hsw_end.2.1, hsw_end.2.2.1]; omega,
        by simp [hsw_end.2.2.2.1, ht1],
        by simp [hsw_end.2.2.2.1, q0], ?_, hsw_end.2.2.2.2.2⟩
      funext i
      by_cases hi : i = 2
      · subst hi; simp [hsw_end.2.2.2.2.1]
      · simp [hi, hsw_end.2.2.2.2.1]
    have hbdB1 : BlkHeadsIn aux cfg (l2.length + 1) cap := by
      intro r hr i
      by_cases hle : r ≤ l2.length
      · rw [(hswap r hle (by omega)).2.2.2.2.1]
        by_cases hi : i = 2
        · subst hi; simp; omega
        · rw [Function.update_of_ne hi]; exact hcap_all cfg hp i
      · have : r = l2.length + 1 := by omega
        subst this; change 0 ≤ cfgB1.workTapePos i ∧ cfgB1.workTapePos i ≤ cap
        rw [hcfgB1_spec.2.2.2.2.2.1]
        by_cases hi : i = 2
        · subst hi; simp; omega
        · rw [Function.update_of_ne hi]; exact hcap_all cfg hp i
    have hrewB := blk_run_rewTape cfgB1 .insSwapRew (.cntScan true true) 2 q0 l2.length cap
      hcfgB1_spec.1 (by have := hcfgB1_spec.2.1; have := hcfgB1_spec.2.2.1; omega)
      hcfgB1_spec.2.2.2.2.1 (by rw [hcfgB1_spec.2.2.2.2.2.1]; simp)
      (by omega) (by omega) (hbdB1 _ le_rfl)
      (fun _ _ wS b hb => by rw [oneWayBlockOpTM_tr]; dsimp only; rw [hb])
      (fun _ _ wS hb => by rw [oneWayBlockOpTM_tr]; dsimp only; rw [hb])
    set tB := (l2.length + 1) + (l2.length + 1)
    set cfgC0 := oneWayBlockOpTM.runFrom cfg tB
    have hrunB : cfgC0 = oneWayBlockOpTM.runFrom cfgB1 (l2.length + 1) := by
      unfold cfgC0 cfgB1 tB; dsimp only [OneWayInPlaceTM.runFrom_eq]
      rw [← Function.iterate_add_apply, add_comm]
    have hbdB : BlkHeadsIn aux cfg tB cap := blkHeadsIn_trans hbdB1 hrewB.2.2.2.2.2.2.2
    have hC := blk_run_ins_loop z w l1 l2 cap hcap1 hcap2 (lsbVal l1) l1 0 hlen_ok cfgC0 rfl rfl
      (by rw [hrunB]; exact hrewB.1)
      (by rw [hrunB, hrewB.2.2.2.1]; exact hcfgB1_spec.2.1)
      (by rw [hrunB, hrewB.2.2.2.2.1]; exact hcfgB1_spec.2.2.1)
      (by rw [hrunB, hrewB.2.2.2.2.2.1]; exact hcfgB1_spec.2.2.2.1)
      (by rw [hrunB, hrewB.2.2.2.2.2.1, add_zero]; exact hcfgB1_spec.2.2.2.2.1)
      (fun i => by
        rw [hrunB, hrewB.2.2.2.2.2.2.1, hcfgB1_spec.2.2.2.2.2.1]
        by_cases hi : i = 2
        · subst hi; simp
        · simp [Function.update_of_ne hi, hp i])
      (fun idx => by
        rw [hrunB, hrewB.2.2.1, hcfgB1_spec.2.2.2.2.2.2 idx]
        split_ifs <;> first | rfl | omega)
    obtain ⟨tC, htC, hfin, hwp_fin, hbdC, hout⟩ := hC
    refine ⟨tB + tC, by
      have : p - (w + l2.length + 0) ≤ p := Nat.sub_le _ _
      dsimp [tB]; nlinarith, ?_⟩
    have hrun : oneWayBlockOpTM.runFrom cfg (tB + tC) = oneWayBlockOpTM.runFrom cfgC0 tC := by
      unfold cfgC0; dsimp only [OneWayInPlaceTM.runFrom_eq]; rw [← Function.iterate_add_apply,
        add_comm]
    rw [hrun]
    exact ⟨hfin, hwp_fin, blkHeadsIn_trans hbdB hbdC, fun hle => by simpa using hout (by omega)⟩
  · -- `p < w + l2.length`: `.insSwap` hits `readSymbol = none` at `writePos = p` and halts!
    set k0 := p - w
    have hk0_lt : k0 < l2.length := by omega
    have hsw := hswap k0 hk0_lt.le (by omega)
    set c0 := oneWayBlockOpTM.runFrom cfg k0
    have hsym2 : c0.workTapes 2 (c0.workTapePos 2) = some (l2[k0]'hk0_lt) := by
      rw [hsw.2.2.2.1, hsw.2.2.2.2.1, Function.update_self, Function.update_self]
      set curL := ((List.ofFn z).drop w).take k0 ++ l2.drop k0
      have htk_len : (((List.ofFn z).drop w).take k0).length = k0 := by
        simp [List.length_take, List.length_drop]; omega
      have hcur_k : curL[k0]'(by simp [curL, htk_len]; omega) = l2[k0]'hk0_lt := by
        simp only [curL, List.getElem_append_right htk_len.le, htk_len, Nat.sub_self,
          List.getElem_drop, add_zero]
      rw [tapeSeg_inner (by simp [curL, htk_len]; omega), hcur_k]
    have hrs : c0.readSymbol = none := by
      have hreq : c0.readPos.val = p + 1 := by have := hsw.2.2.1; omega
      dsimp only [OneWayInPlaceCfg.readSymbol_eq]; simp [hreq]
    have hfin : oneWayBlockOpTM.runFrom cfg (k0 + 1) = { c0 with state := none } := by
      rw [OneWayInPlaceTM.runFrom_succ]; change oneWayBlockOpTM.step c0 = _
      dsimp only [OneWayInPlaceTM.step_eq]
      simp only [hsw.1, oneWayBlockOpTM_tr, hsym2, hrs]
      dsimp only [OneWayInPlaceAction.apply_eq]; simp_rw [blkAct_eq, blkNop_eq]
      refine OneWayInPlaceCfg.ext rfl (by simp) rfl rfl
        (by ext; simp [OneWayInPlaceCfg.clampReadPos_val, hsw.2.1, hsw.2.2.1]; omega)
        rfl (by funext i; simp)
    refine ⟨k0 + 1, by nlinarith, by rw [hfin], by rw [hfin]; dsimp only; rw [hsw.2.1]; omega, ?_,
      fun hle => by omega⟩
    intro r hr i
    by_cases hle : r ≤ k0
    · rw [(hswap r (by omega) (by omega)).2.2.2.2.1]
      by_cases hi : i = 2
      · subst hi; simp; omega
      · rw [Function.update_of_ne hi]; exact hcap_all cfg hp i
    · have : r = k0 + 1 := by omega
      subst this; rw [hfin, hsw.2.2.2.2.1]
      by_cases hi : i = 2
      · subst hi; simp; omega
      · rw [Function.update_of_ne hi]; exact hcap_all cfg hp i

end Papers.arxiv_2512_09374
