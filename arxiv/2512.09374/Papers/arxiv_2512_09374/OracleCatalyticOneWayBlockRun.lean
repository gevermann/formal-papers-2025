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
public import Papers.arxiv_2512_09374.OracleCatalyticOneWayBlockPhases
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Load-Phase Proofs and Main API for the Universal Block-Operation `1way-inplaceFL` Machine

Completes the load-phase verification (`blk_run_load_any`, `blk_run_load_valid`) and packages
`oneWayBlockOpFn` with `oneWayInPlaceLinearAux_oneWayBlockOp`, exact semantic specifications on
`nop`/`delWindow`/`insWindow`, and `oneWayBlockOp_comp_logSpace`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

section BlockOpRun

private theorem moveInputPos_one_val {n : ℕ} (p : Fin (n + 2)) (hp : p.val ≠ n + 1) :
    (Turing.moveInputPos p 1).val = p.val + 1 := by
  simpa using congrArg Fin.val (Turing.moveInputPos_pos_of_ne_right p hp)

private theorem blk_runFrom_add {aux : List Bool} {p : ℕ}
    (c : OneWayInPlaceCfg 3 BlockOpState aux p) (a b : ℕ) :
    oneWayBlockOpTM.runFrom c (a + b) =
      oneWayBlockOpTM.runFrom (oneWayBlockOpTM.runFrom c a) b := by
  dsimp only [OneWayInPlaceTM.runFrom_eq]
  rw [Nat.add_comm a b, Function.iterate_add_apply]

private theorem list_getElem_of_getElem?_eq {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length)
    {v : α} (h : l[i]? = some v) : l[i]'hi = v :=
  Option.some.inj (by rw [← List.getElem?_eq_getElem hi, h])

/-- Advance through one field `fld : Fin 3` from `.loadTag mode fld` at `auxPos = a0 + 1`. -/
private theorem blk_run_load_fld (aux : List Bool) {p : ℕ} (z : Fin p → Bool) (mode : Bool)
    (fld : Fin 3) (c0 : OneWayInPlaceCfg 3 BlockOpState aux p) (a0 : ℕ) (ha0 : a0 ≤ aux.length)
    (hs0 : c0.state = some (.loadTag mode fld)) (hap0 : c0.auxPos.val = a0 + 1)
    (hio0 : c0.ioTape = z) (hwp0 : c0.writePos.val = 0) (hrp0 : c0.readPos.val = 0)
    (htf0 : c0.workTapes fld = tapeSeg []) (hp0 : ∀ i : Fin 3, c0.workTapePos i = 1) :
    let cap := aux.length + 2
    (∃ t ≤ 2 * (aux.length - a0) + 2,
      let c := oneWayBlockOpTM.runFrom c0 t
      c.state = some .copyRest ∧ c.ioTape = z ∧ c.writePos.val = 0 ∧ c.readPos.val = 1 ∧
      BlkHeadsIn aux c0 t cap) ∨
    (∃ (l : List Bool) (a1 t : ℕ),
      a0 ≤ a1 ∧ a1 ≤ aux.length ∧ l.length ≤ a1 - a0 ∧
      t ≤ 2 * (a1 - a0) + l.length + 4 ∧
      let c := oneWayBlockOpTM.runFrom c0 t
      c.state = some (if h : fld.val < 2 then .loadTag mode ⟨fld.val + 1, by omega⟩
        else .startRead mode) ∧
      c.auxPos.val = a1 + 1 ∧ c.ioTape = z ∧ c.writePos.val = 0 ∧
      c.readPos.val = (if fld.val < 2 then 0 else 1) ∧
      c.workTapes = Function.update c0.workTapes fld (tapeSeg l) ∧
      (∀ i : Fin 3, c.workTapePos i = 1) ∧
      BlkHeadsIn aux c0 t cap) := by
  set cap := aux.length + 2
  have hrec : ∀ (rem : ℕ) (pos : ℕ) (hpos : pos + rem = aux.length) (acc : List Bool)
      (hacc : acc.length ≤ pos - a0) (c : OneWayInPlaceCfg 3 BlockOpState aux p),
      a0 ≤ pos →
      c.state = some (.loadTag mode fld) →
      c.auxPos.val = pos + 1 →
      c.ioTape = z → c.writePos.val = 0 → c.readPos.val = 0 →
      c.workTapes = Function.update c0.workTapes fld (tapeSeg acc) →
      c.workTapePos = Function.update (fun _ : Fin 3 => (1 : ℤ)) fld ((acc.length : ℤ) + 1) →
      (∃ t ≤ 2 * rem + 2,
        let f := oneWayBlockOpTM.runFrom c t
        f.state = some .copyRest ∧ f.ioTape = z ∧ f.writePos.val = 0 ∧ f.readPos.val = 1 ∧
        BlkHeadsIn aux c t cap) ∨
      (∃ (l : List Bool) (a1 t : ℕ),
        pos ≤ a1 ∧ a1 ≤ aux.length ∧ l.length ≤ acc.length + (a1 - pos) ∧
        t ≤ 2 * (a1 - pos) + l.length + 4 ∧
        let f := oneWayBlockOpTM.runFrom c t
        f.state = some (if h : fld.val < 2 then .loadTag mode ⟨fld.val + 1, by omega⟩
          else .startRead mode) ∧
        f.auxPos.val = a1 + 1 ∧ f.ioTape = z ∧ f.writePos.val = 0 ∧
        f.readPos.val = (if fld.val < 2 then 0 else 1) ∧
        f.workTapes = Function.update c0.workTapes fld (tapeSeg l) ∧
        (∀ i : Fin 3, f.workTapePos i = 1) ∧
        BlkHeadsIn aux c t cap) := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | _ rem ih =>
      intro pos hpos acc hacc c ha0p hsc hapc hioc hwpc hrpc hwtc hwpc'
      have hbd_c : ∀ i : Fin 3, 0 ≤ c.workTapePos i ∧ c.workTapePos i ≤ cap := by
        intro i; rw [hwpc']; by_cases hi : i = fld <;> simp [hi, cap] <;> omega
      have hfinish_rew : ∀ (cR : OneWayInPlaceCfg 3 BlockOpState aux p) (a1 : ℕ),
          a1 ≤ aux.length → pos ≤ a1 →
          cR.state = some (.rewLoad mode fld) → cR.auxPos.val = a1 + 1 →
          cR.ioTape = z → cR.writePos.val = 0 → cR.readPos.val = 0 →
          cR.workTapes = Function.update c0.workTapes fld (tapeSeg acc) →
          cR.workTapePos = Function.update (fun _ : Fin 3 => (1 : ℤ)) fld (acc.length : ℤ) →
          ∃ t ≤ acc.length + 2,
            let f := oneWayBlockOpTM.runFrom cR t
            f.state = some (if h : fld.val < 2 then .loadTag mode ⟨fld.val + 1, by omega⟩
              else .startRead mode) ∧
            f.auxPos.val = a1 + 1 ∧ f.ioTape = z ∧ f.writePos.val = 0 ∧
            f.readPos.val = (if fld.val < 2 then 0 else 1) ∧
            f.workTapes = Function.update c0.workTapes fld (tapeSeg acc) ∧
            (∀ i : Fin 3, f.workTapePos i = 1) ∧
            BlkHeadsIn aux cR t cap := by
        intro cR a1 ha1 hpa1 hsR hapR hioR hwpR hrpR hwtR hwppR
        have hbdR : ∀ i : Fin 3, 0 ≤ cR.workTapePos i ∧ cR.workTapePos i ≤ cap := by
          intro i; rw [hwppR]; by_cases hi : i = fld <;> simp [hi, cap] <;> omega
        have hrew := blk_run_rewTape cR (.rewLoad mode fld) (.rewLoadStep mode fld)
          fld acc acc.length cap hsR (by omega) (by rw [hwtR]; simp) (by rw [hwppR]; simp)
          le_rfl (by omega) hbdR
          (fun _ _ wS b hb => by rw [oneWayBlockOpTM_tr]; dsimp only; rw [hb])
          (fun _ _ wS hb => by rw [oneWayBlockOpTM_tr]; dsimp only; rw [hb])
        set cS := oneWayBlockOpTM.runFrom cR (acc.length + 1)
        set cF := oneWayBlockOpTM.step cS
        have hcF : cF.state = some (if h : fld.val < 2 then .loadTag mode ⟨fld.val + 1, by omega⟩
              else .startRead mode) ∧
            cF.auxPos.val = a1 + 1 ∧ cF.ioTape = z ∧ cF.writePos.val = 0 ∧
            cF.readPos.val = (if fld.val < 2 then 0 else 1) ∧
            cF.workTapes = Function.update c0.workTapes fld (tapeSeg acc) ∧
            (∀ i : Fin 3, cF.workTapePos i = 1) := by
          unfold cF; dsimp only [OneWayInPlaceTM.step_eq]; rw [hrew.1]; dsimp only
          rw [oneWayBlockOpTM_tr]; dsimp only
          by_cases hf2 : fld.val < 2
          · simp only [hf2, ↓reduceDIte, ↓reduceIte]
            dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
            have hwpS : cS.writePos.val = 0 := by
              rw [show cS.writePos = cR.writePos from hrew.2.2.2.1, hwpR]
            have hrpS : cS.readPos.val = 0 := by
              rw [show cS.readPos = cR.readPos from hrew.2.2.2.2.1, hrpR]
            refine ⟨rfl, by rw [Turing.moveInputPos_zero, hrew.2.1, hapR], hrew.2.2.1.trans hioR,
              hwpS, by rw [OneWayInPlaceCfg.clampReadPos_val]; dsimp only; omega,
              hrew.2.2.2.2.2.1.trans hwtR, fun i => by
                rw [hrew.2.2.2.2.2.2.1, hwppR]
                by_cases hi : i = fld <;> simp [hi]⟩
          · simp only [hf2, ↓reduceDIte, ↓reduceIte]
            dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
            have hwpS : cS.writePos.val = 0 := by
              rw [show cS.writePos = cR.writePos from hrew.2.2.2.1, hwpR]
            have hrpS : cS.readPos.val = 0 := by
              rw [show cS.readPos = cR.readPos from hrew.2.2.2.2.1, hrpR]
            refine ⟨rfl, by rw [Turing.moveInputPos_zero, hrew.2.1, hapR], hrew.2.2.1.trans hioR,
              hwpS, by rw [OneWayInPlaceCfg.clampReadPos_val]; dsimp only; omega,
              hrew.2.2.2.2.2.1.trans hwtR, fun i => by
                rw [hrew.2.2.2.2.2.2.1, hwppR]
                by_cases hi : i = fld <;> simp [hi]⟩
        refine ⟨(acc.length + 1) + 1, by omega, ?_⟩
        have hrun : oneWayBlockOpTM.runFrom cR ((acc.length + 1) + 1) = cF :=
          OneWayInPlaceTM.runFrom_succ _ _ _
        rw [hrun]
        refine ⟨hcF.1, hcF.2.1, hcF.2.2.1, hcF.2.2.2.1, hcF.2.2.2.2.1, hcF.2.2.2.2.2.1,
          hcF.2.2.2.2.2.2, blkHeadsIn_trans hrew.2.2.2.2.2.2.2 ?_⟩
        intro r hr i
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
        · exact hrew.2.2.2.2.2.2.2 _ le_rfl i
        · change 0 ≤ cF.workTapePos i ∧ cF.workTapePos i ≤ cap
          rw [hcF.2.2.2.2.2.2 i]; simp [cap]; omega
      by_cases hrem0 : rem = 0
      · have hsymA : c.auxSymbol = none := by
          dsimp only [OneWayInPlaceCfg.auxSymbol_eq]; simp [show c.auxPos.val =
            aux.length + 1 by omega]
        by_cases hf2 : fld.val = 2
        · set cR := oneWayBlockOpTM.step c
          have hcR : cR.state = some (.rewLoad mode fld) ∧ cR.auxPos.val = pos + 1 ∧
              cR.ioTape = z ∧ cR.writePos.val = 0 ∧ cR.readPos.val = 0 ∧
              cR.workTapes = Function.update c0.workTapes fld (tapeSeg acc) ∧
              cR.workTapePos =
                Function.update (fun _ : Fin 3 => (1 : ℤ)) fld (acc.length : ℤ) := by
            unfold cR; dsimp only [OneWayInPlaceTM.step_eq]; rw [hsc]; dsimp only
            rw [oneWayBlockOpTM_tr]; dsimp only
            rw [hsymA]; simp only [hf2, ↓reduceIte]
            dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkOne_eq]
            refine ⟨rfl, by rw [Turing.moveInputPos_zero, hapc], hioc, hwpc,
              by simp [OneWayInPlaceCfg.clampReadPos_val, hwpc, hrpc],
              by funext i; by_cases hi : i = fld <;> simp [hi, hwtc],
              by funext i; by_cases hi : i = fld
                 · subst hi; simp [hwpc']
                 · simp [hi, hwpc']⟩
          obtain ⟨tR, htR, hR⟩ := hfinish_rew cR pos (by omega) le_rfl hcR.1 hcR.2.1
            hcR.2.2.1 hcR.2.2.2.1 hcR.2.2.2.2.1 hcR.2.2.2.2.2.1 hcR.2.2.2.2.2.2
          refine Or.inr ⟨acc, pos, 1 + tR, le_rfl, by omega, by omega, by omega, ?_⟩
          have hrun : oneWayBlockOpTM.runFrom c (1 + tR) = oneWayBlockOpTM.runFrom cR tR :=
            blk_runFrom_add c 1 tR
          rw [hrun]
          refine ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1,
            hR.2.2.2.2.2.2.1, blkHeadsIn_trans ?_ hR.2.2.2.2.2.2.2⟩
          intro r hr i
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
          · exact hbd_c i
          · change 0 ≤ cR.workTapePos i ∧ cR.workTapePos i ≤ cap
            rw [hcR.2.2.2.2.2.2]; by_cases hi : i = fld <;> simp [hi, cap] <;> omega
        · set c1 := oneWayBlockOpTM.step c
          have hc1 : c1.state = some .copyRest ∧ c1.ioTape = z ∧ c1.writePos.val = 0 ∧
              c1.readPos.val = 1 ∧ c1.workTapePos = c.workTapePos := by
            unfold c1; dsimp only [OneWayInPlaceTM.step_eq]; rw [hsc]; dsimp only
            rw [oneWayBlockOpTM_tr]; dsimp only
            rw [hsymA]; simp only [hf2, ↓reduceIte]
            dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
            exact ⟨rfl, hioc, hwpc, by simp [OneWayInPlaceCfg.clampReadPos_val, hwpc, hrpc],
              by funext i; simp⟩
          refine Or.inl ⟨1, by omega, hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2.1, ?_⟩
          refine blkHeadsIn_of_const hbd_c fun r hr => ?_
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
          · rfl
          · exact hc1.2.2.2.2
      · have hpos_lt : pos < aux.length := by omega
        have hsymA : c.auxSymbol = some (aux[pos]'hpos_lt) := by
          dsimp only [OneWayInPlaceCfg.auxSymbol_eq]
          have h1 : c.auxPos.val ≠ 0 := by omega
          have h2 : c.auxPos.val ≠ aux.length + 1 := by omega
          simp only [h1, h2, ↓reduceDIte]
          congr 2; omega
        cases hbit : aux[pos]'hpos_lt with
        | true =>
          set c1 := oneWayBlockOpTM.step c
          have hc1 : c1.state = some (.loadBit mode fld) ∧ c1.auxPos.val = pos + 2 ∧
              c1.ioTape = z ∧ c1.writePos.val = 0 ∧ c1.readPos.val = 0 ∧
              c1.workTapes = c.workTapes ∧ c1.workTapePos = c.workTapePos := by
            unfold c1; dsimp only [OneWayInPlaceTM.step_eq]; rw [hsc]; dsimp only
            rw [oneWayBlockOpTM_tr]; dsimp only
            rw [hsymA, hbit]
            dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
            refine ⟨rfl, by rw [moveInputPos_one_val _ (by omega), hapc],
              hioc, hwpc, by simp [OneWayInPlaceCfg.clampReadPos_val, hwpc, hrpc],
              rfl, by funext i; simp⟩
          by_cases hrem1 : rem = 1
          · have hsym1 : c1.auxSymbol = none := by
              dsimp only [OneWayInPlaceCfg.auxSymbol_eq]
              simp [show c1.auxPos.val = aux.length + 1 by rw [hc1.2.1]; omega]
            set c2 := oneWayBlockOpTM.step c1
            have hc2 : c2.state = some .copyRest ∧ c2.ioTape = z ∧ c2.writePos.val = 0 ∧
                c2.readPos.val = 1 ∧ c2.workTapePos = c.workTapePos := by
              unfold c2; dsimp only [OneWayInPlaceTM.step_eq]; rw [hc1.1]; dsimp only
              rw [oneWayBlockOpTM_tr]; dsimp only
              rw [hsym1]
              dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
              exact ⟨rfl, hc1.2.2.1, hc1.2.2.2.1,
                by simp [OneWayInPlaceCfg.clampReadPos_val, hc1.2.2.2.1, hc1.2.2.2.2.1],
                by funext i; simp [hc1.2.2.2.2.2.2]⟩
            refine Or.inl ⟨2, by omega, ?_⟩
            have hrun2 : oneWayBlockOpTM.runFrom c 2 = c2 := rfl
            rw [hrun2]
            refine ⟨hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2.1, ?_⟩
            refine blkHeadsIn_of_const hbd_c fun r hr => ?_
            have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
            rcases this with rfl | rfl | rfl
            · rfl
            · exact hc1.2.2.2.2.2.2
            · exact hc2.2.2.2.2
          · have hpos1_lt : pos + 1 < aux.length := by omega
            have hsym1 : c1.auxSymbol = some (aux[pos + 1]'hpos1_lt) := by
              dsimp only [OneWayInPlaceCfg.auxSymbol_eq]
              have h1 : c1.auxPos.val ≠ 0 := by rw [hc1.2.1]; omega
              have h2 : c1.auxPos.val ≠ aux.length + 1 := by rw [hc1.2.1]; omega
              simp only [h1, h2, ↓reduceDIte]
              congr 2; rw [hc1.2.1]; omega
            set b := aux[pos + 1]'hpos1_lt
            set c2 := oneWayBlockOpTM.step c1
            have hc2 : c2.state = some (.loadTag mode fld) ∧ c2.auxPos.val = pos + 2 + 1 ∧
                c2.ioTape = z ∧ c2.writePos.val = 0 ∧ c2.readPos.val = 0 ∧
                c2.workTapes = Function.update c0.workTapes fld (tapeSeg (acc ++ [b])) ∧
                c2.workTapePos = Function.update (fun _ : Fin 3 => (1 : ℤ)) fld
                  (((acc ++ [b]).length : ℤ) + 1) := by
              unfold c2; dsimp only [OneWayInPlaceTM.step_eq]; rw [hc1.1]; dsimp only
              rw [oneWayBlockOpTM_tr]; dsimp only
              rw [hsym1]
              dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkOne_eq]
              refine ⟨rfl, by rw [moveInputPos_one_val _ (by rw [hc1.2.1]; omega), hc1.2.1],
                hc1.2.2.1, hc1.2.2.2.1,
                by simp [OneWayInPlaceCfg.clampReadPos_val, hc1.2.2.2.1, hc1.2.2.2.2.1], ?_, ?_⟩
              · funext i
                by_cases hi : i = fld
                · subst hi
                  simp only [↓reduceIte, Function.update_self, hc1.2.2.2.2.2.1, hc1.2.2.2.2.2.2,
                    hwtc, hwpc', tapeSeg_append_one]
                · simp [hi, hc1.2.2.2.2.2.1, hwtc]
              · funext i
                by_cases hi : i = fld
                · subst hi; simp [hc1.2.2.2.2.2.2, hwpc']
                · simp [hi, hc1.2.2.2.2.2.2, hwpc']
            have hbd2 : BlkHeadsIn aux c 2 cap := by
              intro r hr i
              have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
              rcases this with rfl | rfl | rfl
              · exact hbd_c i
              · change 0 ≤ c1.workTapePos i ∧ c1.workTapePos i ≤ cap
                rw [hc1.2.2.2.2.2.2]; exact hbd_c i
              · change 0 ≤ c2.workTapePos i ∧ c2.workTapePos i ≤ cap
                rw [hc2.2.2.2.2.2.2]; by_cases hi : i = fld <;> simp [hi, cap] <;> omega
            have hsub := ih (rem - 2) (by omega) (pos + 2) (by omega) (acc ++ [b])
              (by simp; omega) c2 (by omega) hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2.1
              hc2.2.2.2.2.1 hc2.2.2.2.2.2.1 hc2.2.2.2.2.2.2
            rcases hsub with ⟨t', ht', hf⟩ | ⟨l, a1, t', hpa1, ha1, hll, ht', hf⟩
            · refine Or.inl ⟨2 + t', by omega, ?_⟩
              have hrun : oneWayBlockOpTM.runFrom c (2 + t') = oneWayBlockOpTM.runFrom c2 t' :=
                blk_runFrom_add c 2 t'
              rw [hrun]
              exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, blkHeadsIn_trans hbd2 hf.2.2.2.2⟩
            · refine Or.inr ⟨l, a1, 2 + t', by omega, ha1, by simp at hll; omega, by omega, ?_⟩
              have hrun : oneWayBlockOpTM.runFrom c (2 + t') = oneWayBlockOpTM.runFrom c2 t' :=
                blk_runFrom_add c 2 t'
              rw [hrun]
              exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.1, blkHeadsIn_trans hbd2 hf.2.2.2.2.2.2.2⟩
        | false =>
          by_cases hf2 : fld.val < 2
          · set c1 := oneWayBlockOpTM.step c
            have hc1 : c1.state = some (.skipSep mode ⟨fld.val, hf2⟩) ∧
                c1.auxPos.val = pos + 2 ∧ c1.ioTape = z ∧ c1.writePos.val = 0 ∧
                c1.readPos.val = 0 ∧ c1.workTapes = c.workTapes ∧
                c1.workTapePos = c.workTapePos := by
              unfold c1; dsimp only [OneWayInPlaceTM.step_eq]; rw [hsc]; dsimp only
              rw [oneWayBlockOpTM_tr]; dsimp only
              rw [hsymA, hbit]; simp only [hf2, ↓reduceDIte]
              dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
              refine ⟨rfl, by rw [moveInputPos_one_val _ (by omega), hapc],
                hioc, hwpc, by simp [OneWayInPlaceCfg.clampReadPos_val, hwpc, hrpc],
                rfl, by funext i; simp⟩
            by_cases hsep : ∃ h1 : pos + 1 < aux.length, aux[pos + 1]'h1 = false
            · obtain ⟨hpos1_lt, hbf⟩ := hsep
              have hsym1 : c1.auxSymbol = some false := by
                dsimp only [OneWayInPlaceCfg.auxSymbol_eq]
                have h1 : c1.auxPos.val ≠ 0 := by rw [hc1.2.1]; omega
                have h2 : c1.auxPos.val ≠ aux.length + 1 := by rw [hc1.2.1]; omega
                simp only [h1, h2, ↓reduceDIte]
                congr 1; convert hbf using 2; rw [hc1.2.1]; omega
              set cR := oneWayBlockOpTM.step c1
              have hcR : cR.state = some (.rewLoad mode fld) ∧ cR.auxPos.val = pos + 2 + 1 ∧
                  cR.ioTape = z ∧ cR.writePos.val = 0 ∧ cR.readPos.val = 0 ∧
                  cR.workTapes = Function.update c0.workTapes fld (tapeSeg acc) ∧
                  cR.workTapePos =
                    Function.update (fun _ : Fin 3 => (1 : ℤ)) fld (acc.length : ℤ) := by
                unfold cR; dsimp only [OneWayInPlaceTM.step_eq]; rw [hc1.1]; dsimp only
                rw [oneWayBlockOpTM_tr]; dsimp only
                rw [hsym1]
                dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkOne_eq]
                have hfld_eq : (⟨fld.val, by omega⟩ : Fin 3) = fld := Fin.ext rfl
                simp only [hfld_eq]
                refine ⟨trivial, by rw [moveInputPos_one_val _ (by rw [hc1.2.1]; omega), hc1.2.1],
                  hc1.2.2.1, hc1.2.2.2.1,
                  by simp [OneWayInPlaceCfg.clampReadPos_val, hc1.2.2.2.1, hc1.2.2.2.2.1],
                  by funext i; by_cases hi : i = fld <;> simp [hi, hc1.2.2.2.2.2.1, hwtc],
                  by funext i; by_cases hi : i = fld
                     · subst hi; simp [hc1.2.2.2.2.2.2, hwpc']
                     · simp [hi, hc1.2.2.2.2.2.2, hwpc']⟩
              have hbd2 : BlkHeadsIn aux c 2 cap := by
                intro r hr i
                have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
                rcases this with rfl | rfl | rfl
                · exact hbd_c i
                · change 0 ≤ c1.workTapePos i ∧ c1.workTapePos i ≤ cap
                  rw [hc1.2.2.2.2.2.2]; exact hbd_c i
                · change 0 ≤ cR.workTapePos i ∧ cR.workTapePos i ≤ cap
                  rw [hcR.2.2.2.2.2.2]; by_cases hi : i = fld <;> simp [hi, cap] <;> omega
              obtain ⟨tR, htR, hR⟩ := hfinish_rew cR (pos + 2) (by omega) (by omega)
                hcR.1 hcR.2.1 hcR.2.2.1 hcR.2.2.2.1 hcR.2.2.2.2.1 hcR.2.2.2.2.2.1 hcR.2.2.2.2.2.2
              refine Or.inr ⟨acc, pos + 2, 2 + tR, by omega, by omega, by omega, by omega, ?_⟩
              have hrun : oneWayBlockOpTM.runFrom c (2 + tR) = oneWayBlockOpTM.runFrom cR tR :=
                blk_runFrom_add c 2 tR
              rw [hrun]
              exact ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1,
                hR.2.2.2.2.2.2.1, blkHeadsIn_trans hbd2 hR.2.2.2.2.2.2.2⟩
            · have hsym_ne : c1.auxSymbol ≠ some false := by
                dsimp only [OneWayInPlaceCfg.auxSymbol_eq]
                by_cases hlt1 : pos + 1 < aux.length
                · have h1 : c1.auxPos.val ≠ 0 := by rw [hc1.2.1]; omega
                  have h2 : c1.auxPos.val ≠ aux.length + 1 := by rw [hc1.2.1]; omega
                  simp only [h1, h2, ↓reduceDIte, ne_eq, Option.some.injEq]
                  intro heq; apply hsep; exact ⟨hlt1, by convert heq using 2; rw [hc1.2.1]; omega⟩
                · have h2 : c1.auxPos.val = aux.length + 1 := by rw [hc1.2.1]; omega
                  simp [h2]
              set c2 := oneWayBlockOpTM.step c1
              have hc2 : c2.state = some .copyRest ∧ c2.ioTape = z ∧ c2.writePos.val = 0 ∧
                  c2.readPos.val = 1 ∧ c2.workTapePos = c.workTapePos := by
                unfold c2; dsimp only [OneWayInPlaceTM.step_eq]; rw [hc1.1]; dsimp only
                rw [oneWayBlockOpTM_tr]; dsimp only
                cases hsy : c1.auxSymbol with
                | none =>
                  dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
                  exact ⟨rfl, hc1.2.2.1, hc1.2.2.2.1,
                    by simp [OneWayInPlaceCfg.clampReadPos_val, hc1.2.2.2.1, hc1.2.2.2.2.1],
                    by funext i; simp [hc1.2.2.2.2.2.2]⟩
                | some b =>
                  cases b with
                  | false => exact absurd hsy hsym_ne
                  | true =>
                    dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
                    exact ⟨rfl, hc1.2.2.1, hc1.2.2.2.1,
                      by simp [OneWayInPlaceCfg.clampReadPos_val, hc1.2.2.2.1, hc1.2.2.2.2.1],
                      by funext i; simp [hc1.2.2.2.2.2.2]⟩
              refine Or.inl ⟨2, by omega, ?_⟩
              have hrun2 : oneWayBlockOpTM.runFrom c 2 = c2 := rfl
              rw [hrun2]
              refine ⟨hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2.1, ?_⟩
              refine blkHeadsIn_of_const hbd_c fun r hr => ?_
              have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
              rcases this with rfl | rfl | rfl
              · rfl
              · exact hc1.2.2.2.2.2.2
              · exact hc2.2.2.2.2
          · set cR := oneWayBlockOpTM.step c
            have hcR : cR.state = some (.rewLoad mode fld) ∧ cR.auxPos.val = pos + 1 ∧
                cR.ioTape = z ∧ cR.writePos.val = 0 ∧ cR.readPos.val = 0 ∧
                cR.workTapes = Function.update c0.workTapes fld (tapeSeg acc) ∧
                cR.workTapePos =
                  Function.update (fun _ : Fin 3 => (1 : ℤ)) fld (acc.length : ℤ) := by
              unfold cR; dsimp only [OneWayInPlaceTM.step_eq]; rw [hsc]; dsimp only
              rw [oneWayBlockOpTM_tr]; dsimp only
              rw [hsymA, hbit]; simp only [hf2, ↓reduceDIte]
              dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkOne_eq]
              refine ⟨rfl, by rw [Turing.moveInputPos_zero, hapc], hioc, hwpc,
                by simp [OneWayInPlaceCfg.clampReadPos_val, hwpc, hrpc],
                by funext i; by_cases hi : i = fld <;> simp [hi, hwtc],
                by funext i; by_cases hi : i = fld
                   · subst hi; simp [hwpc']
                   · simp [hi, hwpc']⟩
            obtain ⟨tR, htR, hR⟩ := hfinish_rew cR pos (by omega) le_rfl hcR.1 hcR.2.1
              hcR.2.2.1 hcR.2.2.2.1 hcR.2.2.2.2.1 hcR.2.2.2.2.2.1 hcR.2.2.2.2.2.2
            refine Or.inr ⟨acc, pos, 1 + tR, le_rfl, by omega, by omega, by omega, ?_⟩
            have hrun : oneWayBlockOpTM.runFrom c (1 + tR) = oneWayBlockOpTM.runFrom cR tR :=
              blk_runFrom_add c 1 tR
            rw [hrun]
            refine ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1,
              hR.2.2.2.2.2.2.1, blkHeadsIn_trans ?_ hR.2.2.2.2.2.2.2⟩
            intro r hr i
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
            · exact hbd_c i
            · change 0 ≤ cR.workTapePos i ∧ cR.workTapePos i ≤ cap
              rw [hcR.2.2.2.2.2.2]; by_cases hi : i = fld <;> simp [hi, cap] <;> omega
  simpa using hrec (aux.length - a0) a0 (by omega) [] (by simp) c0 le_rfl hs0 hap0 hio0 hwp0 hrp0
    (by funext i; by_cases hi : i = fld <;> simp [hi, htf0])
    (by funext i; by_cases hi : i = fld <;> simp [hi, hp0])

/-- Load phase on any auxiliary string `aux`: exits cleanly into `.copyRest` (at `writePos = 0`,
`readPos = 1`, `ioTape = z`), or finishes loading three lists `l0, l1, l2` onto tapes `0, 1, 2`
(with `l0.length, l1.length, l2.length ≤ aux.length`) and lands in `.cntScan mode false`. -/
private theorem blk_run_step1 (aux : List Bool) {p : ℕ} (z : Fin p → Bool) :
    let init := OneWayInPlaceCfg.init BlockOpState.start aux z
    oneWayBlockOpTM.runFrom init 1 =
      { init with state := some .readHdr, auxPos := ⟨1, by omega⟩, workTapePos := fun _ => 1 } := by
  intro init
  change oneWayBlockOpTM.step init = _
  unfold init; dsimp only [OneWayInPlaceTM.step_eq, OneWayInPlaceCfg.init_eq]
  rw [oneWayBlockOpTM_tr]; dsimp only
  dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq]
  refine OneWayInPlaceCfg.ext rfl (by ext; simp [Turing.moveInputPos]) rfl rfl
    (by ext; simp [OneWayInPlaceCfg.clampReadPos_val]) rfl (by funext i; simp)

private theorem blk_run_load_any (aux : List Bool) {p : ℕ} (z : Fin p → Bool) :
    let init := OneWayInPlaceCfg.init BlockOpState.start aux z
    let cap := aux.length + 2
    (∃ t ≤ 4 * aux.length + 12,
      let c := oneWayBlockOpTM.runFrom init t
      c.state = some .copyRest ∧ c.ioTape = z ∧ c.writePos.val = 0 ∧ c.readPos.val = 1 ∧
      BlkHeadsIn aux init t cap) ∨
    (∃ (mode : Bool) (l0 l1 l2 : List Bool) (t : ℕ),
      l0.length ≤ aux.length ∧ l1.length ≤ aux.length ∧ l2.length ≤ aux.length ∧
      t ≤ 4 * aux.length + 12 ∧
      let c := oneWayBlockOpTM.runFrom init t
      c.state = some (.cntScan mode false) ∧ c.ioTape = z ∧ c.writePos.val = 0 ∧
      c.readPos.val = 1 ∧ c.workTapes 0 = tapeSeg l0 ∧ c.workTapes 1 = tapeSeg l1 ∧
      c.workTapes 2 = tapeSeg l2 ∧ (∀ i : Fin 3, c.workTapePos i = 1) ∧
      BlkHeadsIn aux init t cap) := by
  set init := OneWayInPlaceCfg.init BlockOpState.start aux z
  set cap := aux.length + 2
  set c1 := oneWayBlockOpTM.runFrom init 1
  have hst1 : c1 = { init with
      state := some .readHdr, auxPos := ⟨1, by omega⟩, workTapePos := fun _ => 1 } :=
    blk_run_step1 aux z
  by_cases hhdr : ∃ h0 : 0 < aux.length, aux[0]'h0 = true
  · obtain ⟨h0, haux0⟩ := hhdr
    have hne : aux ≠ [] := by intro h; simp [h] at h0
    have hsym1 : c1.auxSymbol = some true := by
      dsimp only [OneWayInPlaceCfg.auxSymbol_eq]; rw [hst1]; simp [haux0, hne]
    set c2 := oneWayBlockOpTM.step c1
    have hc2 : c2 =
        { init with
          state := some .readMode,
          auxPos := ⟨2, by omega⟩,
          workTapePos := fun _ => 1 } := by
      unfold c2; dsimp only [OneWayInPlaceTM.step_eq]; rw [hst1]; dsimp only
      rw [oneWayBlockOpTM_tr]; dsimp only
      have : ({ init with
          state := some .readHdr,
          auxPos := ⟨1, by omega⟩,
          workTapePos := fun _ => 1 } : OneWayInPlaceCfg 3 BlockOpState aux p).auxSymbol =
          some true := by simpa [c1, hst1] using hsym1
      rw [this]; dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
      refine OneWayInPlaceCfg.ext rfl
        (by apply Fin.ext; rw [moveInputPos_one_val _ (by change 1 ≠ aux.length + 1; omega)])
        rfl rfl (by ext; simp [OneWayInPlaceCfg.clampReadPos_val, init, OneWayInPlaceCfg.init_eq])
        rfl (by funext i; simp)
    by_cases hmode : 1 < aux.length
    · set mode := aux[1]'hmode
      have hsym2 : c2.auxSymbol = some mode := by
        dsimp only [OneWayInPlaceCfg.auxSymbol_eq]; rw [hc2]
        simp [show 2 ≠ aux.length + 1 by omega, mode]
      set c3 := oneWayBlockOpTM.step c2
      have hc3 : c3 =
          { init with
            state := some (.loadTag mode 0),
            auxPos := ⟨3, by omega⟩,
            workTapePos := fun _ => 1 } := by
        unfold c3; dsimp only [OneWayInPlaceTM.step_eq]; rw [hc2]; dsimp only
        rw [oneWayBlockOpTM_tr]; dsimp only
        have : ({ init with
            state := some .readMode,
            auxPos := ⟨2, by omega⟩,
            workTapePos := fun _ => 1 } : OneWayInPlaceCfg 3 BlockOpState aux p).auxSymbol =
            some mode := by simpa [hc2] using hsym2
        rw [this]; dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
        refine OneWayInPlaceCfg.ext rfl
          (by apply Fin.ext; rw [moveInputPos_one_val _ (by change 2 ≠ aux.length + 1; omega)])
          rfl rfl (by ext; simp [OneWayInPlaceCfg.clampReadPos_val, init, OneWayInPlaceCfg.init_eq])
          rfl (by funext i; simp)
      have hbd3 : BlkHeadsIn aux init 3 cap := by
        intro r hr i
        have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · simp [OneWayInPlaceTM.runFrom_eq, init, OneWayInPlaceCfg.init_eq]
        · change 0 ≤ c1.workTapePos i ∧ c1.workTapePos i ≤ cap; rw [hst1]; simp [cap]; omega
        · change 0 ≤ c2.workTapePos i ∧ c2.workTapePos i ≤ cap; rw [hc2]; simp [cap]; omega
        · change 0 ≤ c3.workTapePos i ∧ c3.workTapePos i ≤ cap; rw [hc3]; simp [cap]; omega
      have hc3_run : oneWayBlockOpTM.runFrom init 3 = c3 := rfl
      have hnil : (fun _ : ℤ => (none : Option Bool)) = tapeSeg [] := by
        funext x; rw [tapeSeg_eq]; simp; omega
      have hf0 := blk_run_load_fld aux z mode 0 c3 2 (by omega) (by rw [hc3]) (by rw [hc3])
        (by rw [hc3]; rfl) (by rw [hc3]; rfl) (by rw [hc3]; rfl) (by rw [hc3]; exact hnil)
        (fun i => by rw [hc3])
      rcases hf0 with ⟨t0, ht0, h0s⟩ | ⟨l0, a1, t0, ha01, ha1, hl0, ht0, h0s⟩
      · refine Or.inl ⟨3 + t0, by omega, ?_⟩
        rw [blk_runFrom_add, hc3_run]
        exact ⟨h0s.1, h0s.2.1, h0s.2.2.1, h0s.2.2.2.1,
          blkHeadsIn_trans hbd3 (hc3_run ▸ h0s.2.2.2.2)⟩
      · set c4 := oneWayBlockOpTM.runFrom c3 t0
        have hc4_run : oneWayBlockOpTM.runFrom init (3 + t0) = c4 := by
          rw [blk_runFrom_add, hc3_run]
        have hbd4 : BlkHeadsIn aux init (3 + t0) cap :=
          blkHeadsIn_trans hbd3 (hc3_run ▸ h0s.2.2.2.2.2.2.2)
        have hf1 := blk_run_load_fld aux z mode 1 c4 a1 ha1 (by simpa using h0s.1) h0s.2.1
          h0s.2.2.1 h0s.2.2.2.1 (by simpa using h0s.2.2.2.2.1)
          (by rw [h0s.2.2.2.2.2.1, Function.update_of_ne (by decide), hc3]; exact hnil)
          h0s.2.2.2.2.2.2.1
        rcases hf1 with ⟨t1, ht1, h1s⟩ | ⟨l1, a2, t1, ha12, ha2, hl1, ht1, h1s⟩
        · refine Or.inl ⟨(3 + t0) + t1, by omega, ?_⟩
          rw [blk_runFrom_add, hc4_run]
          exact ⟨h1s.1, h1s.2.1, h1s.2.2.1, h1s.2.2.2.1,
            blkHeadsIn_trans hbd4 (hc4_run ▸ h1s.2.2.2.2)⟩
        · set c5 := oneWayBlockOpTM.runFrom c4 t1
          have hc5_run : oneWayBlockOpTM.runFrom init ((3 + t0) + t1) = c5 := by
            rw [blk_runFrom_add, hc4_run]
          have hbd5 : BlkHeadsIn aux init ((3 + t0) + t1) cap :=
            blkHeadsIn_trans hbd4 (hc4_run ▸ h1s.2.2.2.2.2.2.2)
          have hf2 := blk_run_load_fld aux z mode 2 c5 a2 ha2 (by simpa using h1s.1) h1s.2.1
            h1s.2.2.1 h1s.2.2.2.1 (by simpa using h1s.2.2.2.2.1)
            (by rw [h1s.2.2.2.2.2.1, Function.update_of_ne (by decide), h0s.2.2.2.2.2.1,
              Function.update_of_ne (by decide), hc3]; exact hnil)
            h1s.2.2.2.2.2.2.1
          rcases hf2 with ⟨t2, ht2, h2s⟩ | ⟨l2, a3, t2, ha23, ha3, hl2, ht2, h2s⟩
          · refine Or.inl ⟨((3 + t0) + t1) + t2, by omega, ?_⟩
            rw [blk_runFrom_add, hc5_run]
            exact ⟨h2s.1, h2s.2.1, h2s.2.2.1, h2s.2.2.2.1,
              blkHeadsIn_trans hbd5 (hc5_run ▸ h2s.2.2.2.2)⟩
          · set c6 := oneWayBlockOpTM.runFrom c5 t2
            set c7 := oneWayBlockOpTM.step c6
            have hc7 : c7.state = some (.cntScan mode false) ∧ c7.ioTape = z ∧
                c7.writePos.val = 0 ∧ c7.readPos.val = 1 ∧
                c7.workTapes = c6.workTapes ∧ c7.workTapePos = c6.workTapePos := by
              unfold c7; dsimp only [OneWayInPlaceTM.step_eq]
              have hs6 : c6.state = some (.startRead mode) := by simpa using h2s.1
              rw [hs6]; dsimp only; rw [oneWayBlockOpTM_tr]; dsimp only
              dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
              exact ⟨rfl, h2s.2.2.1, h2s.2.2.2.1,
                by simp [OneWayInPlaceCfg.clampReadPos_val, h2s.2.2.2.1,
                  show c6.readPos.val = 1 by simpa using h2s.2.2.2.2.1],
                rfl, by funext i; simp⟩
            have hrun6 : oneWayBlockOpTM.runFrom init (((3 + t0) + t1) + t2) = c6 := by
              rw [blk_runFrom_add, hc5_run]
            have hbd6 : BlkHeadsIn aux init (((3 + t0) + t1) + t2) cap :=
              blkHeadsIn_trans hbd5 (hc5_run ▸ h2s.2.2.2.2.2.2.2)
            refine Or.inr ⟨mode, l0, l1, l2, (((3 + t0) + t1) + t2) + 1,
              by omega, by omega, by omega, by omega, ?_⟩
            have hrun7 : oneWayBlockOpTM.runFrom init ((((3 + t0) + t1) + t2) + 1) = c7 := by
              rw [OneWayInPlaceTM.runFrom_succ, hrun6]
            rw [hrun7]
            refine ⟨hc7.1, hc7.2.1, hc7.2.2.1, hc7.2.2.2.1,
              by rw [hc7.2.2.2.2.1, h2s.2.2.2.2.2.1, Function.update_of_ne (by decide),
                h1s.2.2.2.2.2.1, Function.update_of_ne (by decide), h0s.2.2.2.2.2.1]; simp,
              by rw [hc7.2.2.2.2.1, h2s.2.2.2.2.2.1, Function.update_of_ne (by decide),
                h1s.2.2.2.2.2.1]; simp,
              by rw [hc7.2.2.2.2.1, h2s.2.2.2.2.2.1]; simp,
              fun i => by rw [hc7.2.2.2.2.2]; exact h2s.2.2.2.2.2.2.1 i,
              blkHeadsIn_trans hbd6 ?_⟩
            intro r hr i
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
            · exact hbd6 _ le_rfl i
            · rw [hrun6]; change 0 ≤ c7.workTapePos i ∧ c7.workTapePos i ≤ cap
              rw [hc7.2.2.2.2.2, h2s.2.2.2.2.2.2.1 i]; simp [cap]; omega
    · have hsym2 : c2.auxSymbol = none := by
        dsimp only [OneWayInPlaceCfg.auxSymbol_eq]; rw [hc2]; simp [show 2 =
          aux.length + 1 by omega]
      set c3 := oneWayBlockOpTM.step c2
      have hc3 : c3.state = some .copyRest ∧ c3.ioTape = z ∧ c3.writePos.val = 0 ∧
          c3.readPos.val = 1 ∧ c3.workTapePos = fun _ => 1 := by
        unfold c3; dsimp only [OneWayInPlaceTM.step_eq]; rw [hc2]; dsimp only
        rw [oneWayBlockOpTM_tr]; dsimp only
        have : ({ init with
            state := some .readMode,
            auxPos := ⟨2, by omega⟩,
            workTapePos := fun _ => 1 } : OneWayInPlaceCfg 3 BlockOpState aux p).auxSymbol =
            none := by simpa [hc2] using hsym2
        rw [this]; dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
        exact ⟨rfl, rfl, rfl, by simp [OneWayInPlaceCfg.clampReadPos_val, init,
          OneWayInPlaceCfg.init_eq], by funext i; simp⟩
      refine Or.inl ⟨3, by omega, ?_⟩
      have hrun3 : oneWayBlockOpTM.runFrom init 3 = c3 := rfl
      rw [hrun3]
      refine ⟨hc3.1, hc3.2.1, hc3.2.2.1, hc3.2.2.2.1, ?_⟩
      intro r hr i
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · simp [OneWayInPlaceTM.runFrom_eq, init, OneWayInPlaceCfg.init_eq]
      · change 0 ≤ c1.workTapePos i ∧ c1.workTapePos i ≤ cap; rw [hst1]; simp [cap]; omega
      · change 0 ≤ c2.workTapePos i ∧ c2.workTapePos i ≤ cap; rw [hc2]; simp [cap]; omega
      · change 0 ≤ c3.workTapePos i ∧ c3.workTapePos i ≤ cap; rw [hc3.2.2.2.2]; simp [cap]; omega
  · have hsym_ne : c1.auxSymbol ≠ some true := by
      dsimp only [OneWayInPlaceCfg.auxSymbol_eq]; rw [hst1]
      by_cases h0 : 0 < aux.length
      · simp only [show (1 : ℕ) ≠ 0 by decide, show 1 ≠ aux.length + 1 by omega, ↓reduceDIte,
          ne_eq, Option.some.injEq]
        intro h; exact hhdr ⟨h0, h⟩
      · have h0' : aux.length = 0 := by omega
        simp [h0']
    set c2 := oneWayBlockOpTM.step c1
    have hc2 : c2.state = some .copyRest ∧ c2.ioTape = z ∧ c2.writePos.val = 0 ∧
        c2.readPos.val = 1 ∧ c2.workTapePos = fun _ => 1 := by
      unfold c2; dsimp only [OneWayInPlaceTM.step_eq]; rw [hst1]; dsimp only
      rw [oneWayBlockOpTM_tr]; dsimp only
      cases hsy : c1.auxSymbol with
      | none =>
        have : ({ init with
            state := some .readHdr,
            auxPos := ⟨1, by omega⟩,
            workTapePos := fun _ => 1 } : OneWayInPlaceCfg 3 BlockOpState aux p).auxSymbol =
            none := by simpa [c1, hst1] using hsy
        rw [this]; dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
        exact ⟨rfl, rfl, rfl, by simp [OneWayInPlaceCfg.clampReadPos_val, init,
          OneWayInPlaceCfg.init_eq], by funext i; simp⟩
      | some b =>
        cases b with
        | true => exact absurd hsy hsym_ne
        | false =>
          have : ({ init with
              state := some .readHdr,
              auxPos := ⟨1, by omega⟩,
              workTapePos := fun _ => 1 } : OneWayInPlaceCfg 3 BlockOpState aux p).auxSymbol =
              some false := by simpa [c1, hst1] using hsy
          rw [this]; dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
          exact ⟨rfl, rfl, rfl, by simp [OneWayInPlaceCfg.clampReadPos_val, init,
            OneWayInPlaceCfg.init_eq], by funext i; simp⟩
    refine Or.inl ⟨2, by omega, ?_⟩
    have hrun2 : oneWayBlockOpTM.runFrom init 2 = c2 := rfl
    rw [hrun2]
    refine ⟨hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2.1, ?_⟩
    intro r hr i
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simp [OneWayInPlaceTM.runFrom_eq, init, OneWayInPlaceCfg.init_eq]
    · change 0 ≤ c1.workTapePos i ∧ c1.workTapePos i ≤ cap; rw [hst1]; simp [cap]; omega
    · change 0 ≤ c2.workTapePos i ∧ c2.workTapePos i ≤ cap; rw [hc2.2.2.2.2]; simp [cap]; omega

/-- Explicit load-phase specification on well-formed `encBlockCmd` (`delWindow`/`insWindow`). -/
private theorem blk_run_load_valid (mode : Bool) (l0 l1 l2 : List Bool) {p : ℕ} (z : Fin p → Bool) :
    let aux := [true, mode] ++ encTwoBitStream l0 ++ [false, false] ++
      encTwoBitStream l1 ++ [false, false] ++ encTwoBitStream l2
    let init := OneWayInPlaceCfg.init BlockOpState.start aux z
    ∃ t,
      let c := oneWayBlockOpTM.runFrom init t
      c.state = some (.cntScan mode false) ∧ c.ioTape = z ∧ c.writePos.val = 0 ∧
      c.readPos.val = 1 ∧ c.workTapes 0 = tapeSeg l0 ∧ c.workTapes 1 = tapeSeg l1 ∧
      c.workTapes 2 = tapeSeg l2 ∧ (∀ i : Fin 3, c.workTapePos i = 1) := by
  set aux := [true, mode] ++ encTwoBitStream l0 ++ [false, false] ++
    encTwoBitStream l1 ++ [false, false] ++ encTwoBitStream l2
  set init := OneWayInPlaceCfg.init BlockOpState.start aux z
  -- Helper: feeding `encTwoBitStream bs` starting at `aux[pos]` loads `bs` onto tape `fld`.
  have hstream : ∀ (fld : Fin 3) (bs : List Bool) (pos : ℕ)
      (hpos : pos + 2 * bs.length ≤ aux.length)
      (hmatch : ∀ j (hj : j < bs.length),
        aux[pos + 2 * j]'(by omega) = true ∧ aux[pos + 2 * j + 1]'(by omega) = bs[j]'hj)
      (c0 : OneWayInPlaceCfg 3 BlockOpState aux p),
      c0.state = some (.loadTag mode fld) → c0.auxPos.val = pos + 1 →
      c0.ioTape = z → c0.writePos.val = 0 → c0.readPos.val = 0 →
      c0.workTapes fld = tapeSeg [] → (∀ i : Fin 3, c0.workTapePos i = 1) →
      let c := oneWayBlockOpTM.runFrom c0 (2 * bs.length)
      c.state = some (.loadTag mode fld) ∧ c.auxPos.val = pos + 2 * bs.length + 1 ∧
      c.ioTape = z ∧ c.writePos.val = 0 ∧ c.readPos.val = 0 ∧
      c.workTapes = Function.update c0.workTapes fld (tapeSeg bs) ∧
      c.workTapePos = Function.update (fun _ : Fin 3 => (1 : ℤ)) fld ((bs.length : ℤ) + 1) := by
    intro fld bs pos hpos hmatch c0 hs0 hap0 hio0 hwp0 hrp0 htf0 hp0
    have hloop : ∀ k (hk : k ≤ bs.length),
        let c := oneWayBlockOpTM.runFrom c0 (2 * k)
        c.state = some (.loadTag mode fld) ∧ c.auxPos.val = pos + 2 * k + 1 ∧
        c.ioTape = z ∧ c.writePos.val = 0 ∧ c.readPos.val = 0 ∧
        c.workTapes = Function.update c0.workTapes fld (tapeSeg (bs.take k)) ∧
        c.workTapePos = Function.update (fun _ : Fin 3 => (1 : ℤ)) fld ((k : ℤ) + 1) := by
      intro k hk
      induction k with
      | zero =>
        simp only [mul_zero, OneWayInPlaceTM.runFrom_eq, Function.iterate_zero_apply, Nat.cast_zero,
          zero_add, List.take_zero]
        refine ⟨hs0, by omega, hio0, hwp0, hrp0, ?_, ?_⟩
        · funext i; by_cases hi : i = fld <;> simp [hi, htf0]
        · funext i; by_cases hi : i = fld <;> simp [hi, hp0]
      | succ k ih =>
        obtain ⟨hs, hap, hio, hwp, hrp, hwt, hwp'⟩ := ih (by omega)
        set ck := oneWayBlockOpTM.runFrom c0 (2 * k)
        have hmt := hmatch k (by omega)
        have hsym1 : ck.auxSymbol = some true := by
          dsimp only [OneWayInPlaceCfg.auxSymbol_eq]
          have h1 : ck.auxPos.val ≠ 0 := by omega
          have h2 : ck.auxPos.val ≠ aux.length + 1 := by omega
          simp only [h1, h2, ↓reduceDIte]
          congr 1; convert hmt.1 using 2; omega
        set ck1 := oneWayBlockOpTM.step ck
        have hck1 : ck1.state = some (.loadBit mode fld) ∧ ck1.auxPos.val = pos + 2 * k + 2 ∧
            ck1.ioTape = z ∧ ck1.writePos.val = 0 ∧ ck1.readPos.val = 0 ∧
            ck1.workTapes = ck.workTapes ∧ ck1.workTapePos = ck.workTapePos := by
          unfold ck1; dsimp only [OneWayInPlaceTM.step_eq]; rw [hs]; dsimp only
          rw [oneWayBlockOpTM_tr]; dsimp only; rw [hsym1]
          dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
          exact ⟨rfl, by rw [moveInputPos_one_val _ (by omega), hap],
            hio, hwp, by simp [OneWayInPlaceCfg.clampReadPos_val, hwp, hrp],
            rfl, by funext i; simp⟩
        have hsym2 : ck1.auxSymbol = some (bs[k]'(by omega)) := by
          dsimp only [OneWayInPlaceCfg.auxSymbol_eq]
          have h1 : ck1.auxPos.val ≠ 0 := by rw [hck1.2.1]; omega
          have h2 : ck1.auxPos.val ≠ aux.length + 1 := by rw [hck1.2.1]; omega
          simp only [h1, h2, ↓reduceDIte]
          congr 1; convert hmt.2 using 2; rw [hck1.2.1]; omega
        have hrun2 : oneWayBlockOpTM.runFrom c0 (2 * (k + 1)) = oneWayBlockOpTM.step ck1 := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, OneWayInPlaceTM.runFrom_succ,
            OneWayInPlaceTM.runFrom_succ]
        rw [hrun2]; dsimp only [OneWayInPlaceTM.step_eq]; rw [hck1.1]; dsimp only
        rw [oneWayBlockOpTM_tr]; dsimp only
        rw [hsym2]; dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkOne_eq]
        refine ⟨rfl, by rw [moveInputPos_one_val _ (by rw [hck1.2.1]; omega), hck1.2.1]; omega,
          hck1.2.2.1, hck1.2.2.2.1,
          by simp [OneWayInPlaceCfg.clampReadPos_val, hck1.2.2.2.1, hck1.2.2.2.2.1], ?_, ?_⟩
        · funext i
          by_cases hi : i = fld
          · subst hi
            simp only [↓reduceIte, Function.update_self, hck1.2.2.2.2.2.1, hck1.2.2.2.2.2.2,
              hwt, hwp']
            have htk : (bs.take k).length = k := by simp [List.length_take]; omega
            rw [show ((k : ℤ) + 1) = (((bs.take k).length : ℤ) + 1) by omega,
              tapeSeg_append_one, ← List.take_succ_eq_append_getElem (by omega)]
          · simp [hi, hck1.2.2.2.2.2.1, hwt]
        · funext i
          by_cases hi : i = fld
          · subst hi; simp [hck1.2.2.2.2.2.2, hwp']
          · simp [hi, hck1.2.2.2.2.2.2, hwp']
    simpa [List.take_length] using hloop bs.length le_rfl
  -- Match helper for `encTwoBitStream`.
  have henc_get : ∀ (bs : List Bool) (j : ℕ) (hj : j < bs.length),
      (encTwoBitStream bs)[2 * j]'(by rw [length_encTwoBitStream]; omega) = true ∧
      (encTwoBitStream bs)[2 * j + 1]'(by rw [length_encTwoBitStream]; omega) = bs[j]'hj := by
    intro bs
    induction bs with
    | nil => intro j hj; simp at hj
    | cons b bs ih =>
      intro j hj
      cases j with
      | zero => simp [encTwoBitStream_cons]
      | succ j =>
        have := ih j (by simpa using hj)
        simpa [encTwoBitStream_cons, show 2 * (j + 1) = (2 * j) + 2 by omega] using this
  -- Run 3 header steps: `.start` → `.readHdr` → `.readMode` → `.loadTag mode 0`.
  have haux_ge : 2 ≤ aux.length := by simp [aux]
  set c3 := oneWayBlockOpTM.runFrom init 3
  have hc3 : c3 =
      { init with
        state := some (.loadTag mode 0),
        auxPos := ⟨3, by omega⟩,
        workTapePos := fun _ => 1 } := by
    have h1 := blk_run_step1 aux z
    have h2 : oneWayBlockOpTM.runFrom init 2 =
        { init with
          state := some .readMode,
          auxPos := ⟨2, by omega⟩,
          workTapePos := fun _ => 1 } := by
      change oneWayBlockOpTM.step (oneWayBlockOpTM.runFrom init 1) = _
      rw [h1]; dsimp only [OneWayInPlaceTM.step_eq]; rw [oneWayBlockOpTM_tr]; dsimp only
      have hsym : ({ init with
          state := some .readHdr,
          auxPos := ⟨1, by omega⟩,
          workTapePos := fun _ => 1 } : OneWayInPlaceCfg 3 BlockOpState aux p).auxSymbol =
          some true := by
        dsimp only [OneWayInPlaceCfg.auxSymbol_eq]; simp [aux]
      rw [hsym]; dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
      refine OneWayInPlaceCfg.ext rfl
        (by apply Fin.ext; rw [moveInputPos_one_val _ (by change 1 ≠ aux.length + 1; omega)])
        rfl rfl (by ext; simp [OneWayInPlaceCfg.clampReadPos_val, init, OneWayInPlaceCfg.init_eq])
        rfl (by funext i; simp)
    change oneWayBlockOpTM.step (oneWayBlockOpTM.runFrom init 2) = _
    rw [h2]; dsimp only [OneWayInPlaceTM.step_eq]; rw [oneWayBlockOpTM_tr]; dsimp only
    have hsym : ({ init with
        state := some .readMode,
        auxPos := ⟨2, by omega⟩,
        workTapePos := fun _ => 1 } : OneWayInPlaceCfg 3 BlockOpState aux p).auxSymbol =
        some mode := by
      dsimp only [OneWayInPlaceCfg.auxSymbol_eq]; simp [aux]
    rw [hsym]; dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
    refine OneWayInPlaceCfg.ext rfl
      (by apply Fin.ext; rw [moveInputPos_one_val _ (by change 2 ≠ aux.length + 1; omega)])
      rfl rfl (by ext; simp [OneWayInPlaceCfg.clampReadPos_val, init, OneWayInPlaceCfg.init_eq])
      rfl (by funext i; simp)
  have hnil : (fun _ : ℤ => (none : Option Bool)) = tapeSeg [] := by
    funext x; rw [tapeSeg_eq]; simp; omega
  have haux_len : aux.length = 2 + 2 * l0.length + 2 + 2 * l1.length + 2 + 2 * l2.length := by
    simp [aux, length_encTwoBitStream]; omega
  -- Load field 0 (`l0`), consume `[false, false]`, rewind tape 0.
  have hs0 := hstream 0 l0 2 (by omega) (fun j hj => by
    have h0 := henc_get l0 j hj
    have hg : ∀ idx (hidx : idx < (encTwoBitStream l0).length),
        aux[2 + idx]'(by rw [length_encTwoBitStream] at hidx; omega) =
          (encTwoBitStream l0)[idx]'hidx := by
      intro idx hidx
      refine list_getElem_of_getElem?_eq _ ?_
      have hpre : ([true, mode] : List Bool).length = 2 := rfl
      rw [show aux = [true, mode] ++ (encTwoBitStream l0 ++ [false, false] ++
          encTwoBitStream l1 ++ [false, false] ++ encTwoBitStream l2) by simp [aux],
        List.getElem?_append_right (by omega), hpre, show 2 + idx - 2 = idx by omega,
        List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx]
    exact ⟨(hg (2 * j) (by rw [length_encTwoBitStream]; omega)).trans h0.1,
      (hg (2 * j + 1) (by rw [length_encTwoBitStream]; omega)).trans h0.2⟩)
    c3 (by rw [hc3]) (by rw [hc3]) (by rw [hc3]; rfl) (by rw [hc3]; rfl) (by rw [hc3]; rfl)
    (by rw [hc3]; exact hnil) (fun i => by rw [hc3])
  set p1 := 2 + 2 * l0.length
  set c3a := oneWayBlockOpTM.runFrom c3 (2 * l0.length)
  have hsep0a : aux[p1]'(by omega) = false := by
    refine list_getElem_of_getElem?_eq _ ?_
    have hpre : ([true, mode] ++ encTwoBitStream l0).length = p1 := by
      simp [p1, length_encTwoBitStream]; omega
    rw [show aux = ([true, mode] ++ encTwoBitStream l0) ++
        ([false, false] ++ encTwoBitStream l1 ++ [false, false] ++ encTwoBitStream l2) by
        simp [aux],
      List.getElem?_append_right (by omega), hpre, Nat.sub_self]; rfl
  have hsep0b : aux[p1 + 1]'(by omega) = false := by
    refine list_getElem_of_getElem?_eq _ ?_
    have hpre : ([true, mode] ++ encTwoBitStream l0).length = p1 := by
      simp [p1, length_encTwoBitStream]; omega
    rw [show aux = ([true, mode] ++ encTwoBitStream l0) ++
        ([false, false] ++ encTwoBitStream l1 ++ [false, false] ++ encTwoBitStream l2) by
        simp [aux],
      List.getElem?_append_right (by omega), hpre, show p1 + 1 - p1 = 1 by omega]; rfl
  -- Helper: consume `[false, false]` separator and rewind tape `fld < 2` to next field.
  have hsep_rew : ∀ (fld : Fin 3) (hf : fld.val < 2) (bs : List Bool) (pos : ℕ) (hpos : pos + 2 ≤
    aux.length)
      (hb0 : aux[pos]'(by omega) = false) (hb1 : aux[pos + 1]'(by omega) = false)
      (c : OneWayInPlaceCfg 3 BlockOpState aux p),
      c.state = some (.loadTag mode fld) → c.auxPos.val = pos + 1 →
      c.ioTape = z → c.writePos.val = 0 → c.readPos.val = 0 →
      c.workTapes fld = tapeSeg bs →
      c.workTapePos = Function.update (fun _ : Fin 3 => (1 : ℤ)) fld ((bs.length : ℤ) + 1) →
      let c' := oneWayBlockOpTM.runFrom c (2 + (bs.length + 1) + 1)
      c'.state = some (.loadTag mode ⟨fld.val + 1, by omega⟩) ∧
      c'.auxPos.val = pos + 2 + 1 ∧ c'.ioTape = z ∧ c'.writePos.val = 0 ∧ c'.readPos.val = 0 ∧
      c'.workTapes = c.workTapes ∧ (∀ i : Fin 3, c'.workTapePos i = 1) := by
    intro fld hf bs pos hpos hb0 hb1 c hsc hapc hioc hwpc hrpc htfc hwpc'
    have hsym0 : c.auxSymbol = some false := by
      dsimp only [OneWayInPlaceCfg.auxSymbol_eq]
      simp only [show c.auxPos.val ≠ 0 by omega, show c.auxPos.val ≠ aux.length + 1 by omega,
        ↓reduceDIte]
      congr 1; convert hb0 using 2; omega
    set ca := oneWayBlockOpTM.step c
    have hca : ca.state = some (.skipSep mode ⟨fld.val, hf⟩) ∧ ca.auxPos.val = pos + 2 ∧
        ca.ioTape = z ∧ ca.writePos.val = 0 ∧ ca.readPos.val = 0 ∧
        ca.workTapes = c.workTapes ∧ ca.workTapePos = c.workTapePos := by
      unfold ca; dsimp only [OneWayInPlaceTM.step_eq]; rw [hsc]; dsimp only
      rw [oneWayBlockOpTM_tr]; dsimp only
      rw [hsym0]; simp only [hf, ↓reduceDIte]
      dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
      exact ⟨rfl, by rw [moveInputPos_one_val _ (by omega), hapc],
        hioc, hwpc, by simp [OneWayInPlaceCfg.clampReadPos_val, hwpc, hrpc],
        rfl, by funext i; simp⟩
    have hsym1 : ca.auxSymbol = some false := by
      dsimp only [OneWayInPlaceCfg.auxSymbol_eq]
      simp only [show ca.auxPos.val ≠ 0 by rw [hca.2.1]; omega,
        show ca.auxPos.val ≠ aux.length + 1 by rw [hca.2.1]; omega, ↓reduceDIte]
      congr 1; convert hb1 using 2; rw [hca.2.1]; omega
    set cb := oneWayBlockOpTM.step ca
    have hcb : cb.state = some (.rewLoad mode fld) ∧ cb.auxPos.val = pos + 2 + 1 ∧
        cb.ioTape = z ∧ cb.writePos.val = 0 ∧ cb.readPos.val = 0 ∧
        cb.workTapes = c.workTapes ∧
        cb.workTapePos = Function.update (fun _ : Fin 3 => (1 : ℤ)) fld (bs.length : ℤ) := by
      unfold cb; dsimp only [OneWayInPlaceTM.step_eq]; rw [hca.1]; dsimp only
      rw [oneWayBlockOpTM_tr]; dsimp only
      rw [hsym1]; dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkOne_eq]
      have hfeq : (⟨fld.val, by omega⟩ : Fin 3) = fld := Fin.ext rfl
      simp only [hfeq]
      refine ⟨trivial, by rw [moveInputPos_one_val _ (by rw [hca.2.1]; omega), hca.2.1],
        hca.2.2.1, hca.2.2.2.1,
        by simp [OneWayInPlaceCfg.clampReadPos_val, hca.2.2.2.1, hca.2.2.2.2.1],
        by funext i; by_cases hi : i = fld <;> simp [hi, hca.2.2.2.2.2.1],
        by funext i; by_cases hi : i = fld
           · subst hi; simp [hca.2.2.2.2.2.2, hwpc']
           · simp [hi, hca.2.2.2.2.2.2, hwpc']⟩
    have hrew := blk_run_rewTape cb (.rewLoad mode fld) (.rewLoadStep mode fld)
      fld bs bs.length (bs.length + 1) hcb.1
      (by have := hcb.2.2.2.1; have := hcb.2.2.2.2.1; omega)
      (by rw [hcb.2.2.2.2.2.1]; exact htfc)
      (by rw [hcb.2.2.2.2.2.2]; simp) le_rfl le_rfl
      (fun i => by rw [hcb.2.2.2.2.2.2]; by_cases hi : i = fld <;> simp [hi])
      (fun _ _ wS b hb => by rw [oneWayBlockOpTM_tr]; dsimp only; rw [hb])
      (fun _ _ wS hb => by rw [oneWayBlockOpTM_tr]; dsimp only; rw [hb])
    set cc := oneWayBlockOpTM.runFrom cb (bs.length + 1)
    have hrun : oneWayBlockOpTM.runFrom c (2 + (bs.length + 1) + 1) =
        oneWayBlockOpTM.step cc := by
      have hcb_run : oneWayBlockOpTM.runFrom c 2 = cb := rfl
      rw [OneWayInPlaceTM.runFrom_succ, blk_runFrom_add, hcb_run]
    rw [hrun]; dsimp only [OneWayInPlaceTM.step_eq]
    rw [show cc.state = some (.rewLoadStep mode fld) from hrew.1]; dsimp only
    rw [oneWayBlockOpTM_tr]; dsimp only
    simp only [hf, ↓reduceDIte]
    dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
    have hwp_cc : cc.writePos.val = 0 := by
      rw [show cc.writePos = cb.writePos from hrew.2.2.2.1, hcb.2.2.2.1]
    have hrp_cc : cc.readPos.val = 0 := by
      rw [show cc.readPos = cb.readPos from hrew.2.2.2.2.1, hcb.2.2.2.2.1]
    exact ⟨rfl,
      by rw [Turing.moveInputPos_zero, show cc.auxPos = cb.auxPos from hrew.2.1, hcb.2.1],
      (show cc.ioTape = cb.ioTape from hrew.2.2.1).trans hcb.2.2.1,
      hwp_cc, by rw [OneWayInPlaceCfg.clampReadPos_val]; dsimp only; omega,
      (show cc.workTapes = cb.workTapes from hrew.2.2.2.2.2.1).trans hcb.2.2.2.2.2.1,
      fun i => by
                  rw [show cc.workTapePos = Function.update cb.workTapePos fld 1 from
                    hrew.2.2.2.2.2.2.1, hcb.2.2.2.2.2.2]
                  by_cases hi : i = fld <;> simp [hi]⟩
  have hr0 := hsep_rew 0 (by decide) l0 p1 (by omega) hsep0a hsep0b c3a hs0.1 hs0.2.1 hs0.2.2.1
    hs0.2.2.2.1 hs0.2.2.2.2.1 (by rw [hs0.2.2.2.2.2.1]; simp) hs0.2.2.2.2.2.2
  set c4 := oneWayBlockOpTM.runFrom c3a (2 + (l0.length + 1) + 1)
  -- Load field 1 (`l1`), consume `[false, false]`, rewind tape 1.
  have hs1 := hstream 1 l1 (p1 + 2) (by omega) (fun j hj => by
    have h1 := henc_get l1 j hj
    have hg : ∀ idx (hidx : idx < (encTwoBitStream l1).length),
        aux[p1 + 2 + idx]'(by rw [length_encTwoBitStream] at hidx; omega) =
          (encTwoBitStream l1)[idx]'hidx := by
      intro idx hidx
      refine list_getElem_of_getElem?_eq _ ?_
      have hpre : ([true, mode] ++ encTwoBitStream l0 ++ [false, false]).length = p1 + 2 := by
        simp [p1, length_encTwoBitStream]; omega
      rw [show aux = ([true, mode] ++ encTwoBitStream l0 ++ [false, false]) ++
          (encTwoBitStream l1 ++ ([false, false] ++ encTwoBitStream l2)) by simp [aux],
        List.getElem?_append_right (by omega), hpre,
        show p1 + 2 + idx - (p1 + 2) = idx by omega,
        List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx]
    exact ⟨(hg (2 * j) (by rw [length_encTwoBitStream]; omega)).trans h1.1,
      (hg (2 * j + 1) (by rw [length_encTwoBitStream]; omega)).trans h1.2⟩)
    c4 hr0.1 hr0.2.1 hr0.2.2.1 hr0.2.2.2.1 hr0.2.2.2.2.1
    (by rw [hr0.2.2.2.2.2.1, hs0.2.2.2.2.2.1, Function.update_of_ne (by decide), hc3]; exact hnil)
    hr0.2.2.2.2.2.2
  set p2 := p1 + 2 + 2 * l1.length
  set c4a := oneWayBlockOpTM.runFrom c4 (2 * l1.length)
  have hsep1a : aux[p2]'(by omega) = false := by
    refine list_getElem_of_getElem?_eq _ ?_
    have hpre : ([true, mode] ++ encTwoBitStream l0 ++ [false, false] ++
        encTwoBitStream l1).length = p2 := by simp [p2, p1, length_encTwoBitStream]; omega
    rw [show aux = ([true, mode] ++ encTwoBitStream l0 ++ [false, false] ++ encTwoBitStream l1) ++
        ([false, false] ++ encTwoBitStream l2) by simp [aux],
      List.getElem?_append_right (by omega), hpre, Nat.sub_self]; rfl
  have hsep1b : aux[p2 + 1]'(by omega) = false := by
    refine list_getElem_of_getElem?_eq _ ?_
    have hpre : ([true, mode] ++ encTwoBitStream l0 ++ [false, false] ++
        encTwoBitStream l1).length = p2 := by simp [p2, p1, length_encTwoBitStream]; omega
    rw [show aux = ([true, mode] ++ encTwoBitStream l0 ++ [false, false] ++ encTwoBitStream l1) ++
        ([false, false] ++ encTwoBitStream l2) by simp [aux],
      List.getElem?_append_right (by omega), hpre, show p2 + 1 - p2 = 1 by omega]; rfl
  have hr1 := hsep_rew 1 (by decide) l1 p2 (by omega) hsep1a hsep1b c4a hs1.1 hs1.2.1 hs1.2.2.1
    hs1.2.2.2.1 hs1.2.2.2.2.1 (by rw [hs1.2.2.2.2.2.1]; simp) hs1.2.2.2.2.2.2
  set c5 := oneWayBlockOpTM.runFrom c4a (2 + (l1.length + 1) + 1)
  -- Load field 2 (`l2`), hit `none`, rewind tape 2, `.startRead` → `.cntScan mode false`.
  have hs2 := hstream 2 l2 (p2 + 2) (by omega) (fun j hj => by
    have h2 := henc_get l2 j hj
    have hg : ∀ idx (hidx : idx < (encTwoBitStream l2).length),
        aux[p2 + 2 + idx]'(by rw [length_encTwoBitStream] at hidx; omega) =
          (encTwoBitStream l2)[idx]'hidx := by
      intro idx hidx
      refine list_getElem_of_getElem?_eq _ ?_
      have hpre : ([true, mode] ++ encTwoBitStream l0 ++ [false, false] ++
          encTwoBitStream l1 ++ [false, false]).length = p2 + 2 := by
        simp [p2, p1, length_encTwoBitStream]; omega
      rw [show aux = ([true, mode] ++ encTwoBitStream l0 ++ [false, false] ++
          encTwoBitStream l1 ++ [false, false]) ++ encTwoBitStream l2 by simp [aux],
        List.getElem?_append_right (by omega), hpre, show p2 + 2 + idx - (p2 + 2) = idx by omega,
        List.getElem?_eq_getElem hidx]
    exact ⟨(hg (2 * j) (by rw [length_encTwoBitStream]; omega)).trans h2.1,
      (hg (2 * j + 1) (by rw [length_encTwoBitStream]; omega)).trans h2.2⟩)
    c5 hr1.1 hr1.2.1 hr1.2.2.1 hr1.2.2.2.1 hr1.2.2.2.2.1
    (by rw [hr1.2.2.2.2.2.1, hs1.2.2.2.2.2.1, Function.update_of_ne (by decide),
      hr0.2.2.2.2.2.1, hs0.2.2.2.2.2.1, Function.update_of_ne (by decide), hc3]; exact hnil)
    hr1.2.2.2.2.2.2
  set c5a := oneWayBlockOpTM.runFrom c5 (2 * l2.length)
  have hsym_end : c5a.auxSymbol = none := by
    dsimp only [OneWayInPlaceCfg.auxSymbol_eq]
    simp [show c5a.auxPos.val = aux.length + 1 by have := hs2.2.1; omega]
  set c5b := oneWayBlockOpTM.step c5a
  have hc5b : c5b.state = some (.rewLoad mode 2) ∧ c5b.ioTape = z ∧ c5b.writePos.val = 0 ∧
      c5b.readPos.val = 0 ∧ c5b.workTapes = c5a.workTapes ∧
      c5b.workTapePos = Function.update (fun _ : Fin 3 => (1 : ℤ)) 2 (l2.length : ℤ) := by
    unfold c5b; dsimp only [OneWayInPlaceTM.step_eq]; rw [hs2.1]; dsimp only
    rw [oneWayBlockOpTM_tr]; dsimp only
    rw [hsym_end]
    dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkOne_eq]
    refine ⟨rfl, hs2.2.2.1, hs2.2.2.2.1,
      by simp [OneWayInPlaceCfg.clampReadPos_val, hs2.2.2.2.1, hs2.2.2.2.2.1],
      by funext i; by_cases hi : i = 2 <;> simp [hi],
      by funext i; by_cases hi : i = 2
         · subst hi; simp [hs2.2.2.2.2.2.2]
         · simp [hi, hs2.2.2.2.2.2.2]⟩
  have hrew2 := blk_run_rewTape c5b (.rewLoad mode 2) (.rewLoadStep mode 2) 2 l2 l2.length
    (l2.length + 1) hc5b.1 (by have := hc5b.2.2.1; have := hc5b.2.2.2.1; omega)
    (by rw [hc5b.2.2.2.2.1, hs2.2.2.2.2.2.1]; simp)
    (by rw [hc5b.2.2.2.2.2]; simp) le_rfl le_rfl
    (fun i => by rw [hc5b.2.2.2.2.2]; by_cases hi : i = 2 <;> simp [hi])
    (fun _ _ wS b hb => by rw [oneWayBlockOpTM_tr]; dsimp only; rw [hb])
    (fun _ _ wS hb => by rw [oneWayBlockOpTM_tr]; dsimp only; rw [hb])
  set c5c := oneWayBlockOpTM.runFrom c5b (l2.length + 1)
  set c5d := oneWayBlockOpTM.step c5c
  have hc5d : c5d.state = some (.startRead mode) ∧ c5d.ioTape = z ∧ c5d.writePos.val = 0 ∧
      c5d.readPos.val = 1 ∧ c5d.workTapes = c5a.workTapes ∧
      (∀ i : Fin 3, c5d.workTapePos i = 1) := by
    unfold c5d; dsimp only [OneWayInPlaceTM.step_eq]
    rw [show c5c.state = some (.rewLoadStep mode 2) from hrew2.1]; dsimp only
    rw [oneWayBlockOpTM_tr]; dsimp only
    simp only [show ¬ (2 : Fin 3).val < 2 by decide, ↓reduceDIte]
    dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
    have hwp_5c : c5c.writePos.val = 0 := by
      rw [show c5c.writePos = c5b.writePos from hrew2.2.2.2.1, hc5b.2.2.1]
    have hrp_5c : c5c.readPos.val = 0 := by
      rw [show c5c.readPos = c5b.readPos from hrew2.2.2.2.2.1, hc5b.2.2.2.1]
    exact ⟨rfl, (show c5c.ioTape = c5b.ioTape from hrew2.2.2.1).trans hc5b.2.1, hwp_5c,
      by rw [OneWayInPlaceCfg.clampReadPos_val]; dsimp only; omega,
      (show c5c.workTapes = c5b.workTapes from hrew2.2.2.2.2.2.1).trans hc5b.2.2.2.2.1,
      fun i => by
                  rw [show c5c.workTapePos = Function.update c5b.workTapePos 2 1 from
                    hrew2.2.2.2.2.2.2.1, hc5b.2.2.2.2.2]
                  by_cases hi : i = 2 <;> simp [hi]⟩
  set c5e := oneWayBlockOpTM.step c5d
  set tTot := 3 + 2 * l0.length + (2 + (l0.length + 1) + 1) + 2 * l1.length +
    (2 + (l1.length + 1) + 1) + 2 * l2.length + 1 + (l2.length + 1) + 1 + 1
  have hrunTot : oneWayBlockOpTM.runFrom init tTot = c5e := by
    dsimp only [tTot]
    rw [blk_runFrom_add init _ 1, blk_runFrom_add init _ 1,
      blk_runFrom_add init _ (l2.length + 1), blk_runFrom_add init _ 1,
      blk_runFrom_add init _ (2 * l2.length),
      blk_runFrom_add init _ (2 + (l1.length + 1) + 1),
      blk_runFrom_add init _ (2 * l1.length),
      blk_runFrom_add init _ (2 + (l0.length + 1) + 1),
      blk_runFrom_add init 3 (2 * l0.length)]
    rfl
  refine ⟨tTot, ?_⟩
  rw [hrunTot]; unfold c5e; dsimp only [OneWayInPlaceTM.step_eq]; rw [hc5d.1]; dsimp only
  rw [oneWayBlockOpTM_tr]; dsimp only
  dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
  refine ⟨rfl, hc5d.2.1, hc5d.2.2.1,
    by simp [OneWayInPlaceCfg.clampReadPos_val, hc5d.2.2.1, hc5d.2.2.2.1],
    by rw [hc5d.2.2.2.2.1, hs2.2.2.2.2.2.1, Function.update_of_ne (by decide),
      hr1.2.2.2.2.2.1, hs1.2.2.2.2.2.1, Function.update_of_ne (by decide),
      hr0.2.2.2.2.2.1, hs0.2.2.2.2.2.1]; simp,
    by rw [hc5d.2.2.2.2.1, hs2.2.2.2.2.2.1, Function.update_of_ne (by decide),
      hr1.2.2.2.2.2.1, hs1.2.2.2.2.2.1]; simp,
    by rw [hc5d.2.2.2.2.1, hs2.2.2.2.2.2.1]; simp,
    fun i => by simp [hc5d.2.2.2.2.2 i]⟩

/-- Explicit halting-time upper bound for `oneWayBlockOpTM` on any `(aux, z)`. -/
@[expose] def blockOpTimeBound (aux z : List Bool) : ℕ :=
  20 * (aux.length + 3) * (z.length + 3) + 100

/-- Universal computable linear-aux `1way-inplaceFL` block-operation function. -/
@[expose] def oneWayBlockOpFn (p : List Bool × List Bool) : List Bool :=
  List.ofFn (oneWayBlockOpTM.run p.1 (fun i : Fin p.2.length => p.2[i.val]'i.isLt)
    (blockOpTimeBound p.1 p.2)).ioTape

/-- `oneWayBlockOpTM` halts within `blockOpTimeBound aux z` with `writePos = z.length` and all 3
work heads within `[0, aux.length + 2]` on every `(aux, z)`. -/
private theorem oneWayBlockOpTM_halts_all (aux z : List Bool) :
    let orig : Fin z.length → Bool := fun i => z[i]
    let fin := oneWayBlockOpTM.run aux orig (blockOpTimeBound aux z)
    fin.state = none ∧ fin.writePos.val = z.length ∧
    oneWayBlockOpTM.workSpace (OneWayInPlaceCfg.init .start aux orig)
      (blockOpTimeBound aux z) ≤ 3 * (aux.length + 3) := by
  set orig : Fin z.length → Bool := fun i => z[i]
  set init := OneWayInPlaceCfg.init BlockOpState.start aux orig
  set cap := aux.length + 2
  have hex : ∃ t ≤ blockOpTimeBound aux z,
      let fin := oneWayBlockOpTM.runFrom init t
      fin.state = none ∧ fin.writePos.val = z.length ∧ BlkHeadsIn aux init t cap := by
    rcases blk_run_load_any aux orig with ⟨tL, htL, hsL, hioL, hwL, hrL, hbdL⟩ |
        ⟨mode, l0, l1, l2, tL, hl0, hl1, hl2, htL, hsL, hioL, hwL, hrL, ht0, ht1, ht2, hpL, hbdL⟩
    · set cL := oneWayBlockOpTM.runFrom init tL
      have hrest := blk_run_copyRest orig cL cap hsL (by omega)
        (fun _ _ => by rw [hioL]) (hbdL _ le_rfl)
      set tR := z.length - cL.writePos.val + 1
      have htR : tR ≤ z.length + 1 := by omega
      have htB : tL + tR ≤ blockOpTimeBound aux z := by
        unfold blockOpTimeBound; nlinarith only [htL, htR]
      refine ⟨tL + tR, htB, ?_⟩
      rw [blk_runFrom_add]; exact ⟨hrest.1, hrest.2.1, blkHeadsIn_trans hbdL hrest.2.2.2⟩
    · set cL := oneWayBlockOpTM.runFrom init tL
      have hA := blk_run_phaseA orig mode l0 l1 l2 cap cL hsL hioL hwL hrL ht0 ht1 ht2 hpL
        (by omega) (by omega)
      by_cases hle0 : lsbVal l0 ≤ z.length
      · simp only [hle0, ↓reduceIte] at hA
        obtain ⟨tA, htA, hsA, hioA, hwA, hrA, ht1A, ht2A, hpA, hbdA⟩ := hA
        have htA' : tA ≤ (z.length + 1) * (4 * aux.length + 7) :=
          htA.trans (Nat.mul_le_mul (by omega) (by omega))
        set cA := oneWayBlockOpTM.runFrom cL tA
        cases mode with
        | false =>
          simp only [Bool.not_false, ↓reduceIte] at hsA
          have hD := blk_run_del orig (lsbVal l0) hle0 l1 l2 cap cA hsA hioA hwA hrA ht1A ht2A
            hpA (by omega) (by omega)
          obtain ⟨tD, htD, hfin, hwp_fin, hbdD, -⟩ := hD
          have htD' : tD ≤ (z.length + 2) * (4 * aux.length + 10) + 4 * aux.length + 20 :=
            htD.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
              (by omega)) le_rfl)
          refine ⟨tL + (tA + tD), by unfold blockOpTimeBound; nlinarith only [htL, htA', htD'], ?_⟩
          rw [blk_runFrom_add, blk_runFrom_add]
          exact ⟨hfin, hwp_fin, blkHeadsIn_trans hbdL (blkHeadsIn_trans hbdA hbdD)⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsA
          have hI := blk_run_ins orig (lsbVal l0) hle0 l1 l2 cap cA hsA hioA hwA hrA ht1A ht2A
            hpA (by omega) (by omega)
          obtain ⟨tI, htI, hfin, hwp_fin, hbdI, -⟩ := hI
          have htI' : tI ≤ (z.length + 2) * (6 * aux.length + 12) + 4 * aux.length + 20 :=
            htI.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
              (by omega)) le_rfl)
          refine ⟨tL + (tA + tI), by unfold blockOpTimeBound; nlinarith only [htL, htA', htI'], ?_⟩
          rw [blk_runFrom_add, blk_runFrom_add]
          exact ⟨hfin, hwp_fin, blkHeadsIn_trans hbdL (blkHeadsIn_trans hbdA hbdI)⟩
      · simp only [hle0, ↓reduceIte] at hA
        obtain ⟨tA, htA, hfin, hwp_fin, hbdA⟩ := hA
        have htA' : tA ≤ (z.length + 1) * (4 * aux.length + 7) + (z.length + 1) :=
          htA.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) le_rfl)
        refine ⟨tL + tA, by unfold blockOpTimeBound; nlinarith only [htL, htA'], ?_⟩
        rw [blk_runFrom_add]
        exact ⟨hfin, hwp_fin, blkHeadsIn_trans hbdL hbdA⟩
  obtain ⟨t, ht_le, hst, hwp, hbd⟩ := hex
  have heq := OneWayInPlaceTM.runFrom_eq_of_halted oneWayBlockOpTM init ht_le hst
  refine ⟨by
      change (oneWayBlockOpTM.runFrom init (blockOpTimeBound aux z)).state = none
      rw [heq]; exact hst,
    by
      change (oneWayBlockOpTM.runFrom init (blockOpTimeBound aux z)).writePos.val = z.length
      rw [heq]; exact hwp, ?_⟩
  dsimp only [OneWayInPlaceTM.workSpace_eq]
  have hper : ∀ i : Fin 3,
      (oneWayBlockOpTM.visitedByTape init (blockOpTimeBound aux z) i).card ≤ aux.length + 3 := by
    intro i
    have hsub : oneWayBlockOpTM.visitedByTape init (blockOpTimeBound aux z) i ⊆
        Finset.Icc (0 : ℤ) (cap : ℤ) := by
      intro pos hpos
      simp only [OneWayInPlaceTM.visitedByTape_eq, Finset.mem_image, Finset.mem_range] at hpos
      obtain ⟨r, -, rfl⟩ := hpos
      simp only [Finset.mem_Icc]
      by_cases hrt : r ≤ t
      · exact hbd r hrt i
      · rw [OneWayInPlaceTM.runFrom_eq_of_halted oneWayBlockOpTM init (by omega) hst]
        exact hbd t le_rfl i
    have hc := Finset.card_le_card hsub
    rw [Int.card_Icc] at hc
    have : ((cap : ℤ) + 1 - 0).toNat = aux.length + 3 := by dsimp [cap]; omega
    rwa [this] at hc
  calc ∑ i : Fin 3, (oneWayBlockOpTM.visitedByTape init (blockOpTimeBound aux z) i).card
      ≤ ∑ _i : Fin 3, (aux.length + 3) := Finset.sum_le_sum fun i _ => hper i
    _ = 3 * (aux.length + 3) := by simp

/-- `oneWayBlockOpFn` is a linear-aux `1way-inplaceFL` transform. -/
theorem oneWayInPlaceLinearAux_oneWayBlockOp : OneWayInPlaceLinearAux oneWayBlockOpFn := by
  refine ⟨fun p => by simp [oneWayBlockOpFn], 3, BlockOpState, inferInstance, oneWayBlockOpTM,
    9, fun p => blockOpTimeBound p.1 p.2, fun p => ?_⟩
  have h := oneWayBlockOpTM_halts_all p.1 p.2
  exact ⟨h.1, h.2.1, rfl, h.2.2.trans (by omega)⟩

/-- Exact semantics of `oneWayBlockOpFn` on `encBlockCmd .nop`. -/
theorem oneWayBlockOpFn_nop (z : List Bool) :
    oneWayBlockOpFn (encBlockCmd .nop, z) = z := by
  set aux := encBlockCmd .nop
  set orig : Fin z.length → Bool := fun i => z[i]
  set init := OneWayInPlaceCfg.init BlockOpState.start aux orig
  have haux_len : aux.length = 1 := by simp [aux, encBlockCmd_nop]
  have hst2 : oneWayBlockOpTM.runFrom init 2 =
      { init with
        state := some .copyRest,
        auxPos := ⟨1, by omega⟩,
        readPos := ⟨1, by omega⟩,
        workTapePos := fun _ => 1 } := by
    have h1 := blk_run_step1 aux orig
    change oneWayBlockOpTM.step (oneWayBlockOpTM.runFrom init 1) = _
    rw [h1]; dsimp only [OneWayInPlaceTM.step_eq]
    rw [oneWayBlockOpTM_tr]; dsimp only
    have hsym : ({ init with
        state := some .readHdr,
        auxPos := ⟨1, by omega⟩,
        workTapePos := fun _ => 1 } : OneWayInPlaceCfg 3 BlockOpState aux z.length).auxSymbol =
        some false := by
      dsimp only [OneWayInPlaceCfg.auxSymbol_eq]; simp [aux, encBlockCmd_nop]
    rw [hsym]; dsimp only [OneWayInPlaceAction.apply_eq]; dsimp only [blkAct_eq, blkNop_eq]
    refine OneWayInPlaceCfg.ext rfl (by ext; simp [Turing.moveInputPos]) rfl rfl
      (by ext; simp [OneWayInPlaceCfg.clampReadPos_val, OneWayInPlaceCfg.init_eq])
      rfl (by funext i; simp)
  have hrest := blk_run_copyRest orig (oneWayBlockOpTM.runFrom init 2) 1
    (by rw [hst2]) (by rw [hst2]; simp [init, OneWayInPlaceCfg.init_eq])
    (fun _ _ => by rw [hst2]; rfl) (fun i => by rw [hst2]; simp)
  set t := 2 + (z.length - (oneWayBlockOpTM.runFrom init 2).writePos.val + 1)
  have ht_eq : oneWayBlockOpTM.runFrom init t =
      oneWayBlockOpTM.runFrom (oneWayBlockOpTM.runFrom init 2)
        (z.length - (oneWayBlockOpTM.runFrom init 2).writePos.val + 1) :=
    blk_runFrom_add init 2 _
  have hhalt := oneWayBlockOpTM_halts_all aux z
  have hsame : (oneWayBlockOpTM.runFrom init (blockOpTimeBound aux z)).ioTape =
      (oneWayBlockOpTM.runFrom init t).ioTape := by
    by_cases hle : t ≤ blockOpTimeBound aux z
    · rw [OneWayInPlaceTM.runFrom_eq_of_halted oneWayBlockOpTM init hle
        (by rw [ht_eq]; exact hrest.1)]
    · exact (congrArg OneWayInPlaceCfg.ioTape
        (OneWayInPlaceTM.runFrom_eq_of_halted oneWayBlockOpTM init (by omega) hhalt.1)).symm
  unfold oneWayBlockOpFn; dsimp only [OneWayInPlaceTM.run_eq]
  change List.ofFn (oneWayBlockOpTM.runFrom init (blockOpTimeBound aux z)).ioTape = z
  rw [hsame, ht_eq, hrest.2.2.1, hst2]
  refine List.ext_getElem (by simp) fun i h1 h2 => by simp [init, OneWayInPlaceCfg.init_eq, orig]

/-- Exact semantics of `oneWayBlockOpFn` on valid `encBlockCmd (.delWindow a d data)`. -/
theorem oneWayBlockOpFn_delWindow {a d : ℕ} {data z : List Bool}
    (h : a + d + data.length ≤ z.length) :
    oneWayBlockOpFn (encBlockCmd (.delWindow a d data), z) =
      applyBlockCmd (.delWindow a d data) z := by
  set aux := encBlockCmd (.delWindow a d data)
  set orig : Fin z.length → Bool := fun i => z[i]
  set init := OneWayInPlaceCfg.init BlockOpState.start aux orig
  have hL := blk_run_load_valid false (Nat.bits a) (Nat.bits d) data orig
  obtain ⟨tL, hsL, hioL, hwL, hrL, ht0, ht1, ht2, hpL⟩ := hL
  set cL := oneWayBlockOpTM.runFrom init tL
  set cap := max (Nat.bits a).length (max (Nat.bits d).length data.length) + 1
  have hA := blk_run_phaseA orig false (Nat.bits a) (Nat.bits d) data cap cL hsL hioL hwL hrL
    ht0 ht1 ht2 hpL (by omega) (by omega)
  rw [lsbVal_natBits] at hA
  simp only [show a ≤ z.length by omega, ↓reduceIte, Bool.not_false] at hA
  obtain ⟨tA, -, hsA, hioA, hwA, hrA, ht1A, ht2A, hpA, -⟩ := hA
  set cA := oneWayBlockOpTM.runFrom cL tA
  have hD := blk_run_del orig a (by omega) (Nat.bits d) data cap cA hsA hioA hwA hrA ht1A ht2A hpA
    (by omega) (by omega)
  obtain ⟨tD, -, hfin, -, -, hout⟩ := hD
  set t := tL + (tA + tD)
  have hrun : oneWayBlockOpTM.runFrom init t = oneWayBlockOpTM.runFrom cA tD := by
    dsimp only [t]; rw [blk_runFrom_add, blk_runFrom_add]
  have hhalt := oneWayBlockOpTM_halts_all aux z
  have hsame : (oneWayBlockOpTM.runFrom init (blockOpTimeBound aux z)).ioTape =
      (oneWayBlockOpTM.runFrom init t).ioTape := by
    by_cases hle : t ≤ blockOpTimeBound aux z
    · rw [OneWayInPlaceTM.runFrom_eq_of_halted oneWayBlockOpTM init hle (by rw [hrun]; exact hfin)]
    · exact (congrArg OneWayInPlaceCfg.ioTape
        (OneWayInPlaceTM.runFrom_eq_of_halted oneWayBlockOpTM init (by omega) hhalt.1)).symm
  have hof : List.ofFn orig = z := List.ext_getElem (by simp) fun i h1 h2 => by simp [orig]
  unfold oneWayBlockOpFn; dsimp only [OneWayInPlaceTM.run_eq]
  change List.ofFn (oneWayBlockOpTM.runFrom init (blockOpTimeBound aux z)).ioTape = _
  rw [hsame, hrun]
  rw [lsbVal_natBits] at hout
  simpa [hof] using hout h

/-- Exact semantics of `oneWayBlockOpFn` on valid `encBlockCmd (.insWindow a d data)`. -/
theorem oneWayBlockOpFn_insWindow {a d : ℕ} {data z : List Bool}
    (h : a + d + data.length ≤ z.length) :
    oneWayBlockOpFn (encBlockCmd (.insWindow a d data), z) =
      applyBlockCmd (.insWindow a d data) z := by
  set aux := encBlockCmd (.insWindow a d data)
  set orig : Fin z.length → Bool := fun i => z[i]
  set init := OneWayInPlaceCfg.init BlockOpState.start aux orig
  have hL := blk_run_load_valid true (Nat.bits a) (Nat.bits d) data orig
  obtain ⟨tL, hsL, hioL, hwL, hrL, ht0, ht1, ht2, hpL⟩ := hL
  set cL := oneWayBlockOpTM.runFrom init tL
  set cap := max (Nat.bits a).length (max (Nat.bits d).length data.length) + 1
  have hA := blk_run_phaseA orig true (Nat.bits a) (Nat.bits d) data cap cL hsL hioL hwL hrL
    ht0 ht1 ht2 hpL (by omega) (by omega)
  rw [lsbVal_natBits] at hA
  simp only [show a ≤ z.length by omega, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hA
  obtain ⟨tA, -, hsA, hioA, hwA, hrA, ht1A, ht2A, hpA, -⟩ := hA
  set cA := oneWayBlockOpTM.runFrom cL tA
  have hI := blk_run_ins orig a (by omega) (Nat.bits d) data cap cA hsA hioA hwA hrA ht1A ht2A hpA
    (by omega) (by omega)
  obtain ⟨tI, -, hfin, -, -, hout⟩ := hI
  set t := tL + (tA + tI)
  have hrun : oneWayBlockOpTM.runFrom init t = oneWayBlockOpTM.runFrom cA tI := by
    dsimp only [t]; rw [blk_runFrom_add, blk_runFrom_add]
  have hhalt := oneWayBlockOpTM_halts_all aux z
  have hsame : (oneWayBlockOpTM.runFrom init (blockOpTimeBound aux z)).ioTape =
      (oneWayBlockOpTM.runFrom init t).ioTape := by
    by_cases hle : t ≤ blockOpTimeBound aux z
    · rw [OneWayInPlaceTM.runFrom_eq_of_halted oneWayBlockOpTM init hle (by rw [hrun]; exact hfin)]
    · exact (congrArg OneWayInPlaceCfg.ioTape
        (OneWayInPlaceTM.runFrom_eq_of_halted oneWayBlockOpTM init (by omega) hhalt.1)).symm
  have hof : List.ofFn orig = z := List.ext_getElem (by simp) fun i h1 h2 => by simp [orig]
  unfold oneWayBlockOpFn; dsimp only [OneWayInPlaceTM.run_eq]
  change List.ofFn (oneWayBlockOpTM.runFrom init (blockOpTimeBound aux z)).ioTape = _
  rw [hsame, hrun]
  rw [lsbVal_natBits] at hout
  simpa [hof] using hout h

/-- Master `1way-inplaceFL` constructor: compose any `FL` command extractor `h` with
`(h aux).length ≤ O(log |aux|)` with `oneWayBlockOpFn`. -/
theorem oneWayBlockOp_comp_logSpace {h : List Bool → List Bool} {ch : ℕ}
    (hh : ComputableInLogSpace h encBits encBits)
    (hlen : ∀ aux, (h aux).length ≤ ch * (Nat.log2 aux.length + 1)) :
    OneWayInPlaceFLWithAux (fun p => oneWayBlockOpFn (h p.1, p.2)) :=
  oneWayInPlaceLinearAux_oneWayBlockOp.comp_logSpace hh hlen

end BlockOpRun

end Papers.arxiv_2512_09374
