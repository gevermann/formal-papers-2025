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

public import Papers.arxiv_2512_09374.SearchToDecisionDecomp

/-!
# Single-Step & Threshold-Scan Traces for General `PSPACE` Catalytic Search

Proves `pspace_run_compress`: starting from `phase 3` with `blk + rem = N`
(`N = pspaceNBlks k m sVal`, `rem > 0`) and `CompInvN N` on blocks `0 .. blk - 1` (with all
VRAM bits `< blk` cleared to `false`), `pspaceSearchMachine` either finds a min-isolating block
(emitting the unique minimum witness and decompressing to `phase 99` with `τ₀` restored) or
compresses all `N` blocks and enters `phase 20` with all `N` VRAM bits initialized to `false`.
-/

namespace Papers.arxiv_2512_09374

public section

open _root_.Turing.MultiTapeTM

/-! ### 1. Single-Step Lemmas for Compression Phases `3, 5..14` -/

section CompSteps

variable {k : ℕ} {spec : PspaceTmSpec k} {mFn bInFn sFn : ℕ → ℕ}
  {bitPos : ℕ × ℕ × ℕ → Option ℕ} {A : Set (List Bool)} {cLen : ℕ}
  {qWord : PspaceSrchSt → (Fin cLen → Bool) → List Bool}
  {inp : List Bool} {s : PspaceSrchSt} {τ : Fin cLen → Bool} {out : List Bool}

theorem psComp_step3 (hph : s.phase = 3) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 4, lo := 0, hi := s.mhi - 1, qMode := 0, retPhase := 5 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph,
    execCatOpSem_eq]

theorem psComp_step5 (hph : s.phase = 5) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 6, w0 := s.lo, e := 0 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph,
    execCatOpSem_eq]

theorem psComp_step6_query (hph : s.phase = 6) (he : s.e < s.m) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨@ite _ (qWord s τ ∈ A) (Classical.propDecidable _)
        { s with phase := 7, idx := 0, acc := 0, pow2 := 1 }
        { s with e := s.e + 1 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → False) := by
  classical
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  by_cases hq : qWord s τ ∈ A <;> simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp,
    pspaceSearchMachine_next, hph, he, hq]

theorem psComp_step6_exit (hph : s.phase = 6) (he : ¬ s.e < s.m) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 13, e := 0 }, τ, out ++ [true]⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.emitBit true) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, he,
    execCatOpSem_eq]

theorem psComp_step7_loop (hph : s.phase = 7) (hk : s.idx < srchBCat s.m)
    (haddr : s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx < cLen) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    let rb : ℕ := if τ ⟨s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx, haddr⟩ then 1 else 0
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }, τ, out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op →
      op = CatOp.readCat (s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx)) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq, haddr]

theorem psComp_step7_exit (hph : s.phase = 7) (hk : ¬ s.idx < srchBCat s.m) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 8, idx := 0, acc := s.acc + 1, pow2 := s.bShiftPow }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq]

theorem psComp_step8_loop_none (hph : s.phase = 8) (hk : s.idx < s.bIn)
    (hbp : bitPos (s.n, s.e, s.idx) = none) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with idx := s.idx + 1, pow2 := 2 * s.pow2 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    hbp, execCatOpSem_eq]

theorem psComp_step8_loop_some {addr : ℕ} (hph : s.phase = 8) (hk : s.idx < s.bIn)
    (hbp : bitPos (s.n, s.e, s.idx) = some addr) (haddr : addr < inp.length) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    let rb : ℕ := if inp[addr]'haddr then 1 else 0
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.readInput addr) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    hbp, execCatOpSem_eq, List.getElem?_eq_getElem haddr]

theorem psComp_step8_exit (hph : s.phase = 8) (hk : ¬ s.idx < s.bIn) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨if s.acc ≤ s.w0 then { s with phase := 9 } else { s with phase := 6, e := s.e + 1 },
        τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  by_cases hle : s.acc ≤
    s.w0 <;> simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next,
      hph, hk, hle, execCatOpSem_eq]

theorem psComp_step9 (hph : s.phase = 9) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨@ite _ (qWord s τ ∈ A) (Classical.propDecidable _) { s with phase := 10, idx := 0 }
        { s with phase := 6, e := s.e + 1 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → False) := by
  classical
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  by_cases hq : qWord s τ ∈ A <;> simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp,
    pspaceSearchMachine_next, hph, hq]

theorem psComp_step10_loop (hph : s.phase = 10) (he : s.e < s.m - 1)
    (hk : s.idx < srchBCat s.m)
    (hsrc : s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx < cLen) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    let rb : ℕ := if τ ⟨s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx, hsrc⟩
      then 1 else 0
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 11, lo := rb }, τ, out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op →
      op = CatOp.readCat (s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx)) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, he,
    hk, execCatOpSem_eq, hsrc]

theorem psComp_step10_exit (hph : s.phase = 10)
    (hcond : ¬ (s.e < s.m - 1 ∧ s.idx < srchBCat s.m)) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 12, idx := 0, acc := s.e }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph,
    hcond, execCatOpSem_eq]

theorem psComp_step11 (hph : s.phase = 11)
    (hdst : s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx < cLen) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 10, idx := s.idx + 1 },
        Function.update τ ⟨s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx, hdst⟩
          (decide (s.lo = 1)),
        out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op →
      op = CatOp.writeCat (s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx)
        (decide (s.lo = 1))) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph,
    execCatOpSem_eq, hdst]

theorem psComp_step12_loop (hph : s.phase = 12) (hk : s.idx < srchBIdx s.m)
    (hdst : s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx < cLen) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with idx := s.idx + 1, acc := s.acc / 2 },
        Function.update τ ⟨s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx, hdst⟩
          (decide (s.acc % 2 = 1)),
        out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op →
      op = CatOp.writeCat (s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx)
        (decide (s.acc % 2 = 1))) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq, hdst]

theorem psComp_step12_exit (hph : s.phase = 12) (hk : ¬ s.idx < srchBIdx s.m)
    (hvram : srchVramPos s.m s.blk < cLen) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨if s.blk + 1 < pspaceNBlks k s.m s.sVal then { s with phase := 3, blk := s.blk + 1 }
       else { s with phase := 20, blk := s.blk + 1, hasBest := 0, bestW := 0, idx := 0 },
        Function.update τ ⟨srchVramPos s.m s.blk, hvram⟩ false, out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op → op = CatOp.writeCat (srchVramPos s.m s.blk) false) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  by_cases hmore : s.blk + 1 < pspaceNBlks k s.m s.sVal <;>
    simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next,
      hph, hk, hmore, execCatOpSem_eq, hvram]

theorem psComp_step13_query (hph : s.phase = 13) (he : s.e < s.m) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 14, lo := @ite _ (qWord s τ ∈ A) (Classical.propDecidable _) 0 1 },
        τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → False) := by
  classical
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  by_cases hq : qWord s τ ∈ A <;> simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp,
    pspaceSearchMachine_next, hph, he, hq]

theorem psComp_step13_exit (hph : s.phase = 13) (he : ¬ s.e < s.m) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 15 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, he,
    execCatOpSem_eq]

theorem psComp_step14 (hph : s.phase = 14) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 13, e := s.e + 1 }, τ, out ++ [decide (s.lo = 1)]⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op → op = CatOp.emitBit (decide (s.lo = 1))) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph,
    execCatOpSem_eq]

end CompSteps

/-! ### 2. Modular Phase-Block Traces (`phase 6..14`, Single-Block Compression) -/

theorem psComp_s6_valid {α : Type} {enc : α ↪ List Bool} {k : ℕ} {spec : PspaceTmSpec k}
    {mFn bInFn sFn : ℕ → ℕ} (wSpec : InputWeightSpec α enc mFn bInFn)
    (x : α) {cLen : ℕ} (sBase : PspaceSrchSt)
    (hn1 : sBase.n = (enc x).length) (hm1 : sBase.m = mFn (enc x).length)
    (hb1 : sBase.bIn = bInFn (enc x).length) (hs1 : sBase.sVal = sFn (enc x).length)
    (hmhi1 : sBase.mhi = 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hbsh1 : sBase.bShiftPow = 2 ^ srchBShift (mFn (enc x).length))
    (hbst1 : sBase.bStep = 2 ^ (bInFn (enc x).length + srchBIdx (mFn (enc x).length)))
    (htm1 : PspaceTmRegsLe sBase (pspaceBmax k spec.nSt (enc x).length (mFn (enc x).length)
      (bInFn (enc x).length) (sFn (enc x).length) cLen))
    (blk : ℕ) (hblk_le : blk ≤ cLen)
    (hblk_c : (blk + 1) * srchBlockLen (mFn (enc x).length) ≤ cLen)
    (w0 : ℕ) (hw0_lt : w0 < 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (ph e' lo' idx' acc' pow' : ℕ) (τ' : Fin cLen → Bool)
    (hph' : ph ∈ ({6, 7, 8, 9, 10, 11, 12, 13, 14, 15} : Set ℕ))
    (he' : e' ≤ mFn (enc x).length)
    (hlo' : lo' ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hidx' : idx' ≤ pspaceBmax k spec.nSt (enc x).length (mFn (enc x).length)
      (bInFn (enc x).length) (sFn (enc x).length) cLen)
    (hacc' : acc' ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hpow' : pow' ≤ pspaceBmax k spec.nSt (enc x).length (mFn (enc x).length)
      (bInFn (enc x).length) (sFn (enc x).length) cLen) :
    let n := (enc x).length
    let m := mFn n
    let bIn := bInFn n
    let Bmax := pspaceBmax k spec.nSt n m bIn (sFn n) cLen
    let Smax := 60 * (Nat.log2 Bmax + 1) + 30
    let M := pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos
    let s : PspaceSrchSt :=
      { sBase with
        phase := ph, blk := blk, e := e', lo := lo', hi := w0, w0 := w0,
        idx := idx', acc := acc', pow2 := pow', retPhase := 5, qMode := 0 }
    s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen ∧
    (encPspaceSrchSt s).length ≤ Smax ∧ (encSearchQSt (M.qInit (s, 0))).length ≤ Smax := by
  intro n m bIn Bmax Smax M s
  have hMhi_lt' : 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length) + 1 <
      2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length) := by
    have h1 : 1 ≤ srchEHi (mFn (enc x).length) (bInFn (enc x).length) := by
      dsimp only [srchEHi_eq, srchBShift_eq]; omega
    have h2 : 2 ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length) :=
      Nat.pow_le_pow_right (n := 2) (by omega) h1
    have hmul : 2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length) =
        2 * 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length) := by
      dsimp only [srchBFn_eq]; rw [pow_succ']
    omega
  have hv' : s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen := by
    by_cases h613 : ph = 6 ∨ ph = 13
    · dsimp only [PspaceSrchSt.toQParams_eq]; rw [SearchQParams.valid_iff]
      simp only [s, hn1, hm1, hb1, show ph ≠ 2 by rcases h613 with rfl | rfl <;> omega,
        show ph ≠ 4 by rcases h613 with rfl | rfl <;> omega, h613, ↓reduceIte]
      exact ⟨trivial, trivial, trivial, by omega, by omega, fun _ => by omega,
        fun _ _ => ⟨hblk_c, fun _ => by omega⟩⟩
    · by_cases h9 : ph = 9
      · dsimp only [PspaceSrchSt.toQParams_eq]; rw [SearchQParams.valid_iff]
        simp only [s, hn1, hm1, hb1, h9, show (9 : ℕ) ≠ 2 by decide, show (9 : ℕ) ≠ 4 by decide,
          show (9 : ℕ) ≠ 6 by decide, show (9 : ℕ) ≠ 13 by decide, or_self, ↓reduceIte]
        exact ⟨trivial, trivial, trivial, by omega, by omega, fun _ => by omega,
          fun _ _ => ⟨hblk_c, fun _ => by omega⟩⟩
      · exact pspace_hv_def (enc := enc) (mFn := mFn) (bInFn := bInFn) (cLen := cLen) x s
          hn1 hm1 hb1
          (by dsimp only [s]
              rcases hph' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          (by dsimp only [s]
              rcases hph' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          (fun h => h613 (Or.inl h)) h9 (fun h => h613 (Or.inr h))
  exact ⟨hv', pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x s τ'
    (by dsimp only [s]
        rcases hph' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    hn1 hm1 hb1 hs1 hmhi1.le hbsh1.le hbst1.le hblk_le he' hlo' hw0_lt.le hw0_lt.le hidx' hacc'
    hpow' (by dsimp only [s]; decide) (by dsimp only [s]; decide) htm1 hv'⟩

/-- State-encoding length bound for `pspaceSearchMachine` compression steps. -/
abbrev psCompSmax (k nSt : ℕ) (mFn bInFn sFn : ℕ → ℕ) (n cLen : ℕ) : ℕ :=
  60 * (Nat.log2 (pspaceBmax k nSt n (mFn n) (bInFn n) (sFn n) cLen) + 1) + 30

/-- Query-word length for `pspaceSearchMachine` compression steps. -/
abbrev psCompQlen (mFn bInFn : ℕ → ℕ) (n : ℕ) : ℕ :=
  n + mFn n * srchBFn (mFn n) (bInFn n) + srchBFn (mFn n) (bInFn n)

/-- Weighted decision oracle used by `pspaceSearchMachine` compression steps. -/
abbrev psCompOracle {α : Type} (enc : α ↪ List Bool) {mFn bInFn : ℕ → ℕ}
    (hm : Monotone mFn) (hb : Monotone bInFn) (R : α × List Bool → Prop) : Set (List Bool) :=
  WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
    (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R

/-- Query-word map for `pspaceSearchMachine` compression steps. -/
noncomputable abbrev psCompQWord {α : Type} {enc : α ↪ List Bool} {mFn bInFn : ℕ → ℕ}
    (wSpec : InputWeightSpec α enc mFn bInFn) (x : α) {cLen : ℕ}
    (s : PspaceSrchSt) (τ' : Fin cLen → Bool) : List Bool :=
  searchQWord wSpec x s.toQParams τ'

theorem psComp_phase78 {α : Type} {enc : α ↪ List Bool} {k : ℕ} {spec : PspaceTmSpec k}
    {mFn bInFn sFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (x : α) {cLen : ℕ} (τ₀ τ : Fin cLen → Bool) (sBase : PspaceSrchSt)
    (hn1 : sBase.n = (enc x).length) (hm1 : sBase.m = mFn (enc x).length)
    (hb1 : sBase.bIn = bInFn (enc x).length) (hs1 : sBase.sVal = sFn (enc x).length)
    (hmhi1 : sBase.mhi = 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hbsh1 : sBase.bShiftPow = 2 ^ srchBShift (mFn (enc x).length))
    (hbst1 : sBase.bStep = 2 ^ (bInFn (enc x).length + srchBIdx (mFn (enc x).length)))
    (htm1 : PspaceTmRegsLe sBase (pspaceBmax k spec.nSt (enc x).length (mFn (enc x).length)
      (bInFn (enc x).length) (sFn (enc x).length) cLen))
    (blk : ℕ) (hblk_le : blk ≤ cLen)
    (hblk_c : (blk + 1) * srchBlockLen (mFn (enc x).length) ≤ cLen)
    (hbeq_blk : BlockEq (m := mFn (enc x).length) τ₀ τ blk)
    (w0 : ℕ) (hw0_lt : w0 < 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (e' : ℕ) (he' : e' < mFn (enc x).length) :
    let Wblk := blockWeight (wSpec.wIn x) τ₀ blk
    let s6 (ph e0 lo0 idx0 acc0 pow0 : ℕ) : PspaceSrchSt :=
      { sBase with
        phase := ph, blk := blk, e := e0, lo := lo0, hi := w0, w0 := w0,
        idx := idx0, acc := acc0, pow2 := pow0, retPhase := 5, qMode := 0 }
    ∃ t ≤ srchBCat (mFn (enc x).length) + bInFn (enc x).length + 1,
      StepRun encPspaceSrchSt encSearchQSt (pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos)
        (psCompOracle enc hm hb R) (psCompQWord wSpec x) (enc x)
        ⟨s6 7 e' w0 0 0 1, τ, []⟩
        ⟨s6 8 e' w0 (bInFn (enc x).length) (Wblk ⟨e', he'⟩)
          (2 ^ (srchBShift (mFn (enc x).length) + bInFn (enc x).length)), τ, []⟩
        t (psCompSmax k spec.nSt mFn bInFn sFn (enc x).length cLen)
        (psCompQlen mFn bInFn (enc x).length)
        (srchBFn (mFn (enc x).length) (bInFn (enc x).length) + 1)
        (max (enc x).length cLen) := by
  classical
  intro Wblk s6
  let n := (enc x).length; let m := mFn n; let bIn := bInFn n
  let bW := srchBFn m bIn; let Bmax := pspaceBmax k spec.nSt n m bIn (sFn n) cLen
  let Smax := psCompSmax k spec.nSt mFn bInFn sFn n cLen; let Qlen := psCompQlen mFn bInFn n
  let Pmax := max n cLen; let M := pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos
  let A := psCompOracle enc hm hb R; let qWord := psCompQWord wSpec x (cLen := cLen)
  set bCat := srchBCat m
  set bShift := srchBShift m
  set eHi := srchEHi m bIn
  set Mhi := 2 ^ eHi
  set Bsh := 2 ^ bShift
  have h2bW_le_B : 2 ^ bW ≤ Bmax :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (pspaceBmax_base_le ..))
  have hbW_le_B : bW ≤ Bmax := Nat.lt_two_pow_self.le.trans h2bW_le_B
  have hbCat_le_bW : bCat ≤ bW := by
    dsimp only [bW, bCat, srchBFn_eq, srchEHi_eq, srchBShift_eq]; omega
  have hbIn_le_bW : bIn ≤ bW := by dsimp only [bW, srchBFn_eq, srchEHi_eq]; omega
  have hbCat_le_eHi : bCat ≤ eHi := by dsimp only [eHi, bCat, srchEHi_eq, srchBShift_eq]; omega
  have hS6 := fun ph e0 lo0 idx0 acc0 pow0 hph' he0 hlo0 hi0 ha0 hp0 =>
    psComp_s6_valid (k := k) (spec := spec) (sFn := sFn) wSpec x sBase hn1 hm1 hb1 hs1 hmhi1 hbsh1
      hbst1 htm1 blk hblk_le hblk_c w0 hw0_lt ph e0 lo0 idx0 acc0 pow0 τ hph' he0 hlo0 hi0 ha0 hp0
  let s7j (j : ℕ) := s6 7 e' w0 j (readCatNat τ (blk * srchBlockLen m + e' * bCat) j) (2 ^ j)
  have h7loop : ∀ j ≤ bCat, StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
      ⟨s7j 0, τ, []⟩ ⟨s7j j, τ, []⟩ j Smax Qlen (bW + 1) Pmax := by
    intro j hj
    induction j with
    | zero =>
      exact StepRun.refl (hS6 7 e' w0 0 0 1 (Or.inr (Or.inl rfl)) he'.le hw0_lt.le
        (Nat.zero_le _) (Nat.zero_le _) (Nat.one_le_two_pow.trans h2bW_le_B)).2
    | succ j ihj =>
      have hjlt : j < bCat := by omega
      have hse : blk * srchBlockLen m + e' * bCat + bCat ≤ cLen := slot_end_le he' hblk_c
      have haddr : blk * srchBlockLen m + e' * bCat + j < cLen := by omega
      obtain ⟨hst, hnh, hop, hne'⟩ := psComp_step7_loop (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τ) (out := []) (s := s7j j) rfl (by simpa [s7j, s6, hm1] using hjlt)
        (by simpa [s7j, s6, hm1] using haddr)
      have hidx_eq : (⟨blk * srchBlockLen sBase.m + e' * srchBCat sBase.m + j,
          by simpa [hm1] using haddr⟩ : Fin cLen) =
          ⟨blk * srchBlockLen m + e' * bCat + j, haddr⟩ := Fin.ext (by simp [hm1, bCat, m, n])
      have h1 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s7j j, τ, []⟩ ⟨s7j (j + 1), τ, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          rw [hst]; congr 1; dsimp only [s7j, s6]; congr 1
          · rw [readCatNat_succ]; simp only [haddr, ↓reduceDIte, hidx_eq]
            cases τ ⟨blk * srchBlockLen m + e' * bCat + j, haddr⟩ <;> simp
          · rw [pow_succ'])
          hnh
          (hS6 7 e' w0 j _ (2 ^ j) (Or.inr (Or.inl rfl)) he'.le hw0_lt.le
            (((by omega : j ≤ bCat).trans hbCat_le_bW).trans hbW_le_B)
            ((readCatNat_lt _ _ _).le.trans
              (Nat.pow_le_pow_right (n := 2) (by omega) ((by omega : j ≤ bCat).trans hbCat_le_eHi)))
            ((Nat.pow_le_pow_right (n := 2) (by omega)
              ((by omega : j ≤ bCat).trans hbCat_le_bW)).trans h2bW_le_B)).2
          (hS6 7 e' w0 (j + 1) _ (2 ^ (j + 1)) (Or.inr (Or.inl rfl)) he'.le hw0_lt.le
            ((hj.trans hbCat_le_bW).trans hbW_le_B)
            ((readCatNat_lt _ _ _).le.trans
              (Nat.pow_le_pow_right (n := 2) (by omega) (hj.trans hbCat_le_eHi)))
            ((Nat.pow_le_pow_right (n := 2) (by omega) (hj.trans hbCat_le_bW)).trans h2bW_le_B)).2
          (fun op h => by
            rw [hop op h]; simp only [s7j, s6, hm1]
            exact ⟨haddr, (le_of_lt haddr).trans (le_max_right _ _)⟩)
          (fun h => absurd h hne')
      exact (ihj (by omega)).trans h1
  have hrc_eq : readCatNat τ (blk * srchBlockLen m + e' * bCat) bCat =
      catBlockVec τ₀ blk ⟨e', he'⟩ := by
    have hse : blk * srchBlockLen m + e' * bCat + bCat ≤ cLen := slot_end_le he' hblk_c
    have hbl_eq : srchBlockLen m = m * bCat := rfl
    refine readCatNat_congr hse hse fun j hj => hbeq_blk _ (by dsimp only [m, n]; omega) ?_
    dsimp only [m, n] at *
    have h1 : (e' + 1) * bCat ≤ mFn (enc x).length * bCat := Nat.mul_le_mul_right _ he'
    rw [Nat.succ_mul, hbl_eq]; rw [Nat.add_mul, one_mul] at h1; omega
  let s8j (j : ℕ) := s6 8 e' w0 j ((catBlockVec τ₀ blk ⟨e', he'⟩ + 1) +
    (wSpec.wIn x ⟨e', he'⟩ % 2 ^ j) * Bsh) (2 ^ (bShift + j))
  have hs8j_acc : ∀ j ≤ bIn, (s8j j).acc ≤ Mhi := fun j hj => by
    dsimp only [s8j, s6]
    have h1 : wSpec.wIn x ⟨e', he'⟩ % 2 ^ j < 2 ^ bIn :=
      lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos j))
        (Nat.pow_le_pow_right (n := 2) (by omega) hj)
    have h2 : catBlockVec τ₀ blk ⟨e', he'⟩ + 1 < Bsh :=
      lt_of_le_of_lt (readCatNat_lt _ _ _) (two_pow_bCat_lt_bShift m)
    have h3 : (wSpec.wIn x ⟨e', he'⟩ % 2 ^ j + 1) * Bsh ≤ 2 ^ bIn * Bsh :=
      Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, one_mul] at h3
    have h4 : 2 ^ bIn * Bsh ≤ Mhi := by
      dsimp only [Bsh, Mhi]; rw [← pow_add]
      exact Nat.pow_le_pow_right (n := 2) (by omega) (by dsimp only [eHi, srchEHi_eq]; omega)
    omega
  have hbShift_in_le_bW : ∀ j ≤ bIn, bShift + j ≤ bW := fun j hj => by
    dsimp only [bW, bShift, srchBFn_eq, srchEHi_eq]; omega
  have h7_exit : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
      ⟨s7j bCat, τ, []⟩ ⟨s8j 0, τ, []⟩ 1 Smax Qlen (bW + 1) Pmax := by
    obtain ⟨hst, hnh, hop, hne'⟩ := psComp_step7_exit (k := k) (spec := spec) (mFn := mFn)
      (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
      (inp := enc x) (τ := τ) (out := []) (s := s7j bCat) rfl
      (by simp only [s7j, s6, hm1, bCat, m, n]; omega)
    exact StepRun.single (by
      rw [hst]; congr 1; dsimp only [s7j, s8j, s6, Bsh, bShift, m, n]
      rw [hrc_eq, hbsh1]; simp [Nat.mod_one]; rfl) hnh
      (hS6 7 e' w0 bCat _ (2 ^ bCat) (Or.inr (Or.inl rfl)) he'.le hw0_lt.le
        (hbCat_le_bW.trans hbW_le_B)
        ((readCatNat_lt _ _ _).le.trans (Nat.pow_le_pow_right (n := 2) (by omega) hbCat_le_eHi))
        ((Nat.pow_le_pow_right (n := 2) (by omega) hbCat_le_bW).trans h2bW_le_B)).2
      (hS6 8 e' w0 0 _ (2 ^ (bShift + 0)) (Or.inr (Or.inr (Or.inl rfl))) he'.le hw0_lt.le
        (Nat.zero_le _) (hs8j_acc 0 (Nat.zero_le _))
        ((Nat.pow_le_pow_right (n := 2) (by omega) (hbShift_in_le_bW 0 (Nat.zero_le _))).trans
          h2bW_le_B)).2
      (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne')
  have h8loop : ∀ j ≤ bIn, StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
      ⟨s8j 0, τ, []⟩ ⟨s8j j, τ, []⟩ j Smax Qlen (bW + 1) Pmax := by
    intro j hj
    induction j with
    | zero =>
      exact StepRun.refl (hS6 8 e' w0 0 _ _ (Or.inr (Or.inr (Or.inl rfl))) he'.le hw0_lt.le
        (Nat.zero_le _) (hs8j_acc 0 (Nat.zero_le _))
        ((Nat.pow_le_pow_right (n := 2) (by omega) (hbShift_in_le_bW 0 (Nat.zero_le _))).trans
          h2bW_le_B)).2
    | succ j ihj =>
      have hjlt : j < bIn := by omega
      have hspec := wSpec.bitPos_spec x ⟨e', he'⟩ j hjlt
      have hmod : wSpec.wIn x ⟨e', he'⟩ % 2 ^ (j + 1) =
          wSpec.wIn x ⟨e', he'⟩ % 2 ^ j +
            (Nat.testBit (wSpec.wIn x ⟨e', he'⟩) j).toNat * 2 ^ j := by
        rw [← sum_testBit_two_pow, ← sum_testBit_two_pow, Finset.sum_range_succ]
      have hpow_mul : 2 ^ (bShift + j) = 2 ^ j * Bsh := by
        dsimp only [Bsh]; rw [← pow_add, add_comm]
      have hScur := (hS6 8 e' w0 j _ _ (Or.inr (Or.inr (Or.inl rfl))) he'.le hw0_lt.le
        (((by omega : j ≤ bIn).trans hbIn_le_bW).trans hbW_le_B) (hs8j_acc j (by omega))
        ((Nat.pow_le_pow_right (n := 2) (by omega) (hbShift_in_le_bW j (by omega))).trans
          h2bW_le_B)).2
      have hSnxt := (hS6 8 e' w0 (j + 1) _ _ (Or.inr (Or.inr (Or.inl rfl))) he'.le hw0_lt.le
        ((hj.trans hbIn_le_bW).trans hbW_le_B) (hs8j_acc (j + 1) hj)
        ((Nat.pow_le_pow_right (n := 2) (by omega) (hbShift_in_le_bW (j + 1) hj)).trans
          h2bW_le_B)).2
      have h1 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s8j j, τ, []⟩ ⟨s8j (j + 1), τ, []⟩ 1 Smax Qlen (bW + 1) Pmax := by
        cases hbp : wSpec.bitPos (n, e', j) with
        | none =>
          rw [hbp] at hspec
          obtain ⟨hst, hnh, hop, hne'⟩ := psComp_step8_loop_none (k := k) (spec := spec)
            (mFn := mFn) (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A)
            (qWord := qWord) (inp := enc x) (τ := τ) (out := []) (s := s8j j) rfl
            (by simpa [s8j, s6, hb1] using hjlt) (by simpa [s8j, s6, hn1] using hbp)
          exact StepRun.single (by
            rw [hst]; congr 1; dsimp only [s8j, s6]; congr 1
            · rw [hmod, hspec]; simp
            · rw [← Nat.add_assoc, pow_succ']) hnh hScur hSnxt
            (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩)
            (fun h => absurd h hne')
        | some addr =>
          rw [hbp] at hspec; obtain ⟨haddr, heq⟩ := hspec
          obtain ⟨hst, hnh, hop, hne'⟩ := psComp_step8_loop_some (k := k) (spec := spec)
            (mFn := mFn) (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A)
            (qWord := qWord) (inp := enc x) (τ := τ) (out := []) (s := s8j j) rfl
            (by simpa [s8j, s6, hb1] using hjlt) (by simpa [s8j, s6, hn1] using hbp) haddr
          exact StepRun.single (by
            rw [hst]; congr 1; dsimp only [s8j, s6]; congr 1
            · rw [heq, hmod, Nat.add_mul, hpow_mul]
              cases Nat.testBit (wSpec.wIn x ⟨e', he'⟩) j with
              | false => simp
              | true => simp; ring
            · rw [← Nat.add_assoc, pow_succ']) hnh hScur hSnxt
            (fun op h => by
              rw [hop op h]; exact ⟨trivial, (le_of_lt haddr).trans (le_max_left _ _)⟩)
            (fun h => absurd h hne')
      exact (ihj (by omega)).trans h1
  have hs8_fin : s8j bIn = s6 8 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)) := by
    dsimp only [s8j, s6, Wblk, blockWeight_eq, combinedWeight_eq, Bsh]
    congr 1
    rw [Nat.mod_eq_of_lt (wSpec.wIn_lt x ⟨e', he'⟩)]
    ring
  refine ⟨bCat + 1 + bIn, by change bCat + 1 + bIn ≤ bCat + bIn + 1; omega, ?_⟩
  rw [← hs8_fin]
  exact ((h7loop bCat le_rfl).trans h7_exit).trans (h8loop bIn le_rfl)

theorem psComp_test_one {α : Type} {enc : α ↪ List Bool} {k : ℕ} {spec : PspaceTmSpec k}
    {mFn bInFn sFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (x : α) {cLen : ℕ} (τ₀ τ : Fin cLen → Bool) (sBase : PspaceSrchSt)
    (hn1 : sBase.n = (enc x).length) (hm1 : sBase.m = mFn (enc x).length)
    (hb1 : sBase.bIn = bInFn (enc x).length) (hs1 : sBase.sVal = sFn (enc x).length)
    (hmhi1 : sBase.mhi = 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hbsh1 : sBase.bShiftPow = 2 ^ srchBShift (mFn (enc x).length))
    (hbst1 : sBase.bStep = 2 ^ (bInFn (enc x).length + srchBIdx (mFn (enc x).length)))
    (htm1 : PspaceTmRegsLe sBase (pspaceBmax k spec.nSt (enc x).length (mFn (enc x).length)
      (bInFn (enc x).length) (sFn (enc x).length) cLen))
    (hne : ({z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}).Nonempty)
    (blk : ℕ) (hblk_le : blk ≤ cLen)
    (hblk_c : (blk + 1) * srchBlockLen (mFn (enc x).length) ≤ cLen)
    (hbeq_blk : BlockEq (m := mFn (enc x).length) τ₀ τ blk)
    (e' : ℕ) (he' : e' < mFn (enc x).length) (idx' acc' pow' : ℕ)
    (hidx' : idx' ≤ pspaceBmax k spec.nSt (enc x).length (mFn (enc x).length)
      (bInFn (enc x).length) (sFn (enc x).length) cLen)
    (hacc' : acc' ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hpow' : pow' ≤ pspaceBmax k spec.nSt (enc x).length (mFn (enc x).length)
      (bInFn (enc x).length) (sFn (enc x).length) cLen) :
    let Smax := psCompSmax k spec.nSt mFn bInFn sFn (enc x).length cLen
    let Qlen := psCompQlen mFn bInFn (enc x).length
    let M := pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos
    let A := psCompOracle enc hm hb R
    let qWord := fun s τ' => searchQWord wSpec x s.toQParams τ'
    let F : Set (Fin (mFn (enc x).length) → Bool) := {z | R (x, List.ofFn z)}
    let Wblk := blockWeight (wSpec.wIn x) τ₀ blk
    let w0 := minSubsetWeight F Wblk
    let s6 (ph e0 lo0 idx0 acc0 pow0 : ℕ) : PspaceSrchSt :=
      { sBase with
        phase := ph, blk := blk, e := e0, lo := lo0, hi := w0, w0 := w0,
        idx := idx0, acc := acc0, pow2 := pow0, retPhase := 5, qMode := 0 }
    (¬ IsThresholdElement F Wblk ⟨e', he'⟩ →
      ∃ t ≤ srchBCat (mFn (enc x).length) + bInFn (enc x).length + 4, ∃ idx2 acc2 pow2 : ℕ,
        idx2 ≤ pspaceBmax k spec.nSt (enc x).length (mFn (enc x).length)
          (bInFn (enc x).length) (sFn (enc x).length) cLen ∧
        acc2 ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length) ∧
        pow2 ≤ pspaceBmax k spec.nSt (enc x).length (mFn (enc x).length)
          (bInFn (enc x).length) (sFn (enc x).length) cLen ∧
        StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s6 6 e' w0 idx' acc' pow', τ, []⟩ ⟨s6 6 (e' + 1) w0 idx2 acc2 pow2, τ, []⟩
          t Smax Qlen (srchBFn (mFn (enc x).length) (bInFn (enc x).length) + 1)
          (max (enc x).length cLen)) ∧
    (IsThresholdElement F Wblk ⟨e', he'⟩ →
      ∃ t ≤ srchBCat (mFn (enc x).length) + bInFn (enc x).length + 4, ∃ acc2 pow2 : ℕ,
        acc2 ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length) ∧
        pow2 ≤ pspaceBmax k spec.nSt (enc x).length (mFn (enc x).length)
          (bInFn (enc x).length) (sFn (enc x).length) cLen ∧
        StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s6 6 e' w0 idx' acc' pow', τ, []⟩ ⟨s6 10 e' w0 0 acc2 pow2, τ, []⟩
          t Smax Qlen (srchBFn (mFn (enc x).length) (bInFn (enc x).length) + 1)
          (max (enc x).length cLen)) := by
  classical
  intro Smax Qlen M A qWord F Wblk w0 s6
  let n := (enc x).length; let m := mFn n; let bIn := bInFn n
  let bW := srchBFn m bIn; let Bmax := pspaceBmax k spec.nSt n m bIn (sFn n) cLen
  let Pmax := max n cLen
  set bCat := srchBCat m
  set bShift := srchBShift m
  set eHi := srchEHi m bIn
  set Mhi := 2 ^ eHi
  have hB_base : max (max n cLen) (max (2 ^ bW) 4) ≤ Bmax := pspaceBmax_base_le ..
  have h2bW_le_B : 2 ^ bW ≤ Bmax :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (pspaceBmax_base_le ..))
  have hbW_le_B : bW ≤ Bmax := Nat.lt_two_pow_self.le.trans h2bW_le_B
  have hQok : ∀ s τ', s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen →
      (qWord s τ').length ≤ Qlen ∧
      M.QReaderSpecAt encSearchQSt (enc x) qWord s τ' (bW + 1) Smax Pmax :=
    fun s τ' hv => pspace_qOk_of_valid (k := k) (spec := spec) (sFn := sFn) wSpec x s τ' Bmax
      hB_base hv
  have hbIn_le_bW : bIn ≤ bW := by dsimp only [bW, srchBFn_eq, srchEHi_eq]; omega
  have hWpos : ∀ e : Fin m, 0 < Wblk e := fun e => combinedWeight_pos _ _ _ e
  have hw0_lt : w0 < Mhi := by
    obtain ⟨⟨y, hy, hyw⟩, _⟩ := minSubsetWeight_spec hne (W := Wblk)
    dsimp only [w0]; rw [← hyw]; exact subsetWeight_blockWeight_lt_Mhi (wSpec.wIn_lt x) τ₀ blk y
  have hS6 := fun ph e0 lo0 idx0 acc0 pow0 hph' he0 hlo0 hi0 ha0 hp0 =>
    psComp_s6_valid (k := k) (spec := spec) (sFn := sFn) wSpec x sBase hn1 hm1 hb1 hs1 hmhi1 hbsh1
      hbst1 htm1 blk hblk_le hblk_c w0 hw0_lt ph e0 lo0 idx0 acc0 pow0 τ hph' he0 hlo0 hi0 ha0 hp0
  have hS6e := hS6 6 e' w0 idx' acc' pow' (Or.inl rfl) he'.le hw0_lt.le hidx' hacc' hpow'
  have hmem6 : qWord (s6 6 e' w0 idx' acc' pow') τ ∈ A ↔
      ∃ z ∈ F, subsetWeight (Function.update Wblk ⟨e', he'⟩ (w0 + 1)) z ≤ w0 := by
    dsimp only [qWord, A]; rw [searchQWord_of_valid (hv := hS6e.1)]
    change encWeightedQuery enc mFn (fun l => srchBFn (mFn l) (bInFn l))
        (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb)
        (srchBFn_mono hm hb) (searchQueryOf wSpec x _ τ hS6e.1) ∈ _ ↔ _
    rw [mem_weightedDecisionOracle_iff]
    rw [mem_weightedDecisionLang_searchQueryOf]
    have hW6 := searchQueryWeight_uncomp_eq (wIn := wSpec.wIn x) hbeq_blk hblk_c
      (s6 6 e' w0 idx' acc' pow').toQParams
      (by simp [PspaceSrchSt.toQParams_eq, s6]) (by simp [PspaceSrchSt.toQParams_eq, s6])
      (Or.inr (Or.inl (by simp [PspaceSrchSt.toQParams_eq, s6])))
    have hthr6 : (s6 6 e' w0 idx' acc' pow').toQParams.thr = w0 := by
      dsimp only [PspaceSrchSt.toQParams_eq]; simp [s6]
    rw [hW6, hthr6]; simp [PspaceSrchSt.toQParams_eq, s6, he', Wblk, F]
  obtain ⟨t78, ht78, hrun78⟩ := psComp_phase78 (k := k) (spec := spec) (sFn := sFn) hm hb wSpec R
    x τ₀ τ sBase hn1 hm1 hb1 hs1 hmhi1 hbsh1 hbst1 htm1 blk hblk_le hblk_c hbeq_blk w0 hw0_lt e'
    he'
  change t78 ≤ srchBCat m + bIn + 1 at ht78
  have hWe_lt_Mhi : Wblk ⟨e', he'⟩ ≤ Mhi :=
    (blockWeight_lt_Mhi (wSpec.wIn_lt x) τ₀ blk ⟨e', he'⟩).le.trans
      (Nat.pow_le_pow_right (n := 2) (by omega) (by
        change bIn + srchBShift m ≤ eHi; dsimp only [eHi, srchEHi_eq]; omega))
  have hpow8_le : 2 ^ (bShift + bIn) ≤ Bmax :=
    (Nat.pow_le_pow_right (n := 2) (by omega) (by
      dsimp only [bW, bShift, srchBFn_eq, srchEHi_eq]; omega)).trans h2bW_le_B
  have hS8end := hS6 8 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))
    (Or.inr (Or.inr (Or.inl rfl))) he'.le hw0_lt.le (hbIn_le_bW.trans hbW_le_B) hWe_lt_Mhi hpow8_le
  have hS9e := hS6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) he'.le hw0_lt.le (hbIn_le_bW.trans hbW_le_B)
    hWe_lt_Mhi hpow8_le
  have hmem9 : qWord (s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))) τ ∈ A ↔
      ∃ y ∈ F, subsetWeight (Function.update Wblk ⟨e', he'⟩ 0) y ≤ w0 - Wblk ⟨e', he'⟩ := by
    dsimp only [qWord, A]; rw [searchQWord_of_valid (hv := hS9e.1)]
    change encWeightedQuery enc mFn (fun l => srchBFn (mFn l) (bInFn l))
        (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb)
        (srchBFn_mono hm hb) (searchQueryOf wSpec x _ τ hS9e.1) ∈ _ ↔ _
    rw [mem_weightedDecisionOracle_iff]
    rw [mem_weightedDecisionLang_searchQueryOf]
    have hW9 := searchQueryWeight_uncomp_eq (wIn := wSpec.wIn x) hbeq_blk hblk_c
      (s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))).toQParams
      (by simp [PspaceSrchSt.toQParams_eq, s6]) (by simp [PspaceSrchSt.toQParams_eq, s6])
      (Or.inr (Or.inr (by simp [PspaceSrchSt.toQParams_eq, s6])))
    have hthr9 : (s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))).toQParams.thr =
        w0 - Wblk ⟨e', he'⟩ := by dsimp only [PspaceSrchSt.toQParams_eq]; simp [s6]
    rw [hW9, hthr9]; simp [PspaceSrchSt.toQParams_eq, s6, he', Wblk, F]
  constructor
  · intro hnot
    have hfail : ¬ (Wblk ⟨e', he'⟩ ≤ w0 ∧
        (qWord (s6 6 e' w0 idx' acc' pow') τ ∈ A) ∧
        (qWord (s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))) τ ∈ A)) := by
      rintro ⟨hleW, hq6, hq9⟩
      exact hnot ((thresholdTest_iff_isThresholdElement hne hWpos ⟨e', he'⟩).mp
        ⟨hleW, hmem6.mp hq6, hmem9.mp hq9⟩)
    obtain ⟨hst6, hnh6, hop6⟩ := psComp_step6_query (k := k) (spec := spec) (mFn := mFn)
      (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
      (inp := enc x) (τ := τ) (out := []) (s := s6 6 e' w0 idx' acc' pow') rfl
      (by simpa [s6, hm1] using he')
    by_cases hq6 : qWord (s6 6 e' w0 idx' acc' pow') τ ∈ A
    · rw [ite_eq_left hq6] at hst6
      have h6_7 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s6 6 e' w0 idx' acc' pow', τ, []⟩ ⟨s6 7 e' w0 0 0 1, τ, []⟩
          1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single hst6 hnh6 hS6e.2
          (hS6 7 e' w0 0 0 1 (Or.inr (Or.inl rfl)) he'.le hw0_lt.le (Nat.zero_le _)
            (Nat.zero_le _) (Nat.one_le_two_pow.trans h2bW_le_B)).2
          (fun op h => False.elim (hop6 op h)) (fun _ => hQok _ τ hS6e.1)
      obtain ⟨hst8, hnh8, hop8, hne8⟩ := psComp_step8_exit (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τ) (out := [])
        (s := s6 8 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))) rfl
        (by simp only [s6, hb1, bIn, n]; omega)
      by_cases hleW : Wblk ⟨e', he'⟩ ≤ w0
      · have hq9 : qWord (s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))) τ ∉ A :=
          fun h => hfail ⟨hleW, hq6, h⟩
        have h8_9 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
            ⟨s6 8 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
            ⟨s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
            1 Smax Qlen (bW + 1) Pmax :=
          StepRun.single (by simpa [s6, hleW] using hst8) hnh8 hS8end.2 hS9e.2
            (fun op h => by rw [hop8 op h]; exact ⟨trivial, Nat.zero_le _⟩)
            (fun h => absurd h hne8)
        obtain ⟨hst9, hnh9, hop9⟩ := psComp_step9 (k := k) (spec := spec) (mFn := mFn)
          (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
          (inp := enc x) (τ := τ) (out := [])
          (s := s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))) rfl
        rw [ite_eq_right hq9] at hst9
        have h9_6 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
            ⟨s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
            ⟨s6 6 (e' + 1) w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
            1 Smax Qlen (bW + 1) Pmax :=
          StepRun.single hst9 hnh9 hS9e.2
            (hS6 6 (e' + 1) w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)) (Or.inl rfl) he'
              hw0_lt.le (hbIn_le_bW.trans hbW_le_B) hWe_lt_Mhi hpow8_le).2
            (fun op h => False.elim (hop9 op h)) (fun _ => hQok _ τ hS9e.1)
        exact ⟨_, by change _ ≤ srchBCat m + bIn + 4; omega, bIn, Wblk ⟨e', he'⟩,
          2 ^ (bShift + bIn), hbIn_le_bW.trans hbW_le_B,
          hWe_lt_Mhi, hpow8_le, ((h6_7.trans hrun78).trans h8_9).trans h9_6⟩
      · have h8_6 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
            ⟨s6 8 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
            ⟨s6 6 (e' + 1) w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
            1 Smax Qlen (bW + 1) Pmax :=
          StepRun.single (by simpa [s6, hleW] using hst8) hnh8 hS8end.2
            (hS6 6 (e' + 1) w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)) (Or.inl rfl) he'
              hw0_lt.le (hbIn_le_bW.trans hbW_le_B) hWe_lt_Mhi hpow8_le).2
            (fun op h => by rw [hop8 op h]; exact ⟨trivial, Nat.zero_le _⟩)
            (fun h => absurd h hne8)
        exact ⟨_, by change _ ≤ srchBCat m + bIn + 4; omega, bIn, Wblk ⟨e', he'⟩,
          2 ^ (bShift + bIn), hbIn_le_bW.trans hbW_le_B,
          hWe_lt_Mhi, hpow8_le, (h6_7.trans hrun78).trans h8_6⟩
    · rw [ite_eq_right hq6] at hst6
      have h6_next : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s6 6 e' w0 idx' acc' pow', τ, []⟩ ⟨s6 6 (e' + 1) w0 idx' acc' pow', τ, []⟩
          1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single hst6 hnh6 hS6e.2
          (hS6 6 (e' + 1) w0 idx' acc' pow' (Or.inl rfl) he' hw0_lt.le hidx' hacc' hpow').2
          (fun op h => False.elim (hop6 op h)) (fun _ => hQok _ τ hS6e.1)
      exact ⟨1, by omega, idx', acc', pow', hidx', hacc', hpow', h6_next⟩
  · intro hth
    obtain ⟨hleW, hq6', hq9'⟩ :=
      (thresholdTest_iff_isThresholdElement hne hWpos ⟨e', he'⟩).mpr hth
    have hleW' : Wblk ⟨e', he'⟩ ≤ w0 := hleW
    have hq6 : qWord (s6 6 e' w0 idx' acc' pow') τ ∈ A := hmem6.mpr hq6'
    have hq9 : qWord (s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))) τ ∈ A :=
      hmem9.mpr hq9'
    obtain ⟨hst6, hnh6, hop6⟩ := psComp_step6_query (k := k) (spec := spec) (mFn := mFn)
      (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
      (inp := enc x) (τ := τ) (out := []) (s := s6 6 e' w0 idx' acc' pow') rfl
      (by simpa [s6, hm1] using he')
    rw [ite_eq_left hq6] at hst6
    have h6_7 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s6 6 e' w0 idx' acc' pow', τ, []⟩ ⟨s6 7 e' w0 0 0 1, τ, []⟩
        1 Smax Qlen (bW + 1) Pmax :=
      StepRun.single hst6 hnh6 hS6e.2
        (hS6 7 e' w0 0 0 1 (Or.inr (Or.inl rfl)) he'.le hw0_lt.le (Nat.zero_le _)
          (Nat.zero_le _) (Nat.one_le_two_pow.trans h2bW_le_B)).2
        (fun op h => False.elim (hop6 op h)) (fun _ => hQok _ τ hS6e.1)
    obtain ⟨hst8, hnh8, hop8, hne8⟩ := psComp_step8_exit (k := k) (spec := spec) (mFn := mFn)
      (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
      (inp := enc x) (τ := τ) (out := [])
      (s := s6 8 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))) rfl
      (by simp only [s6, hb1, bIn, n]; omega)
    have h8_9 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s6 8 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
        ⟨s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
        1 Smax Qlen (bW + 1) Pmax :=
      StepRun.single (by simpa [s6, hleW'] using hst8) hnh8 hS8end.2 hS9e.2
        (fun op h => by rw [hop8 op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne8)
    obtain ⟨hst9, hnh9, hop9⟩ := psComp_step9 (k := k) (spec := spec) (mFn := mFn)
      (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
      (inp := enc x) (τ := τ) (out := [])
      (s := s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))) rfl
    rw [ite_eq_left hq9] at hst9
    have h9_10 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
        ⟨s6 10 e' w0 0 (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
        1 Smax Qlen (bW + 1) Pmax :=
      StepRun.single hst9 hnh9 hS9e.2
        (hS6 10 e' w0 0 (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) he'.le hw0_lt.le (Nat.zero_le _)
          hWe_lt_Mhi hpow8_le).2
        (fun op h => False.elim (hop9 op h)) (fun _ => hQok _ τ hS9e.1)
    exact ⟨_, by change _ ≤ srchBCat m + bIn + 4; omega, Wblk ⟨e', he'⟩, 2 ^ (bShift + bIn),
      hWe_lt_Mhi, hpow8_le,
      ((h6_7.trans hrun78).trans h8_9).trans h9_10⟩

theorem psComp_iso_emit {α : Type} {enc : α ↪ List Bool} {k : ℕ} {spec : PspaceTmSpec k}
    {mFn bInFn sFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (x : α) {cLen : ℕ} (τ₀ τ : Fin cLen → Bool) (sBase : PspaceSrchSt)
    (hn1 : sBase.n = (enc x).length) (hm1 : sBase.m = mFn (enc x).length)
    (hb1 : sBase.bIn = bInFn (enc x).length) (hs1 : sBase.sVal = sFn (enc x).length)
    (hmhi1 : sBase.mhi = 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hbsh1 : sBase.bShiftPow = 2 ^ srchBShift (mFn (enc x).length))
    (hbst1 : sBase.bStep = 2 ^ (bInFn (enc x).length + srchBIdx (mFn (enc x).length)))
    (htm1 : PspaceTmRegsLe sBase (pspaceBmax k spec.nSt (enc x).length (mFn (enc x).length)
      (bInFn (enc x).length) (sFn (enc x).length) cLen))
    (blk : ℕ) (hblk_le : blk ≤ cLen)
    (hblk_c : (blk + 1) * srchBlockLen (mFn (enc x).length) ≤ cLen)
    (hbeq_blk : BlockEq (m := mFn (enc x).length) τ₀ τ blk)
    (yStar : Fin (mFn (enc x).length) → Bool)
    (hyMin : IsMinWitness {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}
      (blockWeight (wSpec.wIn x) τ₀ blk) yStar)
    (hyUniq : ∀ y, IsMinWitness {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}
      (blockWeight (wSpec.wIn x) τ₀ blk) y → y = yStar)
    (idxM accM powM : ℕ)
    (hiM : idxM ≤ pspaceBmax k spec.nSt (enc x).length (mFn (enc x).length)
      (bInFn (enc x).length) (sFn (enc x).length) cLen)
    (haM : accM ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hpM : powM ≤ pspaceBmax k spec.nSt (enc x).length (mFn (enc x).length)
      (bInFn (enc x).length) (sFn (enc x).length) cLen) :
    let Smax := psCompSmax k spec.nSt mFn bInFn sFn (enc x).length cLen
    let Qlen := psCompQlen mFn bInFn (enc x).length
    let M := pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos
    let A := psCompOracle enc hm hb R
    let qWord := fun s τ' => searchQWord wSpec x s.toQParams τ'
    let F : Set (Fin (mFn (enc x).length) → Bool) := {z | R (x, List.ofFn z)}
    let Wblk := blockWeight (wSpec.wIn x) τ₀ blk
    let w0 := minSubsetWeight F Wblk
    let s6 (ph e0 lo0 idx0 acc0 pow0 : ℕ) : PspaceSrchSt :=
      { sBase with
        phase := ph, blk := blk, e := e0, lo := lo0, hi := w0, w0 := w0,
        idx := idx0, acc := acc0, pow2 := pow0, retPhase := 5, qMode := 0 }
    ∃ lom ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length),
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s6 6 (mFn (enc x).length) w0 idxM accM powM, τ, []⟩
        ⟨s6 15 (mFn (enc x).length) lom idxM accM powM, τ, true :: List.ofFn yStar⟩
        (2 * mFn (enc x).length + 2) Smax Qlen
        (srchBFn (mFn (enc x).length) (bInFn (enc x).length) + 1) (max (enc x).length cLen) := by
  classical
  intro Smax Qlen M A qWord F Wblk w0 s6
  let n := (enc x).length; let m := mFn n; let bIn := bInFn n
  let bW := srchBFn m bIn; let Bmax := pspaceBmax k spec.nSt n m bIn (sFn n) cLen
  let Pmax := max n cLen
  set Mhi := 2 ^ srchEHi m bIn
  have h1_le_Mhi : 1 ≤ Mhi := Nat.one_le_two_pow
  have hB_base : max (max n cLen) (max (2 ^ bW) 4) ≤ Bmax := pspaceBmax_base_le ..
  have hQok : ∀ s τ', s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen →
      (qWord s τ').length ≤ Qlen ∧
      M.QReaderSpecAt encSearchQSt (enc x) qWord s τ' (bW + 1) Smax Pmax :=
    fun s τ' hv => pspace_qOk_of_valid (k := k) (spec := spec) (sFn := sFn) wSpec x s τ' Bmax
      hB_base hv
  have hw0_lt : w0 < Mhi := by
    obtain ⟨⟨y, hy, hyw⟩, _⟩ := minSubsetWeight_spec ⟨yStar, hyMin.1⟩ (W := Wblk)
    dsimp only [w0]; rw [← hyw]; exact subsetWeight_blockWeight_lt_Mhi (wSpec.wIn_lt x) τ₀ blk y
  have hS6 := fun ph e0 lo0 idx0 acc0 pow0 hph' he0 hlo0 hi0 ha0 hp0 =>
    psComp_s6_valid (k := k) (spec := spec) (sFn := sFn) wSpec x sBase hn1 hm1 hb1 hs1 hmhi1 hbsh1
      hbst1 htm1 blk hblk_le hblk_c w0 hw0_lt ph e0 lo0 idx0 acc0 pow0 τ hph' he0 hlo0 hi0 ha0 hp0
  obtain ⟨hst6, hnh6, hop6, hne6⟩ := psComp_step6_exit (k := k) (spec := spec) (mFn := mFn)
    (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
    (inp := enc x) (τ := τ) (out := []) (s := s6 6 m w0 idxM accM powM) rfl
    (by simp only [s6, hm1, m, n]; omega)
  have h6_13 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
      ⟨s6 6 m w0 idxM accM powM, τ, []⟩ ⟨s6 13 0 w0 idxM accM powM, τ, [true]⟩
      1 Smax Qlen (bW + 1) Pmax :=
    StepRun.single (by simpa [s6] using hst6) hnh6
      (hS6 6 m w0 idxM accM powM (Or.inl rfl) le_rfl hw0_lt.le hiM haM hpM).2
      (hS6 13 0 w0 idxM accM powM
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        (Nat.zero_le _) hw0_lt.le hiM haM hpM).2
      (fun op h => by rw [hop6 op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne6)
  have h13_loop : ∀ (j : ℕ) (hj : j ≤ m), ∃ loj ≤ Mhi,
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s6 13 0 w0 idxM accM powM, τ, [true]⟩
        ⟨s6 13 j loj idxM accM powM,
          τ, true :: List.ofFn (fun i : Fin j => yStar ⟨i.val, i.isLt.trans_le hj⟩)⟩
        (2 * j) Smax Qlen (bW + 1) Pmax := by
    intro j hj
    induction j with
    | zero =>
      exact ⟨w0, hw0_lt.le, StepRun.refl (hS6 13 0 w0 idxM accM powM
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        (Nat.zero_le _) hw0_lt.le hiM haM hpM).2⟩
    | succ j ihj =>
      obtain ⟨loj, hloj, hrunj⟩ := ihj (by omega)
      have hjlt : j < mFn (enc x).length := by dsimp only [m, n] at hj; omega
      have hjle : j ≤ mFn (enc x).length := hjlt.le
      have hScur := hS6 13 j loj idxM accM powM
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        hjle hloj hiM haM hpM
      have hmem13 : qWord (s6 13 j loj idxM accM powM) τ ∈ A ↔ yStar ⟨j, hjlt⟩ = false := by
        dsimp only [qWord, A]; rw [searchQWord_of_valid (hv := hScur.1)]
        change encWeightedQuery enc mFn (fun l => srchBFn (mFn l) (bInFn l))
            (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb)
            (srchBFn_mono hm hb) (searchQueryOf wSpec x _ τ hScur.1) ∈ _ ↔ _
        rw [mem_weightedDecisionOracle_iff]
        rw [mem_weightedDecisionLang_searchQueryOf]
        have hW13 := searchQueryWeight_uncomp_eq (wIn := wSpec.wIn x) hbeq_blk hblk_c
          (s6 13 j loj idxM accM powM).toQParams
          (by simp [PspaceSrchSt.toQParams_eq, s6]) (by simp [PspaceSrchSt.toQParams_eq, s6])
          (Or.inr (Or.inl (by simp [PspaceSrchSt.toQParams_eq, s6])))
        have hthr13 : (s6 13 j loj idxM accM powM).toQParams.thr = w0 := by
          dsimp only [PspaceSrchSt.toQParams_eq]; simp [s6]
        rw [hW13, hthr13]
        have hmod13 : (s6 13 j loj idxM accM powM).toQParams.modKind = 1 ∧
            (s6 13 j loj idxM accM powM).toQParams.modIdx = j ∧
            (s6 13 j loj idxM accM powM).toQParams.w0 = w0 := by
          dsimp only [PspaceSrchSt.toQParams_eq]; simp [s6]
        rw [hmod13.1, hmod13.2.1, hmod13.2.2]
        simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hjlt, ↓reduceDIte]
        have hiff := unique_min_mem_iff_not_weightedDecision hyMin hyUniq ⟨j, hjlt⟩
        cases h : yStar ⟨j, hjlt⟩
        · simpa [h, w0, F, Wblk] using hiff
        · simpa [h, w0, F, Wblk] using hiff
      set bOut := yStar ⟨j, hjlt⟩
      have hlo_eq : (if qWord (s6 13 j loj idxM accM powM) τ ∈ A then (0 : ℕ) else 1) =
          if bOut = true then 1 else 0 := by rw [hmem13]; cases bOut <;> simp
      have hlo_le : (if bOut = true then (1 : ℕ) else 0) ≤ Mhi := by split_ifs <;> omega
      obtain ⟨hst13, hnh13, hop13⟩ := psComp_step13_query (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τ)
        (out := true :: List.ofFn fun i : Fin j => yStar ⟨i.val, i.isLt.trans_le hjle⟩)
        (s := s6 13 j loj idxM accM powM) rfl (by simpa [s6, hm1] using hjlt)
      have hstep1 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s6 13 j loj idxM accM powM, τ,
            true :: List.ofFn (fun i : Fin j => yStar ⟨i.val, i.isLt.trans_le hjle⟩)⟩
          ⟨s6 14 j (if bOut = true then 1 else 0) idxM accM powM, τ,
            true :: List.ofFn (fun i : Fin j => yStar ⟨i.val, i.isLt.trans_le hjle⟩)⟩
          1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by simpa [s6, hlo_eq] using hst13) hnh13 hScur.2
          (hS6 14 j (if bOut = true then 1 else 0) idxM accM powM
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
            hjle hlo_le hiM haM hpM).2
          (fun op h => False.elim (hop13 op h)) (fun _ => hQok _ τ hScur.1)
      have hout_eq :
          (true :: List.ofFn (fun i : Fin j => yStar ⟨i.val, i.isLt.trans_le hjle⟩)) ++ [bOut] =
          true :: List.ofFn (fun i : Fin (j + 1) => yStar ⟨i.val, i.isLt.trans_le hj⟩) := by
        rw [List.cons_append]; congr 1
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        simp only [List.length_append, List.length_ofFn, List.length_singleton] at h1
        by_cases hij : i < j
        · rw [List.getElem_append_left (by simp [hij]), List.getElem_ofFn, List.getElem_ofFn]
        · have hieq : i = j := by omega
          subst hieq
          rw [List.getElem_append_right (by simp), List.getElem_ofFn]; simp [bOut]
      obtain ⟨hst14, hnh14, hop14, hne14⟩ := psComp_step14 (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τ)
        (out := true :: List.ofFn fun i : Fin j => yStar ⟨i.val, i.isLt.trans_le hjle⟩)
        (s := s6 14 j (if bOut = true then 1 else 0) idxM accM powM) rfl
      have hbdec : decide ((if bOut = true then (1 : ℕ) else 0) = 1) = bOut := by
        cases bOut <;> rfl
      have hstep2 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s6 14 j (if bOut = true then 1 else 0) idxM accM powM, τ,
            true :: List.ofFn (fun i : Fin j => yStar ⟨i.val, i.isLt.trans_le hjle⟩)⟩
          ⟨s6 13 (j + 1) (if bOut = true then 1 else 0) idxM accM powM, τ,
            true :: List.ofFn (fun i : Fin (j + 1) => yStar ⟨i.val, i.isLt.trans_le hj⟩)⟩
          1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by simpa [s6, hbdec, hout_eq] using hst14) hnh14
          (hS6 14 j (if bOut = true then 1 else 0) idxM accM powM
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
            hjle hlo_le hiM haM hpM).2
          (hS6 13 (j + 1) (if bOut = true then 1 else 0) idxM accM powM
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
            hj hlo_le hiM haM hpM).2
          (fun op h => by rw [hop14 op h]; exact ⟨trivial, Nat.zero_le _⟩)
          (fun h => absurd h hne14)
      exact ⟨if bOut = true then 1 else 0, hlo_le,
        by simpa [Nat.mul_succ, Nat.add_assoc] using (hrunj.trans hstep1).trans hstep2⟩
  obtain ⟨lom, hlom, hrun13⟩ := h13_loop m le_rfl
  obtain ⟨hst13e, hnh13e, hop13e, hne13e⟩ := psComp_step13_exit (k := k) (spec := spec) (mFn := mFn)
    (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
    (inp := enc x) (τ := τ) (out := true :: List.ofFn yStar) (s := s6 13 m lom idxM accM powM) rfl
    (by simp only [s6, hm1, m, n]; omega)
  have h13_15 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
      ⟨s6 13 m lom idxM accM powM, τ, true :: List.ofFn yStar⟩
      ⟨s6 15 m lom idxM accM powM, τ, true :: List.ofFn yStar⟩
      1 Smax Qlen (bW + 1) Pmax :=
    StepRun.single hst13e hnh13e
      (hS6 13 m lom idxM accM powM
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        le_rfl hlom hiM haM hpM).2
      (hS6 15 m lom idxM accM powM
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
        le_rfl hlom hiM haM hpM).2
      (fun op h => by rw [hop13e op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne13e)
  refine ⟨lom, hlom, ?_⟩
  have htot := (h6_13.trans (by simpa using hrun13)).trans h13_15
  simpa [show 1 + 2 * m + 1 = 2 * m + 2 by omega] using htot


end

end Papers.arxiv_2512_09374
