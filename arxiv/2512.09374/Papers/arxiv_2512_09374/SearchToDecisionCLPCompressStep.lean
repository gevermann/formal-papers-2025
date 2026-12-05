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

public import Papers.arxiv_2512_09374.SearchToDecisionCLPPrefix

/-!
# Compression-Loop Step and Phase-Block Traces for Fixed-Cardinality Catalytic Search

Provides the standalone single-step lemmas for phases `3` and `5–14` of `fixedCardMachine`, the
validity helper `fcComp_s6_valid`, the weight-reconstruction trace `fcComp_phase78`, the
threshold-element test trace `fcComp_test_one`, and the min-isolating emission trace
`fcComp_iso_emit`, consumed by `SearchToDecisionCLPCompress`.
-/

namespace Papers.arxiv_2512_09374

public section

open _root_.Turing.MultiTapeTM

/-! ### 1. Standalone Single-Step Lemmas for Phases 3, 5–14 -/

section StepLemmas

variable {mFn bInFn kFn : ℕ → ℕ} {bitPos : ℕ × ℕ × ℕ → Option ℕ}
  {A : Set (List Bool)} {cLen : ℕ} {qWord : FixedCardSt → (Fin cLen → Bool) → List Bool}
  {inp : List Bool} {s : FixedCardSt} {τ : Fin cLen → Bool} {out : List Bool}

theorem fcComp_step3 (hph : s.phase = 3) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 4, lo := 0, hi := s.mhi - 1, qMode := 0, retPhase := 5 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph,
    execCatOpSem_eq]

theorem fcComp_step5 (hph : s.phase = 5) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 6, w0 := s.lo, e := 0 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph,
    execCatOpSem_eq]

theorem fcComp_step6_query (hph : s.phase = 6) (he : s.e < s.m) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨@ite _ (qWord s τ ∈ A) (Classical.propDecidable _)
        { s with phase := 7, idx := 0, acc := 0, pow2 := 1 }
        { s with e := s.e + 1 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → False) := by
  classical
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  by_cases hq : qWord s τ ∈ A <;> simp [fixedCardMachine_halted, fixedCardMachine_stepOp,
    fixedCardMachine_next, hph, he, hq]

theorem fcComp_step6_exit (hph : s.phase = 6) (he : ¬ s.e < s.m) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 13, e := 0 }, τ, out ++ [true]⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.emitBit true) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph, he,
    execCatOpSem_eq]

theorem fcComp_step7_loop (hph : s.phase = 7) (hk : s.idx < srchBCat s.m)
    (haddr : s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx < cLen) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    let rb : ℕ := if τ ⟨s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx, haddr⟩ then 1 else 0
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }, τ, out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op →
      op = CatOp.readCat (s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx)) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph, hk,
    execCatOpSem_eq, haddr]

theorem fcComp_step7_exit (hph : s.phase = 7) (hk : ¬ s.idx < srchBCat s.m) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 8, idx := 0, acc := s.acc + 1, pow2 := s.bShiftPow }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph, hk,
    execCatOpSem_eq]

theorem fcComp_step8_loop_none (hph : s.phase = 8) (hk : s.idx < s.bIn)
    (hbp : bitPos (s.n, s.e, s.idx) = none) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with idx := s.idx + 1, pow2 := 2 * s.pow2 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph, hk, hbp,
    execCatOpSem_eq]

theorem fcComp_step8_loop_some {addr : ℕ} (hph : s.phase = 8) (hk : s.idx < s.bIn)
    (hbp : bitPos (s.n, s.e, s.idx) = some addr) (haddr : addr < inp.length) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    let rb : ℕ := if inp[addr]'haddr then 1 else 0
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.readInput addr) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph, hk, hbp,
    execCatOpSem_eq, List.getElem?_eq_getElem haddr]

theorem fcComp_step8_exit (hph : s.phase = 8) (hk : ¬ s.idx < s.bIn) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨if s.acc ≤ s.w0 then { s with phase := 9 } else { s with phase := 6, e := s.e + 1 },
        τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  by_cases hle : s.acc ≤
    s.w0 <;> simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph, hk,
      hle, execCatOpSem_eq]

theorem fcComp_step9 (hph : s.phase = 9) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨@ite _ (qWord s τ ∈ A) (Classical.propDecidable _) { s with phase := 10, idx := 0 }
        { s with phase := 6, e := s.e + 1 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → False) := by
  classical
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  by_cases hq : qWord s τ ∈ A <;> simp [fixedCardMachine_halted, fixedCardMachine_stepOp,
    fixedCardMachine_next, hph, hq]

theorem fcComp_step10_loop (hph : s.phase = 10) (he : s.e < s.m - 1)
    (hk : s.idx < srchBCat s.m)
    (hsrc : s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx < cLen) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    let rb : ℕ := if τ ⟨s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx, hsrc⟩
      then 1 else 0
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 11, lo := rb }, τ, out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op →
      op = CatOp.readCat (s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx)) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph, he, hk,
    execCatOpSem_eq, hsrc]

theorem fcComp_step10_exit (hph : s.phase = 10)
    (hcond : ¬ (s.e < s.m - 1 ∧ s.idx < srchBCat s.m)) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 12, idx := 0, acc := s.e }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph, hcond,
    execCatOpSem_eq]

theorem fcComp_step11 (hph : s.phase = 11)
    (hdst : s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx < cLen) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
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
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph,
    execCatOpSem_eq,
    hdst]

theorem fcComp_step12_loop (hph : s.phase = 12) (hk : s.idx < srchBIdx s.m)
    (hdst : s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx < cLen) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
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
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph, hk,
    execCatOpSem_eq, hdst]

theorem fcComp_step12_exit (hph : s.phase = 12) (hk : ¬ s.idx < srchBIdx s.m)
    (hvram : srchVramPos s.m s.blk < cLen) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨if s.blk + 1 < s.m then { s with phase := 3, blk := s.blk + 1 }
       else { s with phase := 20, blk := s.blk + 1 },
        Function.update τ ⟨srchVramPos s.m s.blk, hvram⟩ false, out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op → op = CatOp.writeCat (srchVramPos s.m s.blk) false) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  by_cases hmore : s.blk +
    1 < s.m <;> simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph,
      hk, hmore, execCatOpSem_eq, hvram]

theorem fcComp_step13_query (hph : s.phase = 13) (he : s.e < s.m) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 14, lo := @ite _ (qWord s τ ∈ A) (Classical.propDecidable _) 0 1 },
        τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → False) := by
  classical
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  by_cases hq : qWord s τ ∈ A <;> simp [fixedCardMachine_halted, fixedCardMachine_stepOp,
    fixedCardMachine_next, hph, he, hq]

theorem fcComp_step13_exit (hph : s.phase = 13) (he : ¬ s.e < s.m) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 15 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph, he,
    execCatOpSem_eq]

theorem fcComp_step14 (hph : s.phase = 14) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 13, e := s.e + 1 }, τ, out ++ [decide (s.lo = 1)]⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op → op = CatOp.emitBit (decide (s.lo = 1))) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph,
    execCatOpSem_eq]

end StepLemmas

/-! ### 2. Modular Phase-Block Lemmas (Fresh Heartbeat Budgets) -/

/-- Register bound parameter for `fixedCardMachine` compression steps. -/
abbrev fcCompBmax (mFn bInFn kFn : ℕ → ℕ) (n cLen : ℕ) : ℕ :=
  max (max n cLen) (max (2 ^ srchBFn (mFn n) (bInFn n)) (max (kFn n) 100))

/-- State-encoding length bound for `fixedCardMachine` compression steps. -/
abbrev fcCompSmax (mFn bInFn kFn : ℕ → ℕ) (n cLen : ℕ) : ℕ :=
  36 * (Nat.log2 (fcCompBmax mFn bInFn kFn n cLen) + 1) + 18

/-- Query-word length for `fixedCardMachine` compression steps. -/
abbrev fcCompQlen (mFn bInFn : ℕ → ℕ) (n : ℕ) : ℕ :=
  n + mFn n * srchBFn (mFn n) (bInFn n) + srchBFn (mFn n) (bInFn n)

/-- Weighted decision oracle used by `fixedCardMachine` compression steps. -/
abbrev fcCompOracle {α : Type} (enc : α ↪ List Bool) {mFn bInFn : ℕ → ℕ}
    (hm : Monotone mFn) (hb : Monotone bInFn) (R : α × List Bool → Prop) : Set (List Bool) :=
  WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
    (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R

/-- Phase-6–15 `FixedCardSt` template for `fixedCardMachine` compression steps. -/
abbrev fcCompSt6 (mFn bInFn kFn : ℕ → ℕ) (n blk w0 ph e0 lo0 idx0 acc0 pow0 : ℕ) : FixedCardSt :=
  ⟨ph, n, mFn n, bInFn n, kFn n, 2 ^ srchEHi (mFn n) (bInFn n), 2 ^ srchBShift (mFn n),
    2 ^ (bInFn n + srchBIdx (mFn n)), blk, e0, lo0, w0, w0, idx0, acc0, pow0, 5, 0⟩

/-- Query-word map for `fixedCardMachine` compression steps. -/
noncomputable abbrev fcCompQWord {α : Type} {enc : α ↪ List Bool} {mFn bInFn : ℕ → ℕ}
    (wSpec : InputWeightSpec α enc mFn bInFn) (x : α) {cLen : ℕ}
    (s : FixedCardSt) (τ' : Fin cLen → Bool) : List Bool :=
  searchQWord wSpec x s.toQParams τ'

theorem fcComp_s6_valid {α : Type} {enc : α ↪ List Bool}
    {mFn bInFn kFn : ℕ → ℕ} (wSpec : InputWeightSpec α enc mFn bInFn)
    (x : α) {cLen : ℕ} (blk : ℕ) (hblk_lt : blk < mFn (enc x).length)
    (hblk_c : (blk + 1) * srchBlockLen (mFn (enc x).length) ≤ cLen)
    (w0 : ℕ) (hw0_lt : w0 < 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (ph e' lo' idx' acc' pow' : ℕ) (τ' : Fin cLen → Bool)
    (hph' : ph ∈ ({6, 7, 8, 9, 10, 11, 12, 13, 14, 15} : Set ℕ))
    (he' : e' ≤ mFn (enc x).length)
    (hlo' : lo' ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hidx' : idx' ≤ srchBFn (mFn (enc x).length) (bInFn (enc x).length))
    (hacc' : acc' ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hpow' : pow' ≤ 2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length)) :
    let Smax := fcCompSmax mFn bInFn kFn (enc x).length cLen
    let M := fixedCardMachine mFn bInFn kFn wSpec.bitPos
    let s : FixedCardSt := ⟨ph, (enc x).length, mFn (enc x).length, bInFn (enc x).length,
      kFn (enc x).length, 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length),
      2 ^ srchBShift (mFn (enc x).length),
      2 ^ (bInFn (enc x).length + srchBIdx (mFn (enc x).length)),
      blk, e', lo', w0, w0, idx', acc', pow', 5, 0⟩
    s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen ∧
    (encFixedCardSt s).length ≤ Smax ∧ (encSearchQSt (M.qInit (s, 0))).length ≤ Smax := by
  intro Smax M s
  let n := (enc x).length; let m := mFn n; let bIn := bInFn n
  let bW := srchBFn m bIn; let Bmax := fcCompBmax mFn bInFn kFn n cLen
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
    · dsimp only [FixedCardSt.toQParams_eq]; rw [SearchQParams.valid_iff]
      simp only [s, show ph ≠ 2 by rcases h613 with rfl | rfl <;> omega,
        show ph ≠ 4 by rcases h613 with rfl | rfl <;> omega, h613, ↓reduceIte]
      exact ⟨trivial, trivial, trivial, by omega, by omega, fun _ => by omega,
        fun _ _ => ⟨hblk_c, fun _ => by omega⟩⟩
    · by_cases h9 : ph = 9
      · dsimp only [FixedCardSt.toQParams_eq]; rw [SearchQParams.valid_iff]
        simp only [s, h9, show (9 : ℕ) ≠ 2 by decide, show (9 : ℕ) ≠ 4 by decide,
          show (9 : ℕ) ≠ 6 by decide, show (9 : ℕ) ≠ 13 by decide, or_self, ↓reduceIte]
        exact ⟨trivial, trivial, trivial, by omega, by omega, fun _ => by omega,
          fun _ _ => ⟨hblk_c, fun _ => by omega⟩⟩
      · exact fixedCard_hv_def (enc := enc) (mFn := mFn) (bInFn := bInFn) (cLen := cLen) x s
          rfl rfl rfl
          (by dsimp only [s]
              rcases hph' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          (by dsimp only [s]
              rcases hph' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          (fun h => h613 (Or.inl h)) h9 (fun h => h613 (Or.inr h))
          (by dsimp only [s]
              rcases hph' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  exact ⟨hv', fixedCard_hS_valid (kFn := kFn) wSpec x s τ'
    (by dsimp only [s]
        rcases hph' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    rfl rfl rfl rfl le_rfl le_rfl le_rfl hblk_lt.le he' hlo' hw0_lt.le hw0_lt.le hidx' hacc' hpow'
    (by dsimp only [s]; decide) (by dsimp only [s]; decide) hv'⟩

/-- Standalone trace computing `Wblk ⟨e', he'⟩` in phases `7 -> 8`. -/
theorem fcComp_phase78 {α : Type} {enc : α ↪ List Bool}
    {mFn bInFn kFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (x : α) {cLen : ℕ} (τ₀ τ : Fin cLen → Bool)
    (blk : ℕ) (hblk_lt : blk < mFn (enc x).length)
    (hblk_c : (blk + 1) * srchBlockLen (mFn (enc x).length) ≤ cLen)
    (hbeq_blk : BlockEq (m := mFn (enc x).length) τ₀ τ blk)
    (w0 : ℕ) (hw0_lt : w0 < 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (e' : ℕ) (he' : e' < mFn (enc x).length) :
    let Wblk := blockWeight (wSpec.wIn x) τ₀ blk
    let s6 (ph e0 lo0 idx0 acc0 pow0 : ℕ) : FixedCardSt :=
      fcCompSt6 mFn bInFn kFn (enc x).length blk w0 ph e0 lo0 idx0 acc0 pow0
    ∃ t ≤ srchBCat (mFn (enc x).length) + bInFn (enc x).length + 1,
      StepRun encFixedCardSt encSearchQSt (fixedCardMachine mFn bInFn kFn wSpec.bitPos)
        (fcCompOracle enc hm hb R) (fcCompQWord wSpec x) (enc x)
        ⟨s6 7 e' w0 0 0 1, τ, []⟩
        ⟨s6 8 e' w0 (bInFn (enc x).length) (Wblk ⟨e', he'⟩)
          (2 ^ (srchBShift (mFn (enc x).length) + bInFn (enc x).length)), τ, []⟩
        t (fcCompSmax mFn bInFn kFn (enc x).length cLen) (fcCompQlen mFn bInFn (enc x).length)
        (srchBFn (mFn (enc x).length) (bInFn (enc x).length) + 1)
        (max (enc x).length cLen) := by
  classical
  intro Wblk s6
  let n := (enc x).length; let m := mFn n; let bIn := bInFn n
  let bW := srchBFn m bIn; let Bmax := fcCompBmax mFn bInFn kFn n cLen
  let Smax := fcCompSmax mFn bInFn kFn n cLen; let Qlen := fcCompQlen mFn bInFn n
  let Pmax := max n cLen; let M := fixedCardMachine mFn bInFn kFn wSpec.bitPos
  let A := fcCompOracle enc hm hb R; let qWord := fcCompQWord wSpec x (cLen := cLen)
  set bCat := srchBCat m
  set bShift := srchBShift m
  set eHi := srchEHi m bIn
  set Mhi := 2 ^ eHi
  set Bsh := 2 ^ bShift
  have hbCat_le_bW : bCat ≤ bW := by
    dsimp only [bW, bCat, srchBFn_eq, srchEHi_eq, srchBShift_eq]; omega
  have hbIn_le_bW : bIn ≤ bW := by dsimp only [bW, srchBFn_eq, srchEHi_eq]; omega
  have hbCat_le_eHi : bCat ≤ eHi := by dsimp only [eHi, bCat, srchEHi_eq, srchBShift_eq]; omega
  have hS6 := fun ph e0 lo0 idx0 acc0 pow0 hph' he0 hlo0 hi0 ha0 hp0 =>
    fcComp_s6_valid (kFn := kFn) wSpec x blk hblk_lt hblk_c w0 hw0_lt ph e0 lo0 idx0 acc0 pow0
      τ hph' he0 hlo0 hi0 ha0 hp0
  let s7k (k : ℕ) := s6 7 e' w0 k (readCatNat τ (blk * srchBlockLen m + e' * bCat) k) (2 ^ k)
  have h7loop : ∀ k ≤ bCat, StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
      ⟨s7k 0, τ, []⟩ ⟨s7k k, τ, []⟩ k Smax Qlen (bW + 1) Pmax := by
    intro k hk
    induction k with
    | zero =>
      exact StepRun.refl (hS6 7 e' w0 0 0 1 (Or.inr (Or.inl rfl)) he'.le hw0_lt.le
        (Nat.zero_le _) (Nat.zero_le _) Nat.one_le_two_pow).2
    | succ k ihk =>
      have hklt : k < bCat := by omega
      have hse : blk * srchBlockLen m + e' * bCat + bCat ≤ cLen := slot_end_le he' hblk_c
      have haddr : blk * srchBlockLen m + e' * bCat + k < cLen := by omega
      obtain ⟨hst, hnh, hop, hne'⟩ := fcComp_step7_loop (mFn := mFn) (bInFn := bInFn)
        (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
        (τ := τ) (out := []) (s := s7k k) rfl hklt haddr
      have h1 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s7k k, τ, []⟩ ⟨s7k (k + 1), τ, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          rw [hst]; congr 1; dsimp only [s7k, s6]; congr 1
          · rw [readCatNat_succ]; simp only [haddr, ↓reduceDIte]
            cases τ ⟨blk * srchBlockLen m + e' * bCat + k, haddr⟩ <;> simp
          · rw [pow_succ'])
          hnh
          (hS6 7 e' w0 k _ (2 ^ k) (Or.inr (Or.inl rfl)) he'.le hw0_lt.le
            ((by omega : k ≤ bCat).trans hbCat_le_bW)
            ((readCatNat_lt _ _ _).le.trans
              (Nat.pow_le_pow_right (n := 2) (by omega) ((by omega : k ≤ bCat).trans hbCat_le_eHi)))
            (Nat.pow_le_pow_right (n := 2) (by omega) ((by omega : k ≤ bCat).trans hbCat_le_bW))).2
          (hS6 7 e' w0 (k + 1) _ (2 ^ (k + 1)) (Or.inr (Or.inl rfl)) he'.le hw0_lt.le
            (hk.trans hbCat_le_bW)
            ((readCatNat_lt _ _ _).le.trans
              (Nat.pow_le_pow_right (n := 2) (by omega) (hk.trans hbCat_le_eHi)))
            (Nat.pow_le_pow_right (n := 2) (by omega) (hk.trans hbCat_le_bW))).2
          (fun op h => by
            rw [hop op h]; exact ⟨haddr, (le_of_lt haddr).trans (le_max_right _ _)⟩)
          (fun h => absurd h hne')
      exact (ihk (by omega)).trans h1
  have hrc_eq : readCatNat τ (blk * srchBlockLen m + e' * bCat) bCat =
      catBlockVec τ₀ blk ⟨e', he'⟩ := by
    have hse : blk * srchBlockLen m + e' * bCat + bCat ≤ cLen := slot_end_le he' hblk_c
    have hbl_eq : srchBlockLen m = m * bCat := rfl
    refine readCatNat_congr hse hse fun j hj => hbeq_blk _ (by dsimp only [m, n]; omega) ?_
    dsimp only [m, n] at *
    have h1 : (e' + 1) * bCat ≤ mFn (enc x).length * bCat := Nat.mul_le_mul_right _ he'
    rw [Nat.succ_mul, hbl_eq]; rw [Nat.add_mul, one_mul] at h1; omega
  let s8k (k : ℕ) := s6 8 e' w0 k ((catBlockVec τ₀ blk ⟨e', he'⟩ + 1) +
    (wSpec.wIn x ⟨e', he'⟩ % 2 ^ k) * Bsh) (2 ^ (bShift + k))
  have hs8k_acc : ∀ k ≤ bIn, (s8k k).acc ≤ Mhi := fun k hk => by
    dsimp only [s8k, s6]
    have h1 : wSpec.wIn x ⟨e', he'⟩ % 2 ^ k < 2 ^ bIn :=
      lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k))
        (Nat.pow_le_pow_right (n := 2) (by omega) hk)
    have h2 : catBlockVec τ₀ blk ⟨e', he'⟩ + 1 < Bsh :=
      lt_of_le_of_lt (readCatNat_lt _ _ _) (two_pow_bCat_lt_bShift m)
    have h3 : (wSpec.wIn x ⟨e', he'⟩ % 2 ^ k + 1) * Bsh ≤ 2 ^ bIn * Bsh :=
      Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, one_mul] at h3
    have h4 : 2 ^ bIn * Bsh ≤ Mhi := by
      dsimp only [Bsh, Mhi]; rw [← pow_add]
      exact Nat.pow_le_pow_right (n := 2) (by omega) (by dsimp only [eHi, srchEHi_eq]; omega)
    omega
  have hbShift_in_le_bW : ∀ k ≤ bIn, bShift + k ≤ bW := fun k hk => by
    dsimp only [bW, bShift, srchBFn_eq, srchEHi_eq]; omega
  have h7_exit : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
      ⟨s7k bCat, τ, []⟩ ⟨s8k 0, τ, []⟩ 1 Smax Qlen (bW + 1) Pmax := by
    obtain ⟨hst, hnh, hop, hne'⟩ := fcComp_step7_exit (mFn := mFn) (bInFn := bInFn)
      (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
      (τ := τ) (out := []) (s := s7k bCat) rfl (Nat.lt_irrefl _)
    exact StepRun.single (by
      rw [hst]; congr 1; dsimp only [s7k, s8k, s6, fcCompSt6, Bsh, bShift]
      rw [hrc_eq]; simp [Nat.mod_one, m, n]) hnh
      (hS6 7 e' w0 bCat _ (2 ^ bCat) (Or.inr (Or.inl rfl)) he'.le hw0_lt.le hbCat_le_bW
        ((readCatNat_lt _ _ _).le.trans (Nat.pow_le_pow_right (n := 2) (by omega) hbCat_le_eHi))
        (Nat.pow_le_pow_right (n := 2) (by omega) hbCat_le_bW)).2
      (hS6 8 e' w0 0 _ (2 ^ (bShift + 0)) (Or.inr (Or.inr (Or.inl rfl))) he'.le hw0_lt.le
        (Nat.zero_le _) (hs8k_acc 0 (Nat.zero_le _))
        (Nat.pow_le_pow_right (n := 2) (by omega) (hbShift_in_le_bW 0 (Nat.zero_le _)))).2
      (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne')
  have h8loop : ∀ k ≤ bIn, StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
      ⟨s8k 0, τ, []⟩ ⟨s8k k, τ, []⟩ k Smax Qlen (bW + 1) Pmax := by
    intro k hk
    induction k with
    | zero =>
      exact StepRun.refl (hS6 8 e' w0 0 _ _ (Or.inr (Or.inr (Or.inl rfl))) he'.le hw0_lt.le
        (Nat.zero_le _) (hs8k_acc 0 (Nat.zero_le _))
        (Nat.pow_le_pow_right (n := 2) (by omega) (hbShift_in_le_bW 0 (Nat.zero_le _)))).2
    | succ k ihk =>
      have hklt : k < bIn := by omega
      have hspec := wSpec.bitPos_spec x ⟨e', he'⟩ k hklt
      have hmod : wSpec.wIn x ⟨e', he'⟩ % 2 ^ (k + 1) =
          wSpec.wIn x ⟨e', he'⟩ % 2 ^ k +
            (Nat.testBit (wSpec.wIn x ⟨e', he'⟩) k).toNat * 2 ^ k := by
        rw [← sum_testBit_two_pow, ← sum_testBit_two_pow, Finset.sum_range_succ]
      have hpow_mul : 2 ^ (bShift + k) = 2 ^ k * Bsh := by
        dsimp only [Bsh]; rw [← pow_add, add_comm]
      have hScur := (hS6 8 e' w0 k _ _ (Or.inr (Or.inr (Or.inl rfl))) he'.le hw0_lt.le
        ((by omega : k ≤ bIn).trans hbIn_le_bW) (hs8k_acc k (by omega))
        (Nat.pow_le_pow_right (n := 2) (by omega) (hbShift_in_le_bW k (by omega)))).2
      have hSnxt := (hS6 8 e' w0 (k + 1) _ _ (Or.inr (Or.inr (Or.inl rfl))) he'.le hw0_lt.le
        (hk.trans hbIn_le_bW) (hs8k_acc (k + 1) hk)
        (Nat.pow_le_pow_right (n := 2) (by omega) (hbShift_in_le_bW (k + 1) hk))).2
      have h1 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s8k k, τ, []⟩ ⟨s8k (k + 1), τ, []⟩ 1 Smax Qlen (bW + 1) Pmax := by
        cases hbp : wSpec.bitPos (n, e', k) with
        | none =>
          rw [hbp] at hspec
          obtain ⟨hst, hnh, hop, hne'⟩ := fcComp_step8_loop_none (mFn := mFn) (bInFn := bInFn)
            (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
            (τ := τ) (out := []) (s := s8k k) rfl hklt hbp
          exact StepRun.single (by
            rw [hst]; congr 1; dsimp only [s8k, s6]; congr 1
            · rw [hmod, hspec]; simp
            · rw [← Nat.add_assoc, pow_succ']) hnh hScur hSnxt
            (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩)
            (fun h => absurd h hne')
        | some addr =>
          rw [hbp] at hspec; obtain ⟨haddr, heq⟩ := hspec
          obtain ⟨hst, hnh, hop, hne'⟩ := fcComp_step8_loop_some (mFn := mFn) (bInFn := bInFn)
            (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
            (τ := τ) (out := []) (s := s8k k) rfl hklt hbp haddr
          exact StepRun.single (by
            rw [hst]; congr 1; dsimp only [s8k, s6]; congr 1
            · rw [heq, hmod, Nat.add_mul, hpow_mul]
              cases Nat.testBit (wSpec.wIn x ⟨e', he'⟩) k with
              | false => simp
              | true => simp; ring
            · rw [← Nat.add_assoc, pow_succ']) hnh hScur hSnxt
            (fun op h => by
              rw [hop op h]; exact ⟨trivial, (le_of_lt haddr).trans (le_max_left _ _)⟩)
            (fun h => absurd h hne')
      exact (ihk (by omega)).trans h1
  have hs8_fin : s8k bIn = s6 8 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)) := by
    dsimp only [s8k, s6, Wblk, blockWeight_eq, combinedWeight_eq, Bsh]
    congr 1
    rw [Nat.mod_eq_of_lt (wSpec.wIn_lt x ⟨e', he'⟩)]
    ring
  refine ⟨bCat + 1 + bIn, by change bCat + 1 + bIn ≤ bCat + bIn + 1; omega, ?_⟩
  rw [← hs8_fin]
  exact ((h7loop bCat le_rfl).trans h7_exit).trans (h8loop bIn le_rfl)

/-- Standalone trace for testing one candidate `e' < m` in phases `6 -> (7 -> 8 -> 9)`. -/
theorem fcComp_test_one {α : Type} {enc : α ↪ List Bool}
    {mFn bInFn kFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (x : α) {cLen : ℕ} (τ₀ τ : Fin cLen → Bool)
    (hne : ({z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}).Nonempty)
    (blk : ℕ) (hblk_lt : blk < mFn (enc x).length)
    (hblk_c : (blk + 1) * srchBlockLen (mFn (enc x).length) ≤ cLen)
    (hbeq_blk : BlockEq (m := mFn (enc x).length) τ₀ τ blk)
    (e' : ℕ) (he' : e' < mFn (enc x).length) (idx' acc' pow' : ℕ)
    (hidx' : idx' ≤ srchBFn (mFn (enc x).length) (bInFn (enc x).length))
    (hacc' : acc' ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hpow' : pow' ≤ 2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length)) :
    let Smax := fcCompSmax mFn bInFn kFn (enc x).length cLen
    let Qlen := fcCompQlen mFn bInFn (enc x).length
    let M := fixedCardMachine mFn bInFn kFn wSpec.bitPos
    let A := fcCompOracle enc hm hb R
    let qWord := fun s τ' => searchQWord wSpec x s.toQParams τ'
    let F : Set (Fin (mFn (enc x).length) → Bool) := {z | R (x, List.ofFn z)}
    let Wblk := blockWeight (wSpec.wIn x) τ₀ blk
    let w0 := minSubsetWeight F Wblk
    let s6 (ph e0 lo0 idx0 acc0 pow0 : ℕ) : FixedCardSt :=
      fcCompSt6 mFn bInFn kFn (enc x).length blk w0 ph e0 lo0 idx0 acc0 pow0
    (¬ IsThresholdElement F Wblk ⟨e', he'⟩ →
      ∃ t ≤ srchBCat (mFn (enc x).length) + bInFn (enc x).length + 4, ∃ idx2 acc2 pow2 : ℕ,
        idx2 ≤ srchBFn (mFn (enc x).length) (bInFn (enc x).length) ∧
        acc2 ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length) ∧
        pow2 ≤ 2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length) ∧
        StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s6 6 e' w0 idx' acc' pow', τ, []⟩ ⟨s6 6 (e' + 1) w0 idx2 acc2 pow2, τ, []⟩
          t Smax Qlen (srchBFn (mFn (enc x).length) (bInFn (enc x).length) + 1)
          (max (enc x).length cLen)) ∧
    (IsThresholdElement F Wblk ⟨e', he'⟩ →
      ∃ t ≤ srchBCat (mFn (enc x).length) + bInFn (enc x).length + 4, ∃ acc2 pow2 : ℕ,
        acc2 ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length) ∧
        pow2 ≤ 2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length) ∧
        StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s6 6 e' w0 idx' acc' pow', τ, []⟩ ⟨s6 10 e' w0 0 acc2 pow2, τ, []⟩
          t Smax Qlen (srchBFn (mFn (enc x).length) (bInFn (enc x).length) + 1)
          (max (enc x).length cLen)) := by
  classical
  intro Smax Qlen M A qWord F Wblk w0 s6
  let n := (enc x).length; let m := mFn n; let bIn := bInFn n
  let bW := srchBFn m bIn; let Bmax := fcCompBmax mFn bInFn kFn n cLen
  let Pmax := max n cLen
  set bCat := srchBCat m
  set bShift := srchBShift m
  set eHi := srchEHi m bIn
  set Mhi := 2 ^ eHi
  have hB_base : max (max n cLen) (max (2 ^ bW) 4) ≤ Bmax :=
    max_le_max_left _ (max_le_max_left _ (le_trans (by omega) (le_max_right _ _)))
  have hQok : ∀ s τ', s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen →
      (qWord s τ').length ≤ Qlen ∧
      M.QReaderSpecAt encSearchQSt (enc x) qWord s τ' (bW + 1) Smax Pmax :=
    fun s τ' hv => qOk_of_valid (kFn := kFn) wSpec x s τ' Bmax hB_base hv
  have hbIn_le_bW : bIn ≤ bW := by dsimp only [bW, srchBFn_eq, srchEHi_eq]; omega
  have hWpos : ∀ e : Fin m, 0 < Wblk e := fun e => combinedWeight_pos _ _ _ e
  have hw0_lt : w0 < Mhi := by
    obtain ⟨⟨y, hy, hyw⟩, _⟩ := minSubsetWeight_spec hne (W := Wblk)
    dsimp only [w0]; rw [← hyw]; exact subsetWeight_blockWeight_lt_Mhi (wSpec.wIn_lt x) τ₀ blk y
  have hS6 := fun ph e0 lo0 idx0 acc0 pow0 hph' he0 hlo0 hi0 ha0 hp0 =>
    fcComp_s6_valid (kFn := kFn) wSpec x blk hblk_lt hblk_c w0 hw0_lt ph e0 lo0 idx0 acc0 pow0
      τ hph' he0 hlo0 hi0 ha0 hp0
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
      (s6 6 e' w0 idx' acc' pow').toQParams rfl rfl (Or.inr (Or.inl rfl))
    have hthr6 : (s6 6 e' w0 idx' acc' pow').toQParams.thr = w0 := by
      dsimp only [FixedCardSt.toQParams_eq]; simp [s6]
    rw [hW6, hthr6]; simp [FixedCardSt.toQParams_eq, s6, he', Wblk, F]
  obtain ⟨t78, ht78, hrun78⟩ := fcComp_phase78 (kFn := kFn) hm hb wSpec R x τ₀ τ blk hblk_lt hblk_c
    hbeq_blk w0 hw0_lt e' he'
  change t78 ≤ srchBCat m + bIn + 1 at ht78
  have hWe_lt_Mhi : Wblk ⟨e', he'⟩ ≤ Mhi :=
    (blockWeight_lt_Mhi (wSpec.wIn_lt x) τ₀ blk ⟨e', he'⟩).le.trans
      (Nat.pow_le_pow_right (n := 2) (by omega) (by
        change bIn + srchBShift m ≤ eHi; dsimp only [eHi, srchEHi_eq]; omega))
  have hpow8_le : 2 ^ (bShift + bIn) ≤ 2 ^ bW :=
    Nat.pow_le_pow_right (n :=
      2) (by omega) (by dsimp only [bW, bShift, srchBFn_eq, srchEHi_eq]; omega)
  have hS8end := hS6 8 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))
    (Or.inr (Or.inr (Or.inl rfl))) he'.le hw0_lt.le hbIn_le_bW hWe_lt_Mhi hpow8_le
  have hS9e := hS6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) he'.le hw0_lt.le hbIn_le_bW hWe_lt_Mhi hpow8_le
  have hmem9 : qWord (s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))) τ ∈ A ↔
      ∃ y ∈ F, subsetWeight (Function.update Wblk ⟨e', he'⟩ 0) y ≤ w0 - Wblk ⟨e', he'⟩ := by
    dsimp only [qWord, A]; rw [searchQWord_of_valid (hv := hS9e.1)]
    change encWeightedQuery enc mFn (fun l => srchBFn (mFn l) (bInFn l))
        (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb)
        (srchBFn_mono hm hb) (searchQueryOf wSpec x _ τ hS9e.1) ∈ _ ↔ _
    rw [mem_weightedDecisionOracle_iff]
    rw [mem_weightedDecisionLang_searchQueryOf]
    have hW9 := searchQueryWeight_uncomp_eq (wIn := wSpec.wIn x) hbeq_blk hblk_c
      (s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))).toQParams rfl rfl
      (Or.inr (Or.inr rfl))
    have hthr9 : (s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))).toQParams.thr =
        w0 - Wblk ⟨e', he'⟩ := by dsimp only [FixedCardSt.toQParams_eq]; simp [s6]
    rw [hW9, hthr9]; simp [FixedCardSt.toQParams_eq, s6, he', Wblk, F]
  constructor
  · intro hnot
    have hfail : ¬ (Wblk ⟨e', he'⟩ ≤ w0 ∧
        (qWord (s6 6 e' w0 idx' acc' pow') τ ∈ A) ∧
        (qWord (s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))) τ ∈ A)) := by
      rintro ⟨hleW, hq6, hq9⟩
      exact hnot ((thresholdTest_iff_isThresholdElement hne hWpos ⟨e', he'⟩).mp
        ⟨hleW, hmem6.mp hq6, hmem9.mp hq9⟩)
    obtain ⟨hst6, hnh6, hop6⟩ := fcComp_step6_query (mFn := mFn) (bInFn := bInFn) (kFn := kFn)
      (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x) (τ := τ) (out := [])
      (s := s6 6 e' w0 idx' acc' pow') rfl he'
    by_cases hq6 : qWord (s6 6 e' w0 idx' acc' pow') τ ∈ A
    · rw [ite_eq_left hq6] at hst6
      have h6_7 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s6 6 e' w0 idx' acc' pow', τ, []⟩ ⟨s6 7 e' w0 0 0 1, τ, []⟩
          1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single hst6 hnh6 hS6e.2
          (hS6 7 e' w0 0 0 1 (Or.inr (Or.inl rfl)) he'.le hw0_lt.le (Nat.zero_le _)
            (Nat.zero_le _) Nat.one_le_two_pow).2
          (fun op h => False.elim (hop6 op h)) (fun _ => hQok _ τ hS6e.1)
      obtain ⟨hst8, hnh8, hop8, hne8⟩ := fcComp_step8_exit (mFn := mFn) (bInFn := bInFn)
        (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
        (τ := τ) (out := []) (s := s6 8 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)))
        rfl (Nat.lt_irrefl _)
      by_cases hleW : Wblk ⟨e', he'⟩ ≤ w0
      · have hq9 : qWord (s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))) τ ∉ A :=
          fun h => hfail ⟨hleW, hq6, h⟩
        have h8_9 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
            ⟨s6 8 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
            ⟨s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
            1 Smax Qlen (bW + 1) Pmax :=
          StepRun.single (by simpa [s6, hleW] using hst8) hnh8 hS8end.2 hS9e.2
            (fun op h => by rw [hop8 op h]; exact ⟨trivial, Nat.zero_le _⟩)
            (fun h => absurd h hne8)
        obtain ⟨hst9, hnh9, hop9⟩ := fcComp_step9 (mFn := mFn) (bInFn := bInFn) (kFn := kFn)
          (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x) (τ := τ) (out := [])
          (s := s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))) rfl
        rw [ite_eq_right hq9] at hst9
        have h9_6 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
            ⟨s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
            ⟨s6 6 (e' + 1) w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
            1 Smax Qlen (bW + 1) Pmax :=
          StepRun.single hst9 hnh9 hS9e.2
            (hS6 6 (e' + 1) w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)) (Or.inl rfl) he'
              hw0_lt.le hbIn_le_bW hWe_lt_Mhi hpow8_le).2
            (fun op h => False.elim (hop9 op h)) (fun _ => hQok _ τ hS9e.1)
        exact ⟨_, by change _ ≤ srchBCat m + bIn + 4; omega,
          bIn, Wblk ⟨e', he'⟩, 2 ^ (bShift + bIn), hbIn_le_bW, hWe_lt_Mhi,
          hpow8_le, ((h6_7.trans hrun78).trans h8_9).trans h9_6⟩
      · have h8_6 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
            ⟨s6 8 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
            ⟨s6 6 (e' + 1) w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
            1 Smax Qlen (bW + 1) Pmax :=
          StepRun.single (by simpa [s6, hleW] using hst8) hnh8 hS8end.2
            (hS6 6 (e' + 1) w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)) (Or.inl rfl) he'
              hw0_lt.le hbIn_le_bW hWe_lt_Mhi hpow8_le).2
            (fun op h => by rw [hop8 op h]; exact ⟨trivial, Nat.zero_le _⟩)
            (fun h => absurd h hne8)
        exact ⟨_, by change _ ≤ srchBCat m + bIn + 4; omega,
          bIn, Wblk ⟨e', he'⟩, 2 ^ (bShift + bIn), hbIn_le_bW, hWe_lt_Mhi,
          hpow8_le, (h6_7.trans hrun78).trans h8_6⟩
    · rw [ite_eq_right hq6] at hst6
      have h6_next : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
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
    obtain ⟨hst6, hnh6, hop6⟩ := fcComp_step6_query (mFn := mFn) (bInFn := bInFn) (kFn := kFn)
      (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x) (τ := τ) (out := [])
      (s := s6 6 e' w0 idx' acc' pow') rfl he'
    rw [ite_eq_left hq6] at hst6
    have h6_7 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨s6 6 e' w0 idx' acc' pow', τ, []⟩ ⟨s6 7 e' w0 0 0 1, τ, []⟩
        1 Smax Qlen (bW + 1) Pmax :=
      StepRun.single hst6 hnh6 hS6e.2
        (hS6 7 e' w0 0 0 1 (Or.inr (Or.inl rfl)) he'.le hw0_lt.le (Nat.zero_le _)
          (Nat.zero_le _) Nat.one_le_two_pow).2
        (fun op h => False.elim (hop6 op h)) (fun _ => hQok _ τ hS6e.1)
    obtain ⟨hst8, hnh8, hop8, hne8⟩ := fcComp_step8_exit (mFn := mFn) (bInFn := bInFn)
      (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
      (τ := τ) (out := []) (s := s6 8 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)))
      rfl (Nat.lt_irrefl _)
    have h8_9 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨s6 8 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
        ⟨s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
        1 Smax Qlen (bW + 1) Pmax :=
      StepRun.single (by simpa [s6, hleW'] using hst8) hnh8 hS8end.2 hS9e.2
        (fun op h => by rw [hop8 op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne8)
    obtain ⟨hst9, hnh9, hop9⟩ := fcComp_step9 (mFn := mFn) (bInFn := bInFn) (kFn := kFn)
      (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x) (τ := τ) (out := [])
      (s := s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))) rfl
    rw [ite_eq_left hq9] at hst9
    have h9_10 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨s6 9 e' w0 bIn (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
        ⟨s6 10 e' w0 0 (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn)), τ, []⟩
        1 Smax Qlen (bW + 1) Pmax :=
      StepRun.single hst9 hnh9 hS9e.2
        (hS6 10 e' w0 0 (Wblk ⟨e', he'⟩) (2 ^ (bShift + bIn))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) he'.le hw0_lt.le (Nat.zero_le _)
          hWe_lt_Mhi hpow8_le).2
        (fun op h => False.elim (hop9 op h)) (fun _ => hQok _ τ hS9e.1)
    exact ⟨_, by change _ ≤ srchBCat m + bIn + 4; omega,
      Wblk ⟨e', he'⟩, 2 ^ (bShift + bIn), hWe_lt_Mhi, hpow8_le,
      ((h6_7.trans hrun78).trans h8_9).trans h9_10⟩

/-- Standalone Branch-A trace (`phase 6` exit at `e = m` -> `phase 13/14` emission -> `phase 15`).
-/
theorem fcComp_iso_emit {α : Type} {enc : α ↪ List Bool}
    {mFn bInFn kFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (x : α) {cLen : ℕ} (τ₀ τ : Fin cLen → Bool)
    (blk : ℕ) (hblk_lt : blk < mFn (enc x).length)
    (hblk_c : (blk + 1) * srchBlockLen (mFn (enc x).length) ≤ cLen)
    (hbeq_blk : BlockEq (m := mFn (enc x).length) τ₀ τ blk)
    (yStar : Fin (mFn (enc x).length) → Bool)
    (hyMin : IsMinWitness {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}
      (blockWeight (wSpec.wIn x) τ₀ blk) yStar)
    (hyUniq : ∀ y, IsMinWitness {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}
      (blockWeight (wSpec.wIn x) τ₀ blk) y → y = yStar)
    (idxM accM powM : ℕ)
    (hiM : idxM ≤ srchBFn (mFn (enc x).length) (bInFn (enc x).length))
    (haM : accM ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hpM : powM ≤ 2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length)) :
    let Smax := fcCompSmax mFn bInFn kFn (enc x).length cLen
    let Qlen := fcCompQlen mFn bInFn (enc x).length
    let M := fixedCardMachine mFn bInFn kFn wSpec.bitPos
    let A := fcCompOracle enc hm hb R
    let qWord := fun s τ' => searchQWord wSpec x s.toQParams τ'
    let F : Set (Fin (mFn (enc x).length) → Bool) := {z | R (x, List.ofFn z)}
    let Wblk := blockWeight (wSpec.wIn x) τ₀ blk
    let w0 := minSubsetWeight F Wblk
    let s6 (ph e0 lo0 idx0 acc0 pow0 : ℕ) : FixedCardSt :=
      fcCompSt6 mFn bInFn kFn (enc x).length blk w0 ph e0 lo0 idx0 acc0 pow0
    ∃ lom ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length),
      StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨s6 6 (mFn (enc x).length) w0 idxM accM powM, τ, []⟩
        ⟨s6 15 (mFn (enc x).length) lom idxM accM powM, τ, true :: List.ofFn yStar⟩
        (2 * mFn (enc x).length + 2) Smax Qlen
        (srchBFn (mFn (enc x).length) (bInFn (enc x).length) + 1) (max (enc x).length cLen) := by
  classical
  intro Smax Qlen M A qWord F Wblk w0 s6
  let n := (enc x).length; let m := mFn n; let bIn := bInFn n
  let bW := srchBFn m bIn; let Bmax := fcCompBmax mFn bInFn kFn n cLen
  let Pmax := max n cLen
  set Mhi := 2 ^ srchEHi m bIn
  have h1_le_Mhi : 1 ≤ Mhi := Nat.one_le_two_pow
  have hB_base : max (max n cLen) (max (2 ^ bW) 4) ≤ Bmax :=
    max_le_max_left _ (max_le_max_left _ (le_trans (by omega) (le_max_right _ _)))
  have hQok : ∀ s τ', s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen →
      (qWord s τ').length ≤ Qlen ∧
      M.QReaderSpecAt encSearchQSt (enc x) qWord s τ' (bW + 1) Smax Pmax :=
    fun s τ' hv => qOk_of_valid (kFn := kFn) wSpec x s τ' Bmax hB_base hv
  have hw0_lt : w0 < Mhi := by
    obtain ⟨⟨y, hy, hyw⟩, _⟩ := minSubsetWeight_spec ⟨yStar, hyMin.1⟩ (W := Wblk)
    dsimp only [w0]; rw [← hyw]; exact subsetWeight_blockWeight_lt_Mhi (wSpec.wIn_lt x) τ₀ blk y
  have hS6 := fun ph e0 lo0 idx0 acc0 pow0 hph' he0 hlo0 hi0 ha0 hp0 =>
    fcComp_s6_valid (kFn := kFn) wSpec x blk hblk_lt hblk_c w0 hw0_lt ph e0 lo0 idx0 acc0 pow0
      τ hph' he0 hlo0 hi0 ha0 hp0
  obtain ⟨hst6, hnh6, hop6, hne6⟩ := fcComp_step6_exit (mFn := mFn) (bInFn := bInFn) (kFn := kFn)
    (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x) (τ := τ) (out := [])
    (s := s6 6 m w0 idxM accM powM) rfl (Nat.lt_irrefl _)
  have h6_13 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
      ⟨s6 6 m w0 idxM accM powM, τ, []⟩ ⟨s6 13 0 w0 idxM accM powM, τ, [true]⟩
      1 Smax Qlen (bW + 1) Pmax :=
    StepRun.single (by simpa [s6] using hst6) hnh6
      (hS6 6 m w0 idxM accM powM (Or.inl rfl) le_rfl hw0_lt.le hiM haM hpM).2
      (hS6 13 0 w0 idxM accM powM
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        (Nat.zero_le _) hw0_lt.le hiM haM hpM).2
      (fun op h => by rw [hop6 op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne6)
  have h13_loop : ∀ (k : ℕ) (hk : k ≤ m), ∃ lok ≤ Mhi,
      StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨s6 13 0 w0 idxM accM powM, τ, [true]⟩
        ⟨s6 13 k lok idxM accM powM,
          τ, true :: List.ofFn (fun i : Fin k => yStar ⟨i.val, i.isLt.trans_le hk⟩)⟩
        (2 * k) Smax Qlen (bW + 1) Pmax := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨w0, hw0_lt.le, StepRun.refl (hS6 13 0 w0 idxM accM powM
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        (Nat.zero_le _) hw0_lt.le hiM haM hpM).2⟩
    | succ k ihk =>
      obtain ⟨lok, hlok, hrunk⟩ := ihk (by omega)
      have hklt : k < mFn (enc x).length := by dsimp only [m, n] at hk; omega
      have hkle : k ≤ mFn (enc x).length := hklt.le
      have hScur := hS6 13 k lok idxM accM powM
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        hkle hlok hiM haM hpM
      have hmem13 : qWord (s6 13 k lok idxM accM powM) τ ∈ A ↔ yStar ⟨k, hklt⟩ = false := by
        dsimp only [qWord, A]; rw [searchQWord_of_valid (hv := hScur.1)]
        change encWeightedQuery enc mFn (fun l => srchBFn (mFn l) (bInFn l))
            (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb)
            (srchBFn_mono hm hb) (searchQueryOf wSpec x _ τ hScur.1) ∈ _ ↔ _
        rw [mem_weightedDecisionOracle_iff]
        rw [mem_weightedDecisionLang_searchQueryOf]
        have hW13 := searchQueryWeight_uncomp_eq (wIn := wSpec.wIn x) hbeq_blk hblk_c
          (s6 13 k lok idxM accM powM).toQParams rfl rfl (Or.inr (Or.inl rfl))
        have hthr13 : (s6 13 k lok idxM accM powM).toQParams.thr = w0 := by
          dsimp only [FixedCardSt.toQParams_eq]; simp [s6]
        rw [hW13, hthr13]
        have hmod13 : (s6 13 k lok idxM accM powM).toQParams.modKind = 1 ∧
            (s6 13 k lok idxM accM powM).toQParams.modIdx = k ∧
            (s6 13 k lok idxM accM powM).toQParams.w0 = w0 := by
          dsimp only [FixedCardSt.toQParams_eq]; simp [s6]
        rw [hmod13.1, hmod13.2.1, hmod13.2.2]
        simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hklt, ↓reduceDIte]
        have hiff := unique_min_mem_iff_not_weightedDecision hyMin hyUniq ⟨k, hklt⟩
        cases h : yStar ⟨k, hklt⟩
        · simpa [h, w0, F, Wblk] using hiff
        · simpa [h, w0, F, Wblk] using hiff
      set bOut := yStar ⟨k, hklt⟩
      have hlo_eq : (if qWord (s6 13 k lok idxM accM powM) τ ∈ A then (0 : ℕ) else 1) =
          if bOut = true then 1 else 0 := by
        rw [hmem13]; cases bOut <;> simp
      have hlo_le : (if bOut = true then (1 : ℕ) else 0) ≤ Mhi := by split_ifs <;> omega
      obtain ⟨hst13, hnh13, hop13⟩ := fcComp_step13_query (mFn := mFn) (bInFn := bInFn)
        (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
        (τ := τ) (out := true :: List.ofFn fun i : Fin k => yStar ⟨i.val, i.isLt.trans_le hkle⟩)
        (s := s6 13 k lok idxM accM powM) rfl hklt
      have hstep1 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s6 13 k lok idxM accM powM, τ,
            true :: List.ofFn (fun i : Fin k => yStar ⟨i.val, i.isLt.trans_le hkle⟩)⟩
          ⟨s6 14 k (if bOut = true then 1 else 0) idxM accM powM, τ,
            true :: List.ofFn (fun i : Fin k => yStar ⟨i.val, i.isLt.trans_le hkle⟩)⟩
          1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by simpa [s6, hlo_eq] using hst13) hnh13 hScur.2
          (hS6 14 k (if bOut = true then 1 else 0) idxM accM powM
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
            hkle hlo_le hiM haM hpM).2
          (fun op h => False.elim (hop13 op h)) (fun _ => hQok _ τ hScur.1)
      have hout_eq :
          (true :: List.ofFn (fun i : Fin k => yStar ⟨i.val, i.isLt.trans_le hkle⟩)) ++ [bOut] =
          true :: List.ofFn (fun i : Fin (k + 1) => yStar ⟨i.val, i.isLt.trans_le hk⟩) := by
        rw [List.cons_append]; congr 1
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        simp only [List.length_append, List.length_ofFn, List.length_singleton] at h1
        by_cases hik : i < k
        · rw [List.getElem_append_left (by simp [hik]), List.getElem_ofFn, List.getElem_ofFn]
        · have hieq : i = k := by omega
          subst hieq
          rw [List.getElem_append_right (by simp), List.getElem_ofFn]; simp [bOut]
      obtain ⟨hst14, hnh14, hop14, hne14⟩ := fcComp_step14 (mFn := mFn) (bInFn := bInFn)
        (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
        (τ := τ) (out := true :: List.ofFn fun i : Fin k => yStar ⟨i.val, i.isLt.trans_le hkle⟩)
        (s := s6 14 k (if bOut = true then 1 else 0) idxM accM powM) rfl
      have hbdec : decide ((if bOut = true then (1 : ℕ) else 0) = 1) = bOut := by
        cases bOut <;> rfl
      have hstep2 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s6 14 k (if bOut = true then 1 else 0) idxM accM powM, τ,
            true :: List.ofFn (fun i : Fin k => yStar ⟨i.val, i.isLt.trans_le hkle⟩)⟩
          ⟨s6 13 (k + 1) (if bOut = true then 1 else 0) idxM accM powM, τ,
            true :: List.ofFn (fun i : Fin (k + 1) => yStar ⟨i.val, i.isLt.trans_le hk⟩)⟩
          1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by simpa [s6, hbdec, hout_eq] using hst14) hnh14
          (hS6 14 k (if bOut = true then 1 else 0) idxM accM powM
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
            hkle hlo_le hiM haM hpM).2
          (hS6 13 (k + 1) (if bOut = true then 1 else 0) idxM accM powM
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
            hk hlo_le hiM haM hpM).2
          (fun op h => by rw [hop14 op h]; exact ⟨trivial, Nat.zero_le _⟩)
          (fun h => absurd h hne14)
      exact ⟨if bOut = true then 1 else 0, hlo_le,
        by simpa [Nat.mul_succ, Nat.add_assoc] using (hrunk.trans hstep1).trans hstep2⟩
  obtain ⟨lom, hlom, hrun13⟩ := h13_loop m le_rfl
  obtain ⟨hst13e, hnh13e, hop13e, hne13e⟩ := fcComp_step13_exit (mFn := mFn) (bInFn := bInFn)
    (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x) (τ := τ)
    (out := true :: List.ofFn yStar) (s := s6 13 m lom idxM accM powM) rfl (Nat.lt_irrefl _)
  have h13_15 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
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
