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

public import Papers.arxiv_2512_09374.SearchToDecisionCLPStep

/-!
# Decompression Trace for Fixed-Cardinality Catalytic Search

Proves `fixedCard_run_decompress`: given a state in `phase 15` with catalytic tape satisfying
`CompInv` on blocks `0 .. blk - 1`, `fixedCardMachine` cleanly decompresses all compressed
blocks in reverse order and halts in `phase 99` with the catalytic tape restored to `τ₀`.
-/

namespace Papers.arxiv_2512_09374

public section

private theorem fcDecomp_step15_zero {mFn bInFn kFn : ℕ → ℕ} {bitPos : ℕ × ℕ × ℕ → Option ℕ}
    {A : Set (List Bool)} {cLen : ℕ} {qWord : FixedCardSt → (Fin cLen → Bool) → List Bool}
    {inp : List Bool} {s : FixedCardSt} {τ : Fin cLen → Bool} {out : List Bool}
    (hph : s.phase = 15) (hblk : s.blk = 0) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 99 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph, hblk,
    execCatOpSem_eq]

private theorem fcDecomp_step15_succ {mFn bInFn kFn : ℕ → ℕ} {bitPos : ℕ × ℕ × ℕ → Option ℕ}
    {A : Set (List Bool)} {cLen : ℕ} {qWord : FixedCardSt → (Fin cLen → Bool) → List Bool}
    {inp : List Bool} {s : FixedCardSt} {τ : Fin cLen → Bool} {out : List Bool} {blk : ℕ}
    (hph : s.phase = 15) (hblk : s.blk = blk + 1) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 16, blk := blk, idx := 0, acc := 0, pow2 := 1 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph, hblk,
    execCatOpSem_eq]

private theorem fcDecomp_step16_loop {mFn bInFn kFn : ℕ → ℕ} {bitPos : ℕ × ℕ × ℕ → Option ℕ}
    {A : Set (List Bool)} {cLen : ℕ} {qWord : FixedCardSt → (Fin cLen → Bool) → List Bool}
    {inp : List Bool} {s : FixedCardSt} {τ : Fin cLen → Bool} {out : List Bool}
    (hph : s.phase = 16) (hk : s.idx < srchBIdx s.m)
    (haddr : s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx < cLen) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    let rb : ℕ := if τ ⟨s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx, haddr⟩
      then 1 else 0
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }, τ, out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op →
      op = CatOp.readCat (s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx)) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph, hk,
    execCatOpSem_eq, haddr]

private theorem fcDecomp_step16_exit {mFn bInFn kFn : ℕ → ℕ} {bitPos : ℕ × ℕ × ℕ → Option ℕ}
    {A : Set (List Bool)} {cLen : ℕ} {qWord : FixedCardSt → (Fin cLen → Bool) → List Bool}
    {inp : List Bool} {s : FixedCardSt} {τ : Fin cLen → Bool} {out : List Bool}
    (hph : s.phase = 16) (hk : ¬ s.idx < srchBIdx s.m) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 4, e := s.acc, lo := 0, hi := s.mhi - 1, qMode := 3, retPhase := 17 },
        τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph, hk,
    execCatOpSem_eq]

private theorem fcDecomp_step17 {mFn bInFn kFn : ℕ → ℕ} {bitPos : ℕ × ℕ × ℕ → Option ℕ}
    {A : Set (List Bool)} {cLen : ℕ} {qWord : FixedCardSt → (Fin cLen → Bool) → List Bool}
    {inp : List Bool} {s : FixedCardSt} {τ : Fin cLen → Bool} {out : List Bool}
    (hph : s.phase = 17) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 4, w0 := s.lo, lo := 0, hi := s.mhi - 1, qMode := 2, retPhase := 18 },
        τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph,
    execCatOpSem_eq]

private theorem fcDecomp_step18 {mFn bInFn kFn : ℕ → ℕ} {bitPos : ℕ × ℕ × ℕ → Option ℕ}
    {A : Set (List Bool)} {cLen : ℕ} {qWord : FixedCardSt → (Fin cLen → Bool) → List Bool}
    {inp : List Bool} {s : FixedCardSt} {τ : Fin cLen → Bool} {out : List Bool}
    (hph : s.phase = 18) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 19, acc := (s.w0 - s.lo) % s.bShiftPow - 1, idx := 0 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph,
    execCatOpSem_eq]

private theorem fcDecomp_step19_loop {mFn bInFn kFn : ℕ → ℕ} {bitPos : ℕ × ℕ × ℕ → Option ℕ}
    {A : Set (List Bool)} {cLen : ℕ} {qWord : FixedCardSt → (Fin cLen → Bool) → List Bool}
    {inp : List Bool} {s : FixedCardSt} {τ : Fin cLen → Bool} {out : List Bool}
    (hph : s.phase = 19) (he : s.e < s.m - 1) (hk : s.idx < srchBCat s.m)
    (hsrc : s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx < cLen) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    let rb : ℕ := if τ ⟨s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx, hsrc⟩ then 1 else 0
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 26, lo := rb }, τ, out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op →
      op = CatOp.readCat (s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx)) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph, he, hk,
    execCatOpSem_eq, hsrc]

private theorem fcDecomp_step19_exit {mFn bInFn kFn : ℕ → ℕ} {bitPos : ℕ × ℕ × ℕ → Option ℕ}
    {A : Set (List Bool)} {cLen : ℕ} {qWord : FixedCardSt → (Fin cLen → Bool) → List Bool}
    {inp : List Bool} {s : FixedCardSt} {τ : Fin cLen → Bool} {out : List Bool}
    (hph : s.phase = 19) (hcond : ¬ (s.e < s.m - 1 ∧ s.idx < srchBCat s.m)) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 27, idx := 0 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph, hcond,
    execCatOpSem_eq]

private theorem fcDecomp_step26 {mFn bInFn kFn : ℕ → ℕ} {bitPos : ℕ × ℕ × ℕ → Option ℕ}
    {A : Set (List Bool)} {cLen : ℕ} {qWord : FixedCardSt → (Fin cLen → Bool) → List Bool}
    {inp : List Bool} {s : FixedCardSt} {τ : Fin cLen → Bool} {out : List Bool}
    (hph : s.phase = 26)
    (hdst : s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx < cLen) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 19, idx := s.idx + 1 },
        Function.update τ ⟨s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx, hdst⟩
          (decide (s.lo = 1)),
        out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op →
      op = CatOp.writeCat (s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx)
        (decide (s.lo = 1))) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph,
    execCatOpSem_eq,
    hdst]

private theorem fcDecomp_step27_loop {mFn bInFn kFn : ℕ → ℕ} {bitPos : ℕ × ℕ × ℕ → Option ℕ}
    {A : Set (List Bool)} {cLen : ℕ} {qWord : FixedCardSt → (Fin cLen → Bool) → List Bool}
    {inp : List Bool} {s : FixedCardSt} {τ : Fin cLen → Bool} {out : List Bool}
    (hph : s.phase = 27) (hk : s.idx < srchBCat s.m)
    (hdst : s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx < cLen) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with idx := s.idx + 1, acc := s.acc / 2 },
        Function.update τ ⟨s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx, hdst⟩
          (decide (s.acc % 2 = 1)),
        out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op →
      op = CatOp.writeCat (s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx)
        (decide (s.acc % 2 = 1))) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph, hk,
    execCatOpSem_eq, hdst]

private theorem fcDecomp_step27_exit {mFn bInFn kFn : ℕ → ℕ} {bitPos : ℕ × ℕ × ℕ → Option ℕ}
    {A : Set (List Bool)} {cLen : ℕ} {qWord : FixedCardSt → (Fin cLen → Bool) → List Bool}
    {inp : List Bool} {s : FixedCardSt} {τ : Fin cLen → Bool} {out : List Bool}
    (hph : s.phase = 27) (hk : ¬ s.idx < srchBCat s.m) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 15 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, hph, hk,
    execCatOpSem_eq]

/-- Decompression trace (`phase 15 -> 99`): restores all compressed blocks `0 .. blk - 1`
back to `τ₀`. -/
theorem fixedCard_run_decompress {α : Type} {enc : α ↪ List Bool}
    {mFn bInFn kFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (x : α) {cLen : ℕ} (hcLen : mFn (enc x).length * srchBlockLen (mFn (enc x).length) ≤ cLen)
    (τ₀ : Fin cLen → Bool) (hm_pos : 0 < mFn (enc x).length)
    (hne : ({z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}).Nonempty) :
    let n := (enc x).length
    let m := mFn n
    let bIn := bInFn n
    let bW := srchBFn m bIn
    let Bmax := max (max n cLen) (max (2 ^ bW) (max (kFn n) 100))
    let Qlen := n + m * bW + bW
    let M := fixedCardMachine mFn bInFn kFn wSpec.bitPos
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let qWord := fun s τ' => searchQWord wSpec x s.toQParams τ'
    ∀ (blk : ℕ) (τ : Fin cLen → Bool) (eArr : ℕ → ℕ) (outF : List Bool)
      (sBase : FixedCardSt),
      sBase.phase = 15 → sBase.n = n → sBase.m = m → sBase.bIn = bIn →
      sBase.kVal = kFn n → sBase.mhi = 2 ^ srchEHi m bIn →
      sBase.bShiftPow = 2 ^ srchBShift m → sBase.bStep = 2 ^ (bIn + srchBIdx m) →
      sBase.blk = blk → sBase.e ≤ m → sBase.lo ≤ 2 ^ srchEHi m bIn →
      sBase.hi ≤ 2 ^ srchEHi m bIn → sBase.w0 ≤ 2 ^ srchEHi m bIn →
      sBase.idx ≤ bW → sBase.acc ≤ 2 ^ srchEHi m bIn → sBase.pow2 ≤ 2 ^ bW →
      sBase.retPhase ≤ 99 → sBase.qMode ≤ 5 →
      CompInv {z : Fin m → Bool | R (x, List.ofFn z)} (wSpec.wIn x) τ₀ blk τ eArr →
      ∃ t ≤ blk * (srchBIdx m + 2 * bW + 4 * srchBCat m + 16) + 1, ∃ sEnd : FixedCardSt,
        sEnd.phase = 99 ∧
        StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨sBase, τ, outF⟩ ⟨sEnd, τ₀, outF⟩ t
          (36 * (Nat.log2 Bmax + 1) + 18) Qlen (bW + 1) (max n cLen) := by
  classical
  intro n m bIn bW Bmax Qlen M A qWord
  set Smax := 36 * (Nat.log2 Bmax + 1) + 18
  set Pmax := max n cLen
  set F : Set (Fin m → Bool) := {z : Fin m → Bool | R (x, List.ofFn z)}
  set bIdx := srchBIdx m
  set bCat := srchBCat m
  set bShift := srchBShift m
  set eHi := srchEHi m bIn
  set Mhi := 2 ^ eHi
  set Bsh := 2 ^ bShift
  set Bst := 2 ^ (bIn + bIdx)
  have hB_base : max (max n cLen) (max (2 ^ bW) 4) ≤ Bmax :=
    max_le_max_left _ (max_le_max_left _ (le_trans (by omega) (le_max_right _ _)))
  have hMhi_lt : Mhi < 2 ^ bW := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  have hMhi_lt' : Mhi + 1 < 2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length) := by
    have h2 : 2 ≤ Mhi := by
      have h1 : 1 ≤ eHi := by dsimp only [eHi, srchEHi_eq, srchBShift_eq]; omega
      exact Nat.pow_le_pow_right (n := 2) (by omega) h1
    have hmul : 2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length) = 2 * Mhi := by
      change 2 ^ (eHi + 1) = 2 * 2 ^ eHi; rw [pow_succ']
    omega
  have hbIdx_le_bW : bIdx ≤ bW := by
    dsimp only [bW, bIdx, srchBFn_eq, srchEHi_eq, srchBShift_eq, srchBCat_eq]; omega
  have hbCat_le_bW : bCat ≤ bW := by
    dsimp only [bW, bCat, srchBFn_eq, srchEHi_eq, srchBShift_eq]; omega
  have hS_valid : ∀ (s : FixedCardSt) (τ' : Fin cLen → Bool),
      s.phase ≤ 99 → s.n = n → s.m = m → s.bIn = bIn → s.kVal = kFn n →
      s.mhi ≤ Mhi → s.bShiftPow ≤ Bsh → s.bStep ≤ Bst → s.blk ≤ m → s.e ≤ m →
      s.lo ≤ Mhi → s.hi ≤ Mhi → s.w0 ≤ Mhi → s.idx ≤ bW → s.acc ≤ Mhi →
      s.pow2 ≤ 2 ^ bW → s.retPhase ≤ 99 → s.qMode ≤ 5 →
      s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen →
      (encFixedCardSt s).length ≤ Smax ∧ (encSearchQSt (M.qInit (s, 0))).length ≤ Smax :=
    fixedCard_hS_valid (kFn := kFn) wSpec x
  have hv_def := fun (s : FixedCardSt) =>
    fixedCard_hv_def (enc := enc) (mFn := mFn) (bInFn := bInFn) (cLen := cLen) x s
  let mkS (ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm' : ℕ) : FixedCardSt :=
    ⟨ph, n, m, bIn, kFn n, Mhi, Bsh, Bst, blk', e', lo', hi', w0', idx', acc', pow2', ret', qm'⟩
  have hv_mk : ∀ ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm',
      ph ≠ 2 → ph ≠ 4 → ph ≠ 6 → ph ≠ 9 → ph ≠ 13 → ph ≠ 22 →
      (mkS ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm').toQParams.Valid
        (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen :=
    fun ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm' p2 p4 p6 p9 p13 p22 =>
      hv_def _ rfl rfl rfl p2 p4 p6 p9 p13 p22
  have hS_mk : ∀ ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm' (τ' : Fin cLen → Bool),
      ph ≤ 99 → blk' ≤ m → e' ≤ m → lo' ≤ Mhi → hi' ≤ Mhi → w0' ≤ Mhi →
      idx' ≤ bW → acc' ≤ Mhi → pow2' ≤ 2 ^ bW → ret' ≤ 99 → qm' ≤ 5 →
      (mkS ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm').toQParams.Valid
        (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen →
      (encFixedCardSt (mkS ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm')).length ≤ Smax ∧
      (encSearchQSt (M.qInit (mkS ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm', 0))).length ≤
        Smax :=
    fun ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm' τ' hph hblk' he' hlo' hhi' hw0' hidx' hacc'
      hpow' hret' hqm' hv =>
      hS_valid _ τ' hph rfl rfl rfl rfl le_rfl le_rfl le_rfl hblk' he' hlo' hhi' hw0' hidx' hacc'
        hpow' hret' hqm' hv
  have hblk_le_cLen : ∀ blk < m, (blk + 1) * srchBlockLen m ≤ cLen := fun blk hblk =>
    (Nat.mul_le_mul_right _ hblk).trans hcLen
  have hCompInv_zero_eq : ∀ {τ eArr}, CompInv F (wSpec.wIn x) τ₀ 0 τ eArr → τ = τ₀ :=
    fun hinv => compInv_zero_eq hm_pos hinv
  let CompInv (blk : ℕ) (τ : Fin cLen → Bool) (eArr : ℕ → ℕ) : Prop :=
    Papers.arxiv_2512_09374.CompInv F (wSpec.wIn x) τ₀ blk τ eArr
  intro blk
  induction blk with
  | zero =>
    intro τ eArr outF sBase hph hn1 hm1 hb1 hk1 hmhi1 hbsh1 hbst1 hblk1 he1 hlo1 hhi1
      hw01 hidx1 hacc1 hpow1 hret1 hqm1 hinv
    have hτeq : τ = τ₀ := hCompInv_zero_eq hinv
    subst τ
    rcases sBase with ⟨ph0, n0, m0, bIn0, k0, mhi0, bsh0, bst0, blk0, e0, lo0, hi0, w00, idx0,
      acc0, pow0, ret0, qm0⟩
    dsimp only at hph hn1 hm1 hb1 hk1 hmhi1 hbsh1 hbst1 hblk1
    dsimp only at he1 hlo1 hhi1 hw01 hidx1 hacc1 hpow1 hret1 hqm1
    subst hph hn1 hm1 hb1 hk1 hmhi1 hbsh1 hbst1 hblk1
    let sEnd := mkS 99 0 e0 lo0 hi0 w00 idx0 acc0 pow0 ret0 qm0
    have hSbase := hS_mk 15 0 e0 lo0 hi0 w00 idx0 acc0 pow0 ret0 qm0 τ₀ (by decide) (Nat.zero_le _)
      he1 hlo1 hhi1 hw01 hidx1 hacc1 hpow1 hret1 hqm1
      (hv_mk 15 0 e0 lo0 hi0 w00 idx0 acc0 pow0 ret0 qm0 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    have hSend := hS_mk 99 0 e0 lo0 hi0 w00 idx0 acc0 pow0 ret0 qm0 τ₀ (by decide) (Nat.zero_le _)
      he1 hlo1 hhi1 hw01 hidx1 hacc1 hpow1 hret1 hqm1
      (hv_mk 99 0 e0 lo0 hi0 w00 idx0 acc0 pow0 ret0 qm0 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    obtain ⟨hst, hnh, hop, hne⟩ := fcDecomp_step15_zero (mFn := mFn) (bInFn := bInFn) (kFn := kFn)
      (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x) (τ := τ₀) (out := outF)
      (s := mkS 15 0 e0 lo0 hi0 w00 idx0 acc0 pow0 ret0 qm0) rfl rfl
    exact ⟨1, by omega, sEnd, rfl, StepRun.single hst hnh hSbase hSend
      (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne)⟩
  | succ blk ih =>
    intro τ eArr outF sBase hph hn1 hm1 hb1 hk1 hmhi1 hbsh1 hbst1 hblk1 he1 hlo1 hhi1
      hw01 hidx1 hacc1 hpow1 hret1 hqm1 hinv
    rcases sBase with ⟨ph0, n0, m0, bIn0, k0, mhi0, bsh0, bst0, blk0, e0, lo0, hi0, w00, idx0,
      acc0, pow0, ret0, qm0⟩
    dsimp only at hph hn1 hm1 hb1 hk1 hmhi1 hbsh1 hbst1 hblk1
    dsimp only at he1 hlo1 hhi1 hw01 hidx1 hacc1 hpow1 hret1 hqm1
    subst hph hn1 hm1 hb1 hk1 hmhi1 hbsh1 hbst1 hblk1
    obtain ⟨hblk_le, hcomp_all, hbeq_all, htail_all⟩ := hinv
    have hblk_lt : blk < m := by omega
    have hblk_c : (blk + 1) * srchBlockLen m ≤ cLen := hblk_le_cLen blk hblk_lt
    obtain ⟨he₀_lt, hth_e₀, hcomp_blk⟩ := hcomp_all blk (Nat.lt_succ_self blk)
    set e₀ := eArr blk
    have hSbase := hS_mk 15 (blk + 1) e0 lo0 hi0 w00 idx0 acc0 pow0 ret0 qm0 τ (by decide)
      hblk_le he1 hlo1 hhi1 hw01 hidx1 hacc1 hpow1 hret1 hqm1
      (hv_mk 15 (blk + 1) e0 lo0 hi0 w00 idx0 acc0 pow0 ret0 qm0 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))
    -- Step 1: `phase 15` -> `phase 16`, `blk := blk`, `idx := 0, acc := 0, pow2 := 1`.
    let s16 (k : ℕ) : FixedCardSt :=
      mkS 16 blk e0 lo0 hi0 w00 k (readCatNat τ (blk * srchBlockLen m + (m - 1) * bCat) k)
        (2 ^ k) ret0 qm0
    have hS16 : ∀ k ≤ bIdx, (encFixedCardSt (s16 k)).length ≤ Smax ∧
        (encSearchQSt (M.qInit (s16 k, 0))).length ≤ Smax := fun k hk =>
      hS_mk 16 blk e0 lo0 hi0 w00 k _ (2 ^ k) ret0 qm0 τ (by decide) hblk_lt.le he1 hlo1 hhi1 hw01
        (hk.trans hbIdx_le_bW)
        ((readCatNat_lt _ _ _).le.trans (Nat.pow_le_pow_right (by omega) (by
          dsimp only [eHi, bIdx, srchEHi_eq]; omega)))
        (Nat.pow_le_pow_right (by omega) (hk.trans hbIdx_le_bW)) hret1 hqm1
        (hv_mk 16 blk e0 lo0 hi0 w00 k _ (2 ^ k) ret0 qm0 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide))
    have h15_16 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨mkS 15 (blk + 1) e0 lo0 hi0 w00 idx0 acc0 pow0 ret0 qm0, τ, outF⟩
        ⟨s16 0, τ, outF⟩ 1 Smax Qlen (bW + 1) Pmax := by
      obtain ⟨hst, hnh, hop, hne⟩ := fcDecomp_step15_succ (mFn := mFn) (bInFn := bInFn)
        (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x) (τ := τ)
        (out := outF) (blk := blk)
        (s := mkS 15 (blk + 1) e0 lo0 hi0 w00 idx0 acc0 pow0 ret0 qm0) rfl rfl
      exact StepRun.single (by simpa [s16, mkS, readCatNat_zero] using hst) hnh hSbase
        (hS16 0 (Nat.zero_le _))
        (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne)
    -- Step 2: `phase 16` loop (`bIdx` steps) reads `e₀`.
    have hlast_end := slot_end_le (show m - 1 < m by omega) hblk_c
    have h16_loop : ∀ k ≤ bIdx,
        StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s16 0, τ, outF⟩ ⟨s16 k, τ, outF⟩ k Smax Qlen (bW + 1) Pmax := by
      intro k hk
      induction k with
      | zero => exact StepRun.refl (hS16 0 (Nat.zero_le _))
      | succ k ihk =>
        have hklt : k < bIdx := by omega
        have haddr : blk * srchBlockLen m + (m - 1) * bCat + k < cLen := by
          have : bIdx ≤ bCat := by unfold bCat; dsimp only [srchBCat_eq]; omega
          dsimp only [bCat]; omega
        obtain ⟨hst, hnh, hop, hne⟩ := fcDecomp_step16_loop (mFn := mFn) (bInFn := bInFn)
          (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
          (τ := τ) (out := outF) (s := s16 k) rfl hklt haddr
        have h1 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
            ⟨s16 k, τ, outF⟩ ⟨s16 (k + 1), τ, outF⟩ 1 Smax Qlen (bW + 1) Pmax :=
          StepRun.single (by
            rw [hst]; congr 1
            dsimp only [s16, mkS]; congr 1
            · rw [readCatNat_succ]; simp only [haddr, ↓reduceDIte]
              cases τ ⟨blk * srchBlockLen m + (m - 1) * bCat + k, haddr⟩ <;> simp
            · rw [pow_succ'])
            hnh (hS16 k (by omega)) (hS16 (k + 1) hk)
            (fun op h => by
              rw [hop op h]; exact ⟨haddr, (le_of_lt haddr).trans (le_max_right _ _)⟩)
            (fun h => absurd h hne)
        exact (ihk (by omega)).trans h1
    -- Step 3: `phase 16` exit -> `phase 4` (`qMode := 3`, `retPhase := 17`) to find `w'`.
    have he₀_read : readCatNat τ (blk * srchBlockLen m + (m - 1) * bCat) bIdx = e₀ :=
      hcomp_blk.2.1
    let s4A : FixedCardSt := mkS 4 blk e₀ 0 (Mhi - 1) w00 bIdx e₀ (2 ^ bIdx) 17 3
    have hS4A_valid : ∀ {lo' hi'}, 0 ≤ lo' → lo' ≤ hi' → hi' ≤ Mhi - 1 →
        let s' := { s4A with lo := lo', hi := hi' }
        s'.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen ∧
        (encFixedCardSt s').length ≤ Smax ∧
        (encFixedCardSt { s' with phase := 17 }).length ≤ Smax ∧
        ({ s' with phase := 17 }.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn)
          x cLen) := by
      intro lo' hi' _ _ hhi' s'
      have hs'_eq : s' = mkS 4 blk e₀ lo' hi' w00 bIdx e₀ (2 ^ bIdx) 17 3 := rfl
      have hs17_eq : { s' with phase := 17 } =
          mkS 17 blk e₀ lo' hi' w00 bIdx e₀ (2 ^ bIdx) 17 3 := rfl
      have hv' : (mkS 4 blk e₀ lo' hi' w00 bIdx e₀ (2 ^ bIdx) 17 3).toQParams.Valid
          (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen := by
        dsimp only [FixedCardSt.toQParams_eq]; rw [SearchQParams.valid_iff]
        simp only [mkS, show (4 : ℕ) ≠ 2 by decide, ↓reduceIte]
        exact ⟨rfl, rfl, rfl, by omega, by omega, fun h => by omega,
          fun _ _ => ⟨hblk_c, fun _ => he₀_lt⟩⟩
      have hv17 := hv_mk 17 blk e₀ lo' hi' w00 bIdx e₀ (2 ^ bIdx) 17 3 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
      have he0_Mhi : e₀ ≤ Mhi := by
        have h1 : m < 2 ^ bIdx := lt_two_pow_srchBIdx m
        have h2 : 2 ^ bIdx ≤ Mhi := Nat.pow_le_pow_right (by omega) (by
          dsimp only [eHi, bIdx, srchEHi_eq]; omega)
        omega
      refine ⟨hs'_eq.symm ▸ hv',
        (hS_mk 4 blk e₀ lo' hi' w00 bIdx e₀ (2 ^ bIdx) 17 3 τ (by decide) hblk_lt.le he₀_lt.le
          (by omega) (by omega) hw01 hbIdx_le_bW he0_Mhi
          (Nat.pow_le_pow_right (by omega) hbIdx_le_bW) (by decide) (by decide) hv').1,
        (hS_mk 17 blk e₀ lo' hi' w00 bIdx e₀ (2 ^ bIdx) 17 3 τ (by decide) hblk_lt.le he₀_lt.le
          (by omega) (by omega) hw01 hbIdx_le_bW he0_Mhi
          (Nat.pow_le_pow_right (by omega) hbIdx_le_bW) (by decide) (by decide) hv17).1,
        hs17_eq.symm ▸ hv17⟩
    have h16_exit : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨s16 bIdx, τ, outF⟩ ⟨s4A, τ, outF⟩ 1 Smax Qlen (bW + 1) Pmax := by
      obtain ⟨hst, hnh, hop, hne⟩ := fcDecomp_step16_exit (mFn := mFn) (bInFn := bInFn)
        (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
        (τ := τ) (out := outF) (s := s16 bIdx) rfl (Nat.lt_irrefl _)
      exact StepRun.single (by simpa [s16, s4A, mkS, he₀_read] using hst) hnh
        (hS16 bIdx le_rfl)
        ⟨(hS4A_valid le_rfl (Nat.zero_le _) le_rfl).2.1,
          length_encSearchQSt_qInit_zero_le wSpec x τ _ Bmax hB_base
            (Or.inl (hS4A_valid le_rfl (Nat.zero_le _) le_rfl).1)⟩
        (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne)
    -- Recovery math for block `blk`:
    set Wblk := blockWeight (wSpec.wIn x) τ₀ blk
    have hwMin_lt : minSubsetWeight F Wblk < Mhi := by
      obtain ⟨⟨y, hy, hyw⟩, _⟩ := minSubsetWeight_spec hne (W := Wblk)
      rw [← hyw]; exact subsetWeight_blockWeight_lt_Mhi (wSpec.wIn_lt x) τ₀ blk y
    obtain ⟨hw'_eq, hw''_eq, hrec_eq⟩ := recomp_weight_recovery hth_e₀ hwMin_lt
    set W' := Function.update Wblk ⟨e₀, he₀_lt⟩ Mhi
    set W'' := Function.update Wblk ⟨e₀, he₀_lt⟩ 0
    set w' := minSubsetWeight F Wblk
    set w'' := w' - Wblk ⟨e₀, he₀_lt⟩
    let s17 : FixedCardSt := mkS 17 blk e₀ w' w' w00 bIdx e₀ (2 ^ bIdx) 17 3
    have hbinA : ∃ t ≤ bW + 2,
        StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s4A, τ, outF⟩ ⟨s17, τ, outF⟩ t Smax Qlen (bW + 1) Pmax := by
      have hrun := run_binSearch (kFn := kFn) wSpec x hm hb R τ outF Bmax hB_base s4A rfl
        rfl rfl (Nat.zero_le _)
          (by dsimp [s4A, mkS]; exact (Nat.sub_le _ _).trans_lt hMhi_lt)
          hS4A_valid W'
        (fun {lo' hi'} _ _ _ =>
          searchQueryWeight_compressed_eq (wIn := wSpec.wIn x) hcomp_blk hblk_c
            ({ s4A with lo := lo', hi := hi' }).toQParams rfl rfl rfl (Or.inr rfl))
        w' (Nat.zero_le _) (by dsimp [s4A, mkS]; omega)
        (fun t _ _ => by
          obtain ⟨⟨y0, hy0, hy0w⟩, hle⟩ := minSubsetWeight_spec hne (W := W')
          rw [hw'_eq] at hy0w hle
          exact ⟨fun ⟨y, hy, hyw⟩ => (hle y hy).trans hyw,
            fun ht => ⟨y0, hy0, hy0w.le.trans ht⟩⟩)
      simpa [s4A, s17, mkS, bW, Smax, Qlen, Pmax] using hrun
    obtain ⟨tA, htA, hrunA⟩ := hbinA
    -- Step 4: `phase 17` -> `phase 4` (`qMode := 2`, `retPhase := 18`) to find `w''`.
    let s4B : FixedCardSt := mkS 4 blk e₀ 0 (Mhi - 1) w' bIdx e₀ (2 ^ bIdx) 18 2
    have hS4B_valid : ∀ {lo' hi'}, 0 ≤ lo' → lo' ≤ hi' → hi' ≤ Mhi - 1 →
        let s' := { s4B with lo := lo', hi := hi' }
        s'.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen ∧
        (encFixedCardSt s').length ≤ Smax ∧
        (encFixedCardSt { s' with phase := 18 }).length ≤ Smax ∧
        ({ s' with phase := 18 }.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn)
          x cLen) := by
      intro lo' hi' _ _ hhi' s'
      have hs'_eq : s' = mkS 4 blk e₀ lo' hi' w' bIdx e₀ (2 ^ bIdx) 18 2 := rfl
      have hs18_eq : { s' with phase := 18 } =
          mkS 18 blk e₀ lo' hi' w' bIdx e₀ (2 ^ bIdx) 18 2 := rfl
      have hv' : (mkS 4 blk e₀ lo' hi' w' bIdx e₀ (2 ^ bIdx) 18 2).toQParams.Valid
          (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen := by
        dsimp only [FixedCardSt.toQParams_eq]; rw [SearchQParams.valid_iff]
        simp only [mkS, show (4 : ℕ) ≠ 2 by decide, ↓reduceIte]
        exact ⟨rfl, rfl, rfl, by omega, by omega, fun h => by omega,
          fun _ _ => ⟨hblk_c, fun _ => he₀_lt⟩⟩
      have hv18 := hv_mk 18 blk e₀ lo' hi' w' bIdx e₀ (2 ^ bIdx) 18 2 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
      have he0_Mhi : e₀ ≤ Mhi := by
        have h1 : m < 2 ^ bIdx := lt_two_pow_srchBIdx m
        have h2 : 2 ^ bIdx ≤ Mhi := Nat.pow_le_pow_right (by omega) (by
          dsimp only [eHi, bIdx, srchEHi_eq]; omega)
        omega
      refine ⟨hs'_eq.symm ▸ hv',
        (hS_mk 4 blk e₀ lo' hi' w' bIdx e₀ (2 ^ bIdx) 18 2 τ (by decide) hblk_lt.le he₀_lt.le
          (by omega) (by omega) (by omega) hbIdx_le_bW he0_Mhi
          (Nat.pow_le_pow_right (by omega) hbIdx_le_bW) (by decide) (by decide) hv').1,
        (hS_mk 18 blk e₀ lo' hi' w' bIdx e₀ (2 ^ bIdx) 18 2 τ (by decide) hblk_lt.le he₀_lt.le
          (by omega) (by omega) (by omega) hbIdx_le_bW he0_Mhi
          (Nat.pow_le_pow_right (by omega) hbIdx_le_bW) (by decide) (by decide) hv18).1,
        hs18_eq.symm ▸ hv18⟩
    have h17_4B : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨s17, τ, outF⟩ ⟨s4B, τ, outF⟩ 1 Smax Qlen (bW + 1) Pmax := by
      obtain ⟨hst, hnh, hop, hne⟩ := fcDecomp_step17 (mFn := mFn) (bInFn := bInFn) (kFn := kFn)
        (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x) (τ := τ) (out := outF)
        (s := s17) rfl
      exact StepRun.single hst hnh
        ⟨(hS4A_valid (Nat.zero_le w') le_rfl (by omega)).2.2.1,
          length_encSearchQSt_qInit_zero_le wSpec x τ _ Bmax hB_base
            (Or.inl (hS4A_valid (Nat.zero_le w') le_rfl (by omega)).2.2.2)⟩
        ⟨(hS4B_valid le_rfl (Nat.zero_le _) le_rfl).2.1,
          length_encSearchQSt_qInit_zero_le wSpec x τ _ Bmax hB_base
            (Or.inl (hS4B_valid le_rfl (Nat.zero_le _) le_rfl).1)⟩
        (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne)
    let s18 : FixedCardSt := mkS 18 blk e₀ w'' w'' w' bIdx e₀ (2 ^ bIdx) 18 2
    have hbinB : ∃ t ≤ bW + 2,
        StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s4B, τ, outF⟩ ⟨s18, τ, outF⟩ t Smax Qlen (bW + 1) Pmax := by
      have hrun := run_binSearch (kFn := kFn) wSpec x hm hb R τ outF Bmax hB_base s4B rfl
        rfl rfl (Nat.zero_le _)
          (by dsimp [s4B, mkS]; exact (Nat.sub_le _ _).trans_lt hMhi_lt)
          hS4B_valid W''
        (fun {lo' hi'} _ _ _ =>
          searchQueryWeight_compressed_eq (wIn := wSpec.wIn x) hcomp_blk hblk_c
            ({ s4B with lo := lo', hi := hi' }).toQParams rfl rfl rfl (Or.inl rfl))
        w'' (Nat.zero_le _) (by dsimp [s4B, mkS]; omega)
        (fun t _ _ => by
          obtain ⟨⟨y0, hy0, hy0w⟩, hle⟩ := minSubsetWeight_spec hne (W := W'')
          rw [hw''_eq] at hy0w hle
          exact ⟨fun ⟨y, hy, hyw⟩ => (hle y hy).trans hyw,
            fun ht => ⟨y0, hy0, hy0w.le.trans ht⟩⟩)
      simpa [s4B, s18, mkS, bW, Smax, Qlen, Pmax] using hrun
    obtain ⟨tB, htB, hrunB⟩ := hbinB
    -- Step 5: `phase 18` computes `v₀ = catBlockVec τ₀ blk ⟨e₀, he₀_lt⟩`.
    set v₀ := catBlockVec τ₀ blk ⟨e₀, he₀_lt⟩
    have hv₀_lt : v₀ < 2 ^ bCat := readCatNat_lt _ _ _
    have hv₀_le_Mhi : v₀ ≤ Mhi :=
      hv₀_lt.le.trans (Nat.pow_le_pow_right (by omega) (by
        dsimp only [eHi, bCat, srchEHi_eq, srchBShift_eq]; omega))
    have hv₀_rec : (w' - w'') % Bsh - 1 = v₀ := by
      have hsub : w' - w'' = Wblk ⟨e₀, he₀_lt⟩ := by
        rw [← hw'_eq, ← hw''_eq]; exact hrec_eq.symm
      rw [hsub]
      have hlow : v₀ + 1 < Bsh := lt_of_le_of_lt hv₀_lt (two_pow_bCat_lt_bShift m)
      change (wSpec.wIn x ⟨e₀, he₀_lt⟩ * Bsh + (v₀ + 1)) % Bsh - 1 = v₀
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlow]; omega
    let s19 (ph lo' idx' acc' : ℕ) : FixedCardSt :=
      mkS ph blk e₀ lo' w'' w' idx' acc' (2 ^ bIdx) 18 2
    have hS19_any : ∀ (ph lo' idx' acc' : ℕ) (τ' : Fin cLen → Bool),
        (ph = 19 ∨ ph = 26 ∨ ph = 27 ∨ ph = 15) → lo' ≤ Mhi → idx' ≤ bCat → acc' ≤ Mhi →
        (encFixedCardSt (s19 ph lo' idx' acc')).length ≤ Smax ∧
        (encSearchQSt (M.qInit (s19 ph lo' idx' acc', 0))).length ≤ Smax := by
      intro ph lo' idx' acc' τ' hph' hlo' hidx' hacc'
      have hne' : ph ≠ 2 ∧ ph ≠ 4 ∧ ph ≠ 6 ∧ ph ≠ 9 ∧ ph ≠ 13 ∧ ph ≠ 22 := by
        rcases hph' with rfl | rfl | rfl | rfl <;> omega
      exact hS_mk ph blk e₀ lo' w'' w' idx' acc' (2 ^ bIdx) 18 2 τ'
        (by rcases hph' with rfl | rfl | rfl | rfl <;> decide) hblk_lt.le he₀_lt.le hlo'
        (by omega) (by omega) (hidx'.trans hbCat_le_bW) hacc'
        (Nat.pow_le_pow_right (by omega) hbIdx_le_bW) (by decide) (by decide)
        (hv_mk ph blk e₀ lo' w'' w' idx' acc' (2 ^ bIdx) 18 2 hne'.1 hne'.2.1 hne'.2.2.1
          hne'.2.2.2.1 hne'.2.2.2.2.1 hne'.2.2.2.2.2)
    have h18_19 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨s18, τ, outF⟩ ⟨s19 19 w'' 0 v₀, τ, outF⟩ 1 Smax Qlen (bW + 1) Pmax := by
      obtain ⟨hst, hnh, hop, hne⟩ := fcDecomp_step18 (mFn := mFn) (bInFn := bInFn) (kFn := kFn)
        (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x) (τ := τ) (out := outF)
        (s := s18) rfl
      exact StepRun.single (by simpa [s18, s19, mkS, hv₀_rec] using hst) hnh
        ⟨(hS4B_valid (Nat.zero_le w'') le_rfl (by omega)).2.2.1,
          length_encSearchQSt_qInit_zero_le wSpec x τ _ Bmax hB_base
            (Or.inl (hS4B_valid (Nat.zero_le w'') le_rfl (by omega)).2.2.2)⟩
        (hS19_any 19 w'' 0 v₀ τ (Or.inl rfl) (by omega) (Nat.zero_le _) hv₀_le_Mhi)
        (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne)
    -- Step 6: `phase 19/26` restores slot `m - 1` when `e₀ < m - 1`, then enters `phase 27`.
    have h19_to_27 : ∃ (t19 : ℕ) (τ1 : Fin cLen → Bool) (lo19 : ℕ),
        t19 ≤ 2 * bCat + 1 ∧ lo19 ≤ Mhi ∧
        StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s19 19 w'' 0 v₀, τ, outF⟩ ⟨s19 27 lo19 0 v₀, τ1, outF⟩
          t19 Smax Qlen (bW + 1) Pmax ∧
        (∀ p : Fin cLen,
          (p.val < blk * srchBlockLen m + (m - 1) * bCat ∨
            blk * srchBlockLen m + (m - 1) * bCat + bCat ≤ p.val) → τ1 p = τ p) ∧
        (e₀ < m - 1 → ∀ j < bCat,
          ∀ h2 : blk * srchBlockLen m + (m - 1) * bCat + j < cLen,
            τ1 ⟨blk * srchBlockLen m + (m - 1) * bCat + j, h2⟩ =
              τ₀ ⟨blk * srchBlockLen m + (m - 1) * bCat + j, h2⟩) := by
      by_cases he₀_last : e₀ < m - 1
      · have hcopy : ∀ k ≤ bCat, ∃ (τk : Fin cLen → Bool) (lok : ℕ), lok ≤ Mhi ∧
            StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
              ⟨s19 19 w'' 0 v₀, τ, outF⟩ ⟨s19 19 lok k v₀, τk, outF⟩
              (2 * k) Smax Qlen (bW + 1) Pmax ∧
            (∀ p : Fin cLen,
              (p.val < blk * srchBlockLen m + (m - 1) * bCat ∨
                blk * srchBlockLen m + (m - 1) * bCat + k ≤ p.val) → τk p = τ p) ∧
            (∀ j < k, ∀ h2 : blk * srchBlockLen m + (m - 1) * bCat + j < cLen,
              τk ⟨blk * srchBlockLen m + (m - 1) * bCat + j, h2⟩ =
                τ₀ ⟨blk * srchBlockLen m + (m - 1) * bCat + j, h2⟩) := by
          intro k hk
          induction k with
          | zero =>
            exact ⟨τ, w'', by omega,
              StepRun.refl (hS19_any 19 w'' 0 v₀ τ (Or.inl rfl) (by omega) (Nat.zero_le _)
                hv₀_le_Mhi),
              fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
          | succ k ihk =>
            obtain ⟨τk, lok, hlok, hrunk, houtk, hink⟩ := ihk (by omega)
            have hklt : k < bCat := by omega
            have hsrc : blk * srchBlockLen m + e₀ * bCat + k < cLen :=
              lt_of_lt_of_le (by dsimp only [bCat]; omega) (slot_end_le he₀_lt hblk_c)
            have hdst : blk * srchBlockLen m + (m - 1) * bCat + k < cLen :=
              lt_of_lt_of_le (by dsimp only [bCat]; omega) hlast_end
            have hsrc_lt_dst : blk * srchBlockLen m + e₀ * bCat + k <
                blk * srchBlockLen m + (m - 1) * bCat := by
              have h1 : (e₀ + 1) * bCat ≤ (m - 1) * bCat :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1; omega
            set bit := τk ⟨blk * srchBlockLen m + e₀ * bCat + k, hsrc⟩
            have hbit_eq : bit = τ₀ ⟨blk * srchBlockLen m + (m - 1) * bCat + k, hdst⟩ := by
              dsimp [bit]
              rw [houtk _ (Or.inl hsrc_lt_dst)]
              exact hcomp_blk.2.2.2 he₀_last k hklt hsrc hdst
            have hstep1 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
                ⟨s19 19 lok k v₀, τk, outF⟩
                ⟨s19 26 (if bit then 1 else 0) k v₀, τk, outF⟩
                1 Smax Qlen (bW + 1) Pmax := by
              obtain ⟨hst, hnh, hop, hne⟩ := fcDecomp_step19_loop (mFn := mFn) (bInFn := bInFn)
                (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
                (τ := τk) (out := outF) (s := s19 19 lok k v₀) rfl he₀_last hklt hsrc
              exact StepRun.single hst hnh
                (hS19_any 19 lok k v₀ τk (Or.inl rfl) hlok (by omega) hv₀_le_Mhi)
                (hS19_any 26 (if bit then 1 else 0) k v₀ τk (Or.inr (Or.inl rfl))
                  (by split_ifs <;> omega) (by omega) hv₀_le_Mhi)
                (fun op h => by
                  rw [hop op h]; exact ⟨hsrc, (le_of_lt hsrc).trans (le_max_right _ _)⟩)
                (fun h => absurd h hne)
            set τk1 := Function.update τk ⟨blk * srchBlockLen m + (m - 1) * bCat + k, hdst⟩ bit
            have hstep2 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
                ⟨s19 26 (if bit then 1 else 0) k v₀, τk, outF⟩
                ⟨s19 19 (if bit then 1 else 0) (k + 1) v₀, τk1, outF⟩
                1 Smax Qlen (bW + 1) Pmax := by
              obtain ⟨hst, hnh, hop, hne⟩ := fcDecomp_step26 (mFn := mFn) (bInFn := bInFn)
                (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
                (τ := τk) (out := outF) (s := s19 26 (if bit then 1 else 0) k v₀) rfl hdst
              have hbdec : decide ((if bit then (1 : ℕ) else 0) = 1) = bit := by cases bit <;> rfl
              exact StepRun.single (by simpa [s19, mkS, hbdec, τk1] using hst) hnh
                (hS19_any 26 (if bit then 1 else 0) k v₀ τk (Or.inr (Or.inl rfl))
                  (by split_ifs <;> omega) (by omega) hv₀_le_Mhi)
                (hS19_any 19 (if bit then 1 else 0) (k + 1) v₀ τk1 (Or.inl rfl)
                  (by split_ifs <;> omega) hk hv₀_le_Mhi)
                (fun op h => by
                  rw [hop op h]; exact ⟨hdst, (le_of_lt hdst).trans (le_max_right _ _)⟩)
                (fun h => absurd h hne)
            refine ⟨τk1, if bit then 1 else 0, by split_ifs <;> omega,
              by simpa [Nat.mul_succ, Nat.add_assoc] using (hrunk.trans hstep1).trans hstep2,
              fun p hp => ?_, fun j hj h2 => ?_⟩
            · have hne : p ≠ ⟨blk * srchBlockLen m + (m - 1) * bCat + k, hdst⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              dsimp only [τk1]; rw [Function.update_of_ne hne]; exact houtk p (by omega)
            · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt' | rfl
              · have hne : (⟨blk * srchBlockLen m + (m - 1) * bCat + j, h2⟩ : Fin cLen) ≠
                    ⟨blk * srchBlockLen m + (m - 1) * bCat + k, hdst⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                dsimp only [τk1]; rw [Function.update_of_ne hne]; exact hink j hlt' h2
              · simp [τk1, hbit_eq]
        obtain ⟨τ1, lo19, hlo19, hrun19, hout19, hin19⟩ := hcopy bCat le_rfl
        have hexit : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
            ⟨s19 19 lo19 bCat v₀, τ1, outF⟩ ⟨s19 27 lo19 0 v₀, τ1, outF⟩
            1 Smax Qlen (bW + 1) Pmax := by
          obtain ⟨hst, hnh, hop, hne⟩ := fcDecomp_step19_exit (mFn := mFn) (bInFn := bInFn)
            (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
            (τ := τ1) (out := outF) (s := s19 19 lo19 bCat v₀) rfl
            (fun h => Nat.lt_irrefl bCat h.2)
          exact StepRun.single hst hnh
            (hS19_any 19 lo19 bCat v₀ τ1 (Or.inl rfl) hlo19 le_rfl hv₀_le_Mhi)
            (hS19_any 27 lo19 0 v₀ τ1 (Or.inr (Or.inr (Or.inl rfl))) hlo19 (Nat.zero_le _)
              hv₀_le_Mhi)
            (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne)
        exact ⟨2 * bCat + 1, τ1, lo19, le_rfl, hlo19, hrun19.trans hexit, hout19,
          fun _ => hin19⟩
      · have hexit : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
            ⟨s19 19 w'' 0 v₀, τ, outF⟩ ⟨s19 27 w'' 0 v₀, τ, outF⟩
            1 Smax Qlen (bW + 1) Pmax := by
          obtain ⟨hst, hnh, hop, hne⟩ := fcDecomp_step19_exit (mFn := mFn) (bInFn := bInFn)
            (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
            (τ := τ) (out := outF) (s := s19 19 w'' 0 v₀) rfl (fun h => he₀_last h.1)
          exact StepRun.single hst hnh
            (hS19_any 19 w'' 0 v₀ τ (Or.inl rfl) (by omega) (Nat.zero_le _) hv₀_le_Mhi)
            (hS19_any 27 w'' 0 v₀ τ (Or.inr (Or.inr (Or.inl rfl))) (by omega) (Nat.zero_le _)
              hv₀_le_Mhi)
            (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne)
        exact ⟨1, τ, w'', by omega, by omega, hexit, fun _ _ => rfl, fun h => absurd h he₀_last⟩
    obtain ⟨t19, τ1, lo19, ht19, hlo19, hrun19, hout19, hin19⟩ := h19_to_27
    -- Step 7: `phase 27` writes `bCat` bits of `v₀` into slot `e₀`, restoring block `blk`!
    have h27_loop : ∀ k ≤ bCat, ∃ τk : Fin cLen → Bool,
        StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s19 27 lo19 0 v₀, τ1, outF⟩ ⟨s19 27 lo19 k (v₀ / 2 ^ k), τk, outF⟩
          k Smax Qlen (bW + 1) Pmax ∧
        (∀ p : Fin cLen,
          (p.val < blk * srchBlockLen m + e₀ * bCat ∨
            blk * srchBlockLen m + e₀ * bCat + k ≤ p.val) → τk p = τ1 p) ∧
        (∀ j < k, ∀ h1 : blk * srchBlockLen m + e₀ * bCat + j < cLen,
          τk ⟨blk * srchBlockLen m + e₀ * bCat + j, h1⟩ =
            τ₀ ⟨blk * srchBlockLen m + e₀ * bCat + j, h1⟩) := by
      intro k hk
      induction k with
      | zero =>
        exact ⟨τ1, by simpa using StepRun.refl (hS19_any 27 lo19 0 v₀ τ1
            (Or.inr (Or.inr (Or.inl rfl))) hlo19 (Nat.zero_le _) hv₀_le_Mhi),
          fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ k ihk =>
        obtain ⟨τk, hrunk, houtk, hink⟩ := ihk (by omega)
        have hklt : k < bCat := by omega
        have hdst : blk * srchBlockLen m + e₀ * bCat + k < cLen :=
          lt_of_lt_of_le (by dsimp only [bCat]; omega) (slot_end_le he₀_lt hblk_c)
        have hbit_eq : decide (v₀ / 2 ^ k % 2 = 1) =
            τ₀ ⟨blk * srchBlockLen m + e₀ * bCat + k, hdst⟩ := by
          rw [← Nat.testBit_eq_decide_div_mod_eq]
          exact testBit_readCatNat τ₀ _ bCat k hklt (slot_end_le he₀_lt hblk_c)
        set τk1 := Function.update τk ⟨blk * srchBlockLen m + e₀ * bCat + k, hdst⟩
          (decide (v₀ / 2 ^ k % 2 = 1))
        have hstep : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
            ⟨s19 27 lo19 k (v₀ / 2 ^ k), τk, outF⟩
            ⟨s19 27 lo19 (k + 1) (v₀ / 2 ^ (k + 1)), τk1, outF⟩
            1 Smax Qlen (bW + 1) Pmax := by
          obtain ⟨hst, hnh, hop, hne⟩ := fcDecomp_step27_loop (mFn := mFn) (bInFn := bInFn)
            (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
            (τ := τk) (out := outF) (s := s19 27 lo19 k (v₀ / 2 ^ k)) rfl hklt hdst
          exact StepRun.single (by
            simpa [s19, mkS, τk1, Nat.div_div_eq_div_mul, ← pow_succ] using hst) hnh
            (hS19_any 27 lo19 k (v₀ / 2 ^ k) τk (Or.inr (Or.inr (Or.inl rfl))) hlo19 (by omega)
              ((Nat.div_le_self _ _).trans hv₀_le_Mhi))
            (hS19_any 27 lo19 (k + 1) (v₀ / 2 ^ (k + 1)) τk1 (Or.inr (Or.inr (Or.inl rfl)))
              hlo19 hk ((Nat.div_le_self _ _).trans hv₀_le_Mhi))
            (fun op h => by
              rw [hop op h]; exact ⟨hdst, (le_of_lt hdst).trans (le_max_right _ _)⟩)
            (fun h => absurd h hne)
        refine ⟨τk1, hrunk.trans hstep, fun p hp => ?_, fun j hj h1 => ?_⟩
        · have hne : p ≠ ⟨blk * srchBlockLen m + e₀ * bCat + k, hdst⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          dsimp only [τk1]; rw [Function.update_of_ne hne]; exact houtk p (by omega)
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt' | rfl
          · have hne : (⟨blk * srchBlockLen m + e₀ * bCat + j, h1⟩ : Fin cLen) ≠
                ⟨blk * srchBlockLen m + e₀ * bCat + k, hdst⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            dsimp only [τk1]; rw [Function.update_of_ne hne]; exact hink j hlt' h1
          · simp [τk1, hbit_eq]
    obtain ⟨τ2, hrun27, hout27, hin27⟩ := h27_loop bCat le_rfl
    let sNext15 : FixedCardSt := s19 15 lo19 bCat (v₀ / 2 ^ bCat)
    have h27_exit : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨s19 27 lo19 bCat (v₀ / 2 ^ bCat), τ2, outF⟩ ⟨sNext15, τ2, outF⟩
        1 Smax Qlen (bW + 1) Pmax := by
      obtain ⟨hst, hnh, hop, hne⟩ := fcDecomp_step27_exit (mFn := mFn) (bInFn := bInFn)
        (kFn := kFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x)
        (τ := τ2) (out := outF) (s := s19 27 lo19 bCat (v₀ / 2 ^ bCat)) rfl (Nat.lt_irrefl _)
      exact StepRun.single hst hnh
        (hS19_any 27 lo19 bCat (v₀ / 2 ^ bCat) τ2 (Or.inr (Or.inr (Or.inl rfl))) hlo19 le_rfl
          ((Nat.div_le_self _ _).trans hv₀_le_Mhi))
        (hS19_any 15 lo19 bCat (v₀ / 2 ^ bCat) τ2 (Or.inr (Or.inr (Or.inr rfl))) hlo19 le_rfl
          ((Nat.div_le_self _ _).trans hv₀_le_Mhi))
        (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne)
    -- Verify `CompInv blk τ2 eArr`!
    have hbl_eq : srchBlockLen m = m * bCat := rfl
    have hout_blk : ∀ p : Fin cLen,
        (p.val < blk * srchBlockLen m ∨ (blk + 1) * srchBlockLen m ≤ p.val) →
        τ2 p = τ p := by
      intro p hp
      have h1 : p.val < blk * srchBlockLen m + e₀ * bCat ∨
          blk * srchBlockLen m + e₀ * bCat + bCat ≤ p.val := by
        have hle : (e₀ + 1) * bCat ≤ m * bCat := Nat.mul_le_mul_right _ he₀_lt
        rw [Nat.succ_mul] at hp; rw [hbl_eq] at hp ⊢; rw [Nat.add_mul, one_mul] at hle
        omega
      have h2 : p.val < blk * srchBlockLen m + (m - 1) * bCat ∨
          blk * srchBlockLen m + (m - 1) * bCat + bCat ≤ p.val := by
        have hle : (m - 1 + 1) * bCat = m * bCat := by rw [Nat.sub_add_cancel hm_pos]
        rw [Nat.succ_mul] at hp; rw [hbl_eq] at hp ⊢; rw [Nat.add_mul, one_mul] at hle
        omega
      rw [hout27 p h1, hout19 p h2]
    have hinv_next : CompInv blk τ2 eArr := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro j hj
        obtain ⟨hej, hthj, hcj⟩ := hcomp_all j (by omega)
        refine ⟨hej, hthj, ?_⟩
        obtain ⟨_, hidxj, hothj, hswj⟩ := hcj
        have hagree : ∀ slot < m, ∀ i < bCat,
            ∀ h : j * srchBlockLen m + slot * bCat + i < cLen,
              τ2 ⟨j * srchBlockLen m + slot * bCat + i, h⟩ =
              τ ⟨j * srchBlockLen m + slot * bCat + i, h⟩ := by
          intro slot hs i hi hlt
          apply hout_blk; left; dsimp only
          have h1 : (slot + 1) * bCat ≤ m * bCat := Nat.mul_le_mul_right _ hs
          have h2 : (j + 1) * srchBlockLen m ≤ blk * srchBlockLen m :=
            Nat.mul_le_mul_right _ hj
          rw [Nat.succ_mul] at h2; rw [hbl_eq] at h2 ⊢
          rw [Nat.add_mul, one_mul] at h1; omega
        refine ⟨hej, ?_, fun slot hs h1 h2 i hi h => by
            rw [hagree slot hs i hi h]; exact hothj slot hs h1 h2 i hi h,
          fun hlt i hi h1 h2 => by
            rw [hagree _ hej i hi h1]; exact hswj hlt i hi h1 h2⟩
        rw [← hidxj]
        have hse := slot_end_le (show m - 1 < m by omega) (hblk_le_cLen j (by omega))
        have hbi_le_bc : bIdx ≤ srchBCat m := by dsimp only [bIdx, srchBCat_eq]; omega
        refine readCatNat_congr (by omega) (by omega) fun i hi =>
          hagree (m - 1) (by omega) i (by dsimp only [bCat, srchBCat_eq]; omega) _
      · intro j hj1 hj2 p hp1 hp2
        rcases Nat.eq_or_lt_of_le hj1 with rfl | hgt
        · have hbcat_pos : 0 < bCat := by dsimp only [bCat, srchBCat_eq]; omega
          set off := p.val - blk * srchBlockLen m
          set slot := off / bCat
          set r := off % bCat
          have hoff_lt : off < m * bCat := by
            dsimp only [off]; rw [Nat.succ_mul, hbl_eq] at hp2; rw [hbl_eq] at hp1 ⊢; omega
          have hslot_lt : slot < m := Nat.div_lt_of_lt_mul (mul_comm m bCat ▸ hoff_lt)
          have hr_lt : r < bCat := Nat.mod_lt _ hbcat_pos
          have hp_eq : p = ⟨blk * srchBlockLen m + slot * bCat + r, by
              have hdm := Nat.div_add_mod off bCat
              have hmul : slot * bCat + r = off := by
                dsimp only [slot, r]; rw [mul_comm]; exact hdm
              omega⟩ := by
            apply Fin.ext; dsimp only
            have hdm := Nat.div_add_mod off bCat
            have hmul : slot * bCat + r = off := by
              dsimp only [slot, r]; rw [mul_comm]; exact hdm
            omega
          rw [hp_eq]
          by_cases hs1 : slot = e₀
          · simp only [hs1]; exact hin27 r hr_lt _
          · by_cases hs2 : slot = m - 1
            · simp only [hs2]
              have he₀_last : e₀ < m - 1 := by omega
              have hne27 : blk * srchBlockLen m + (m - 1) * bCat + r <
                    blk * srchBlockLen m + e₀ * bCat ∨
                  blk * srchBlockLen m + e₀ * bCat + bCat ≤
                    blk * srchBlockLen m + (m - 1) * bCat + r := by
                right
                have h1 : (e₀ + 1) * bCat ≤ (m - 1) * bCat :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at h1; omega
              rw [hout27 _ hne27]; exact hin19 he₀_last r hr_lt _
            · have hne27 : blk * srchBlockLen m + slot * bCat + r <
                    blk * srchBlockLen m + e₀ * bCat ∨
                  blk * srchBlockLen m + e₀ * bCat + bCat ≤
                    blk * srchBlockLen m + slot * bCat + r := by
                rcases Nat.lt_or_gt_of_ne hs1 with hlt | hgt'
                · left
                  have h1 : (slot + 1) * bCat ≤ e₀ * bCat := Nat.mul_le_mul_right _ hlt
                  rw [Nat.add_mul, one_mul] at h1; omega
                · right
                  have h1 : (e₀ + 1) * bCat ≤ slot * bCat := Nat.mul_le_mul_right _ hgt'
                  rw [Nat.add_mul, one_mul] at h1; omega
              have hne19 : blk * srchBlockLen m + slot * bCat + r <
                    blk * srchBlockLen m + (m - 1) * bCat ∨
                  blk * srchBlockLen m + (m - 1) * bCat + bCat ≤
                    blk * srchBlockLen m + slot * bCat + r := by
                left
                have h1 : (slot + 1) * bCat ≤ (m - 1) * bCat :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at h1; omega
              rw [hout27 _ hne27, hout19 _ hne19]
              exact hcomp_blk.2.2.1 slot hslot_lt hs1 hs2 r hr_lt _
        · rw [hout_blk p (Or.inr (le_trans (Nat.mul_le_mul_right _ hgt) hp1))]
          exact hbeq_all j (by omega) hj2 p hp1 hp2
      · intro p hp
        rw [hout_blk p (Or.inr (le_trans (Nat.mul_le_mul_right _ hblk_le) hp))]
        exact htail_all p hp
    -- Chain the 1-block decompression step with IH!
    have hstep_one := ((((((((h15_16.trans (h16_loop bIdx le_rfl)).trans h16_exit).trans
      hrunA).trans h17_4B).trans hrunB).trans h18_19).trans hrun19).trans hrun27).trans h27_exit
    obtain ⟨tRest, htRest, sEnd, hEnd99, hrunRest⟩ :=
      ih τ2 eArr outF sNext15 rfl rfl rfl rfl rfl rfl rfl rfl rfl he₀_lt.le hlo19
        (show sNext15.hi ≤ Mhi by dsimp only [sNext15, s19, mkS]; omega)
        (show sNext15.w0 ≤ Mhi by dsimp only [sNext15, s19, mkS]; omega)
        hbCat_le_bW ((Nat.div_le_self _ _).trans hv₀_le_Mhi)
        (Nat.pow_le_pow_right (by omega) hbIdx_le_bW)
        (show sNext15.retPhase ≤ 99 by dsimp only [sNext15, s19, mkS]; decide)
        (show sNext15.qMode ≤ 5 by dsimp only [sNext15, s19, mkS]; decide) hinv_next
    refine ⟨_, ?_, sEnd, hEnd99, hstep_one.trans hrunRest⟩
    rw [Nat.succ_mul]; omega

end

end Papers.arxiv_2512_09374
