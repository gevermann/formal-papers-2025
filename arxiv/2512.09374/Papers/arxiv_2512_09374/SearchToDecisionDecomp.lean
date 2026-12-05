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

/-!
# Decompression Trace for General `PSPACE` Catalytic Search

Provides the unified register bound `pspaceBmax` / `pspace_hS_valid` and proves
`pspace_run_decompress`: given a state in `phase 15` with catalytic tape satisfying `CompInvN N`
on blocks `0 .. blk - 1` (`N = pspaceNBlks k m sVal`), `pspaceSearchMachine` cleanly decompresses
all compressed blocks in reverse order and halts in `phase 99` with the catalytic tape restored to
`τ₀`.
-/

namespace Papers.arxiv_2512_09374

public section

open _root_.Turing.MultiTapeTM

/-! ### 1. Unified Register Bound & Validity Helper -/

/-- Unified upper bound on all 30 registers of `PspaceSrchSt` throughout a run on input `x`. -/
@[expose] def pspaceBmax (k nSt n m bIn sVal cLen : ℕ) : ℕ :=
  let bW := srchBFn m bIn
  let W := 2 * sVal + 1
  max (max (max n cLen) (max (2 ^ bW) 100))
    (max (max nSt (2 * n + 2 + m)) (max (max (4 ^ k) (W ^ k)) (max W (k + 1))))

theorem pspaceBmax_eq (k nSt n m bIn sVal cLen : ℕ) :
    pspaceBmax k nSt n m bIn sVal cLen =
      let bW := srchBFn m bIn; let W := 2 * sVal + 1
      max (max (max n cLen) (max (2 ^ bW) 100))
        (max (max nSt (2 * n + 2 + m)) (max (max (4 ^ k) (W ^ k)) (max W (k + 1)))) := rfl

/-- Bound on the 12 TM-simulation / best-witness registers of `PspaceSrchSt`, preserved verbatim
across compression and decompression phases (`0..19`, `40`, `41`). -/
@[expose] def PspaceTmRegsLe (s : PspaceSrchSt) (B : ℕ) : Prop :=
  s.hasBest ≤ B ∧ s.bestW ≤ B ∧ s.tmSt ≤ B ∧ s.tmInPos ≤ B ∧ s.tmOut ≤ B ∧ s.inSym ≤ B ∧
  s.headPack ≤ B ∧ s.symPack ≤ B ∧ s.wPack ≤ B ∧ s.dPack ≤ B ∧ s.powW ≤ B ∧ s.tIdx ≤ B

theorem pspaceBmax_base_le (k nSt n m bIn sVal cLen : ℕ) :
    max (max n cLen) (max (2 ^ srchBFn m bIn) 4) ≤ pspaceBmax k nSt n m bIn sVal cLen := by
  unfold pspaceBmax; dsimp only
  exact (max_le (le_max_left _ _) ((max_le (le_max_left _ _)
    ((by decide : 4 ≤ 100).trans (le_max_right _ _))).trans (le_max_right _ _))).trans
    (le_max_left _ _)

theorem pspace_hS_valid {α : Type} {enc : α ↪ List Bool} {k : ℕ} {spec : PspaceTmSpec k}
    {mFn bInFn sFn : ℕ → ℕ} (wSpec : InputWeightSpec α enc mFn bInFn)
    (x : α) {cLen : ℕ} (s : PspaceSrchSt) (τ : Fin cLen → Bool)
    (hph : s.phase ≤ 99) (hn : s.n = (enc x).length) (hm : s.m = mFn (enc x).length)
    (hbIn : s.bIn = bInFn (enc x).length) (hsVal : s.sVal = sFn (enc x).length)
    (hmhi : s.mhi ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hbsh : s.bShiftPow ≤ 2 ^ srchBShift (mFn (enc x).length))
    (hbst : s.bStep ≤ 2 ^ (bInFn (enc x).length + srchBIdx (mFn (enc x).length)))
    (hblk : s.blk ≤ cLen) (he : s.e ≤ mFn (enc x).length)
    (hlo : s.lo ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hhi : s.hi ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hw0 : s.w0 ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hidx : s.idx ≤ pspaceBmax k spec.nSt (enc x).length (mFn (enc x).length)
      (bInFn (enc x).length) (sFn (enc x).length) cLen)
    (hacc : s.acc ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hpow2 : s.pow2 ≤ pspaceBmax k spec.nSt (enc x).length (mFn (enc x).length)
      (bInFn (enc x).length) (sFn (enc x).length) cLen)
    (hret : s.retPhase ≤ 99) (hqm : s.qMode ≤ 5)
    (htm : PspaceTmRegsLe s (pspaceBmax k spec.nSt (enc x).length (mFn (enc x).length)
      (bInFn (enc x).length) (sFn (enc x).length) cLen))
    (hv : s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen) :
    let n := (enc x).length
    let m := mFn n
    let bIn := bInFn n
    let Bmax := pspaceBmax k spec.nSt n m bIn (sFn n) cLen
    let Smax := 60 * (Nat.log2 Bmax + 1) + 30
    let M := pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos
    (encPspaceSrchSt s).length ≤ Smax ∧ (encSearchQSt (M.qInit (s, 0))).length ≤ Smax := by
  intro n m bIn Bmax Smax M
  set bW := srchBFn m bIn
  have hB_base : max (max n cLen) (max (2 ^ bW) 4) ≤ Bmax := pspaceBmax_base_le ..
  have h100 : 100 ≤ Bmax :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have h2bW : 2 ^ bW ≤ Bmax :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hB_base)
  have hMhi_le : 2 ^ srchEHi m bIn ≤ Bmax :=
    (Nat.pow_le_pow_right (by omega) (by unfold bW; dsimp only [srchBFn_eq]; omega)).trans h2bW
  have hBsh_le : 2 ^ srchBShift m ≤ Bmax :=
    (Nat.pow_le_pow_right (by omega) <| by
      unfold bW; dsimp only [srchBFn_eq, srchEHi_eq]; omega).trans h2bW
  have hBst_le : 2 ^ (bIn + srchBIdx m) ≤ Bmax :=
    (Nat.pow_le_pow_right (by omega) <| by
      unfold bW; dsimp only [srchBFn_eq, srchEHi_eq]; omega).trans h2bW
  have hm_le : m ≤ Bmax := by
    have h1 : m < 2 ^ srchBIdx m := lt_two_pow_srchBIdx m
    have h2 : 2 ^ srchBIdx m ≤ 2 ^ bW :=
      Nat.pow_le_pow_right (by omega) (by unfold bW; dsimp only [srchBFn_eq, srchEHi_eq]; omega)
    omega
  have hbIn_le : bIn ≤ Bmax := by
    have h1 : bIn < 2 ^ bIn := Nat.lt_two_pow_self
    have h2 : 2 ^ bIn ≤ 2 ^ bW :=
      Nat.pow_le_pow_right (by omega) (by unfold bW; dsimp only [srchBFn_eq, srchEHi_eq]; omega)
    omega
  have hsVal_le : sFn n ≤ Bmax := by dsimp only [Bmax, pspaceBmax]; omega
  refine ⟨length_encPspaceSrchSt_le s Bmax (by omega) (by dsimp only [Bmax, pspaceBmax]; omega)
      (hm.symm ▸ hm_le) (hbIn.symm ▸ hbIn_le) (hsVal.symm ▸ hsVal_le)
      (hmhi.trans hMhi_le) (hbsh.trans hBsh_le) (hbst.trans hBst_le)
      (by dsimp only [Bmax, pspaceBmax]; omega) (he.trans hm_le)
      (hlo.trans hMhi_le) (hhi.trans hMhi_le) (hw0.trans hMhi_le) hidx
      (hacc.trans hMhi_le) hpow2 (by omega) (by omega)
      htm.1 htm.2.1 htm.2.2.1 htm.2.2.2.1 htm.2.2.2.2.1 htm.2.2.2.2.2.1
      htm.2.2.2.2.2.2.1 htm.2.2.2.2.2.2.2.1 htm.2.2.2.2.2.2.2.2.1 htm.2.2.2.2.2.2.2.2.2.1
      htm.2.2.2.2.2.2.2.2.2.2.1 htm.2.2.2.2.2.2.2.2.2.2.2,
    pspace_qInit_zero_le wSpec x s τ Bmax hB_base (Or.inl hv)⟩

/-! ### 2. Single-Step Lemmas for Decompression Phases `15..19, 40, 41` -/

section DecompSteps

variable {k : ℕ} {spec : PspaceTmSpec k} {mFn bInFn sFn : ℕ → ℕ}
  {bitPos : ℕ × ℕ × ℕ → Option ℕ} {A : Set (List Bool)} {cLen : ℕ}
  {qWord : PspaceSrchSt → (Fin cLen → Bool) → List Bool}
  {inp : List Bool} {s : PspaceSrchSt} {τ : Fin cLen → Bool} {out : List Bool}

private theorem psDecomp_step15_zero (hph : s.phase = 15) (hblk : s.blk = 0) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 99 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hblk,
    execCatOpSem_eq]

private theorem psDecomp_step15_succ {blk : ℕ} (hph : s.phase = 15) (hblk : s.blk = blk + 1) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 16, blk := blk, idx := 0, acc := 0, pow2 := 1 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hblk,
    execCatOpSem_eq]

private theorem psDecomp_step16_loop (hph : s.phase = 16) (hk : s.idx < srchBIdx s.m)
    (haddr : s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx < cLen) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    let rb : ℕ := if τ ⟨s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx, haddr⟩
      then 1 else 0
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }, τ, out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op →
      op = CatOp.readCat (s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx)) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq, haddr]

private theorem psDecomp_step16_exit (hph : s.phase = 16) (hk : ¬ s.idx < srchBIdx s.m) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 4, e := s.acc, lo := 0, hi := s.mhi - 1, qMode := 3, retPhase := 17 },
        τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq]

private theorem psDecomp_step17 (hph : s.phase = 17) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 4, w0 := s.lo, lo := 0, hi := s.mhi - 1, qMode := 2, retPhase := 18 },
        τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph,
    execCatOpSem_eq]

private theorem psDecomp_step18 (hph : s.phase = 18) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 19, acc := (s.w0 - s.lo) % s.bShiftPow - 1, idx := 0 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph,
    execCatOpSem_eq]

private theorem psDecomp_step19_loop (hph : s.phase = 19) (he : s.e < s.m - 1)
    (hk : s.idx < srchBCat s.m)
    (hsrc : s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx < cLen) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    let rb : ℕ := if τ ⟨s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx, hsrc⟩ then 1 else 0
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 40, lo := rb }, τ, out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op →
      op = CatOp.readCat (s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx)) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, he,
    hk, execCatOpSem_eq, hsrc]

private theorem psDecomp_step19_exit (hph : s.phase = 19)
    (hcond : ¬ (s.e < s.m - 1 ∧ s.idx < srchBCat s.m)) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 41, idx := 0 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph,
    hcond, execCatOpSem_eq]

private theorem psDecomp_step40 (hph : s.phase = 40)
    (hdst : s.blk * srchBlockLen s.m + (s.m - 1) * srchBCat s.m + s.idx < cLen) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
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
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph,
    execCatOpSem_eq, hdst]

private theorem psDecomp_step41_loop (hph : s.phase = 41) (hk : s.idx < srchBCat s.m)
    (hdst : s.blk * srchBlockLen s.m + s.e * srchBCat s.m + s.idx < cLen) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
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
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq, hdst]

private theorem psDecomp_step41_exit (hph : s.phase = 41) (hk : ¬ s.idx < srchBCat s.m) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 15 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq]

end DecompSteps

/-! ### 3. Main Decompression Trace (`phase 15 -> 99`) -/

/-- Decompression trace (`phase 15 -> 99`): restores all compressed blocks `0 .. blk - 1`
back to `τ₀`. -/
theorem pspace_run_decompress {α : Type} {enc : α ↪ List Bool} {k : ℕ} {spec : PspaceTmSpec k}
    {mFn bInFn sFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (x : α) {cLen : ℕ}
    (hcLen : pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length) *
      srchBlockLen (mFn (enc x).length) ≤ cLen)
    (τ₀ : Fin cLen → Bool) (hm_pos : 0 < mFn (enc x).length)
    (hne : ({z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}).Nonempty) :
    let n := (enc x).length
    let m := mFn n
    let bIn := bInFn n
    let bW := srchBFn m bIn
    let N := pspaceNBlks k m (sFn n)
    let Bmax := pspaceBmax k spec.nSt n m bIn (sFn n) cLen
    let Qlen := n + m * bW + bW
    let M := pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let qWord := fun s τ' => searchQWord wSpec x s.toQParams τ'
    ∀ (blk : ℕ) (τ : Fin cLen → Bool) (eArr : ℕ → ℕ) (outF : List Bool)
      (sBase : PspaceSrchSt),
      sBase.phase = 15 → sBase.n = n → sBase.m = m → sBase.bIn = bIn →
      sBase.sVal = sFn n → sBase.mhi = 2 ^ srchEHi m bIn →
      sBase.bShiftPow = 2 ^ srchBShift m → sBase.bStep = 2 ^ (bIn + srchBIdx m) →
      sBase.blk = blk → sBase.e ≤ m → sBase.lo ≤ 2 ^ srchEHi m bIn →
      sBase.hi ≤ 2 ^ srchEHi m bIn → sBase.w0 ≤ 2 ^ srchEHi m bIn →
      sBase.idx ≤ Bmax → sBase.acc ≤ 2 ^ srchEHi m bIn → sBase.pow2 ≤ Bmax →
      sBase.retPhase ≤ 99 → sBase.qMode ≤ 5 → PspaceTmRegsLe sBase Bmax →
      CompInvN N {z : Fin m → Bool | R (x, List.ofFn z)} (wSpec.wIn x) τ₀ blk τ eArr →
      ∃ t ≤ blk * (srchBIdx m + 2 * bW + 4 * srchBCat m + 16) + 1, ∃ sEnd : PspaceSrchSt,
        sEnd.phase = 99 ∧
        StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨sBase, τ, outF⟩ ⟨sEnd, τ₀, outF⟩ t
          (60 * (Nat.log2 Bmax + 1) + 30) Qlen (bW + 1) (max n cLen) := by
  classical
  intro n m bIn bW N Bmax Qlen M A qWord
  set Smax := 60 * (Nat.log2 Bmax + 1) + 30
  set Pmax := max n cLen
  set F : Set (Fin m → Bool) := {z : Fin m → Bool | R (x, List.ofFn z)}
  set bIdx := srchBIdx m
  set bCat := srchBCat m
  set bShift := srchBShift m
  set eHi := srchEHi m bIn
  set Mhi := 2 ^ eHi
  set Bsh := 2 ^ bShift
  set Bst := 2 ^ (bIn + bIdx)
  have hB_base : max (max n cLen) (max (2 ^ bW) 4) ≤ Bmax := pspaceBmax_base_le ..
  have hMhi_lt : Mhi < 2 ^ bW := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  have h2bW_le_B : 2 ^ bW ≤ Bmax :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hB_base)
  have hbW_le_B : bW ≤ Bmax := Nat.lt_two_pow_self.le.trans h2bW_le_B
  have hMhi_lt' : Mhi + 1 < 2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length) := by
    have h1 : 1 ≤ eHi := by dsimp only [eHi, srchEHi_eq, srchBShift_eq]; omega
    have h2 : 2 ≤ Mhi := Nat.pow_le_pow_right (n := 2) (by omega) h1
    have hmul : 2 ^ srchBFn (mFn (enc x).length) (bInFn (enc x).length) = 2 * Mhi := by
      change 2 ^ (eHi + 1) = 2 * 2 ^ eHi; rw [pow_succ']
    omega
  have hbIdx_le_bW : bIdx ≤ bW := by
    dsimp only [bW, bIdx, srchBFn_eq, srchEHi_eq, srchBShift_eq, srchBCat_eq]; omega
  have hbCat_le_bW : bCat ≤ bW := by
    dsimp only [bW, bCat, srchBFn_eq, srchEHi_eq, srchBShift_eq]; omega
  have hbl_pos : 1 ≤ srchBlockLen m := by
    dsimp only [srchBlockLen_eq, srchBCat_eq, srchBIdx_eq]
    exact Nat.mul_pos hm_pos (by omega)
  have hN_le_cLen : N ≤ cLen := (Nat.le_mul_of_pos_right N hbl_pos).trans hcLen
  have hblk_le_cLen : ∀ blk < N, (blk + 1) * srchBlockLen m ≤ cLen := fun blk hblk =>
    (Nat.mul_le_mul_right _ hblk).trans hcLen
  have hv_def := fun (s : PspaceSrchSt) =>
    pspace_hv_def (enc := enc) (mFn := mFn) (bInFn := bInFn) (cLen := cLen) x s
  intro blk
  induction blk with
  | zero =>
    intro τ eArr outF sBase hph hn1 hm1 hb1 hs1 hmhi1 hbsh1 hbst1 hblk1 he1 hlo1 hhi1
      hw01 hidx1 hacc1 hpow1 hret1 hqm1 htm1 hinv
    have hτeq : τ = τ₀ := compInvN_zero_eq hm_pos hinv
    subst τ
    let sEnd := { sBase with phase := 99 }
    have hvBase : sBase.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen :=
      hv_def sBase hn1 hm1 hb1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hvEnd : sEnd.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen :=
      hv_def sEnd hn1 hm1 hb1 (by dsimp only [sEnd]; omega) (by dsimp only [sEnd]; omega)
        (by dsimp only [sEnd]; omega) (by dsimp only [sEnd]; omega) (by dsimp only [sEnd]; omega)
    have hSbase := pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x sBase τ₀
      (by omega) hn1 hm1 hb1 hs1 (by rw [hmhi1]) (by rw [hbsh1]) (by rw [hbst1]) (by omega)
      he1 hlo1 hhi1 hw01 hidx1 hacc1 hpow1 hret1 hqm1 htm1 hvBase
    have hSend := pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x sEnd τ₀
      (by dsimp only [sEnd]; omega) hn1 hm1 hb1 hs1 (by dsimp only [sEnd]; rw [hmhi1])
      (by dsimp only [sEnd]; rw [hbsh1]) (by dsimp only [sEnd]; rw [hbst1])
      (by dsimp only [sEnd]; omega) he1 hlo1 hhi1
      hw01 hidx1 hacc1 hpow1 hret1 hqm1 htm1 hvEnd
    obtain ⟨hst, hnh, hop, hne'⟩ := psDecomp_step15_zero (k := k) (spec := spec) (mFn := mFn)
      (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
      (inp := enc x) (τ := τ₀) (out := outF) (s := sBase) hph hblk1
    exact ⟨1, by omega, sEnd, rfl, StepRun.single hst hnh hSbase hSend
      (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne')⟩
  | succ blk ih =>
    intro τ eArr outF sBase hph hn1 hm1 hb1 hs1 hmhi1 hbsh1 hbst1 hblk1 he1 hlo1 hhi1
      hw01 hidx1 hacc1 hpow1 hret1 hqm1 htm1 hinv
    obtain ⟨hblk_le, hcomp_all, hbeq_all, htail_all⟩ := hinv
    have hblk_lt : blk < N := by omega
    have hblk_c : (blk + 1) * srchBlockLen m ≤ cLen := hblk_le_cLen blk hblk_lt
    obtain ⟨he₀_lt, hth_e₀, hcomp_blk⟩ := hcomp_all blk (Nat.lt_succ_self blk)
    set e₀ := eArr blk
    let mkS (ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm' : ℕ) : PspaceSrchSt :=
      { sBase with
        phase := ph, blk := blk', e := e', lo := lo', hi := hi', w0 := w0',
        idx := idx', acc := acc', pow2 := pow2', retPhase := ret', qMode := qm' }
    have hv_mk : ∀ ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm',
        ph ≠ 2 → ph ≠ 4 → ph ≠ 6 → ph ≠ 9 → ph ≠ 13 →
        (mkS ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm').toQParams.Valid
          (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen :=
      fun _ _ _ _ _ _ _ _ _ _ _ p2 p4 p6 p9 p13 =>
        hv_def _ hn1 hm1 hb1 p2 p4 p6 p9 p13
    have hS_mk : ∀ ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm' (τ' : Fin cLen → Bool),
        ph ≤ 99 → blk' ≤ N → e' ≤ m → lo' ≤ Mhi → hi' ≤ Mhi → w0' ≤ Mhi →
        idx' ≤ Bmax → acc' ≤ Mhi → pow2' ≤ Bmax → ret' ≤ 99 → qm' ≤ 5 →
        (mkS ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm').toQParams.Valid
          (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen →
        (encPspaceSrchSt (mkS ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm')).length ≤ Smax ∧
        (encSearchQSt (M.qInit (mkS ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm', 0))).length ≤
          Smax :=
      fun ph blk' e' lo' hi' w0' idx' acc' pow2' ret' qm' τ' hph' hblk' he' hlo' hhi' hw0' hidx'
        hacc' hpow' hret' hqm' hv =>
        pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x _ τ' hph' hn1 hm1 hb1 hs1
          (by dsimp only [mkS]; rw [hmhi1]) (by dsimp only [mkS]; rw [hbsh1])
          (by dsimp only [mkS]; rw [hbst1])
          (hblk'.trans hN_le_cLen) he' hlo' hhi' hw0' hidx' hacc' hpow' hret' hqm' htm1 hv
    have hSbase := pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x sBase τ
      (by omega) hn1 hm1 hb1 hs1 (by rw [hmhi1]) (by rw [hbsh1]) (by rw [hbst1])
      (by omega) he1 hlo1 hhi1 hw01 hidx1 hacc1 hpow1 hret1 hqm1 htm1
      (hv_def sBase hn1 hm1 hb1 (by omega) (by omega) (by omega) (by omega) (by omega))
    -- Step 1: `phase 15` -> `phase 16`, `blk := blk`, `idx := 0, acc := 0, pow2 := 1`.
    let s16 (j : ℕ) : PspaceSrchSt :=
      mkS 16 blk sBase.e sBase.lo sBase.hi sBase.w0 j
        (readCatNat τ (blk * srchBlockLen m + (m - 1) * bCat) j) (2 ^ j) sBase.retPhase sBase.qMode
    have hS16 : ∀ j ≤ bIdx, (encPspaceSrchSt (s16 j)).length ≤ Smax ∧
        (encSearchQSt (M.qInit (s16 j, 0))).length ≤ Smax := fun j hj =>
      hS_mk 16 blk sBase.e sBase.lo sBase.hi sBase.w0 j _ (2 ^ j) sBase.retPhase sBase.qMode τ
        (by decide) hblk_lt.le he1 hlo1 hhi1 hw01
        ((hj.trans hbIdx_le_bW).trans hbW_le_B)
        ((readCatNat_lt _ _ _).le.trans (Nat.pow_le_pow_right (by omega) (by
          dsimp only [eHi, bIdx, srchEHi_eq]; omega)))
        ((Nat.pow_le_pow_right (by omega) (hj.trans hbIdx_le_bW)).trans h2bW_le_B) hret1 hqm1
        (hv_mk 16 blk sBase.e sBase.lo sBase.hi sBase.w0 j _ (2 ^ j) sBase.retPhase sBase.qMode
          (by decide) (by decide) (by decide) (by decide) (by decide))
    have h15_16 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨sBase, τ, outF⟩ ⟨s16 0, τ, outF⟩ 1 Smax Qlen (bW + 1) Pmax := by
      obtain ⟨hst, hnh, hop, hne'⟩ := psDecomp_step15_succ (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τ) (out := outF) (blk := blk) (s := sBase) hph hblk1
      exact StepRun.single (by simpa [s16, mkS, readCatNat_zero] using hst) hnh hSbase
        (hS16 0 (Nat.zero_le _))
        (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne')
    -- Step 2: `phase 16` loop (`bIdx` steps) reads `e₀`.
    have hlast_end := slot_end_le (show m - 1 < m by omega) hblk_c
    have h16_loop : ∀ j ≤ bIdx,
        StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s16 0, τ, outF⟩ ⟨s16 j, τ, outF⟩ j Smax Qlen (bW + 1) Pmax := by
      intro j hj
      induction j with
      | zero => exact StepRun.refl (hS16 0 (Nat.zero_le _))
      | succ j ihj =>
        have hjlt : j < bIdx := by omega
        have haddr : blk * srchBlockLen m + (m - 1) * bCat + j < cLen := by
          have : bIdx ≤ bCat := by unfold bCat; dsimp only [srchBCat_eq]; omega
          dsimp only [bCat]; omega
        obtain ⟨hst, hnh, hop, hne'⟩ := psDecomp_step16_loop (k := k) (spec := spec) (mFn := mFn)
          (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
          (inp := enc x) (τ := τ) (out := outF) (s := s16 j) rfl
          (by simpa [s16, mkS, hm1] using hjlt) (by simpa [s16, mkS, hm1] using haddr)
        have h1 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
            ⟨s16 j, τ, outF⟩ ⟨s16 (j + 1), τ, outF⟩ 1 Smax Qlen (bW + 1) Pmax :=
          StepRun.single (by
            rw [hst]; congr 1
            dsimp only [s16, mkS]; congr 1
            · rw [readCatNat_succ]; simp only [haddr, ↓reduceDIte]
              have hidx_eq : (⟨blk * srchBlockLen sBase.m + (sBase.m - 1) * srchBCat sBase.m + j,
                  by simpa [hm1] using haddr⟩ : Fin cLen) =
                  ⟨blk * srchBlockLen m + (m - 1) * bCat + j, haddr⟩ :=
                Fin.ext (by simp [hm1, bCat])
              rw [hidx_eq]
              cases τ ⟨blk * srchBlockLen m + (m - 1) * bCat + j, haddr⟩ <;> simp
            · rw [pow_succ'])
            hnh (hS16 j (by omega)) (hS16 (j + 1) hj)
            (fun op h => by
              rw [hop op h]; simp only [s16, mkS, hm1]
              exact ⟨haddr, (le_of_lt haddr).trans (le_max_right _ _)⟩)
            (fun h => absurd h hne')
        exact (ihj (by omega)).trans h1
    -- Step 3: `phase 16` exit -> `phase 4` (`qMode := 3`, `retPhase := 17`) to find `w'`.
    have he₀_read : readCatNat τ (blk * srchBlockLen m + (m - 1) * bCat) bIdx = e₀ :=
      hcomp_blk.2.1
    have he0_Mhi : e₀ ≤ Mhi := by
      have h1 : m < 2 ^ bIdx := lt_two_pow_srchBIdx m
      have h2 : 2 ^ bIdx ≤ Mhi := Nat.pow_le_pow_right (by omega) (by
        dsimp only [eHi, bIdx, srchEHi_eq]; omega)
      omega
    let s4A : PspaceSrchSt := mkS 4 blk e₀ 0 (Mhi - 1) sBase.w0 bIdx e₀ (2 ^ bIdx) 17 3
    have hS4A_valid : ∀ {lo' hi'}, 0 ≤ lo' → lo' ≤ hi' → hi' ≤ Mhi - 1 →
        let s' := { s4A with lo := lo', hi := hi' }
        s'.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen ∧
        (encPspaceSrchSt s').length ≤ Smax ∧
        (encPspaceSrchSt { s' with phase := 17 }).length ≤ Smax ∧
        ({ s' with phase := 17 }.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn)
          x cLen) := by
      intro lo' hi' _ _ hhi' s'
      have hs'_eq : s' = mkS 4 blk e₀ lo' hi' sBase.w0 bIdx e₀ (2 ^ bIdx) 17 3 := rfl
      have hs17_eq : { s' with phase := 17 } =
          mkS 17 blk e₀ lo' hi' sBase.w0 bIdx e₀ (2 ^ bIdx) 17 3 := rfl
      have hv' : (mkS 4 blk e₀ lo' hi' sBase.w0 bIdx e₀ (2 ^ bIdx) 17 3).toQParams.Valid
          (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen := by
        dsimp only [PspaceSrchSt.toQParams_eq]; rw [SearchQParams.valid_iff]
        simp only [mkS, hn1, hm1, hb1, show (4 : ℕ) ≠ 2 by decide, ↓reduceIte]
        exact ⟨rfl, rfl, rfl, by omega, by omega, fun _ => by omega,
          fun _ _ => ⟨hblk_c, fun _ => he₀_lt⟩⟩
      have hv17 := hv_mk 17 blk e₀ lo' hi' sBase.w0 bIdx e₀ (2 ^ bIdx) 17 3 (by decide) (by decide)
        (by decide) (by decide) (by decide)
      refine ⟨hs'_eq.symm ▸ hv',
        (hS_mk 4 blk e₀ lo' hi' sBase.w0 bIdx e₀ (2 ^ bIdx) 17 3 τ (by decide) hblk_lt.le he₀_lt.le
          (by omega) (by omega) hw01 (hbIdx_le_bW.trans hbW_le_B) he0_Mhi
          ((Nat.pow_le_pow_right (by omega) hbIdx_le_bW).trans h2bW_le_B)
          (by decide) (by decide) hv').1,
        (hS_mk 17 blk e₀ lo' hi' sBase.w0 bIdx e₀ (2 ^ bIdx) 17 3 τ (by decide) hblk_lt.le he₀_lt.le
          (by omega) (by omega) hw01 (hbIdx_le_bW.trans hbW_le_B) he0_Mhi
          ((Nat.pow_le_pow_right (by omega) hbIdx_le_bW).trans h2bW_le_B)
          (by decide) (by decide) hv17).1,
        hs17_eq.symm ▸ hv17⟩
    have h16_exit : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s16 bIdx, τ, outF⟩ ⟨s4A, τ, outF⟩ 1 Smax Qlen (bW + 1) Pmax := by
      obtain ⟨hst, hnh, hop, hne'⟩ := psDecomp_step16_exit (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τ) (out := outF) (s := s16 bIdx) rfl
        (by simp [s16, mkS, hm1, bIdx])
      exact StepRun.single (by simpa [s16, s4A, mkS, he₀_read, hmhi1] using hst) hnh
        (hS16 bIdx le_rfl)
        ⟨(hS4A_valid le_rfl (Nat.zero_le _) le_rfl).2.1,
          pspace_qInit_zero_le wSpec x _ τ Bmax hB_base
            (Or.inl (hS4A_valid le_rfl (Nat.zero_le _) le_rfl).1)⟩
        (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne')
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
    let s17 : PspaceSrchSt := mkS 17 blk e₀ w' w' sBase.w0 bIdx e₀ (2 ^ bIdx) 17 3
    have hbinA : ∃ t ≤ bW + 2,
        StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s4A, τ, outF⟩ ⟨s17, τ, outF⟩ t Smax Qlen (bW + 1) Pmax := by
      have hrun := pspace_run_binSearch (k := k) (spec := spec) (sFn := sFn) wSpec x hm hb R
        τ outF Bmax hB_base s4A rfl hm1 hb1 (Nat.zero_le _)
          (by dsimp [s4A, mkS]; rw [hm1, hb1]; exact (Nat.sub_le _ _).trans_lt hMhi_lt)
          hS4A_valid W'
        (fun {lo' hi'} _ _ _ => by
          have hq := searchQueryWeight_compressed_eq (wIn := wSpec.wIn x) hcomp_blk hblk_c
            ({ s4A with lo := lo', hi := hi' }).toQParams rfl
            (by simp [PspaceSrchSt.toQParams_eq, s4A, mkS]) rfl (Or.inr rfl)
          have hmk : ({ s4A with lo := lo', hi := hi' }).toQParams.modKind = 3 := by
            simp [PspaceSrchSt.toQParams_eq, s4A, mkS]
          have hbi : ({ s4A with lo := lo', hi := hi' }).toQParams.bIn = bIn := by
            simp [PspaceSrchSt.toQParams_eq, s4A, mkS, hb1]
          rw [hmk, hbi] at hq
          simpa [W', Wblk, Mhi, eHi] using hq)
        w' (Nat.zero_le _) (by dsimp [s4A, mkS]; omega)
        (fun t _ _ => by
          obtain ⟨⟨y0, hy0, hy0w⟩, hle⟩ := minSubsetWeight_spec hne (W := W')
          rw [hw'_eq] at hy0w hle
          exact ⟨fun ⟨y, hy, hyw⟩ => (hle y hy).trans hyw,
            fun ht => ⟨y0, hy0, hy0w.le.trans ht⟩⟩)
      simpa [s4A, s17, mkS, hm1, hb1, bW, Smax, Qlen, Pmax] using hrun
    obtain ⟨tA, htA, hrunA⟩ := hbinA
    -- Step 4: `phase 17` -> `phase 4` (`qMode := 2`, `retPhase := 18`) to find `w''`.
    let s4B : PspaceSrchSt := mkS 4 blk e₀ 0 (Mhi - 1) w' bIdx e₀ (2 ^ bIdx) 18 2
    have hS4B_valid : ∀ {lo' hi'}, 0 ≤ lo' → lo' ≤ hi' → hi' ≤ Mhi - 1 →
        let s' := { s4B with lo := lo', hi := hi' }
        s'.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen ∧
        (encPspaceSrchSt s').length ≤ Smax ∧
        (encPspaceSrchSt { s' with phase := 18 }).length ≤ Smax ∧
        ({ s' with phase := 18 }.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn)
          x cLen) := by
      intro lo' hi' _ _ hhi' s'
      have hs'_eq : s' = mkS 4 blk e₀ lo' hi' w' bIdx e₀ (2 ^ bIdx) 18 2 := rfl
      have hs18_eq : { s' with phase := 18 } =
          mkS 18 blk e₀ lo' hi' w' bIdx e₀ (2 ^ bIdx) 18 2 := rfl
      have hv' : (mkS 4 blk e₀ lo' hi' w' bIdx e₀ (2 ^ bIdx) 18 2).toQParams.Valid
          (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen := by
        dsimp only [PspaceSrchSt.toQParams_eq]; rw [SearchQParams.valid_iff]
        simp only [mkS, hn1, hm1, hb1, show (4 : ℕ) ≠ 2 by decide, ↓reduceIte]
        exact ⟨rfl, rfl, rfl, by omega, by omega, fun _ => by omega,
          fun _ _ => ⟨hblk_c, fun _ => he₀_lt⟩⟩
      have hv18 := hv_mk 18 blk e₀ lo' hi' w' bIdx e₀ (2 ^ bIdx) 18 2 (by decide) (by decide)
        (by decide) (by decide) (by decide)
      refine ⟨hs'_eq.symm ▸ hv',
        (hS_mk 4 blk e₀ lo' hi' w' bIdx e₀ (2 ^ bIdx) 18 2 τ (by decide) hblk_lt.le he₀_lt.le
          (by omega) (by omega) (by omega) (hbIdx_le_bW.trans hbW_le_B) he0_Mhi
          ((Nat.pow_le_pow_right (by omega) hbIdx_le_bW).trans h2bW_le_B)
          (by decide) (by decide) hv').1,
        (hS_mk 18 blk e₀ lo' hi' w' bIdx e₀ (2 ^ bIdx) 18 2 τ (by decide) hblk_lt.le he₀_lt.le
          (by omega) (by omega) (by omega) (hbIdx_le_bW.trans hbW_le_B) he0_Mhi
          ((Nat.pow_le_pow_right (by omega) hbIdx_le_bW).trans h2bW_le_B)
          (by decide) (by decide) hv18).1,
        hs18_eq.symm ▸ hv18⟩
    have h17_4B : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s17, τ, outF⟩ ⟨s4B, τ, outF⟩ 1 Smax Qlen (bW + 1) Pmax := by
      obtain ⟨hst, hnh, hop, hne'⟩ := psDecomp_step17 (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τ) (out := outF) (s := s17) rfl
      exact StepRun.single (by simpa [s17, s4B, mkS, hmhi1] using hst) hnh
        ⟨(hS4A_valid (Nat.zero_le w') le_rfl (by omega)).2.2.1,
          pspace_qInit_zero_le wSpec x _ τ Bmax hB_base
            (Or.inl (hS4A_valid (Nat.zero_le w') le_rfl (by omega)).2.2.2)⟩
        ⟨(hS4B_valid le_rfl (Nat.zero_le _) le_rfl).2.1,
          pspace_qInit_zero_le wSpec x _ τ Bmax hB_base
            (Or.inl (hS4B_valid le_rfl (Nat.zero_le _) le_rfl).1)⟩
        (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne')
    let s18 : PspaceSrchSt := mkS 18 blk e₀ w'' w'' w' bIdx e₀ (2 ^ bIdx) 18 2
    have hbinB : ∃ t ≤ bW + 2,
        StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s4B, τ, outF⟩ ⟨s18, τ, outF⟩ t Smax Qlen (bW + 1) Pmax := by
      have hrun := pspace_run_binSearch (k := k) (spec := spec) (sFn := sFn) wSpec x hm hb R
        τ outF Bmax hB_base s4B rfl hm1 hb1 (Nat.zero_le _)
          (by dsimp [s4B, mkS]; rw [hm1, hb1]; exact (Nat.sub_le _ _).trans_lt hMhi_lt)
          hS4B_valid W''
        (fun {lo' hi'} _ _ _ =>
          searchQueryWeight_compressed_eq (wIn := wSpec.wIn x) hcomp_blk hblk_c
            ({ s4B with lo := lo', hi := hi' }).toQParams rfl
            (by simp [PspaceSrchSt.toQParams_eq, s4B, mkS])
            rfl (Or.inl rfl))
        w'' (Nat.zero_le _) (by dsimp [s4B, mkS]; omega)
        (fun t _ _ => by
          obtain ⟨⟨y0, hy0, hy0w⟩, hle⟩ := minSubsetWeight_spec hne (W := W'')
          rw [hw''_eq] at hy0w hle
          exact ⟨fun ⟨y, hy, hyw⟩ => (hle y hy).trans hyw,
            fun ht => ⟨y0, hy0, hy0w.le.trans ht⟩⟩)
      simpa [s4B, s18, mkS, hm1, hb1, bW, Smax, Qlen, Pmax] using hrun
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
    let s19 (ph lo' idx' acc' : ℕ) : PspaceSrchSt :=
      mkS ph blk e₀ lo' w'' w' idx' acc' (2 ^ bIdx) 18 2
    have hS19_any : ∀ (ph lo' idx' acc' : ℕ) (τ' : Fin cLen → Bool),
        (ph = 19 ∨ ph = 40 ∨ ph = 41 ∨ ph = 15) → lo' ≤ Mhi → idx' ≤ bCat → acc' ≤ Mhi →
        (encPspaceSrchSt (s19 ph lo' idx' acc')).length ≤ Smax ∧
        (encSearchQSt (M.qInit (s19 ph lo' idx' acc', 0))).length ≤ Smax := by
      intro ph lo' idx' acc' τ' hph' hlo' hidx' hacc'
      have hne' : ph ≠ 2 ∧ ph ≠ 4 ∧ ph ≠ 6 ∧ ph ≠ 9 ∧ ph ≠ 13 := by
        rcases hph' with rfl | rfl | rfl | rfl <;> omega
      exact hS_mk ph blk e₀ lo' w'' w' idx' acc' (2 ^ bIdx) 18 2 τ'
        (by rcases hph' with rfl | rfl | rfl | rfl <;> decide) hblk_lt.le he₀_lt.le hlo'
        (by omega) (by omega) ((hidx'.trans hbCat_le_bW).trans hbW_le_B) hacc'
        ((Nat.pow_le_pow_right (by omega) hbIdx_le_bW).trans h2bW_le_B) (by decide) (by decide)
        (hv_mk ph blk e₀ lo' w'' w' idx' acc' (2 ^ bIdx) 18 2 hne'.1 hne'.2.1 hne'.2.2.1
          hne'.2.2.2.1 hne'.2.2.2.2)
    have h18_19 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s18, τ, outF⟩ ⟨s19 19 w'' 0 v₀, τ, outF⟩ 1 Smax Qlen (bW + 1) Pmax := by
      obtain ⟨hst, hnh, hop, hne'⟩ := psDecomp_step18 (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τ) (out := outF) (s := s18) rfl
      exact StepRun.single (by simpa [s18, s19, mkS, hbsh1, hv₀_rec] using hst) hnh
        ⟨(hS4B_valid (Nat.zero_le w'') le_rfl (by omega)).2.2.1,
          pspace_qInit_zero_le wSpec x _ τ Bmax hB_base
            (Or.inl (hS4B_valid (Nat.zero_le w'') le_rfl (by omega)).2.2.2)⟩
        (hS19_any 19 w'' 0 v₀ τ (Or.inl rfl) (by omega) (Nat.zero_le _) hv₀_le_Mhi)
        (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne')
    -- Step 6: `phase 19/40` restores slot `m - 1` when `e₀ < m - 1`, then enters `phase 41`.
    have h19_to_41 : ∃ (t19 : ℕ) (τ1 : Fin cLen → Bool) (lo19 : ℕ),
        t19 ≤ 2 * bCat + 1 ∧ lo19 ≤ Mhi ∧
        StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s19 19 w'' 0 v₀, τ, outF⟩ ⟨s19 41 lo19 0 v₀, τ1, outF⟩
          t19 Smax Qlen (bW + 1) Pmax ∧
        (∀ p : Fin cLen,
          (p.val < blk * srchBlockLen m + (m - 1) * bCat ∨
            blk * srchBlockLen m + (m - 1) * bCat + bCat ≤ p.val) → τ1 p = τ p) ∧
        (e₀ < m - 1 → ∀ j < bCat,
          ∀ h2 : blk * srchBlockLen m + (m - 1) * bCat + j < cLen,
            τ1 ⟨blk * srchBlockLen m + (m - 1) * bCat + j, h2⟩ =
              τ₀ ⟨blk * srchBlockLen m + (m - 1) * bCat + j, h2⟩) := by
      by_cases he₀_last : e₀ < m - 1
      · have hcopy : ∀ j ≤ bCat, ∃ (τj : Fin cLen → Bool) (loj : ℕ), loj ≤ Mhi ∧
            StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
              ⟨s19 19 w'' 0 v₀, τ, outF⟩ ⟨s19 19 loj j v₀, τj, outF⟩
              (2 * j) Smax Qlen (bW + 1) Pmax ∧
            (∀ p : Fin cLen,
              (p.val < blk * srchBlockLen m + (m - 1) * bCat ∨
                blk * srchBlockLen m + (m - 1) * bCat + j ≤ p.val) → τj p = τ p) ∧
            (∀ q < j, ∀ h2 : blk * srchBlockLen m + (m - 1) * bCat + q < cLen,
              τj ⟨blk * srchBlockLen m + (m - 1) * bCat + q, h2⟩ =
                τ₀ ⟨blk * srchBlockLen m + (m - 1) * bCat + q, h2⟩) := by
          intro j hj
          induction j with
          | zero =>
            exact ⟨τ, w'', by omega,
              StepRun.refl (hS19_any 19 w'' 0 v₀ τ (Or.inl rfl) (by omega) (Nat.zero_le _)
                hv₀_le_Mhi),
              fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
          | succ j ihj =>
            obtain ⟨τj, loj, hloj, hrunj, houtj, hinj⟩ := ihj (by omega)
            have hjlt : j < bCat := by omega
            have hsrc : blk * srchBlockLen m + e₀ * bCat + j < cLen :=
              lt_of_lt_of_le (by dsimp only [bCat]; omega) (slot_end_le he₀_lt hblk_c)
            have hdst : blk * srchBlockLen m + (m - 1) * bCat + j < cLen :=
              lt_of_lt_of_le (by dsimp only [bCat]; omega) hlast_end
            have hsrc_lt_dst : blk * srchBlockLen m + e₀ * bCat + j <
                blk * srchBlockLen m + (m - 1) * bCat := by
              have h1 : (e₀ + 1) * bCat ≤ (m - 1) * bCat :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1; omega
            set bit := τj ⟨blk * srchBlockLen m + e₀ * bCat + j, hsrc⟩
            have hbit_eq : bit = τ₀ ⟨blk * srchBlockLen m + (m - 1) * bCat + j, hdst⟩ := by
              dsimp [bit]
              rw [houtj _ (Or.inl hsrc_lt_dst)]
              exact hcomp_blk.2.2.2 he₀_last j hjlt hsrc hdst
            have hstep1 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
                ⟨s19 19 loj j v₀, τj, outF⟩
                ⟨s19 40 (if bit then 1 else 0) j v₀, τj, outF⟩
                1 Smax Qlen (bW + 1) Pmax := by
              obtain ⟨hst, hnh, hop, hne'⟩ := psDecomp_step19_loop (k := k) (spec := spec)
                (mFn := mFn) (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A)
                (qWord := qWord) (inp := enc x) (τ := τj) (out := outF) (s := s19 19 loj j v₀)
                rfl (by simpa [s19, mkS, hm1] using he₀_last)
                (by simpa [s19, mkS, hm1] using hjlt) (by simpa [s19, mkS, hm1] using hsrc)
              have hidx_eq : (⟨blk * srchBlockLen sBase.m + e₀ * srchBCat sBase.m + j,
                  by simpa [hm1] using hsrc⟩ : Fin cLen) =
                  ⟨blk * srchBlockLen m + e₀ * bCat + j, hsrc⟩ := Fin.ext (by simp [hm1, bCat])
              exact StepRun.single (by simpa [s19, mkS, hidx_eq, bit] using hst) hnh
                (hS19_any 19 loj j v₀ τj (Or.inl rfl) hloj (by omega) hv₀_le_Mhi)
                (hS19_any 40 (if bit then 1 else 0) j v₀ τj (Or.inr (Or.inl rfl))
                  (by split_ifs <;> omega) (by omega) hv₀_le_Mhi)
                (fun op h => by
                  rw [hop op h]; simp only [s19, mkS, hm1]
                  exact ⟨hsrc, (le_of_lt hsrc).trans (le_max_right _ _)⟩)
                (fun h => absurd h hne')
            set τj1 := Function.update τj ⟨blk * srchBlockLen m + (m - 1) * bCat + j, hdst⟩ bit
            have hstep2 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
                ⟨s19 40 (if bit then 1 else 0) j v₀, τj, outF⟩
                ⟨s19 19 (if bit then 1 else 0) (j + 1) v₀, τj1, outF⟩
                1 Smax Qlen (bW + 1) Pmax := by
              obtain ⟨hst, hnh, hop, hne'⟩ := psDecomp_step40 (k := k) (spec := spec) (mFn := mFn)
                (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
                (inp := enc x) (τ := τj) (out := outF) (s := s19 40 (if bit then 1 else 0) j v₀)
                rfl (by simpa [s19, mkS, hm1] using hdst)
              have hbdec : decide ((if bit then (1 : ℕ) else 0) = 1) = bit := by cases bit <;> rfl
              have hidx_eq : (⟨blk * srchBlockLen sBase.m + (sBase.m - 1) * srchBCat sBase.m + j,
                  by simpa [hm1] using hdst⟩ : Fin cLen) =
                  ⟨blk * srchBlockLen m + (m - 1) * bCat + j, hdst⟩ :=
                Fin.ext (by simp [hm1, bCat])
              exact StepRun.single (by simpa [s19, mkS, hbdec, hidx_eq, τj1] using hst) hnh
                (hS19_any 40 (if bit then 1 else 0) j v₀ τj (Or.inr (Or.inl rfl))
                  (by split_ifs <;> omega) (by omega) hv₀_le_Mhi)
                (hS19_any 19 (if bit then 1 else 0) (j + 1) v₀ τj1 (Or.inl rfl)
                  (by split_ifs <;> omega) hj hv₀_le_Mhi)
                (fun op h => by
                  rw [hop op h]; simp only [s19, mkS, hm1]
                  exact ⟨hdst, (le_of_lt hdst).trans (le_max_right _ _)⟩)
                (fun h => absurd h hne')
            refine ⟨τj1, if bit then 1 else 0, by split_ifs <;> omega,
              by simpa [Nat.mul_succ, Nat.add_assoc] using (hrunj.trans hstep1).trans hstep2,
              fun p hp => ?_, fun q hq h2 => ?_⟩
            · have hne : p ≠ ⟨blk * srchBlockLen m + (m - 1) * bCat + j, hdst⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              dsimp only [τj1]; rw [Function.update_of_ne hne]; exact houtj p (by omega)
            · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hlt' | rfl
              · have hne : (⟨blk * srchBlockLen m + (m - 1) * bCat + q, h2⟩ : Fin cLen) ≠
                    ⟨blk * srchBlockLen m + (m - 1) * bCat + j, hdst⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                dsimp only [τj1]; rw [Function.update_of_ne hne]; exact hinj q hlt' h2
              · simp [τj1, hbit_eq]
        obtain ⟨τ1, lo19, hlo19, hrun19, hout19, hin19⟩ := hcopy bCat le_rfl
        have hexit : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
            ⟨s19 19 lo19 bCat v₀, τ1, outF⟩ ⟨s19 41 lo19 0 v₀, τ1, outF⟩
            1 Smax Qlen (bW + 1) Pmax := by
          obtain ⟨hst, hnh, hop, hne'⟩ := psDecomp_step19_exit (k := k) (spec := spec) (mFn := mFn)
            (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
            (inp := enc x) (τ := τ1) (out := outF) (s := s19 19 lo19 bCat v₀) rfl
            (fun h => Nat.lt_irrefl bCat (by simpa [s19, mkS, hm1, bCat] using h.2))
          exact StepRun.single hst hnh
            (hS19_any 19 lo19 bCat v₀ τ1 (Or.inl rfl) hlo19 le_rfl hv₀_le_Mhi)
            (hS19_any 41 lo19 0 v₀ τ1 (Or.inr (Or.inr (Or.inl rfl))) hlo19 (Nat.zero_le _)
              hv₀_le_Mhi)
            (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne')
        exact ⟨2 * bCat + 1, τ1, lo19, le_rfl, hlo19, hrun19.trans hexit, hout19, fun _ => hin19⟩
      · have hexit : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
            ⟨s19 19 w'' 0 v₀, τ, outF⟩ ⟨s19 41 w'' 0 v₀, τ, outF⟩
            1 Smax Qlen (bW + 1) Pmax := by
          obtain ⟨hst, hnh, hop, hne'⟩ := psDecomp_step19_exit (k := k) (spec := spec) (mFn := mFn)
            (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
            (inp := enc x) (τ := τ) (out := outF) (s := s19 19 w'' 0 v₀) rfl
            (fun h => he₀_last (by simpa [s19, mkS, hm1] using h.1))
          exact StepRun.single hst hnh
            (hS19_any 19 w'' 0 v₀ τ (Or.inl rfl) (by omega) (Nat.zero_le _) hv₀_le_Mhi)
            (hS19_any 41 w'' 0 v₀ τ (Or.inr (Or.inr (Or.inl rfl))) (by omega) (Nat.zero_le _)
              hv₀_le_Mhi)
            (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne')
        exact ⟨1, τ, w'', by omega, by omega, hexit, fun _ _ => rfl, fun h => absurd h he₀_last⟩
    obtain ⟨t19, τ1, lo19, ht19, hlo19, hrun19, hout19, hin19⟩ := h19_to_41
    -- Step 7: `phase 41` writes `bCat` bits of `v₀` into slot `e₀`, restoring block `blk`!
    have h41_loop : ∀ j ≤ bCat, ∃ τj : Fin cLen → Bool,
        StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s19 41 lo19 0 v₀, τ1, outF⟩ ⟨s19 41 lo19 j (v₀ / 2 ^ j), τj, outF⟩
          j Smax Qlen (bW + 1) Pmax ∧
        (∀ p : Fin cLen,
          (p.val < blk * srchBlockLen m + e₀ * bCat ∨
            blk * srchBlockLen m + e₀ * bCat + j ≤ p.val) → τj p = τ1 p) ∧
        (∀ q < j, ∀ h1 : blk * srchBlockLen m + e₀ * bCat + q < cLen,
          τj ⟨blk * srchBlockLen m + e₀ * bCat + q, h1⟩ =
            τ₀ ⟨blk * srchBlockLen m + e₀ * bCat + q, h1⟩) := by
      intro j hj
      induction j with
      | zero =>
        exact ⟨τ1, by simpa using StepRun.refl (hS19_any 41 lo19 0 v₀ τ1
            (Or.inr (Or.inr (Or.inl rfl))) hlo19 (Nat.zero_le _) hv₀_le_Mhi),
          fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ j ihj =>
        obtain ⟨τj, hrunj, houtj, hinj⟩ := ihj (by omega)
        have hjlt : j < bCat := by omega
        have hdst : blk * srchBlockLen m + e₀ * bCat + j < cLen :=
          lt_of_lt_of_le (by dsimp only [bCat]; omega) (slot_end_le he₀_lt hblk_c)
        have hbit_eq : decide (v₀ / 2 ^ j % 2 = 1) =
            τ₀ ⟨blk * srchBlockLen m + e₀ * bCat + j, hdst⟩ := by
          rw [← Nat.testBit_eq_decide_div_mod_eq]
          exact testBit_readCatNat τ₀ _ bCat j hjlt (slot_end_le he₀_lt hblk_c)
        set τj1 := Function.update τj ⟨blk * srchBlockLen m + e₀ * bCat + j, hdst⟩
          (decide (v₀ / 2 ^ j % 2 = 1))
        have hstep : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
            ⟨s19 41 lo19 j (v₀ / 2 ^ j), τj, outF⟩
            ⟨s19 41 lo19 (j + 1) (v₀ / 2 ^ (j + 1)), τj1, outF⟩
            1 Smax Qlen (bW + 1) Pmax := by
          obtain ⟨hst, hnh, hop, hne'⟩ := psDecomp_step41_loop (k := k) (spec := spec) (mFn := mFn)
            (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
            (inp := enc x) (τ := τj) (out := outF) (s := s19 41 lo19 j (v₀ / 2 ^ j)) rfl
            (by simpa [s19, mkS, hm1] using hjlt) (by simpa [s19, mkS, hm1] using hdst)
          have hidx_eq : (⟨blk * srchBlockLen sBase.m + e₀ * srchBCat sBase.m + j,
              by simpa [hm1] using hdst⟩ : Fin cLen) =
              ⟨blk * srchBlockLen m + e₀ * bCat + j, hdst⟩ := Fin.ext (by simp [hm1, bCat])
          exact StepRun.single (by
            simpa [s19, mkS, hidx_eq, τj1, Nat.div_div_eq_div_mul, ← pow_succ] using hst) hnh
            (hS19_any 41 lo19 j (v₀ / 2 ^ j) τj (Or.inr (Or.inr (Or.inl rfl))) hlo19 (by omega)
              ((Nat.div_le_self _ _).trans hv₀_le_Mhi))
            (hS19_any 41 lo19 (j + 1) (v₀ / 2 ^ (j + 1)) τj1 (Or.inr (Or.inr (Or.inl rfl)))
              hlo19 hj ((Nat.div_le_self _ _).trans hv₀_le_Mhi))
            (fun op h => by
              rw [hop op h]; simp only [s19, mkS, hm1]
              exact ⟨hdst, (le_of_lt hdst).trans (le_max_right _ _)⟩)
            (fun h => absurd h hne')
        refine ⟨τj1, hrunj.trans hstep, fun p hp => ?_, fun q hq h1 => ?_⟩
        · have hne : p ≠ ⟨blk * srchBlockLen m + e₀ * bCat + j, hdst⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          dsimp only [τj1]; rw [Function.update_of_ne hne]; exact houtj p (by omega)
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hlt' | rfl
          · have hne : (⟨blk * srchBlockLen m + e₀ * bCat + q, h1⟩ : Fin cLen) ≠
                ⟨blk * srchBlockLen m + e₀ * bCat + j, hdst⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            dsimp only [τj1]; rw [Function.update_of_ne hne]; exact hinj q hlt' h1
          · simp [τj1, hbit_eq]
    obtain ⟨τ2, hrun41, hout41, hin41⟩ := h41_loop bCat le_rfl
    let sNext15 : PspaceSrchSt := s19 15 lo19 bCat (v₀ / 2 ^ bCat)
    have h41_exit : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s19 41 lo19 bCat (v₀ / 2 ^ bCat), τ2, outF⟩ ⟨sNext15, τ2, outF⟩
        1 Smax Qlen (bW + 1) Pmax := by
      obtain ⟨hst, hnh, hop, hne'⟩ := psDecomp_step41_exit (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τ2) (out := outF) (s := s19 41 lo19 bCat (v₀ / 2 ^ bCat)) rfl
        (by simp [s19, mkS, hm1, bCat])
      exact StepRun.single hst hnh
        (hS19_any 41 lo19 bCat (v₀ / 2 ^ bCat) τ2 (Or.inr (Or.inr (Or.inl rfl))) hlo19 le_rfl
          ((Nat.div_le_self _ _).trans hv₀_le_Mhi))
        (hS19_any 15 lo19 bCat (v₀ / 2 ^ bCat) τ2 (Or.inr (Or.inr (Or.inr rfl))) hlo19 le_rfl
          ((Nat.div_le_self _ _).trans hv₀_le_Mhi))
        (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne')
    -- Verify `CompInvN N ... blk τ2 eArr`!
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
      rw [hout41 p h1, hout19 p h2]
    have hinv_next : CompInvN N F (wSpec.wIn x) τ₀ blk τ2 eArr := by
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
          · simp only [hs1]; exact hin41 r hr_lt _
          · by_cases hs2 : slot = m - 1
            · simp only [hs2]
              have he₀_last : e₀ < m - 1 := by omega
              have hne41 : blk * srchBlockLen m + (m - 1) * bCat + r <
                    blk * srchBlockLen m + e₀ * bCat ∨
                  blk * srchBlockLen m + e₀ * bCat + bCat ≤
                    blk * srchBlockLen m + (m - 1) * bCat + r := by
                right
                have h1 : (e₀ + 1) * bCat ≤ (m - 1) * bCat :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at h1; omega
              rw [hout41 _ hne41]; exact hin19 he₀_last r hr_lt _
            · have hne41 : blk * srchBlockLen m + slot * bCat + r <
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
              rw [hout41 _ hne41, hout19 _ hne19]
              exact hcomp_blk.2.2.1 slot hslot_lt hs1 hs2 r hr_lt _
        · rw [hout_blk p (Or.inr (le_trans (Nat.mul_le_mul_right _ hgt) hp1))]
          exact hbeq_all j (by omega) hj2 p hp1 hp2
      · intro p hp
        rw [hout_blk p (Or.inr (le_trans (Nat.mul_le_mul_right _ hblk_le) hp))]
        exact htail_all p hp
    have hstep_one := ((((((((h15_16.trans (h16_loop bIdx le_rfl)).trans h16_exit).trans
      hrunA).trans h17_4B).trans hrunB).trans h18_19).trans hrun19).trans hrun41).trans h41_exit
    obtain ⟨tRest, htRest, sEnd, hEnd99, hrunRest⟩ :=
      ih τ2 eArr outF sNext15 rfl hn1 hm1 hb1 hs1 hmhi1 hbsh1 hbst1 rfl he₀_lt.le hlo19
        (show sNext15.hi ≤ Mhi by dsimp only [sNext15, s19, mkS]; omega)
        (show sNext15.w0 ≤ Mhi by dsimp only [sNext15, s19, mkS]; omega)
        (hbCat_le_bW.trans hbW_le_B) ((Nat.div_le_self _ _).trans hv₀_le_Mhi)
        ((Nat.pow_le_pow_right (by omega) hbIdx_le_bW).trans h2bW_le_B)
        (show sNext15.retPhase ≤ 99 by dsimp only [sNext15, s19, mkS]; decide)
        (show sNext15.qMode ≤ 5 by dsimp only [sNext15, s19, mkS]; decide) htm1 hinv_next
    refine ⟨_, ?_, sEnd, hEnd99, hstep_one.trans hrunRest⟩
    rw [Nat.succ_mul]; omega

end

end Papers.arxiv_2512_09374
