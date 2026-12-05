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

public import Papers.arxiv_2512_09374.SearchToDecisionCompress
public import Papers.arxiv_2512_09374.CatalyticSearch
import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `PSPACE` Verifier TM Simulation Trace (`phases 20..29`)

Proves `pspace_run_tm`: simulates a `k`-tape `PSPACE` verifier `tm` on
`frame (enc x) ++ List.ofFn y` inside VRAM bits `2 * m .. 2 * m + 2 * k * (2 * s + 1) - 1`,
preserving `CompInvN N` and VRAM bits `0 .. 2 * m - 1` (`y` and `yBest`).
-/

namespace Papers.arxiv_2512_09374

public section

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. Packing, Frame-Indexing, and Binary-Enumeration Helpers -/

section BruteForceHelpers

theorem packBase_update {k r : ℕ} (f : Fin k → ℕ) (t : Fin k) (v : ℕ) :
    packBase r f - f t * r ^ t.val + v * r ^ t.val = packBase r (Function.update f t v) := by
  dsimp only [packBase_eq]
  have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin k => f i * r ^ i.val) (Finset.mem_univ t)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun i : Fin k => Function.update f t v i * r ^ i.val) (Finset.mem_univ t)
  have hrest : ∑ i ∈ Finset.univ.erase t, Function.update f t v i * r ^ i.val =
      ∑ i ∈ Finset.univ.erase t, f i * r ^ i.val :=
    Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [← h1, ← h2, hrest, Function.update_self]
  omega

theorem packBase_const_step (j c W : ℕ) :
    (∑ i : Fin j, c * W ^ i.val) * W + c = ∑ i : Fin (j + 1), c * W ^ i.val := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc]
  rw [Finset.sum_mul, add_comm]

theorem frame_getElem_lt (w : List Bool) (p : ℕ) (hp : p < 2 * w.length) :
    (frame w)[p]'(by rw [length_frame]; omega) =
      if p % 2 = 0 then true else w[p / 2]'(by omega) := by
  induction w generalizing p with
  | nil => simp at hp
  | cons b ws ih =>
    rcases p with _ | _ | p'
    · simp [frame_cons]
    · simp [frame_cons]
    · have hp' : p' < 2 * ws.length := by simp at hp; omega
      have hmod : (p' + 2) % 2 = p' % 2 := by omega
      have hdiv : (p' + 2) / 2 = p' / 2 + 1 := by omega
      have hstep : (frame (b :: ws))[p' + 2]'(by rw [length_frame]; omega) =
          (frame ws)[p']'(by rw [length_frame]; omega) := by
        simp [frame_cons]
      rw [hstep, ih p' hp']
      simp only [hmod]
      split_ifs with h0
      · rfl
      · simp [hdiv]

theorem frame_getElem_end (w : List Bool) :
    (frame w)[2 * w.length]'(by rw [length_frame]; omega) = false := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
    have hstep : (frame (b :: ws))[2 * (b :: ws).length]'(by rw [length_frame]; omega) =
        (frame ws)[2 * ws.length]'(by rw [length_frame]; omega) := by
      simp [frame_cons, Nat.mul_succ]
    rw [hstep, ih]

theorem vram_pos_ne {m a b : ℕ} (hm : 0 < m) (hab : a ≠ b) :
    srchVramPos m a ≠ srchVramPos m b := by
  intro heq
  dsimp only [srchVramPos_eq] at heq
  have hbl : 0 < srchBlockLen m := by
    dsimp only [srchBlockLen_eq, srchBCat_eq, srchBIdx_eq]; exact Nat.mul_pos hm (by omega)
  have hmul : a * srchBlockLen m = b * srchBlockLen m := by omega
  exact hab (Nat.eq_of_mul_eq_mul_right hbl hmul)

theorem vram_tm_lt_N {k m sVal : ℕ} (t : Fin k) (p : Fin (2 * sVal + 1)) (b : ℕ)
    (hb : b < 2) :
    2 * m + 2 * (t.val * (2 * sVal + 1) + p.val) + b < pspaceNBlks k m sVal := by
  dsimp only [pspaceNBlks_eq]
  have h1 : t.val * (2 * sVal + 1) + p.val + 1 ≤ k * (2 * sVal + 1) := by
    have := Nat.mul_le_mul_right (2 * sVal + 1) t.isLt
    rw [Nat.succ_mul] at this; omega
  have h2 := Nat.mul_le_mul_left 2 h1
  rw [← mul_assoc] at h2
  omega

/-- Catalytic VRAM bits `2 * m .. 2 * m + 2 * k * W - 1` faithfully store all work-tape cells of
`cfg` inside the window `[-sVal, sVal]` (shifted by `+ sVal`). -/
@[expose] def TmTapeMatch {k cLen : ℕ} {State : Type} {inp : List Bool}
    (m sVal : ℕ) (cfg : Cfg k Bool State inp) (τ : Fin cLen → Bool)
    (hc : pspaceNBlks k m sVal * srchBlockLen m ≤ cLen) (hm_pos : 0 < m) : Prop :=
  ∀ (t : Fin k) (p : Fin (2 * sVal + 1)),
    let idx0 := 2 * m + 2 * (t.val * (2 * sVal + 1) + p.val)
    let h0 : srchVramPos m idx0 < cLen :=
      lt_of_lt_of_le (srchVramPos_lt hm_pos (vram_tm_lt_N t p 0 (by omega))) hc
    let h1 : srchVramPos m (idx0 + 1) < cLen :=
      lt_of_lt_of_le (srchVramPos_lt hm_pos (vram_tm_lt_N t p 1 (by omega))) hc
    (if τ ⟨srchVramPos m idx0, h0⟩ then some (τ ⟨srchVramPos m (idx0 + 1), h1⟩) else none) =
      cfg.workTapes t ((p.val : ℤ) - (sVal : ℤ))

theorem cellSym_eq_encOptBool (b0 b1 : Bool) :
    (if (if b0 then (1 : ℕ) else 0) = 0 then 0 else if (if b1 then (1 : ℕ) else 0) = 0 then 1
      else 2) = encOptBool (if b0 then some b1 else none) := by
  cases b0 <;> cases b1 <;> rfl

theorem pspaceBmax_bounds (k nSt n m bIn sVal cLen : ℕ) :
    let Bmax := pspaceBmax k nSt n m bIn sVal cLen
    let W := 2 * sVal + 1
    cLen ≤ Bmax ∧ 100 ≤ Bmax ∧ nSt ≤ Bmax ∧ 2 * n + 2 + m ≤ Bmax ∧
    4 ^ k ≤ Bmax ∧ W ^ k ≤ Bmax ∧ W ≤ Bmax ∧ k ≤ Bmax ∧ 3 ^ k ≤ Bmax := by
  intro Bmax W
  have h4k : 4 ^ k ≤ Bmax :=
    (((le_max_left (4 ^ k) _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  exact ⟨((le_max_right n cLen).trans (le_max_left _ _)).trans (le_max_left _ _),
    ((le_max_right (2 ^ srchBFn m bIn) 100).trans (le_max_right _ _)).trans (le_max_left _ _),
    ((le_max_left nSt _).trans (le_max_left _ _)).trans (le_max_right _ _),
    ((le_max_right nSt _).trans (le_max_left _ _)).trans (le_max_right _ _),
    h4k,
    (((le_max_right (4 ^ k) (W ^ k)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _),
    (((le_max_left W (k + 1)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _),
    (Nat.le_succ k).trans
      ((((le_max_right W (k + 1)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)),
    (Nat.pow_le_pow_left (by omega) k).trans h4k⟩

theorem encTmOut_le_three (out : List Bool) : encTmOut out ≤ 3 := by
  cases out with
  | nil => decide
  | cons a l =>
    cases l with
    | nil => cases a <;> decide
    | cons _ _ => exact (encTmOut_cons_cons _ _ _).le

end BruteForceHelpers

/-! ### 2. Single-Step Lemmas for Phases `20..28` -/

section BruteForceSteps

variable {k : ℕ} {spec : PspaceTmSpec k} {mFn bInFn sFn : ℕ → ℕ}
  {bitPos : ℕ × ℕ × ℕ → Option ℕ} {A : Set (List Bool)} {cLen : ℕ}
  {qWord : PspaceSrchSt → (Fin cLen → Bool) → List Bool}
  {inp : List Bool} {s : PspaceSrchSt} {τ : Fin cLen → Bool} {out : List Bool}

theorem psBF_step20_loop (hph : s.phase = 20)
    (hk : s.idx < 2 * k * (2 * s.sVal + 1))
    (haddr : srchVramPos s.m (2 * s.m + s.idx) < cLen) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with idx := s.idx + 1 },
        Function.update τ ⟨srchVramPos s.m (2 * s.m + s.idx), haddr⟩ false, out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op → op = CatOp.writeCat (srchVramPos s.m (2 * s.m + s.idx)) false) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq, haddr]

theorem psBF_step20_exit (hph : s.phase = 20)
    (hk : ¬ s.idx < 2 * k * (2 * s.sVal + 1)) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 21, tIdx := 0, headPack := 0 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq]

theorem psBF_step21_loop (hph : s.phase = 21) (hk : s.tIdx < k) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with headPack := s.headPack * (2 * s.sVal + 1) + s.sVal, tIdx := s.tIdx + 1 },
        τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq]

theorem psBF_step21_exit (hph : s.phase = 21) (hk : ¬ s.tIdx < k) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 22, tmSt := spec.q0, tmInPos := 1, tmOut := 0 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq]

theorem psBF_step22_halt (hph : s.phase = 22) (hst : s.tmSt = spec.nSt) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 30, e := 0, acc := 0 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hst,
    execCatOpSem_eq]

theorem psBF_step23_loop (hph : s.phase = 23) (hk : s.tIdx < k)
    (haddr : srchVramPos s.m
      (2 * s.m + 2 * (s.tIdx * (2 * s.sVal + 1) + (s.headPack / s.powW) % (2 * s.sVal + 1))) <
        cLen) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    let pos := (s.headPack / s.powW) % (2 * s.sVal + 1)
    let rb : ℕ := if τ ⟨srchVramPos s.m (2 * s.m + 2 * (s.tIdx * (2 * s.sVal + 1) + pos)), haddr⟩
      then 1 else 0
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 24, lo := rb }, τ, out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op →
      op = CatOp.readCat (srchVramPos s.m (2 * s.m + 2 * (s.tIdx * (2 * s.sVal + 1) + pos)))) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq, haddr]

theorem psBF_step23_exit (hph : s.phase = 23) (hk : ¬ s.tIdx < k) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    let key := (s.tmSt * 3 + s.inSym) * 3 ^ k + s.symPack
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with
          phase := 28,
          tmSt := spec.trNextSt key,
          tmInPos := moveInPosNat (2 * s.n + 1 + s.m) s.tmInPos (spec.trInDir key),
          tmOut := updateTmOut s.tmOut (spec.trOut key),
          wPack := spec.trWritePack key,
          dPack := spec.trDirPack key,
          tIdx := 0, powW := 1 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq]

theorem psBF_step24 (hph : s.phase = 24)
    (haddr : srchVramPos s.m
      (2 * s.m + 2 * (s.tIdx * (2 * s.sVal + 1) + (s.headPack / s.powW) % (2 * s.sVal + 1)) + 1) <
        cLen) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    let pos := (s.headPack / s.powW) % (2 * s.sVal + 1)
    let rb : ℕ :=
      if τ ⟨srchVramPos s.m (2 * s.m + 2 * (s.tIdx * (2 * s.sVal + 1) + pos) + 1), haddr⟩
      then 1 else 0
    let cellSym := if s.lo = 0 then 0 else if rb = 0 then 1 else 2
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with
          phase := 23,
          symPack := s.symPack + cellSym * s.pow2,
          tIdx := s.tIdx + 1,
          pow2 := 3 * s.pow2,
          powW := s.powW * (2 * s.sVal + 1) }, τ, out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op →
      op = CatOp.readCat
        (srchVramPos s.m (2 * s.m + 2 * (s.tIdx * (2 * s.sVal + 1) + pos) + 1))) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph,
    execCatOpSem_eq, haddr]

theorem psBF_step28_exit (hph : s.phase = 28) (hk : ¬ s.tIdx < k) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 22 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq]

end BruteForceSteps

/-! ### 3. Modular `PSPACE` Verifier Simulation Trace (`phase 20 -> 22 -> 30`) -/

section TmSimTrace

theorem pspace_run_tm_init {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (eSt : State ≃ Fin (Nat.card State))
    {mFn bInFn sFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (x : α) {cLen : ℕ}
    (hcLen : pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length) *
      srchBlockLen (mFn (enc x).length) ≤ cLen)
    (τ₀ τ : Fin cLen → Bool) (eArr : ℕ → ℕ)
    (hm_pos : 0 < mFn (enc x).length) (y : Fin (mFn (enc x).length) → Bool)
    (hinv : CompInvN (pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length))
      {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)} (wSpec.wIn x) τ₀
      (pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length)) τ eArr)
    (s20 : PspaceSrchSt)
    (hph : s20.phase = 20) (hn1 : s20.n = (enc x).length) (hm1 : s20.m = mFn (enc x).length)
    (hb1 : s20.bIn = bInFn (enc x).length) (hs1 : s20.sVal = sFn (enc x).length)
    (hmhi1 : s20.mhi = 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hbsh1 : s20.bShiftPow = 2 ^ srchBShift (mFn (enc x).length))
    (hbst1 : s20.bStep = 2 ^ (bInFn (enc x).length + srchBIdx (mFn (enc x).length)))
    (hblk1 : s20.blk = pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length))
    (he1 : s20.e ≤ mFn (enc x).length)
    (hlo1 : s20.lo ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hhi1 : s20.hi ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hw01 : s20.w0 ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hidx1 : s20.idx = 0)
    (hacc1 : s20.acc ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hpow1 : s20.pow2 ≤ pspaceBmax k (pspaceTmSpecOf tm eSt).nSt (enc x).length
      (mFn (enc x).length) (bInFn (enc x).length) (sFn (enc x).length) cLen)
    (hret1 : s20.retPhase ≤ 99) (hqm1 : s20.qMode ≤ 5)
    (htm1 : PspaceTmRegsLe s20 (pspaceBmax k (pspaceTmSpecOf tm eSt).nSt (enc x).length
      (mFn (enc x).length) (bInFn (enc x).length) (sFn (enc x).length) cLen)) :
    let spec := pspaceTmSpecOf tm eSt
    let n := (enc x).length
    let m := mFn n
    let bIn := bInFn n
    let bW := srchBFn m bIn
    let sVal := sFn n
    let W := 2 * sVal + 1
    let N := pspaceNBlks k m sVal
    let Bmax := pspaceBmax k spec.nSt n m bIn sVal cLen
    let Smax := 60 * (Nat.log2 Bmax + 1) + 30
    let Qlen := n + m * bW + bW
    let Pmax := max n cLen
    let M := pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let qWord := fun s τ' => searchQWord wSpec x s.toQParams τ'
    let inp := encPair enc encBits (x, List.ofFn y)
    ∃ (tInit : ℕ) (s22 : PspaceSrchSt) (τInit : Fin cLen → Bool),
      s22.phase = 22 ∧ s22.n = n ∧ s22.m = m ∧ s22.bIn = bIn ∧ s22.sVal = sVal ∧
      s22.mhi = 2 ^ srchEHi m bIn ∧ s22.bShiftPow = 2 ^ srchBShift m ∧
      s22.bStep = 2 ^ (bIn + srchBIdx m) ∧ s22.blk = N ∧ s22.e ≤ m ∧
      s22.lo ≤ 2 ^ srchEHi m bIn ∧ s22.hi = s20.hi ∧ s22.w0 = s20.w0 ∧
      s22.idx ≤ Bmax ∧ s22.acc ≤ 2 ^ srchEHi m bIn ∧ s22.pow2 ≤ Bmax ∧
      s22.retPhase = s20.retPhase ∧ s22.qMode = s20.qMode ∧
      s22.hasBest = s20.hasBest ∧ s22.bestW = s20.bestW ∧
      s22.tmSt = (eSt tm.q₀).val ∧ s22.tmInPos = (tm.runFrom (tm.initCfg inp) 0).inputPos.val ∧
      s22.tmOut = encTmOut (tm.runFrom (tm.initCfg inp) 0).output ∧
      s22.headPack = packBase W (fun t : Fin k =>
        ((tm.runFrom (tm.initCfg inp) 0).workTapePos t + (sVal : ℤ)).toNat) ∧
      PspaceTmRegsLe s22 Bmax ∧
      CompInvN N {z : Fin m → Bool | R (x, List.ofFn z)} (wSpec.wIn x) τ₀ N τInit eArr ∧
      (∀ v (hv : v < 2 * m),
        τInit ⟨srchVramPos m v,
          lt_of_lt_of_le (srchVramPos_lt hm_pos (by change v < 2 * m + 2 * k * W; omega)) hcLen⟩ =
        τ ⟨srchVramPos m v,
          lt_of_lt_of_le (srchVramPos_lt hm_pos (by change v < 2 * m + 2 * k * W; omega)) hcLen⟩) ∧
      TmTapeMatch m sVal (tm.runFrom (tm.initCfg inp) 0) τInit hcLen hm_pos ∧
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s20, τ, []⟩ ⟨s22, τInit, []⟩ tInit Smax Qlen (bW + 1) Pmax := by
  classical
  intro spec n m bIn bW sVal W N Bmax Smax Qlen Pmax M A qWord inp
  set Mhi := 2 ^ srchEHi m bIn
  have hbl_pos : 1 ≤ srchBlockLen m := by
    dsimp only [srchBlockLen_eq, srchBCat_eq, srchBIdx_eq]; exact Nat.mul_pos hm_pos (by omega)
  have hN_eq : N = 2 * m + 2 * k * W := rfl
  have hN_le_cLen : N ≤ cLen := (Nat.le_mul_of_pos_right N hbl_pos).trans hcLen
  obtain ⟨hcLen_B, h100_le_B, hnSt_le_B, _, _, hWk_le_B, _, hk_le_B, _⟩ :=
    pspaceBmax_bounds k spec.nSt n m bIn sVal cLen
  have hN_le_B : N ≤ Bmax := hN_le_cLen.trans hcLen_B
  have h2kW_le_B : 2 * k * W ≤ Bmax := by omega
  have hW_pos : 0 < W := by dsimp only [W]; omega
  have hS_gen : ∀ (s' : PspaceSrchSt) (τ' : Fin cLen → Bool),
      s'.phase ∈ ({20, 21, 22} : Set ℕ) →
      s'.n = n → s'.m = m → s'.bIn = bIn → s'.sVal = sVal →
      s'.mhi = Mhi → s'.bShiftPow = 2 ^ srchBShift m → s'.bStep = 2 ^ (bIn + srchBIdx m) →
      s'.blk = N → s'.e ≤ m → s'.lo ≤ Mhi → s'.hi ≤ Mhi → s'.w0 ≤ Mhi →
      s'.idx ≤ Bmax → s'.acc ≤ Mhi → s'.pow2 ≤ Bmax → s'.retPhase ≤ 99 → s'.qMode ≤ 5 →
      PspaceTmRegsLe s' Bmax →
      (encPspaceSrchSt s').length ≤ Smax ∧ (encSearchQSt (M.qInit (s', 0))).length ≤ Smax := by
    intro s' τ' hph' hn' hm' hb' hs' hmhi' hbsh' hbst' hblk' he' hlo' hhi' hw0' hidx' hacc' hpow'
      hret' hqm' htm'
    have hph_le : s'.phase ≤ 99 := by rcases hph' with h | h | h <;> rw [h] <;> decide
    have hv' : s'.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen :=
      pspace_hv_def x s' hn' hm' hb'
        (by rcases hph' with h | h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h | h <;> rw [h] <;> decide)
    exact pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x s' τ' hph_le hn' hm' hb' hs'
      hmhi'.le hbsh'.le hbst'.le (hblk'.symm ▸ hN_le_cLen) he' hlo' hhi' hw0' hidx' hacc' hpow'
      hret' hqm' htm' hv'
  have h20_loop : ∀ j (hj : j ≤ 2 * k * W), ∃ τj : Fin cLen → Bool,
      CompInvN N {z : Fin m → Bool | R (x, List.ofFn z)} (wSpec.wIn x) τ₀ N τj eArr ∧
      (∀ v (hv : v < 2 * m),
        τj ⟨srchVramPos m v,
          lt_of_lt_of_le (srchVramPos_lt hm_pos (by change v < 2 * m + 2 * k * W; omega)) hcLen⟩ =
        τ ⟨srchVramPos m v,
          lt_of_lt_of_le (srchVramPos_lt hm_pos (by change v < 2 * m + 2 * k * W; omega)) hcLen⟩) ∧
      (∀ q (hq : q < j),
        τj ⟨srchVramPos m (2 * m + q),
          lt_of_lt_of_le (srchVramPos_lt hm_pos
            (by change 2 * m + q < 2 * m + 2 * k * W; omega))
            hcLen⟩ = false) ∧
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s20, τ, []⟩ ⟨{ s20 with idx := j }, τj, []⟩ j Smax Qlen (bW + 1) Pmax := by
    intro j hj
    induction j with
    | zero =>
      have h20eq : { s20 with idx := 0 } = s20 := by cases s20; dsimp at hidx1; subst hidx1; rfl
      rw [h20eq]
      exact ⟨τ, hinv, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        StepRun.refl (hS_gen s20 τ (by simp [hph]) hn1 hm1 hb1 hs1 hmhi1 hbsh1 hbst1 hblk1 he1
          hlo1 hhi1 hw01 (hidx1 ▸ Nat.zero_le _) hacc1 hpow1 hret1 hqm1 htm1)⟩
    | succ j ih =>
      obtain ⟨τj, hinvj, hvj, hclrj, hrunj⟩ := ih (by omega)
      have hjlt : j < 2 * k * W := by omega
      have hv_lt_N : 2 * m + j < N := by rw [hN_eq]; omega
      have haddr : srchVramPos m (2 * m + j) < cLen :=
        lt_of_lt_of_le (srchVramPos_lt hm_pos hv_lt_N) hcLen
      obtain ⟨hst, hnh, hop, hne'⟩ := psBF_step20_loop (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τj) (out := []) (s := { s20 with idx := j }) hph
        (by simpa [hs1, W] using hjlt) (by simpa [hm1] using haddr)
      set τj1 := Function.update τj ⟨srchVramPos m (2 * m + j), haddr⟩ false
      have hidx_eq : (⟨srchVramPos s20.m (2 * s20.m + j), by simpa [hm1] using haddr⟩ : Fin cLen) =
          ⟨srchVramPos m (2 * m + j), haddr⟩ := Fin.ext (by dsimp only [m, n]; rw [hm1])
      have hstep1 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨{ s20 with idx := j }, τj, []⟩ ⟨{ s20 with idx := j + 1 }, τj1, []⟩
          1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by simpa [hidx_eq, τj1] using hst) hnh
          (hS_gen _ τj (by simp [hph]) hn1 hm1 hb1 hs1 hmhi1 hbsh1 hbst1 hblk1 he1 hlo1 hhi1 hw01
            (by dsimp; omega) hacc1 hpow1 hret1 hqm1 htm1)
          (hS_gen _ τj1 (by simp [hph]) hn1 hm1 hb1 hs1 hmhi1 hbsh1 hbst1 hblk1 he1 hlo1 hhi1 hw01
            (by dsimp; omega) hacc1 hpow1 hret1 hqm1 htm1)
          (fun op h => by
            rw [hop op h]; simp only [hm1]
            exact ⟨haddr, (le_of_lt haddr).trans (le_max_right _ _)⟩)
          (fun h => absurd h hne')
      refine ⟨τj1, compInvN_update_vram hm_pos hinvj (2 * m + j) hv_lt_N haddr false,
        fun v hv => ?_, fun q hq => ?_, hrunj.trans hstep1⟩
      · have hne : (⟨srchVramPos m v,
            lt_of_lt_of_le (srchVramPos_lt hm_pos (by change v < 2 * m + 2 * k * W; omega))
              hcLen⟩ : Fin cLen) ≠ ⟨srchVramPos m (2 * m + j), haddr⟩ := fun h =>
          vram_pos_ne hm_pos (by omega) (congrArg Fin.val h)
        dsimp only [τj1]; rw [Function.update_of_ne hne]; exact hvj v hv
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hlt' | rfl
        · have hne : (⟨srchVramPos m (2 * m + q),
              lt_of_lt_of_le (srchVramPos_lt hm_pos
                (by dsimp only [pspaceNBlks_eq]; dsimp only [m, n, W, sVal] at *; omega))
                hcLen⟩ : Fin cLen) ≠ ⟨srchVramPos m (2 * m + j), haddr⟩ := fun h =>
            vram_pos_ne hm_pos (by omega) (congrArg Fin.val h)
          dsimp only [τj1]; rw [Function.update_of_ne hne]; exact hclrj q hlt'
        · simp [τj1]
  obtain ⟨τInit, hinvInit, hvInit, hclrInit, hrun20⟩ := h20_loop (2 * k * W) le_rfl
  let s21 (j : ℕ) : PspaceSrchSt :=
    { s20 with
      phase := 21, idx := 2 * k * W, tIdx := j,
      headPack := ∑ i : Fin j, sVal * W ^ i.val }
  have hs21_hp : ∀ j ≤ k, (∑ i : Fin j, sVal * W ^ i.val) ≤ Bmax := fun j hj => by
    have hlt : ∑ i : Fin j, sVal * W ^ i.val < W ^ j :=
      packBase_lt (k := j) (r := W) (f := fun _ => sVal) (fun _ => by dsimp only [W]; omega)
    exact (hlt.le.trans (Nat.pow_le_pow_right hW_pos hj)).trans hWk_le_B
  have hS21 : ∀ j ≤ k, (encPspaceSrchSt (s21 j)).length ≤ Smax ∧
      (encSearchQSt (M.qInit (s21 j, 0))).length ≤ Smax := fun j hj =>
    hS_gen (s21 j) τInit (by simp [s21]) hn1 hm1 hb1 hs1 hmhi1 hbsh1 hbst1 hblk1 he1 hlo1 hhi1 hw01
      (by dsimp [s21]; exact h2kW_le_B) hacc1 hpow1 hret1 hqm1
      ⟨htm1.1, htm1.2.1, htm1.2.2.1, htm1.2.2.2.1, htm1.2.2.2.2.1, htm1.2.2.2.2.2.1,
        hs21_hp j hj, htm1.2.2.2.2.2.2.2.1, htm1.2.2.2.2.2.2.2.2.1,
        htm1.2.2.2.2.2.2.2.2.2.1, htm1.2.2.2.2.2.2.2.2.2.2.1, hj.trans hk_le_B⟩
  have h20_21 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
      ⟨{ s20 with idx := 2 * k * W }, τInit, []⟩ ⟨s21 0, τInit, []⟩
      1 Smax Qlen (bW + 1) Pmax := by
    obtain ⟨hst, hnh, hop, hne'⟩ := psBF_step20_exit (k := k) (spec := spec) (mFn := mFn)
      (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
      (inp := enc x) (τ := τInit) (out := []) (s := { s20 with idx := 2 * k * W }) hph
      (by dsimp only [W, sVal, n]; rw [hs1]; exact Nat.lt_irrefl _)
    exact StepRun.single (by simpa [s21] using hst) hnh
      (hS_gen _ τInit (by simp [hph]) hn1 hm1 hb1 hs1 hmhi1 hbsh1 hbst1 hblk1 he1 hlo1 hhi1 hw01
        (by dsimp; exact h2kW_le_B) hacc1 hpow1 hret1 hqm1 htm1)
      (hS21 0 (Nat.zero_le k))
      (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne')
  have h21_loop : ∀ j ≤ k,
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s21 0, τInit, []⟩ ⟨s21 j, τInit, []⟩ j Smax Qlen (bW + 1) Pmax := by
    intro j hj
    induction j with
    | zero => exact StepRun.refl (hS21 0 (Nat.zero_le k))
    | succ j ih =>
      obtain ⟨hst, hnh, hop, hne'⟩ := psBF_step21_loop (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τInit) (out := []) (s := s21 j) rfl (by dsimp [s21]; omega)
      have h1 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s21 j, τInit, []⟩ ⟨s21 (j + 1), τInit, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          rw [hst]; congr 1; dsimp only [s21]; rw [hs1]
          congr 1; exact packBase_const_step j sVal W)
          hnh (hS21 j (by omega)) (hS21 (j + 1) hj)
          (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne')
      exact (ih (by omega)).trans h1
  let s22 : PspaceSrchSt :=
    { s21 k with phase := 22, tmSt := spec.q0, tmInPos := 1, tmOut := 0 }
  have hq0_eq : spec.q0 = (eSt tm.q₀).val := pspaceTmSpecOf_q0 tm eSt
  have hnSt_eq : spec.nSt = Nat.card State := pspaceTmSpecOf_nSt tm eSt
  have htm22 : PspaceTmRegsLe s22 Bmax := by
    have hq0_le : spec.q0 ≤ Bmax := by
      have : spec.q0 < spec.nSt := by rw [hq0_eq, hnSt_eq]; exact (eSt tm.q₀).isLt
      omega
    have h1_le_B : 1 ≤ Bmax := by omega
    exact ⟨htm1.1, htm1.2.1, hq0_le, h1_le_B, Nat.zero_le _, htm1.2.2.2.2.2.1,
      hs21_hp k le_rfl, htm1.2.2.2.2.2.2.2.1, htm1.2.2.2.2.2.2.2.2.1,
      htm1.2.2.2.2.2.2.2.2.2.1, htm1.2.2.2.2.2.2.2.2.2.2.1, hk_le_B⟩
  have h21_22 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
      ⟨s21 k, τInit, []⟩ ⟨s22, τInit, []⟩ 1 Smax Qlen (bW + 1) Pmax := by
    obtain ⟨hst, hnh, hop, hne'⟩ := psBF_step21_exit (k := k) (spec := spec) (mFn := mFn)
      (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
      (inp := enc x) (τ := τInit) (out := []) (s := s21 k) rfl (by dsimp [s21]; omega)
    exact StepRun.single hst hnh (hS21 k le_rfl)
      (hS_gen s22 τInit (by simp [s22]) hn1 hm1 hb1 hs1 hmhi1 hbsh1 hbst1 hblk1 he1 hlo1
        hhi1 hw01 (by dsimp [s22, s21]; exact h2kW_le_B) hacc1 hpow1 hret1 hqm1 htm22)
      (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne')
  have hhp0 : s22.headPack = packBase W (fun t : Fin k =>
      ((tm.runFrom (tm.initCfg inp) 0).workTapePos t + (sVal : ℤ)).toNat) := by
    change (∑ i : Fin k, sVal * W ^ i.val) = _
    dsimp only [packBase_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg, Cfg.init]
  have hmatch0 : TmTapeMatch m sVal (tm.runFrom (tm.initCfg inp) 0) τInit hcLen hm_pos := by
    intro t p
    have hq : 2 * (t.val * W + p.val) < 2 * k * W := by
      have := vram_tm_lt_N (m := m) t p 0 (by omega)
      dsimp only [pspaceNBlks_eq] at this; dsimp only [W] at this ⊢; omega
    have hbit := hclrInit (2 * (t.val * W + p.val)) hq
    change (if τInit _ then some _ else none) = (tm.runFrom (tm.initCfg inp) 0).workTapes t _
    rw [hbit]
    simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg]
  exact ⟨_, s22, τInit, rfl, hn1, hm1, hb1, hs1, hmhi1, hbsh1, hbst1, hblk1, he1, hlo1,
    rfl, rfl, h2kW_le_B, hacc1, hpow1, rfl, rfl, rfl, rfl, hq0_eq,
    by simp [s22, MultiTapeTM.runFrom, MultiTapeNTM.initCfg],
    by simp [s22, MultiTapeTM.runFrom, MultiTapeNTM.initCfg, encTmOut_nil],
    hhp0, htm22, hinvInit, hvInit, hmatch0,
    ((hrun20.trans h20_21).trans (h21_loop k le_rfl)).trans h21_22⟩


end TmSimTrace

end

end Papers.arxiv_2512_09374
