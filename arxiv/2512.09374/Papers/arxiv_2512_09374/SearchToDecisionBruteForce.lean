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


public import Papers.arxiv_2512_09374.SearchToDecisionTmSim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Brute-Force Witness Enumeration & Decompression Trace (`phases 30..39`)

Proves `pspace_run_bruteforce`: enumerates all `2 ^ m` candidate witnesses `y` in VRAM,
verifies each via `pspace_run_tm`, tracks the minimum-`wIn`-weight valid witness `yBest`,
emits `true :: List.ofFn yBest`, and decompresses all `N` catalytic blocks back to `τ₀`.
-/

namespace Papers.arxiv_2512_09374

public section

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

section BinaryEnumHelpers

/-- Candidate witness `y : Fin m → Bool` encoded by the low `m` bits of `v : ℕ`. -/
private def yOfNat (m v : ℕ) : Fin m → Bool := fun i => Nat.testBit v i.val

/-- Natural-number index `< 2 ^ m` of any witness `y : Fin m → Bool`. -/
private def yToNat {m : ℕ} (y : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if y i = true then 2 ^ i.val else 0

private theorem yToNat_lt {m : ℕ} (y : Fin m → Bool) : yToNat y < 2 ^ m := by
  induction m with
  | zero => simp [yToNat]
  | succ m ih =>
    unfold yToNat
    rw [Fin.sum_univ_castSucc, pow_succ]
    have hprev := ih (fun i : Fin m => y i.castSucc)
    unfold yToNat at hprev
    dsimp only at hprev
    simp only [Fin.val_castSucc, Fin.val_last]
    split_ifs <;> omega

private theorem yOfNat_yToNat {m : ℕ} (y : Fin m → Bool) : yOfNat m (yToNat y) = y := by
  funext i
  unfold yOfNat yToNat
  have hsum : (∑ j : Fin m, if y j = true then 2 ^ j.val else 0) =
      readCatNat y 0 m := by
    dsimp only [readCatNat_eq]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.zero_add, j.isLt, ↓reduceDIte]
  rw [hsum]
  simpa using testBit_readCatNat y 0 m i.val i.isLt (by omega)

private theorem testBit_succ_of_low_ones {v r : ℕ}
    (h1 : ∀ j < r, Nat.testBit v j = true) (h0 : Nat.testBit v r = false) (i : ℕ) :
    Nat.testBit (v + 1) i =
      if i < r then false else if i = r then true else Nat.testBit v i := by
  induction r generalizing v i with
  | zero =>
    have hev : v % 2 = 0 := by
      have h := Nat.testBit_zero v; rw [h0] at h; simpa using h.symm
    rcases i with _ | i'
    · simp [Nat.testBit_zero]; omega
    · simp only [Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero, Nat.testBit_succ]
      have hdiv : (v + 1) / 2 = v / 2 := by omega
      rw [hdiv]
  | succ r ih =>
    have hodd : v % 2 = 1 := by
      have h := Nat.testBit_zero v; rw [h1 0 (Nat.succ_pos r)] at h; simpa using h.symm
    rcases i with _ | i'
    · simp [Nat.testBit_zero]; omega
    · have hdiv : (v + 1) / 2 = v / 2 + 1 := by omega
      rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
      rw [ih (v := v / 2) (fun j hj => by simpa [Nat.testBit_succ] using h1 (j + 1) (by omega))
        (by simpa [Nat.testBit_succ] using h0) i']
      by_cases hlt : i' < r
      · simp [hlt, show i' + 1 < r + 1 by omega]
      · by_cases heq : i' = r
        · subst heq; simp
        · simp [hlt, heq, show ¬ i' + 1 < r + 1 by omega]


end BinaryEnumHelpers

section BruteForceSteps

variable {k : ℕ} {spec : PspaceTmSpec k} {mFn bInFn sFn : ℕ → ℕ}
  {bitPos : ℕ × ℕ × ℕ → Option ℕ} {A : Set (List Bool)} {cLen : ℕ}
  {qWord : PspaceSrchSt → (Fin cLen → Bool) → List Bool}
  {inp : List Bool} {s : PspaceSrchSt} {τ : Fin cLen → Bool} {out : List Bool}

private theorem psBF_step30 (hph : s.phase = 30) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨if s.tmOut = 2 then { s with phase := 31, e := 0, acc := 0 }
       else { s with phase := 35, idx := 0 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  by_cases h : s.tmOut =
    2 <;> simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next,
      hph, h, execCatOpSem_eq]

private theorem psBF_step31_loop (hph : s.phase = 31) (he : s.e < s.m)
    (haddr : srchVramPos s.m s.e < cLen) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨if τ ⟨srchVramPos s.m s.e, haddr⟩ then { s with phase := 32, idx := 0, pow2 := 1 }
       else { s with e := s.e + 1 }, τ, out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op → op = CatOp.readCat (srchVramPos s.m s.e)) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  cases hb : τ ⟨srchVramPos s.m s.e, haddr⟩ <;> simp [pspaceSearchMachine_halted,
    pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, he, execCatOpSem_eq, haddr, hb]

private theorem psBF_step31_exit (hph : s.phase = 31) (he : ¬ s.e < s.m) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨if s.hasBest = 0 ∨ s.acc < s.bestW then
         { s with phase := 33, hasBest := 1, bestW := s.acc, idx := 0 }
       else { s with phase := 35, idx := 0 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  by_cases h : s.hasBest = 0 ∨
    s.acc < s.bestW <;> simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp,
      pspaceSearchMachine_next, hph, he, h, execCatOpSem_eq]

private theorem psBF_step32_loop_none (hph : s.phase = 32) (hk : s.idx < s.bIn)
    (hbp : bitPos (s.n, s.e, s.idx) = none) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with idx := s.idx + 1, pow2 := 2 * s.pow2 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    hbp, execCatOpSem_eq]

private theorem psBF_step32_loop_some {addr : ℕ} (hph : s.phase = 32) (hk : s.idx < s.bIn)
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

private theorem psBF_step32_exit (hph : s.phase = 32) (hk : ¬ s.idx < s.bIn) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 31, e := s.e + 1 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq]

private theorem psBF_step33_loop (hph : s.phase = 33) (hk : s.idx < s.m)
    (haddr : srchVramPos s.m s.idx < cLen) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    let rb : ℕ := if τ ⟨srchVramPos s.m s.idx, haddr⟩ then 1 else 0
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 34, lo := rb }, τ, out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op → op = CatOp.readCat (srchVramPos s.m s.idx)) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq, haddr]

private theorem psBF_step33_exit (hph : s.phase = 33) (hk : ¬ s.idx < s.m) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 35, idx := 0 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq]

private theorem psBF_step34 (hph : s.phase = 34)
    (haddr : srchVramPos s.m (s.m + s.idx) < cLen) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 33, idx := s.idx + 1 },
        Function.update τ ⟨srchVramPos s.m (s.m + s.idx), haddr⟩ (decide (s.lo = 1)), out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op →
      op = CatOp.writeCat (srchVramPos s.m (s.m + s.idx)) (decide (s.lo = 1))) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph,
    execCatOpSem_eq, haddr]

private theorem psBF_step35_loop (hph : s.phase = 35) (hk : s.idx < s.m)
    (haddr : srchVramPos s.m s.idx < cLen) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    let rb : ℕ := if τ ⟨srchVramPos s.m s.idx, haddr⟩ then 1 else 0
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 36, lo := rb }, τ, out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op → op = CatOp.readCat (srchVramPos s.m s.idx)) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq, haddr]

private theorem psBF_step35_exit (hph : s.phase = 35) (hk : ¬ s.idx < s.m) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 37 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq]

private theorem psBF_step36 (hph : s.phase = 36) (haddr : srchVramPos s.m s.idx < cLen) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨if s.lo = 1 then { s with phase := 35, idx := s.idx + 1 }
       else { s with phase := 20, idx := 0 },
        Function.update τ ⟨srchVramPos s.m s.idx, haddr⟩ (decide (s.lo = 0)), out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op →
      op = CatOp.writeCat (srchVramPos s.m s.idx) (decide (s.lo = 0))) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  by_cases h : s.lo =
    1 <;> simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next,
      hph, h, execCatOpSem_eq, haddr]

private theorem psBF_step37 (hph : s.phase = 37) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 38, idx := 0 }, τ, out ++ [true]⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.emitBit true) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph,
    execCatOpSem_eq]

private theorem psBF_step38_loop (hph : s.phase = 38) (hk : s.idx < s.m)
    (haddr : srchVramPos s.m (s.m + s.idx) < cLen) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    let rb : ℕ := if τ ⟨srchVramPos s.m (s.m + s.idx), haddr⟩ then 1 else 0
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 39, lo := rb }, τ, out⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op → op = CatOp.readCat (srchVramPos s.m (s.m + s.idx))) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq, haddr]

private theorem psBF_step38_exit (hph : s.phase = 38) (hk : ¬ s.idx < s.m) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ = ⟨{ s with phase := 15 }, τ, out⟩ ∧
    M.halted s = false ∧ (∀ op, M.stepOp s = some op → op = CatOp.nop) ∧ M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph, hk,
    execCatOpSem_eq]

private theorem psBF_step39 (hph : s.phase = 39) :
    let M := pspaceSearchMachine k spec mFn bInFn sFn bitPos
    M.step A qWord inp ⟨s, τ, out⟩ =
      ⟨{ s with phase := 38, idx := s.idx + 1 }, τ, out ++ [decide (s.lo = 1)]⟩ ∧
    M.halted s = false ∧
    (∀ op, M.stepOp s = some op → op = CatOp.emitBit (decide (s.lo = 1))) ∧
    M.stepOp s ≠ none := by
  dsimp only [CatalyticImplicitOracleMachine.step_eq]
  simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, hph,
    execCatOpSem_eq]

end BruteForceSteps

/-! ### 4. Brute-Force Enumeration & Decompression Trace (`phase 20 -> 99`) -/

section BruteForceTrace

/-- Best-witness invariant over checked candidate indices `0 .. v - 1`. -/
private def PspaceBestInv {k cLen m sVal : ℕ} (F : Set (Fin m → Bool)) (wIn : Fin m → ℕ)
    (hcLen : pspaceNBlks k m sVal * srchBlockLen m ≤ cLen) (hm_pos : 0 < m)
    (v hasB bestW : ℕ) (τ' : Fin cLen → Bool) : Prop :=
  (hasB = 0 ∧ ∀ u < v, yOfNat m u ∉ F) ∨
  (hasB = 1 ∧ ∃ yB : Fin m → Bool,
    (∀ i : Fin m, τ' ⟨srchVramPos m (m + i.val),
      lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩ =
        yB i) ∧
    yB ∈ F ∧ bestW = subsetWeight wIn yB ∧
    ∀ u < v, yOfNat m u ∈ F → bestW ≤ subsetWeight wIn (yOfNat m u))

/-- Single-candidate brute-force step from `phase 20` to `phase 35` (`idx = 0`). -/
private theorem pspace_bruteforce_one_cand {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (eSt : State ≃ Fin (Nat.card State))
    {mFn bInFn sFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (decR : α × List Bool → Bool) (hdecR : ∀ p, R p ↔ decR p = true)
    (x : α) {cLen : ℕ}
    (hcLen : pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length) *
      srchBlockLen (mFn (enc x).length) ≤ cLen)
    (τ₀ : Fin cLen → Bool) (eArr : ℕ → ℕ)
    (hm_pos : 0 < mFn (enc x).length)
    (htm_comp : ∀ y : Fin (mFn (enc x).length) → Bool, ∃ tLim,
      tm.ComputesInTimeAndSpace (encPair enc encBits (x, List.ofFn y)) [decR (x, List.ofFn y)]
        tLim (sFn (enc x).length))
    (s20 : PspaceSrchSt)
    (hhi1 : s20.hi ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hw01 : s20.w0 ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hret1 : s20.retPhase ≤ 99) (hqm1 : s20.qMode ≤ 5) :
    let spec := pspaceTmSpecOf tm eSt
    let n := (enc x).length
    let m := mFn n
    let bIn := bInFn n
    let bW := srchBFn m bIn
    let N := pspaceNBlks k m (sFn n)
    let Bmax := pspaceBmax k spec.nSt n m bIn (sFn n) cLen
    let Smax := 60 * (Nat.log2 Bmax + 1) + 30
    let Qlen := n + m * bW + bW
    let Pmax := max n cLen
    let M := pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let qWord := fun s τ' => searchQWord wSpec x s.toQParams τ'
    let F : Set (Fin m → Bool) := {z : Fin m → Bool | R (x, List.ofFn z)}
    ∀ (v : ℕ) (_ : v < 2 ^ m) (sC : PspaceSrchSt) (τC : Fin cLen → Bool),
      sC.phase = 20 → sC.n = n → sC.m = m → sC.bIn = bIn → sC.sVal = sFn n →
      sC.mhi = 2 ^ srchEHi m bIn → sC.bShiftPow = 2 ^ srchBShift m →
      sC.bStep = 2 ^ (bIn + srchBIdx m) →
      sC.blk = N → sC.e ≤ m → sC.lo ≤ 2 ^ srchEHi m bIn → sC.hi = s20.hi → sC.w0 = s20.w0 →
      sC.idx = 0 → sC.acc ≤ 2 ^ srchEHi m bIn → sC.pow2 ≤ Bmax →
      sC.retPhase = s20.retPhase → sC.qMode = s20.qMode → PspaceTmRegsLe sC Bmax →
      CompInvN N F (wSpec.wIn x) τ₀ N τC eArr →
      (∀ i : Fin m, τC ⟨srchVramPos m i.val,
        lt_of_lt_of_le (srchVramPos_lt hm_pos <| by
          dsimp only [m, n, pspaceNBlks_eq]; omega)
          hcLen⟩ = yOfNat m v i) →
      PspaceBestInv F (wSpec.wIn x) hcLen hm_pos v sC.hasBest sC.bestW τC →
      ∃ (tC : ℕ) (s35 : PspaceSrchSt) (τ35 : Fin cLen → Bool),
        s35.phase = 35 ∧ s35.n = n ∧ s35.m = m ∧ s35.bIn = bIn ∧ s35.sVal = sFn n ∧
        s35.mhi = 2 ^ srchEHi m bIn ∧ s35.bShiftPow = 2 ^ srchBShift m ∧
        s35.bStep = 2 ^ (bIn + srchBIdx m) ∧
        s35.blk = N ∧ s35.e ≤ m ∧ s35.lo ≤ 2 ^ srchEHi m bIn ∧ s35.hi = s20.hi ∧ s35.w0 = s20.w0 ∧
        s35.idx = 0 ∧ s35.acc ≤ 2 ^ srchEHi m bIn ∧ s35.pow2 ≤ Bmax ∧
        s35.retPhase = s20.retPhase ∧ s35.qMode = s20.qMode ∧ PspaceTmRegsLe s35 Bmax ∧
        CompInvN N F (wSpec.wIn x) τ₀ N τ35 eArr ∧
        (∀ i : Fin m, τ35 ⟨srchVramPos m i.val,
          lt_of_lt_of_le (srchVramPos_lt hm_pos <| by
            dsimp only [m, n, pspaceNBlks_eq]; omega)
            hcLen⟩ = yOfNat m v i) ∧
        PspaceBestInv F (wSpec.wIn x) hcLen hm_pos (v + 1) s35.hasBest s35.bestW τ35 ∧
        StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨sC, τC, []⟩ ⟨s35, τ35, []⟩ tC Smax Qlen (bW + 1) Pmax := by
  classical
  intro spec n m bIn bW N Bmax Smax Qlen Pmax M A qWord F
  have hn_def : n = (enc x).length := rfl
  have hm_def : m = mFn (enc x).length := rfl
  have hN_def : N = pspaceNBlks k m (sFn n) := rfl
  set sVal := sFn n
  set Mhi := 2 ^ srchEHi m bIn
  have h1_le_Mhi : 1 ≤ Mhi := Nat.one_le_two_pow
  have h2bW_le_B : 2 ^ bW ≤ Bmax :=
    ((le_max_left (2 ^ bW) 100).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hMhi_le_B : Mhi ≤ Bmax :=
    (Nat.pow_le_pow_right (by omega) (by unfold bW; dsimp only [srchBFn_eq]; omega)).trans h2bW_le_B
  have hbIn_le_bW : bIn ≤ bW := by unfold bW; dsimp only [srchBFn_eq, srchEHi_eq]; omega
  have hbW_le_B : bW ≤ Bmax := Nat.lt_two_pow_self.le.trans h2bW_le_B
  have hm_le_B : m ≤ Bmax :=
    ((lt_two_pow_srchBIdx m).le.trans
      (Nat.pow_le_pow_right (by omega) <| by
        unfold bW; dsimp only [srchBFn_eq, srchEHi_eq]; omega)).trans h2bW_le_B
  have hbl_pos : 1 ≤ srchBlockLen m := by
    dsimp only [srchBlockLen_eq, srchBCat_eq, srchBIdx_eq]; exact Nat.mul_pos hm_pos (by omega)
  have hN_le_cLen : N ≤ cLen := (Nat.le_mul_of_pos_right N hbl_pos).trans hcLen
  have h100_le_B : 100 ≤ Bmax :=
    ((le_max_right (2 ^ bW) 100).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hwIn_sum_lt : ∀ y : Fin m → Bool, subsetWeight (wSpec.wIn x) y < Mhi := fun y => by
    have h1 := subsetWeight_le_mul (fun e => Nat.le_of_lt (wSpec.wIn_lt x e)) y
    have h2 : m * 2 ^ bIn < 2 ^ srchBIdx m * 2 ^ bIn :=
      Nat.mul_lt_mul_of_pos_right (lt_two_pow_srchBIdx m) (Nat.two_pow_pos _)
    rw [← pow_add] at h2
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by
      dsimp only [srchEHi_eq]; omega)))
  have hS_bf : ∀ (s' : PspaceSrchSt) (τ' : Fin cLen → Bool),
      s'.phase ∈ ({15, 20, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39} : Set ℕ) →
      s'.n = n → s'.m = m → s'.bIn = bIn → s'.sVal = sVal →
      s'.mhi = Mhi → s'.bShiftPow = 2 ^ srchBShift m → s'.bStep = 2 ^ (bIn + srchBIdx m) →
      s'.blk = N → s'.e ≤ m → s'.lo ≤ Mhi → s'.hi ≤ Mhi → s'.w0 ≤ Mhi →
      s'.idx ≤ Bmax → s'.acc ≤ Mhi → s'.pow2 ≤ Bmax → s'.retPhase ≤ 99 → s'.qMode ≤ 5 →
      PspaceTmRegsLe s' Bmax →
      (encPspaceSrchSt s').length ≤ Smax ∧ (encSearchQSt (M.qInit (s', 0))).length ≤ Smax := by
    intro s' τ' hph' hn' hm' hb' hs' hmhi' hbsh' hbst' hblk' he' hlo' hhi' hw0' hidx' hacc' hpow'
      hret' hqm' htm'
    have hph_le : s'.phase ≤ 99 := by
      rcases hph' with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    have hv' : s'.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen :=
      pspace_hv_def x s' hn' hm' hb'
        (by rcases hph' with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide)
    exact pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x s' τ' hph_le hn' hm' hb' hs'
      hmhi'.le hbsh'.le hbst'.le (hblk'.symm ▸ hN_le_cLen) he' hlo' hhi' hw0' hidx' hacc' hpow'
      hret' hqm' htm' hv'
  let BestInv := PspaceBestInv F (wSpec.wIn x) hcLen hm_pos
  intro v _ sC τC hCph hCn hCm hCb hCs hCmhi hCbsh hCbst hCblk hCe hClo hChi hCw0 hCidx hCacc
    hCpow hCret hCqm hCtm hCinv hCy hCbest
  set y := yOfNat m v
  obtain ⟨tLim, hcomp_y⟩ := htm_comp y
  obtain ⟨tTm, s30, τ30, h30ph, h30n, h30m, h30b, h30s, h30mhi, h30bsh, h30bst, h30blk, h30e,
    h30lo, h30hi, h30w0, h30idx, h30acc, h30pow, h30ret, h30qm, h30hb, h30bw, h30out, h30tm,
    h30inv, h30v, hrunTm⟩ :=
    pspace_run_tm tm eSt hm hb wSpec R x hcLen τ₀ τC eArr hm_pos y hCy hCinv hcomp_y sC
      hCph hCn hCm hCb hCs hCmhi hCbsh hCbst hCblk hCe hClo (hChi ▸ hhi1) (hCw0 ▸ hw01)
      hCidx hCacc hCpow (hCret ▸ hret1) (hCqm ▸ hqm1) hCtm
  have h30y : ∀ i : Fin m, τ30 ⟨srchVramPos m i.val,
      lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩ = y i :=
    fun i => (h30v i.val (by omega)).trans (hCy i)
  have h30best : BestInv v s30.hasBest s30.bestW τ30 := by
    rw [h30hb, h30bw]
    rcases hCbest with ⟨h0, hall⟩ | ⟨h1, yB, hyBv, hyBF, hyBw, hmin⟩
    · exact Or.inl ⟨h0, hall⟩
    · exact Or.inr ⟨h1, yB, fun i => (h30v (m + i.val) (by omega)).trans (hyBv i), hyBF, hyBw,
        hmin⟩
  obtain ⟨hst30, hnh30, hop30, hne30⟩ := psBF_step30 (k := k) (spec := spec) (mFn := mFn)
    (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
    (inp := enc x) (τ := τ30) (out := []) (s := s30) h30ph
  cases hdec : decR (x, List.ofFn y) with
  | false =>
    have hyNotF : y ∉ F := by
      intro hmem; have := (hdecR (x, List.ofFn y)).mp hmem; simp [hdec] at this
    have hout_ne : s30.tmOut ≠ 2 := by rw [h30out, hdec]; decide
    rw [ite_eq_right hout_ne] at hst30
    let s35 := { s30 with phase := 35, idx := 0 }
    have h30_35 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s30, τ30, []⟩ ⟨s35, τ30, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
      StepRun.single hst30 hnh30
        (hS_bf s30 τ30 (by simp [h30ph]) h30n h30m h30b h30s h30mhi h30bsh h30bst h30blk
          (by omega) h30lo (h30hi ▸ hChi ▸ hhi1) (h30w0 ▸ hCw0 ▸ hw01) h30idx (by omega) h30pow
          (h30ret ▸ hCret ▸ hret1) (h30qm ▸ hCqm ▸ hqm1) h30tm)
        (hS_bf s35 τ30 (by simp [s35]) h30n h30m h30b h30s h30mhi h30bsh h30bst h30blk
          (by dsimp [s35]; omega) h30lo (h30hi ▸ hChi ▸ hhi1) (h30w0 ▸ hCw0 ▸ hw01)
          (Nat.zero_le _) (by dsimp [s35]; omega) h30pow (h30ret ▸ hCret ▸ hret1)
          (h30qm ▸ hCqm ▸ hqm1) h30tm)
        (fun op h => by rw [hop30 op h]; exact ⟨trivial, Nat.zero_le _⟩)
        (fun h => absurd h hne30)
    have hbest_next : BestInv (v + 1) s35.hasBest s35.bestW τ30 := by
      change BestInv (v + 1) s30.hasBest s30.bestW τ30
      rcases h30best with ⟨h0, hall⟩ | ⟨h1, yB, hyBv, hyBF, hyBw, hmin⟩
      · refine Or.inl ⟨h0, fun u hu => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | rfl
        · exact hall u hlt
        · exact hyNotF
      · refine Or.inr ⟨h1, yB, hyBv, hyBF, hyBw, fun u hu huF => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | rfl
        · exact hmin u hlt huF
        · exact absurd huF hyNotF
    exact ⟨_, s35, τ30, rfl, h30n, h30m, h30b, h30s, h30mhi, h30bsh, h30bst, h30blk,
      by dsimp [s35]; omega, h30lo, h30hi.trans hChi, h30w0.trans hCw0, rfl,
      by dsimp [s35]; omega, h30pow, h30ret.trans hCret, h30qm.trans hCqm, h30tm,
      h30inv, h30y, hbest_next, hrunTm.trans h30_35⟩
  | true =>
    have hyF : y ∈ F := (hdecR (x, List.ofFn y)).mpr hdec
    have hout_eq : s30.tmOut = 2 := by rw [h30out, hdec]; rfl
    rw [ite_eq_left hout_eq] at hst30
    -- Phase 30 -> 31 (`e = 0, acc = 0`).
    let partW (e' : ℕ) : ℕ :=
      ∑ i : Fin m, if i.val < e' ∧ y i = true then wSpec.wIn x i else 0
    have hpartW_le : ∀ e', partW e' ≤ subsetWeight (wSpec.wIn x) y := fun e' => by
      unfold partW; dsimp only [subsetWeight_eq]
      exact Finset.sum_le_sum fun i _ => by split_ifs <;> simp_all
    let s31 (e' idx' pow' : ℕ) : PspaceSrchSt :=
      { s30 with phase := 31, e := e', acc := partW e', idx := idx', pow2 := pow' }
    have hS31 : ∀ (e' idx' pow' : ℕ), e' ≤ m → idx' ≤ Bmax → pow' ≤ Bmax →
        (encPspaceSrchSt (s31 e' idx' pow')).length ≤ Smax ∧
        (encSearchQSt (M.qInit (s31 e' idx' pow', 0))).length ≤ Smax :=
      fun e' idx' pow' he' hi' hp' =>
        hS_bf (s31 e' idx' pow') τ30 (by simp [s31]) h30n h30m h30b h30s h30mhi h30bsh h30bst
          h30blk he' h30lo (h30hi ▸ hChi ▸ hhi1) (h30w0 ▸ hCw0 ▸ hw01) hi'
          ((hpartW_le e').trans (hwIn_sum_lt y).le) hp'
          (h30ret ▸ hCret ▸ hret1) (h30qm ▸ hCqm ▸ hqm1) h30tm
    have h30_31 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s30, τ30, []⟩ ⟨s31 0 s30.idx s30.pow2, τ30, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
      StepRun.single (by simpa [s31, partW] using hst30) hnh30
        (hS_bf s30 τ30 (by simp [h30ph]) h30n h30m h30b h30s h30mhi h30bsh h30bst h30blk
          (by omega) h30lo (h30hi ▸ hChi ▸ hhi1) (h30w0 ▸ hCw0 ▸ hw01) h30idx (by omega) h30pow
          (h30ret ▸ hCret ▸ hret1) (h30qm ▸ hCqm ▸ hqm1) h30tm)
        (hS31 0 s30.idx s30.pow2 (Nat.zero_le m) h30idx h30pow)
        (fun op h => by rw [hop30 op h]; exact ⟨trivial, Nat.zero_le _⟩)
        (fun h => absurd h hne30)
    -- Phase 31/32 loop accumulates `subsetWeight (wSpec.wIn x) y`.
    have h31_loop : ∀ e' ≤ m, ∃ (t31 idx' pow' : ℕ), idx' ≤ Bmax ∧ pow' ≤ Bmax ∧
        StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s31 0 s30.idx s30.pow2, τ30, []⟩ ⟨s31 e' idx' pow', τ30, []⟩
          t31 Smax Qlen (bW + 1) Pmax := by
      intro e' he'
      induction e' with
      | zero =>
        exact ⟨0, s30.idx, s30.pow2, h30idx, h30pow,
          StepRun.refl (hS31 0 s30.idx s30.pow2 (Nat.zero_le m) h30idx h30pow)⟩
      | succ e' ihe =>
        obtain ⟨t0, idx0, pow0, hi0, hp0, hr0⟩ := ihe (by omega)
        have helt : e' < m := by omega
        let ef : Fin m := ⟨e', helt⟩
        have haddr : srchVramPos m e' < cLen :=
          lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen
        obtain ⟨hst31, hnh31, hop31, hne31⟩ := psBF_step31_loop (k := k) (spec := spec)
          (mFn := mFn) (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A)
          (qWord := qWord) (inp := enc x) (τ := τ30) (out := []) (s := s31 e' idx0 pow0) rfl
          (by simpa [s31, h30m] using helt) (by simpa [s31, h30m] using haddr)
        have hfeq : (⟨srchVramPos (s31 e' idx0 pow0).m e', by simpa [s31, h30m] using haddr⟩ :
            Fin cLen) = ⟨srchVramPos m e', haddr⟩ := Fin.ext (by simp [s31, h30m, hm_def])
        have hbit_y : τ30 ⟨srchVramPos m e', haddr⟩ = y ef := h30y ef
        have hpart_step : partW (e' + 1) =
            partW e' + if y ef = true then wSpec.wIn x ef else 0 := by
          unfold partW
          have h1 := Finset.add_sum_erase Finset.univ
            (fun i : Fin m => if i.val < e' + 1 ∧ y i = true then wSpec.wIn x i else 0)
            (Finset.mem_univ ef)
          have h2 := Finset.add_sum_erase Finset.univ
            (fun i : Fin m => if i.val < e' ∧ y i = true then wSpec.wIn x i else 0)
            (Finset.mem_univ ef)
          have hrest : ∑ i ∈ Finset.univ.erase ef,
              (if i.val < e' + 1 ∧ y i = true then wSpec.wIn x i else 0) =
              ∑ i ∈ Finset.univ.erase ef,
              (if i.val < e' ∧ y i = true then wSpec.wIn x i else 0) :=
            Finset.sum_congr rfl fun i hi => by
              have hne : i.val ≠ e' := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
              have hiff : i.val < e' + 1 ↔ i.val < e' := by omega
              simp [hiff]
          rw [← h1, ← h2, hrest]; simp [ef]; omega
        cases hyef : y ef with
        | false =>
          have hstep : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
              ⟨s31 e' idx0 pow0, τ30, []⟩ ⟨s31 (e' + 1) idx0 pow0, τ30, []⟩
              1 Smax Qlen (bW + 1) Pmax :=
            StepRun.single (by
              rw [hst31, hfeq, hbit_y, hyef]; simp [s31, hpart_step, hyef])
              hnh31 (hS31 e' idx0 pow0 (by omega) hi0 hp0)
              (hS31 (e' + 1) idx0 pow0 he' hi0 hp0)
              (fun op h => by
                rw [hop31 op h]; simp only [s31, h30m]
                exact ⟨haddr, (le_of_lt haddr).trans (le_max_right _ _)⟩)
              (fun h => absurd h hne31)
          exact ⟨t0 + 1, idx0, pow0, hi0, hp0, hr0.trans hstep⟩
        | true =>
          let s32 (j : ℕ) : PspaceSrchSt :=
            { s30 with
              phase := 32, e := e', idx := j,
              acc := partW e' + (wSpec.wIn x ef) % 2 ^ j, pow2 := 2 ^ j }
          have hS32 : ∀ j ≤ bIn, (encPspaceSrchSt (s32 j)).length ≤ Smax ∧
              (encSearchQSt (M.qInit (s32 j, 0))).length ≤ Smax := fun j hj =>
            hS_bf (s32 j) τ30 (by simp [s32]) h30n h30m h30b h30s h30mhi h30bsh h30bst h30blk
              helt.le h30lo (h30hi ▸ hChi ▸ hhi1) (h30w0 ▸ hCw0 ▸ hw01)
              ((hj.trans hbIn_le_bW).trans hbW_le_B)
              (by
                have hmod : (wSpec.wIn x ef) % 2 ^ j ≤ wSpec.wIn x ef := Nat.mod_le _ _
                have hle : partW e' + wSpec.wIn x ef = partW (e' + 1) := by
                  rw [hpart_step, hyef]; simp
                have hle2 := (hpartW_le (e' + 1)).trans (hwIn_sum_lt y).le
                dsimp [s32]; omega)
              ((Nat.pow_le_pow_right (by omega) (hj.trans hbIn_le_bW)).trans h2bW_le_B)
              (h30ret ▸ hCret ▸ hret1) (h30qm ▸ hCqm ▸ hqm1) h30tm
          have h31_32 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
              ⟨s31 e' idx0 pow0, τ30, []⟩ ⟨s32 0, τ30, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
            StepRun.single (by
              rw [hst31, hfeq, hbit_y, hyef]; simp [s31, s32, Nat.mod_one])
              hnh31 (hS31 e' idx0 pow0 (by omega) hi0 hp0) (hS32 0 (Nat.zero_le _))
              (fun op h => by
                rw [hop31 op h]; simp only [s31, h30m]
                exact ⟨haddr, (le_of_lt haddr).trans (le_max_right _ _)⟩)
              (fun h => absurd h hne31)
          have h32_loop : ∀ j ≤ bIn, StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
              ⟨s32 0, τ30, []⟩ ⟨s32 j, τ30, []⟩ j Smax Qlen (bW + 1) Pmax := by
            intro j hj
            induction j with
            | zero => exact StepRun.refl (hS32 0 (Nat.zero_le _))
            | succ j ihj =>
              have hjlt : j < bIn := by omega
              have hspec := wSpec.bitPos_spec x ef j hjlt
              have hmod_step : (wSpec.wIn x ef) % 2 ^ (j + 1) =
                  (wSpec.wIn x ef) % 2 ^ j +
                    (if Nat.testBit (wSpec.wIn x ef) j then 1 else 0) * 2 ^ j := by
                have h1 : (wSpec.wIn x ef) % 2 ^ (j + 1) =
                    (wSpec.wIn x ef) % 2 ^ j + 2 ^ j * ((wSpec.wIn x ef) / 2 ^ j % 2) :=
                  Nat.mod_pow_succ
                rw [Nat.testBit_eq_decide_div_mod_eq]
                rcases Nat.mod_two_eq_zero_or_one (wSpec.wIn x ef / 2 ^ j) with h0 | h1'
                · simp [h1, h0]
                · simp [h1, h1']
              cases hbp : wSpec.bitPos (n, e', j) with
              | none =>
                rw [hbp] at hspec
                obtain ⟨hst32, hnh32, hop32, hne32⟩ := psBF_step32_loop_none (k := k)
                  (spec := spec) (mFn := mFn) (bInFn := bInFn) (sFn := sFn)
                  (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x) (τ := τ30)
                  (out := []) (s := s32 j) rfl (by simpa [s32, h30b] using hjlt)
                  (by simpa [s32, h30n] using hbp)
                have h1 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
                    ⟨s32 j, τ30, []⟩ ⟨s32 (j + 1), τ30, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
                  StepRun.single (by
                    rw [hst32]; congr 1; dsimp only [s32]; congr 1
                    · rw [hmod_step, hspec]; simp
                    · rw [pow_succ'])
                    hnh32 (hS32 j (by omega)) (hS32 (j + 1) hj)
                    (fun op h => by rw [hop32 op h]; exact ⟨trivial, Nat.zero_le _⟩)
                    (fun h => absurd h hne32)
                exact (ihj (by omega)).trans h1
              | some addr =>
                rw [hbp] at hspec
                obtain ⟨haddr_in, hbit_in⟩ := hspec
                obtain ⟨hst32, hnh32, hop32, hne32⟩ := psBF_step32_loop_some (k := k)
                  (spec := spec) (mFn := mFn) (bInFn := bInFn) (sFn := sFn)
                  (bitPos := wSpec.bitPos) (A := A) (qWord := qWord) (inp := enc x) (τ := τ30)
                  (out := []) (s := s32 j) rfl (by simpa [s32, h30b] using hjlt)
                  (by simpa [s32, h30n] using hbp) haddr_in
                have h1 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
                    ⟨s32 j, τ30, []⟩ ⟨s32 (j + 1), τ30, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
                  StepRun.single (by
                    rw [hst32]; congr 1; dsimp only [s32]; congr 1
                    · rw [hbit_in, hmod_step]; omega
                    · rw [pow_succ'])
                    hnh32 (hS32 j (by omega)) (hS32 (j + 1) hj)
                    (fun op h => by
                      rw [hop32 op h]
                      exact ⟨trivial, (le_of_lt haddr_in).trans (le_max_left _ _)⟩)
                    (fun h => absurd h hne32)
                exact (ihj (by omega)).trans h1
          obtain ⟨hst32e, hnh32e, hop32e, hne32e⟩ := psBF_step32_exit (k := k) (spec := spec)
            (mFn := mFn) (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A)
            (qWord := qWord) (inp := enc x) (τ := τ30) (out := []) (s := s32 bIn) rfl
            (by simp only [s32, h30b]; exact Nat.not_lt.mpr le_rfl)
          have hmod_eq : (wSpec.wIn x ef) % 2 ^ bIn = wSpec.wIn x ef :=
            Nat.mod_eq_of_lt (wSpec.wIn_lt x ef)
          have h32_31 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
              ⟨s32 bIn, τ30, []⟩ ⟨s31 (e' + 1) bIn (2 ^ bIn), τ30, []⟩
              1 Smax Qlen (bW + 1) Pmax :=
            StepRun.single (by
              rw [hst32e]; congr 1; dsimp only [s32, s31]; congr 1
              rw [hmod_eq, hpart_step, hyef]; simp)
              hnh32e (hS32 bIn le_rfl)
              (hS31 (e' + 1) bIn (2 ^ bIn) he' (hbIn_le_bW.trans hbW_le_B)
                ((Nat.pow_le_pow_right (by omega) hbIn_le_bW).trans h2bW_le_B))
              (fun op h => by rw [hop32e op h]; exact ⟨trivial, Nat.zero_le _⟩)
              (fun h => absurd h hne32e)
          exact ⟨_, bIn, 2 ^ bIn, hbIn_le_bW.trans hbW_le_B,
            (Nat.pow_le_pow_right (by omega) hbIn_le_bW).trans h2bW_le_B,
            ((hr0.trans h31_32).trans (h32_loop bIn le_rfl)).trans h32_31⟩
    obtain ⟨t31, idxM, powM, hiM, hpM, hrun31⟩ := h31_loop m le_rfl
    have hpartM : partW m = subsetWeight (wSpec.wIn x) y := by
      unfold partW; dsimp only [subsetWeight_eq]
      exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    obtain ⟨hst31e, hnh31e, hop31e, hne31e⟩ := psBF_step31_exit (k := k) (spec := spec)
      (mFn := mFn) (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A)
      (qWord := qWord) (inp := enc x) (τ := τ30) (out := []) (s := s31 m idxM powM) rfl
      (by simp only [s31, h30m]; exact Nat.not_lt.mpr le_rfl)
    by_cases hbetter : s30.hasBest = 0 ∨ subsetWeight (wSpec.wIn x) y < s30.bestW
    · have hcond : (s31 m idxM powM).hasBest = 0 ∨
          (s31 m idxM powM).acc < (s31 m idxM powM).bestW := by
        simpa [s31, hpartM] using hbetter
      rw [ite_eq_left hcond] at hst31e
      -- Phase 33/34 copies `y` (VRAM `0..m-1`) to `yBest` (VRAM `m..2*m-1`).
      let s33 (j lo' : ℕ) : PspaceSrchSt :=
        { s31 m idxM powM with
          phase := 33, hasBest := 1, bestW := subsetWeight (wSpec.wIn x) y, idx := j, lo := lo' }
      have htm33 : ∀ j lo', PspaceTmRegsLe (s33 j lo') Bmax := fun j lo' =>
        ⟨by dsimp [s33]; omega,
          (hwIn_sum_lt y).le.trans hMhi_le_B,
          h30tm.2.2⟩
      have hS33 : ∀ (ph j lo' : ℕ) (τ' : Fin cLen → Bool), (ph = 33 ∨ ph = 34 ∨ ph = 35) →
          j ≤ m → lo' ≤ Mhi →
          (encPspaceSrchSt { s33 j lo' with phase := ph }).length ≤ Smax ∧
          (encSearchQSt (M.qInit ({ s33 j lo' with phase := ph }, 0))).length ≤ Smax :=
        fun ph j lo' τ' hph' hj hlo' =>
          hS_bf _ τ' (by rcases hph' with rfl | rfl | rfl <;> simp) h30n h30m h30b h30s h30mhi
            h30bsh h30bst h30blk le_rfl hlo' (h30hi ▸ hChi ▸ hhi1) (h30w0 ▸ hCw0 ▸ hw01)
            (hj.trans hm_le_B)
            (by dsimp [s33, s31]; rw [hpartM]; exact (hwIn_sum_lt y).le) hpM
            (h30ret ▸ hCret ▸ hret1) (h30qm ▸ hCqm ▸ hqm1) (htm33 j lo')
      have h31_33 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s31 m idxM powM, τ30, []⟩ ⟨s33 0 s30.lo, τ30, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by simpa [s33, s31, hpartM] using hst31e) hnh31e
          (hS31 m idxM powM le_rfl hiM hpM)
          (hS33 33 0 s30.lo τ30 (Or.inl rfl) (Nat.zero_le m) h30lo)
          (fun op h => by rw [hop31e op h]; exact ⟨trivial, Nat.zero_le _⟩)
          (fun h => absurd h hne31e)
      have h33_loop : ∀ j ≤ m, ∃ (loj : ℕ) (τj : Fin cLen → Bool), loj ≤ Mhi ∧
          CompInvN N F (wSpec.wIn x) τ₀ N τj eArr ∧
          (∀ i : Fin m, τj ⟨srchVramPos m i.val,
            lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩ =
              y i) ∧
          (∀ i : Fin m, i.val < j → τj ⟨srchVramPos m (m + i.val),
            lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩ =
              y i) ∧
          StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
            ⟨s33 0 s30.lo, τ30, []⟩ ⟨s33 j loj, τj, []⟩ (2 * j) Smax Qlen (bW + 1) Pmax := by
        intro j hj
        induction j with
        | zero =>
          exact ⟨s30.lo, τ30, h30lo, h30inv, h30y, fun _ h => absurd h (Nat.not_lt_zero _),
            StepRun.refl (hS33 33 0 s30.lo τ30 (Or.inl rfl) (Nat.zero_le m) h30lo)⟩
        | succ j ihj =>
          obtain ⟨loj, τj, hloj, hinvj, hyj, hbj, hrunj⟩ := ihj (by omega)
          have hjlt : j < m := by omega
          have hsrc : srchVramPos m j < cLen :=
            lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen
          have hdst : srchVramPos m (m + j) < cLen :=
            lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen
          set bit := y ⟨j, hjlt⟩
          have hbit_le : (if bit then (1 : ℕ) else 0) ≤ Mhi := by split_ifs <;> omega
          obtain ⟨hst33, hnh33, hop33, hne33⟩ := psBF_step33_loop (k := k) (spec := spec)
            (mFn := mFn) (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A)
            (qWord := qWord) (inp := enc x) (τ := τj) (out := []) (s := s33 j loj) rfl
            (by simpa [s33, s31, h30m] using hjlt) (by simpa [s33, s31, h30m] using hsrc)
          have hstep1 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
              ⟨s33 j loj, τj, []⟩ ⟨{ s33 j (if bit then 1 else 0) with phase := 34 }, τj, []⟩
              1 Smax Qlen (bW + 1) Pmax :=
            StepRun.single (by
              rw [hst33]; congr 1; dsimp only [s33]; congr 1
              have hfeq : (⟨srchVramPos (s33 j loj).m j,
                  by simpa [s33, s31, h30m] using hsrc⟩ : Fin cLen) =
                  ⟨srchVramPos m j, hsrc⟩ := Fin.ext (by simp [s33, s31, h30m, hm_def])
              rw [hfeq, hyj ⟨j, hjlt⟩])
              hnh33 (hS33 33 j loj τj (Or.inl rfl) (by omega) hloj)
              (hS33 34 j (if bit then 1 else 0) τj (Or.inr (Or.inl rfl)) (by omega) hbit_le)
              (fun op h => by
                rw [hop33 op h]; simp only [s33, s31, h30m]
                exact ⟨hsrc, (le_of_lt hsrc).trans (le_max_right _ _)⟩)
              (fun h => absurd h hne33)
          set τj1 := Function.update τj ⟨srchVramPos m (m + j), hdst⟩ bit
          obtain ⟨hst34, hnh34, hop34, hne34⟩ := psBF_step34 (k := k) (spec := spec)
            (mFn := mFn) (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A)
            (qWord := qWord) (inp := enc x) (τ := τj) (out := [])
            (s := { s33 j (if bit then 1 else 0) with phase := 34 }) rfl
            (by simpa [s33, s31, h30m] using hdst)
          have hstep2 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
              ⟨{ s33 j (if bit then 1 else 0) with phase := 34 }, τj, []⟩
              ⟨s33 (j + 1) (if bit then 1 else 0), τj1, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
            StepRun.single (by
              rw [hst34]; congr 1
              have hfeq : (⟨srchVramPos (s33 j (if bit then 1 else 0)).m
                  ((s33 j (if bit then 1 else 0)).m + j),
                  by simpa [s33, s31, h30m] using hdst⟩ : Fin cLen) =
                  ⟨srchVramPos m (m + j), hdst⟩ := Fin.ext (by simp [s33, s31, h30m, hm_def])
              simp [s33, hfeq, τj1])
              hnh34 (hS33 34 j (if bit then 1 else 0) τj (Or.inr (Or.inl rfl)) (by omega) hbit_le)
              (hS33 33 (j + 1) (if bit then 1 else 0) τj1 (Or.inl rfl) hj hbit_le)
              (fun op h => by
                rw [hop34 op h]; simp only [s33, s31, h30m]
                exact ⟨hdst, (le_of_lt hdst).trans (le_max_right _ _)⟩)
              (fun h => absurd h hne34)
          refine ⟨if bit then 1 else 0, τj1, hbit_le,
            compInvN_update_vram hm_pos hinvj (m +
              j) (by unfold N; dsimp only [pspaceNBlks_eq]; omega) hdst bit,
            fun i => ?_, fun i hi => ?_,
            by simpa [Nat.mul_succ, Nat.add_assoc] using (hrunj.trans hstep1).trans hstep2⟩
          · have hne : (⟨srchVramPos m i.val,
                lt_of_lt_of_le (srchVramPos_lt hm_pos
                  (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩ :
                Fin cLen) ≠ ⟨srchVramPos m (m + j), hdst⟩ :=
              fun h => vram_pos_ne hm_pos (by omega) (congrArg Fin.val h)
            dsimp only [τj1]; rw [Function.update_of_ne hne]; exact hyj i
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
            · have hne : (⟨srchVramPos m (m + i.val),
                  lt_of_lt_of_le (srchVramPos_lt hm_pos
                    (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩ :
                  Fin cLen) ≠ ⟨srchVramPos m (m + j), hdst⟩ :=
                fun h => vram_pos_ne hm_pos (by omega) (congrArg Fin.val h)
              dsimp only [τj1]; rw [Function.update_of_ne hne]; exact hbj i hlt
            · have heqf : i = ⟨j, hjlt⟩ := Fin.ext heq
              subst heqf; simp [τj1, bit]
      obtain ⟨loM, τ35, hloM, hinv35, hy35, hb35, hrun33⟩ := h33_loop m le_rfl
      obtain ⟨hst33e, hnh33e, hop33e, hne33e⟩ := psBF_step33_exit (k := k) (spec := spec)
        (mFn := mFn) (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A)
        (qWord := qWord) (inp := enc x) (τ := τ35) (out := []) (s := s33 m loM) rfl
        (by simp only [s33, s31, h30m]; exact Nat.not_lt.mpr le_rfl)
      let s35 := { s33 0 loM with phase := 35 }
      have h33_35 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s33 m loM, τ35, []⟩ ⟨s35, τ35, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by simpa [s35, s33] using hst33e) hnh33e
          (hS33 33 m loM τ35 (Or.inl rfl) le_rfl hloM)
          (hS33 35 0 loM τ35 (Or.inr (Or.inr rfl)) (Nat.zero_le m) hloM)
          (fun op h => by rw [hop33e op h]; exact ⟨trivial, Nat.zero_le _⟩)
          (fun h => absurd h hne33e)
      have hbest_next : BestInv (v + 1) s35.hasBest s35.bestW τ35 := by
        refine Or.inr ⟨rfl, y, fun i => hb35 i i.isLt, hyF, rfl, fun u hu huF => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | rfl
        · rcases h30best with ⟨h0, hall⟩ | ⟨h1, yB, _, _, _, hmin⟩
          · exact absurd huF (hall u hlt)
          · rcases hbetter with h0 | hltW
            · omega
            · exact hltW.le.trans (hmin u hlt huF)
        · exact le_rfl
      exact ⟨_, s35, τ35, rfl, h30n, h30m, h30b, h30s, h30mhi, h30bsh, h30bst, h30blk,
        le_rfl, hloM, h30hi.trans hChi, h30w0.trans hCw0, rfl,
        by dsimp [s35, s33, s31]; rw [hpartM]; exact (hwIn_sum_lt y).le,
        hpM, h30ret.trans hCret, h30qm.trans hCqm, htm33 0 loM,
        hinv35, hy35, hbest_next, (((hrunTm.trans h30_31).trans hrun31).trans h31_33).trans
          (hrun33.trans h33_35)⟩
    · have hcond : ¬ ((s31 m idxM powM).hasBest = 0 ∨
          (s31 m idxM powM).acc < (s31 m idxM powM).bestW) := by
        simpa [s31, hpartM] using hbetter
      rw [ite_eq_right hcond] at hst31e
      let s35 := { s31 m idxM powM with phase := 35, idx := 0 }
      have h31_35 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s31 m idxM powM, τ30, []⟩ ⟨s35, τ30, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single hst31e hnh31e (hS31 m idxM powM le_rfl hiM hpM)
          (hS_bf s35 τ30 (by simp [s35]) h30n h30m h30b h30s h30mhi h30bsh h30bst h30blk
            le_rfl h30lo (h30hi ▸ hChi ▸ hhi1) (h30w0 ▸ hCw0 ▸ hw01) (Nat.zero_le _)
            (by dsimp [s35, s31]; rw [hpartM]; exact (hwIn_sum_lt y).le) hpM
            (h30ret ▸ hCret ▸ hret1) (h30qm ▸ hCqm ▸ hqm1) h30tm)
          (fun op h => by rw [hop31e op h]; exact ⟨trivial, Nat.zero_le _⟩)
          (fun h => absurd h hne31e)
      have hbest_next : BestInv (v + 1) s35.hasBest s35.bestW τ30 := by
        change BestInv (v + 1) s30.hasBest s30.bestW τ30
        rcases h30best with ⟨h0, _⟩ | ⟨h1, yB, hyBv, hyBF, hyBw, hmin⟩
        · exact absurd (Or.inl h0) hbetter
        · refine Or.inr ⟨h1, yB, hyBv, hyBF, hyBw, fun u hu huF => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | rfl
          · exact hmin u hlt huF
          · push Not at hbetter; exact hbetter.2
      exact ⟨_, s35, τ30, rfl, h30n, h30m, h30b, h30s, h30mhi, h30bsh, h30bst, h30blk,
        le_rfl, h30lo, h30hi.trans hChi, h30w0.trans hCw0, rfl,
        by dsimp [s35, s31]; rw [hpartM]; exact (hwIn_sum_lt y).le,
        hpM, h30ret.trans hCret, h30qm.trans hCqm, h30tm,
        h30inv, h30y, hbest_next, ((hrunTm.trans h30_31).trans hrun31).trans h31_35⟩

theorem pspace_run_bruteforce {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (eSt : State ≃ Fin (Nat.card State))
    {mFn bInFn sFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (decR : α × List Bool → Bool) (hdecR : ∀ p, R p ↔ decR p = true)
    (x : α) {cLen : ℕ}
    (hcLen : pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length) *
      srchBlockLen (mFn (enc x).length) ≤ cLen)
    (τ₀ τInit : Fin cLen → Bool) (eArr : ℕ → ℕ)
    (hm_pos : 0 < mFn (enc x).length)
    (hne : ({z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}).Nonempty)
    (htm_comp : ∀ y : Fin (mFn (enc x).length) → Bool, ∃ tLim,
      tm.ComputesInTimeAndSpace (encPair enc encBits (x, List.ofFn y)) [decR (x, List.ofFn y)]
        tLim (sFn (enc x).length))
    (hinv0 : CompInvN (pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length))
      {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)} (wSpec.wIn x) τ₀
      (pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length)) τInit eArr)
    (hvram0 : ∀ v (hv : v < pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length)),
      τInit ⟨srchVramPos (mFn (enc x).length) v,
        lt_of_lt_of_le (srchVramPos_lt hm_pos hv) hcLen⟩ = false)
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
    (hhb1 : s20.hasBest = 0) (_hbw1 : s20.bestW = 0)
    (htm1 : PspaceTmRegsLe s20 (pspaceBmax k (pspaceTmSpecOf tm eSt).nSt (enc x).length
      (mFn (enc x).length) (bInFn (enc x).length) (sFn (enc x).length) cLen)) :
    let spec := pspaceTmSpecOf tm eSt
    let n := (enc x).length
    let m := mFn n
    let bIn := bInFn n
    let bW := srchBFn m bIn
    let Bmax := pspaceBmax k spec.nSt n m bIn (sFn n) cLen
    let Smax := 60 * (Nat.log2 Bmax + 1) + 30
    let Qlen := n + m * bW + bW
    let Pmax := max n cLen
    let M := pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let qWord := fun s τ' => searchQWord wSpec x s.toQParams τ'
    let target : List Bool → Prop := fun yList =>
      ∃ y : Fin m → Bool, yList = List.ofFn y ∧
        IsMinWitness {z : Fin m → Bool | R (x, List.ofFn z)} (wSpec.wIn x) y
    ∃ (tRun : ℕ) (sEnd : PspaceSrchSt) (outF : List Bool),
      sEnd.phase = 99 ∧ ValidSearchOutput encBits target outF ∧
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s20, τInit, []⟩ ⟨sEnd, τ₀, outF⟩ tRun Smax Qlen (bW + 1) Pmax := by
  classical
  intro spec n m bIn bW Bmax Smax Qlen Pmax M A qWord target
  let N := pspaceNBlks k m (sFn n)
  have hn_def : n = (enc x).length := rfl
  have hm_def : m = mFn (enc x).length := rfl
  have hN_def : N = pspaceNBlks k m (sFn n) := rfl
  set sVal := sFn n
  set Mhi := 2 ^ srchEHi m bIn
  set F : Set (Fin m → Bool) := {z : Fin m → Bool | R (x, List.ofFn z)}
  have h1_le_Mhi : 1 ≤ Mhi := Nat.one_le_two_pow
  have h2bW_le_B : 2 ^ bW ≤ Bmax :=
    ((le_max_left (2 ^ bW) 100).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hMhi_le_B : Mhi ≤ Bmax :=
    (Nat.pow_le_pow_right (by omega) (by unfold bW; dsimp only [srchBFn_eq]; omega)).trans h2bW_le_B
  have hbIn_le_bW : bIn ≤ bW := by unfold bW; dsimp only [srchBFn_eq, srchEHi_eq]; omega
  have hbW_le_B : bW ≤ Bmax := Nat.lt_two_pow_self.le.trans h2bW_le_B
  have hm_le_B : m ≤ Bmax :=
    ((lt_two_pow_srchBIdx m).le.trans
      (Nat.pow_le_pow_right (by omega) <| by
        unfold bW; dsimp only [srchBFn_eq, srchEHi_eq]; omega)).trans h2bW_le_B
  have hbl_pos : 1 ≤ srchBlockLen m := by
    dsimp only [srchBlockLen_eq, srchBCat_eq, srchBIdx_eq]; exact Nat.mul_pos hm_pos (by omega)
  have hN_le_cLen : N ≤ cLen := (Nat.le_mul_of_pos_right N hbl_pos).trans hcLen
  have h100_le_B : 100 ≤ Bmax :=
    ((le_max_right (2 ^ bW) 100).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hwIn_sum_lt : ∀ y : Fin m → Bool, subsetWeight (wSpec.wIn x) y < Mhi := fun y => by
    have h1 := subsetWeight_le_mul (fun e => Nat.le_of_lt (wSpec.wIn_lt x e)) y
    have h2 : m * 2 ^ bIn < 2 ^ srchBIdx m * 2 ^ bIn :=
      Nat.mul_lt_mul_of_pos_right (lt_two_pow_srchBIdx m) (Nat.two_pow_pos _)
    rw [← pow_add] at h2
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by
      dsimp only [srchEHi_eq]; omega)))
  have hS_bf : ∀ (s' : PspaceSrchSt) (τ' : Fin cLen → Bool),
      s'.phase ∈ ({15, 20, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39} : Set ℕ) →
      s'.n = n → s'.m = m → s'.bIn = bIn → s'.sVal = sVal →
      s'.mhi = Mhi → s'.bShiftPow = 2 ^ srchBShift m → s'.bStep = 2 ^ (bIn + srchBIdx m) →
      s'.blk = N → s'.e ≤ m → s'.lo ≤ Mhi → s'.hi ≤ Mhi → s'.w0 ≤ Mhi →
      s'.idx ≤ Bmax → s'.acc ≤ Mhi → s'.pow2 ≤ Bmax → s'.retPhase ≤ 99 → s'.qMode ≤ 5 →
      PspaceTmRegsLe s' Bmax →
      (encPspaceSrchSt s').length ≤ Smax ∧ (encSearchQSt (M.qInit (s', 0))).length ≤ Smax := by
    intro s' τ' hph' hn' hm' hb' hs' hmhi' hbsh' hbst' hblk' he' hlo' hhi' hw0' hidx' hacc' hpow'
      hret' hqm' htm'
    have hph_le : s'.phase ≤ 99 := by
      rcases hph' with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    have hv' : s'.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen :=
      pspace_hv_def x s' hn' hm' hb'
        (by rcases hph' with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide)
    exact pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x s' τ' hph_le hn' hm' hb' hs'
      hmhi'.le hbsh'.le hbst'.le (hblk'.symm ▸ hN_le_cLen) he' hlo' hhi' hw0' hidx' hacc' hpow'
      hret' hqm' htm' hv'
  let BestInv := PspaceBestInv F (wSpec.wIn x) hcLen hm_pos
  have hone_cand := pspace_bruteforce_one_cand tm eSt hm hb wSpec R decR hdecR x hcLen τ₀ eArr
    hm_pos htm_comp s20 hhi1 hw01 hret1 hqm1
  -- Binary increment step from `phase 35` (`idx = 0`) on `yOfNat m v`:
  -- if `v + 1 < 2 ^ m`, returns to `phase 20` with `yOfNat m (v + 1)`;
  -- if `v + 1 = 2 ^ m`, exits to `phase 37`.
  have hincr_loop : ∀ (v : ℕ) (hv : v < 2 ^ m) (s35 : PspaceSrchSt) (τ35 : Fin cLen → Bool),
      s35.phase = 35 → s35.n = n → s35.m = m → s35.bIn = bIn → s35.sVal = sVal →
      s35.mhi = Mhi → s35.bShiftPow = 2 ^ srchBShift m → s35.bStep = 2 ^ (bIn + srchBIdx m) →
      s35.blk = N → s35.e ≤ m → s35.lo ≤ Mhi → s35.hi = s20.hi → s35.w0 = s20.w0 →
      s35.idx = 0 → s35.acc ≤ Mhi → s35.pow2 ≤ Bmax →
      s35.retPhase = s20.retPhase → s35.qMode = s20.qMode → PspaceTmRegsLe s35 Bmax →
      CompInvN N F (wSpec.wIn x) τ₀ N τ35 eArr →
      (∀ i : Fin m, τ35 ⟨srchVramPos m i.val,
        lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩ =
        yOfNat m v i) →
      ∀ (r : ℕ) (hr : r ≤ m), (∀ j < r, Nat.testBit v j = true) →
        ∃ (tr lor : ℕ) (τr : Fin cLen → Bool), lor ≤ Mhi ∧
          CompInvN N F (wSpec.wIn x) τ₀ N τr eArr ∧
          (∀ i : Fin m, τr ⟨srchVramPos m (m + i.val),
            lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩ =
            τ35 ⟨srchVramPos m (m + i.val),
              lt_of_lt_of_le (srchVramPos_lt hm_pos
                (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩) ∧
          (∀ i : Fin m, τr ⟨srchVramPos m i.val,
            lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩ =
            if i.val < r then false else yOfNat m v i) ∧
          StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
            ⟨s35, τ35, []⟩ ⟨{ s35 with idx := r, lo := lor }, τr, []⟩
            tr Smax Qlen (bW + 1) Pmax := by
    intro v _ s35 τ35 hph35 hn35 hm35 hb35 hs35 hmhi35 hbsh35 hbst35 hblk35 he35 hlo35 hhi35 hw035
      hidx35 hacc35 hpow35 hret35 hqm35 htm35 hinv35 hy35 r hr hall1
    induction r with
    | zero =>
      have heq : { s35 with idx := 0, lo := s35.lo } = s35 := by
        cases s35; dsimp at hidx35; subst hidx35; rfl
      refine ⟨0, s35.lo, τ35, hlo35, hinv35, fun _ => rfl, fun i => by simpa using hy35 i, ?_⟩
      rw [heq]
      exact StepRun.refl (hS_bf s35 τ35 (by simp [hph35]) hn35 hm35 hb35 hs35 hmhi35 hbsh35 hbst35
        hblk35 he35 hlo35 (hhi35 ▸ hhi1) (hw035 ▸ hw01) (hidx35 ▸ Nat.zero_le _) hacc35 hpow35
        (hret35 ▸ hret1) (hqm35 ▸ hqm1) htm35)
    | succ r ihr =>
      obtain ⟨tr, lor, τr, hlor, hinvr, hbr, hyr, hrunr⟩ :=
        ihr (by omega) fun j hj => hall1 j (by omega)
      have hrlt : r < m := by omega
      have haddr : srchVramPos m r < cLen :=
        lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen
      have hbit1 : τr ⟨srchVramPos m r, haddr⟩ = true := by
        have := hyr ⟨r, hrlt⟩; simpa [yOfNat, hall1 r (Nat.lt_succ_self r)] using this
      obtain ⟨hst35, hnh35, hop35, hne35⟩ := psBF_step35_loop (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τr) (out := []) (s := { s35 with idx := r, lo := lor }) hph35
        (by simpa [hm35] using hrlt) (by simpa [hm35] using haddr)
      have hfeq : (⟨srchVramPos s35.m r, by simpa [hm35] using haddr⟩ : Fin cLen) =
          ⟨srchVramPos m r, haddr⟩ := Fin.ext (by simp [hm35])
      have hstep1 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨{ s35 with idx := r, lo := lor }, τr, []⟩
          ⟨{ s35 with phase := 36, idx := r, lo := 1 }, τr, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by rw [hst35, hfeq, hbit1]; simp) hnh35
          (hS_bf _ τr (by simp [hph35]) hn35 hm35 hb35 hs35 hmhi35 hbsh35 hbst35 hblk35 he35 hlor
            (hhi35 ▸ hhi1) (hw035 ▸ hw01) ((by omega : r ≤ m).trans hm_le_B) hacc35 hpow35
            (hret35 ▸ hret1) (hqm35 ▸ hqm1) htm35)
          (hS_bf _ τr (by simp) hn35 hm35 hb35 hs35 hmhi35 hbsh35 hbst35 hblk35 he35 h1_le_Mhi
            (hhi35 ▸ hhi1) (hw035 ▸ hw01) ((by omega : r ≤ m).trans hm_le_B) hacc35 hpow35
            (hret35 ▸ hret1) (hqm35 ▸ hqm1) htm35)
          (fun op h => by
            rw [hop35 op h]; simp only [hm35]
            exact ⟨haddr, (le_of_lt haddr).trans (le_max_right _ _)⟩)
          (fun h => absurd h hne35)
      set τr1 := Function.update τr ⟨srchVramPos m r, haddr⟩ false
      obtain ⟨hst36, hnh36, hop36, hne36⟩ := psBF_step36 (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τr) (out := []) (s := { s35 with phase := 36, idx := r, lo := 1 })
        rfl (by simpa [hm35] using haddr)
      have hstep2 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨{ s35 with phase := 36, idx := r, lo := 1 }, τr, []⟩
          ⟨{ s35 with idx := r + 1, lo := 1 }, τr1, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          rw [hst36]; congr 1
          · cases s35; dsimp at hph35; subst hph35; rfl
          · simp [hfeq, τr1])
          hnh36
          (hS_bf _ τr (by simp) hn35 hm35 hb35 hs35 hmhi35 hbsh35 hbst35 hblk35 he35 h1_le_Mhi
            (hhi35 ▸ hhi1) (hw035 ▸ hw01) ((by omega : r ≤ m).trans hm_le_B) hacc35 hpow35
            (hret35 ▸ hret1) (hqm35 ▸ hqm1) htm35)
          (hS_bf _ τr1 (by simp [hph35]) hn35 hm35 hb35 hs35 hmhi35 hbsh35 hbst35 hblk35 he35
            h1_le_Mhi (hhi35 ▸ hhi1) (hw035 ▸ hw01) (hr.trans hm_le_B) hacc35 hpow35
            (hret35 ▸ hret1) (hqm35 ▸ hqm1) htm35)
          (fun op h => by
            rw [hop36 op h]; simp only [hm35]
            exact ⟨haddr, (le_of_lt haddr).trans (le_max_right _ _)⟩)
          (fun h => absurd h hne36)
      refine ⟨tr + 2, 1, τr1, h1_le_Mhi,
        compInvN_update_vram hm_pos hinvr r
          (by unfold N; dsimp only [pspaceNBlks_eq]; omega) haddr false,
        fun i => ?_, fun i => ?_, (hrunr.trans hstep1).trans hstep2⟩
      · have hne : (⟨srchVramPos m (m + i.val),
            lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩ :
            Fin cLen) ≠ ⟨srchVramPos m r, haddr⟩ :=
          fun h => vram_pos_ne hm_pos (by omega) (congrArg Fin.val h)
        dsimp only [τr1]; rw [Function.update_of_ne hne]; exact hbr i
      · by_cases hi : i.val = r
        · have heq : (⟨srchVramPos m i.val,
              lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩
                :
              Fin cLen) = ⟨srchVramPos m r, haddr⟩ := Fin.ext (by simp [hi])
          dsimp only [τr1]; rw [heq, Function.update_self]; simp [hi]
        · have hne : (⟨srchVramPos m i.val,
              lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩
                :
              Fin cLen) ≠ ⟨srchVramPos m r, haddr⟩ :=
            fun h => vram_pos_ne hm_pos (by omega) (congrArg Fin.val h)
          dsimp only [τr1]; rw [Function.update_of_ne hne, hyr i]
          have hiff : i.val < r + 1 ↔ i.val < r := by omega
          simp [hiff]
  -- Outer induction over `v ≤ 2 ^ m - 1`, reaching `phase 20` at index `v`.
  have houter : ∀ v < 2 ^ m, ∃ (tV : ℕ) (sV : PspaceSrchSt) (τV : Fin cLen → Bool),
      sV.phase = 20 ∧ sV.n = n ∧ sV.m = m ∧ sV.bIn = bIn ∧ sV.sVal = sVal ∧
      sV.mhi = Mhi ∧ sV.bShiftPow = 2 ^ srchBShift m ∧ sV.bStep = 2 ^ (bIn + srchBIdx m) ∧
      sV.blk = N ∧ sV.e ≤ m ∧ sV.lo ≤ Mhi ∧ sV.hi = s20.hi ∧ sV.w0 = s20.w0 ∧
      sV.idx = 0 ∧ sV.acc ≤ Mhi ∧ sV.pow2 ≤ Bmax ∧
      sV.retPhase = s20.retPhase ∧ sV.qMode = s20.qMode ∧ PspaceTmRegsLe sV Bmax ∧
      CompInvN N F (wSpec.wIn x) τ₀ N τV eArr ∧
      (∀ i : Fin m, τV ⟨srchVramPos m i.val,
        lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩ =
        yOfNat m v i) ∧
      BestInv v sV.hasBest sV.bestW τV ∧
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s20, τInit, []⟩ ⟨sV, τV, []⟩ tV Smax Qlen (bW + 1) Pmax := by
    intro v hv
    induction v with
    | zero =>
      refine ⟨0, s20, τInit, hph, hn1, hm1, hb1, hs1, hmhi1, hbsh1, hbst1, hblk1, he1, hlo1,
        rfl, rfl, hidx1, hacc1, hpow1, rfl, rfl, htm1, hinv0,
        fun i => by
          simpa [yOfNat] using hvram0 i.val (by dsimp only [pspaceNBlks_eq]; omega),
        Or.inl ⟨hhb1, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
        StepRun.refl (hS_bf s20 τInit (by simp [hph]) hn1 hm1 hb1 hs1 hmhi1 hbsh1 hbst1 hblk1 he1
          hlo1 hhi1 hw01 (hidx1 ▸ Nat.zero_le _) hacc1 hpow1 hret1 hqm1 htm1)⟩
    | succ v ihv =>
      obtain ⟨tV, sV, τV, hVph, hVn, hVm, hVb, hVs, hVmhi, hVbsh, hVbst, hVblk, hVe, hVlo, hVhi,
        hVw0, hVidx, hVacc, hVpow, hVret, hVqm, hVtm, hVinv, hVy, hVbest, hVrun⟩ := ihv (by omega)
      obtain ⟨tC, s35, τ35, h35ph, h35n, h35m, h35b, h35s, h35mhi, h35bsh, h35bst, h35blk, h35e,
        h35lo, h35hi, h35w0, h35idx, h35acc, h35pow, h35ret, h35qm, h35tm, h35inv, h35y, h35best,
        hrunC⟩ :=
        hone_cand v (by change v < 2 ^ m; omega) sV τV hVph hVn hVm hVb hVs hVmhi hVbsh hVbst hVblk
          hVe hVlo hVhi hVw0 hVidx hVacc hVpow hVret hVqm hVtm hVinv hVy hVbest
      change s35.m = m at h35m
      -- Since `v + 1 < 2 ^ m`, there is a first `0`-bit `r < m` of `v`.
      have hex0 : ∃ j, j < m ∧ Nat.testBit v j = false := by
        by_contra hall; push Not at hall
        have hall1 : ∀ j < m, Nat.testBit v j = true := fun j hj => by
          cases h : Nat.testBit v j with
          | true => rfl
          | false => exact absurd h (hall j hj)
        have hsum : v = 2 ^ m - 1 := by
          refine Nat.eq_of_testBit_eq fun i => ?_
          by_cases hi : i < m
          · rw [hall1 i hi, Nat.testBit_two_pow_sub_one]; simp [hi]
          · have hv_lt_2i : v < 2 ^ i := lt_of_lt_of_le (show v < 2 ^ m by omega)
              (Nat.pow_le_pow_right (by omega) (by omega))
            rw [Nat.testBit_lt_two_pow hv_lt_2i, Nat.testBit_two_pow_sub_one]; simp [hi]
        omega
      set r := Nat.find hex0
      obtain ⟨hr_lt, hr_zero⟩ := Nat.find_spec hex0
      have hr_ones : ∀ j < r, Nat.testBit v j = true := fun j hj => by
        cases h : Nat.testBit v j with
        | true => rfl
        | false => exact absurd ⟨hj.trans hr_lt, h⟩ (Nat.find_min hex0 hj)
      obtain ⟨tr, lor, τr, hlor, hinvr, hbr, hyr, hrunr⟩ :=
        hincr_loop v (by omega) s35 τ35 h35ph h35n h35m h35b h35s h35mhi h35bsh h35bst h35blk
          h35e h35lo h35hi h35w0 h35idx h35acc h35pow h35ret h35qm h35tm h35inv h35y r hr_lt.le
          hr_ones
      have haddr : srchVramPos m r < cLen :=
        lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen
      have hbit0 : τr ⟨srchVramPos m r, haddr⟩ = false := by
        have := hyr ⟨r, hr_lt⟩
        simp only [Nat.lt_irrefl, ↓reduceIte, yOfNat] at this
        rw [hr_zero] at this; exact this
      obtain ⟨hst35, hnh35, hop35, hne35⟩ := psBF_step35_loop (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τr) (out := []) (s := { s35 with idx := r, lo := lor }) h35ph
        (by dsimp only; rw [h35m]; exact hr_lt) (by simpa [h35m] using haddr)
      have hfeq : (⟨srchVramPos s35.m r, by simpa [h35m] using haddr⟩ : Fin cLen) =
          ⟨srchVramPos m r, haddr⟩ := Fin.ext (by simp [h35m])
      have hstep1 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨{ s35 with idx := r, lo := lor }, τr, []⟩
          ⟨{ s35 with phase := 36, idx := r, lo := 0 }, τr, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by rw [hst35]; dsimp only; rw [hfeq, hbit0]; simp) hnh35
          (hS_bf _ τr (by simp [h35ph]) h35n h35m h35b h35s h35mhi h35bsh h35bst h35blk h35e hlor
            (h35hi ▸ hhi1) (h35w0 ▸ hw01) (hr_lt.le.trans hm_le_B) h35acc h35pow
            (h35ret ▸ hret1) (h35qm ▸ hqm1) h35tm)
          (hS_bf _ τr (by simp) h35n h35m h35b h35s h35mhi h35bsh h35bst h35blk h35e (Nat.zero_le _)
            (h35hi ▸ hhi1) (h35w0 ▸ hw01) (hr_lt.le.trans hm_le_B) h35acc h35pow
            (h35ret ▸ hret1) (h35qm ▸ hqm1) h35tm)
          (fun op h => by
            rw [hop35 op h]; simp only [h35m]
            exact ⟨haddr, (le_of_lt haddr).trans (le_max_right _ _)⟩)
          (fun h => absurd h hne35)
      set τN := Function.update τr ⟨srchVramPos m r, haddr⟩ true
      obtain ⟨hst36, hnh36, hop36, hne36⟩ := psBF_step36 (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τr) (out := []) (s := { s35 with phase := 36, idx := r, lo := 0 })
        rfl (by simpa [h35m] using haddr)
      let sNext := { s35 with phase := 20, idx := 0, lo := 0 }
      have hstep2 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨{ s35 with phase := 36, idx := r, lo := 0 }, τr, []⟩
          ⟨sNext, τN, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          rw [hst36]; congr 1
          simp [hfeq, τN])
          hnh36
          (hS_bf _ τr (by simp) h35n h35m h35b h35s h35mhi h35bsh h35bst h35blk h35e (Nat.zero_le _)
            (h35hi ▸ hhi1) (h35w0 ▸ hw01) (hr_lt.le.trans hm_le_B) h35acc h35pow
            (h35ret ▸ hret1) (h35qm ▸ hqm1) h35tm)
          (hS_bf sNext τN (by simp [sNext]) h35n h35m h35b h35s h35mhi h35bsh h35bst h35blk h35e
            (Nat.zero_le _) (h35hi ▸ hhi1) (h35w0 ▸ hw01) (Nat.zero_le _) h35acc h35pow
            (h35ret ▸ hret1) (h35qm ▸ hqm1) h35tm)
          (fun op h => by
            rw [hop36 op h]; simp only [h35m]
            exact ⟨haddr, (le_of_lt haddr).trans (le_max_right _ _)⟩)
          (fun h => absurd h hne36)
      have hyN : ∀ i : Fin m, τN ⟨srchVramPos m i.val,
          lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩ =
          yOfNat m (v + 1) i := by
        intro i
        unfold yOfNat
        rw [testBit_succ_of_low_ones hr_ones hr_zero i.val]
        by_cases hi : i.val = r
        · have heq : (⟨srchVramPos m i.val,
              lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩
                :
              Fin cLen) = ⟨srchVramPos m r, haddr⟩ := Fin.ext (by simp [hi])
          dsimp only [τN]; rw [heq, Function.update_self]; simp [hi]
        · have hne : (⟨srchVramPos m i.val,
              lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩
                :
              Fin cLen) ≠ ⟨srchVramPos m r, haddr⟩ :=
            fun h => vram_pos_ne hm_pos (by omega) (congrArg Fin.val h)
          dsimp only [τN]; rw [Function.update_of_ne hne, hyr i]
          simp [hi, yOfNat]
      have hbestN : BestInv (v + 1) sNext.hasBest sNext.bestW τN := by
        change BestInv (v + 1) s35.hasBest s35.bestW τN
        rcases h35best with ⟨h0, hall⟩ | ⟨h1, yB, hyBv, hyBF, hyBw, hmin⟩
        · exact Or.inl ⟨h0, hall⟩
        · refine Or.inr ⟨h1, yB, fun i => ?_, hyBF, hyBw, hmin⟩
          have hne : (⟨srchVramPos m (m + i.val),
              lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩
                :
              Fin cLen) ≠ ⟨srchVramPos m r, haddr⟩ :=
            fun h => vram_pos_ne hm_pos (by omega) (congrArg Fin.val h)
          dsimp only [τN]; rw [Function.update_of_ne hne, hbr i]; exact hyBv i
      exact ⟨_, sNext, τN, rfl, h35n, h35m, h35b, h35s, h35mhi, h35bsh, h35bst, h35blk, h35e,
        Nat.zero_le _, h35hi, h35w0, rfl, h35acc, h35pow, h35ret, h35qm, h35tm,
        compInvN_update_vram hm_pos hinvr r
          (by unfold N; dsimp only [pspaceNBlks_eq]; omega) haddr true,
        hyN, hbestN, (((hVrun.trans hrunC).trans hrunr).trans hstep1).trans hstep2⟩
  -- Run the last candidate `v = 2 ^ m - 1`, exit `phase 35 -> 37`, emit `yBest`, decompress!
  have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  obtain ⟨tLast, sLast, τLast, hLph, hLn, hLm, hLb, hLs, hLmhi, hLbsh, hLbst, hLblk, hLe, hLlo,
    hLhi, hLw0, hLidx, hLacc, hLpow, hLret, hLqm, hLtm, hLinv, hLy, hLbest, hLrun⟩ :=
    houter (2 ^ m - 1) (by omega)
  obtain ⟨tC, s35, τ35, h35ph, h35n, h35m, h35b, h35s, h35mhi, h35bsh, h35bst, h35blk, h35e,
    h35lo, h35hi, h35w0, h35idx, h35acc, h35pow, h35ret, h35qm, h35tm, h35inv, h35y, h35best,
    hrunC⟩ :=
    hone_cand (2 ^ m - 1) (by change 2 ^ m - 1 < 2 ^ m; omega) sLast τLast hLph hLn hLm hLb hLs
      hLmhi hLbsh hLbst hLblk hLe hLlo hLhi hLw0 hLidx hLacc hLpow hLret hLqm hLtm hLinv hLy hLbest
  change s35.m = m at h35m
  change BestInv (2 ^ m - 1 + 1) s35.hasBest s35.bestW τ35 at h35best
  have hall_ones : ∀ j < m, Nat.testBit (2 ^ m - 1) j = true := fun j hj => by
    rw [Nat.testBit_two_pow_sub_one]; simp [hj]
  obtain ⟨tr, lor, τr, hlor, hinvr, hbr, _, hrunr⟩ :=
    hincr_loop (2 ^ m - 1) (by omega) s35 τ35 h35ph h35n h35m h35b h35s h35mhi h35bsh h35bst
      h35blk h35e h35lo h35hi h35w0 h35idx h35acc h35pow h35ret h35qm h35tm h35inv h35y m le_rfl
      hall_ones
  -- Extract minimum witness `yBest` from `h35best` (`2 ^ m - 1 + 1 = 2 ^ m`).
  have hyBest_spec : ∃ yB : Fin m → Bool,
      (∀ i : Fin m, τr ⟨srchVramPos m (m + i.val),
        lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen⟩ =
          yB i) ∧
      IsMinWitness F (wSpec.wIn x) yB := by
    rw [Nat.sub_add_cancel h2m_pos] at h35best
    rcases h35best with ⟨_, hall⟩ | ⟨_, yB, hyBv, hyBF, hyBw, hmin⟩
    · obtain ⟨y0, hy0⟩ := hne
      have hidx := yToNat_lt y0
      have hyeq := yOfNat_yToNat y0
      exact absurd (hyeq.symm ▸ hy0) (hall (yToNat y0) hidx)
    · refine ⟨yB, fun i => (hbr i).trans (hyBv i), hyBF, fun z hz => ?_⟩
      rw [← hyBw]
      have hz' : yOfNat m (yToNat z) ∈ F := by rw [yOfNat_yToNat]; exact hz
      have hle := hmin (yToNat z) (yToNat_lt z) hz'
      rw [yOfNat_yToNat] at hle; exact hle
  obtain ⟨yB, hyB_vram, hyB_min⟩ := hyBest_spec
  -- Phase 35 exit -> Phase 37 -> Phase 38/39 emit `true :: List.ofFn yB` -> Phase 15.
  obtain ⟨hst35e, hnh35e, hop35e, hne35e⟩ := psBF_step35_exit (k := k) (spec := spec) (mFn := mFn)
    (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
    (inp := enc x) (τ := τr) (out := []) (s := { s35 with idx := m, lo := lor }) h35ph
    (by simp [h35m])
  let s37 := { s35 with phase := 37, idx := m, lo := lor }
  have h35_37 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
      ⟨{ s35 with idx := m, lo := lor }, τr, []⟩ ⟨s37, τr, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
    StepRun.single hst35e hnh35e
      (hS_bf _ τr (by simp [h35ph]) h35n h35m h35b h35s h35mhi h35bsh h35bst h35blk h35e hlor
        (h35hi ▸ hhi1) (h35w0 ▸ hw01) hm_le_B h35acc h35pow (h35ret ▸ hret1) (h35qm ▸ hqm1) h35tm)
      (hS_bf s37 τr (by simp [s37]) h35n h35m h35b h35s h35mhi h35bsh h35bst h35blk h35e hlor
        (h35hi ▸ hhi1) (h35w0 ▸ hw01) hm_le_B h35acc h35pow (h35ret ▸ hret1) (h35qm ▸ hqm1) h35tm)
      (fun op h => by rw [hop35e op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne35e)
  obtain ⟨hst37, hnh37, hop37, hne37⟩ := psBF_step37 (k := k) (spec := spec) (mFn := mFn)
    (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
    (inp := enc x) (τ := τr) (out := []) (s := s37) rfl
  let s38 (j lo' : ℕ) : PspaceSrchSt := { s35 with phase := 38, idx := j, lo := lo' }
  have hS38 : ∀ (ph j lo' : ℕ), (ph = 38 ∨ ph = 39 ∨ ph = 15) → j ≤ m → lo' ≤ Mhi →
      (encPspaceSrchSt { s38 j lo' with phase := ph }).length ≤ Smax ∧
      (encSearchQSt (M.qInit ({ s38 j lo' with phase := ph }, 0))).length ≤ Smax :=
    fun ph j lo' hph' hj hlo' =>
      hS_bf _ τr (by rcases hph' with rfl | rfl | rfl <;> simp) h35n h35m h35b h35s h35mhi h35bsh
        h35bst h35blk h35e hlo' (h35hi ▸ hhi1) (h35w0 ▸ hw01) (hj.trans hm_le_B) h35acc h35pow
        (h35ret ▸ hret1) (h35qm ▸ hqm1) h35tm
  have h37_38 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
      ⟨s37, τr, []⟩ ⟨s38 0 lor, τr, [true]⟩ 1 Smax Qlen (bW + 1) Pmax :=
    StepRun.single (by simpa [s37, s38] using hst37) hnh37
      (hS_bf s37 τr (by simp [s37]) h35n h35m h35b h35s h35mhi h35bsh h35bst h35blk h35e hlor
        (h35hi ▸ hhi1) (h35w0 ▸ hw01) hm_le_B h35acc h35pow (h35ret ▸ hret1) (h35qm ▸ hqm1) h35tm)
      (hS38 38 0 lor (Or.inl rfl) (Nat.zero_le m) hlor)
      (fun op h => by rw [hop37 op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne37)
  have h38_loop : ∀ j (hj : j ≤ m), ∃ loj ≤ Mhi,
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s38 0 lor, τr, [true]⟩
        ⟨s38 j loj, τr, true :: List.ofFn (fun i : Fin j => yB ⟨i.val, i.isLt.trans_le hj⟩)⟩
        (2 * j) Smax Qlen (bW + 1) Pmax := by
    intro j hj
    induction j with
    | zero => exact ⟨lor, hlor, StepRun.refl (hS38 38 0 lor (Or.inl rfl) (Nat.zero_le m) hlor)⟩
    | succ j ihj =>
      obtain ⟨loj, hloj, hrunj⟩ := ihj (by omega)
      have hjlt : j < m := by omega
      have haddr : srchVramPos m (m + j) < cLen :=
        lt_of_lt_of_le (srchVramPos_lt hm_pos (by dsimp only [pspaceNBlks_eq]; omega)) hcLen
      set bit := yB ⟨j, hjlt⟩
      have hbit_le : (if bit then (1 : ℕ) else 0) ≤ Mhi := by split_ifs <;> omega
      obtain ⟨hst38, hnh38, hop38, hne38⟩ := psBF_step38_loop (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τr)
        (out := true :: List.ofFn (fun i : Fin j => yB ⟨i.val, i.isLt.trans_le (by omega)⟩))
        (s := s38 j loj) rfl (by simpa [s38, h35m] using hjlt) (by simpa [s38, h35m] using haddr)
      have hstep1 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s38 j loj, τr,
            true :: List.ofFn (fun i : Fin j => yB ⟨i.val, i.isLt.trans_le (by omega)⟩)⟩
          ⟨{ s38 j (if bit then 1 else 0) with phase := 39 }, τr,
            true :: List.ofFn (fun i : Fin j => yB ⟨i.val, i.isLt.trans_le (by omega)⟩)⟩
          1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          rw [hst38]; congr 1; dsimp only [s38]; congr 1
          have hfeq : (⟨srchVramPos s35.m (s35.m + j),
              by simpa [h35m] using haddr⟩ : Fin cLen) =
              ⟨srchVramPos m (m + j), haddr⟩ := Fin.ext (by simp [h35m])
          rw [hfeq, hyB_vram ⟨j, hjlt⟩])
          hnh38 (hS38 38 j loj (Or.inl rfl) (by omega) hloj)
          (hS38 39 j (if bit then 1 else 0) (Or.inr (Or.inl rfl)) (by omega) hbit_le)
          (fun op h => by
            rw [hop38 op h]; simp only [s38, h35m]
            exact ⟨haddr, (le_of_lt haddr).trans (le_max_right _ _)⟩)
          (fun h => absurd h hne38)
      obtain ⟨hst39, hnh39, hop39, hne39⟩ := psBF_step39 (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τr)
        (out := true :: List.ofFn (fun i : Fin j => yB ⟨i.val, i.isLt.trans_le (by omega)⟩))
        (s := { s38 j (if bit then 1 else 0) with phase := 39 }) rfl
      have hbdec : decide ((if bit then (1 : ℕ) else 0) = 1) = bit := by cases bit <;> rfl
      have hout_eq :
          (true :: List.ofFn (fun i : Fin j => yB ⟨i.val, i.isLt.trans_le (by omega)⟩)) ++ [bit] =
          true :: List.ofFn (fun i : Fin (j + 1) => yB ⟨i.val, i.isLt.trans_le hj⟩) := by
        rw [List.cons_append]; congr 1
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        simp only [List.length_append, List.length_ofFn, List.length_singleton] at h1
        by_cases hij : i < j
        · rw [List.getElem_append_left (by simp [hij]), List.getElem_ofFn, List.getElem_ofFn]
        · have hieq : i = j := by omega
          subst hieq
          rw [List.getElem_append_right (by simp), List.getElem_ofFn]; simp [bit]
      have hstep2 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨{ s38 j (if bit then 1 else 0) with phase := 39 }, τr,
            true :: List.ofFn (fun i : Fin j => yB ⟨i.val, i.isLt.trans_le (by omega)⟩)⟩
          ⟨s38 (j + 1) (if bit then 1 else 0), τr,
            true :: List.ofFn (fun i : Fin (j + 1) => yB ⟨i.val, i.isLt.trans_le hj⟩)⟩
          1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by simpa [s38, hbdec, hout_eq] using hst39) hnh39
          (hS38 39 j (if bit then 1 else 0) (Or.inr (Or.inl rfl)) (by omega) hbit_le)
          (hS38 38 (j + 1) (if bit then 1 else 0) (Or.inl rfl) hj hbit_le)
          (fun op h => by rw [hop39 op h]; exact ⟨trivial, Nat.zero_le _⟩)
          (fun h => absurd h hne39)
      exact ⟨if bit then 1 else 0, hbit_le,
        by simpa [Nat.mul_succ, Nat.add_assoc] using (hrunj.trans hstep1).trans hstep2⟩
  obtain ⟨lom, hlom, hrun38⟩ := h38_loop m le_rfl
  obtain ⟨hst38e, hnh38e, hop38e, hne38e⟩ := psBF_step38_exit (k := k) (spec := spec) (mFn := mFn)
    (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
    (inp := enc x) (τ := τr) (out := true :: List.ofFn yB) (s := s38 m lom) rfl
    (by simp [s38, h35m])
  let s15 := { s38 m lom with phase := 15 }
  have h38_15 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
      ⟨s38 m lom, τr, true :: List.ofFn yB⟩ ⟨s15, τr, true :: List.ofFn yB⟩
      1 Smax Qlen (bW + 1) Pmax :=
    StepRun.single hst38e hnh38e (hS38 38 m lom (Or.inl rfl) le_rfl hlom)
      (hS38 15 m lom (Or.inr (Or.inr rfl)) le_rfl hlom)
      (fun op h => by rw [hop38e op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne38e)
  -- Phase 15: decompress all `N` blocks back to `τ₀` and halt in `phase 99`.
  obtain ⟨tDec, _, sEnd, hEnd99, hrunDec⟩ :=
    pspace_run_decompress (k := k) (spec := spec) (sFn := sFn) hm hb wSpec R x hcLen τ₀ hm_pos hne
      N τr eArr (true :: List.ofFn yB) s15 rfl h35n h35m h35b h35s h35mhi h35bsh h35bst h35blk
      h35e hlom (h35hi ▸ hhi1) (h35w0 ▸ hw01) hm_le_B h35acc h35pow (h35ret ▸ hret1)
      (h35qm ▸ hqm1) h35tm hinvr
  have hout_ok : ValidSearchOutput encBits target (true :: List.ofFn yB) := by
    have htar : target (List.ofFn yB) := ⟨yB, rfl, hyB_min⟩
    dsimp only [ValidSearchOutput_eq]; rw [ite_eq_left ⟨_, htar⟩]
    exact ⟨_, htar, rfl⟩
  exact ⟨_, sEnd, true :: List.ofFn yB, hEnd99, hout_ok,
    ((((((hLrun.trans hrunC).trans hrunr).trans h35_37).trans h37_38).trans
      (by simpa using hrun38)).trans h38_15).trans hrunDec⟩

end BruteForceTrace

end

end Papers.arxiv_2512_09374
