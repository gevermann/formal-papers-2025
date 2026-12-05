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


public import Papers.arxiv_2512_09374.SearchToDecisionCLPCompress
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-Cardinality `CLP` Search-to-Decision Theorem (`search.tex:397-401`)

Proves exact simulation, polynomial outer time, `O(log n)` workspace, catalytic tape restoration,
and oracle elimination for `fixedCardMachine`:

* `Papers.arxiv_2512_09374.minWeightSearch_CLPSearchWithOracle_of_fixedCard`: fixed-cardinality
  minimum-weight search reduces to `WeightedDecisionOracle` in `CLP^{L_w}`.
* `Papers.arxiv_2512_09374.minWeightSearch_CLPSearch_of_fixedCard`: when
  `WeightedDecisionOracle ∈ CLP`, fixed-cardinality minimum-weight search lies in `CLP` (and hence
  `CL`), proving the `CLP` remark at `search.tex:397-401` used for all three applications in
  `cor:srchalgos`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity

/-! ### 3. Full Exact Simulation of `fixedCardMachine` -/

section FixedCardSimulation

/-- Exact simulation of `fixedCardMachine` on any instance `x` and initial catalytic tape `τ₀`. -/
theorem fixedCardMachine_simulates {α : Type} {enc : α ↪ List Bool}
    {mFn bInFn kFn : ℕ → ℕ}
    (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn)
    (R : α × List Bool → Prop)
    (hcard : ∀ x (y : Fin (mFn (enc x).length) → Bool),
      R (x, List.ofFn y) → hammingWeight y = kFn (enc x).length)
    (x : α) {cLen : ℕ}
    (hcLen : mFn (enc x).length * srchBlockLen (mFn (enc x).length) ≤ cLen)
    (τ₀ : Fin cLen → Bool) :
    let n := (enc x).length
    let m := mFn n
    let bIn := bInFn n
    let bW := srchBFn m bIn
    let Bmax := max (max n cLen) (max (2 ^ bW) (max (kFn n) 100))
    let Qlen := n + m * bW + bW
    let Tmax := n + bW + 20 + m * (bW + m * (srchBCat m + bIn + 6) + 4 * srchBCat m + 16) +
      m * (srchBIdx m + 2 * bW + 4 * srchBCat m + 20) + (bW + 4 * m + 12)
    let M := fixedCardMachine mFn bInFn kFn wSpec.bitPos
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let qWord := fun s τ' => searchQWord wSpec x s.toQParams τ'
    let target : List Bool → Prop := fun yList =>
      ∃ y : Fin m → Bool, yList = List.ofFn y ∧
        IsMinWitness {z : Fin m → Bool | R (x, List.ofFn z)} (wSpec.wIn x) y
    ∃ T ≤ Tmax,
      M.halted (M.run A qWord (enc x) τ₀ T).state = true ∧
      (∀ j < T, M.halted (M.run A qWord (enc x) τ₀ j).state = false) ∧
      ValidSearchOutput encBits target (M.run A qWord (enc x) τ₀ T).output ∧
      (M.run A qWord (enc x) τ₀ T).catTape = τ₀ ∧
      (∀ j ≤ T, (encFixedCardSt (M.run A qWord (enc x) τ₀ j).state).length ≤
          36 * (Nat.log2 Bmax + 1) + 18 ∧
        (encSearchQSt (M.qInit ((M.run A qWord (enc x) τ₀ j).state, 0))).length ≤
          36 * (Nat.log2 Bmax + 1) + 18) ∧
      (∀ j < T, ∀ op, M.stepOp (M.run A qWord (enc x) τ₀ j).state = some op →
        op.IsOuterAllowed cLen ∧ op.scanPos ≤ max n cLen) ∧
      (∀ j < T, M.stepOp (M.run A qWord (enc x) τ₀ j).state = none →
        (qWord (M.run A qWord (enc x) τ₀ j).state
          (M.run A qWord (enc x) τ₀ j).catTape).length ≤ Qlen ∧
        M.QReaderSpecAt encSearchQSt (enc x) qWord (M.run A qWord (enc x) τ₀ j).state
          (M.run A qWord (enc x) τ₀ j).catTape (bW + 1)
          (36 * (Nat.log2 Bmax + 1) + 18) (max n cLen)) := by
  classical
  intro n m bIn bW Bmax Qlen Tmax M A qWord target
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
  have hB_n : n ≤ Bmax := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB_c : cLen ≤ Bmax := le_trans (le_max_right _ _) (le_max_left _ _)
  have hB_w : 2 ^ bW ≤ Bmax := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB_k : kFn n ≤ Bmax :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hB_100 : 100 ≤ Bmax :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hMhi_lt : Mhi < 2 ^ bW := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  have hBsh_le : Bsh ≤ Mhi :=
    Nat.pow_le_pow_right (by omega) (by unfold eHi; dsimp only [srchEHi_eq]; omega)
  have hBst_lt : Bst < Mhi := Nat.pow_lt_pow_right (by omega) (by
    dsimp only [eHi, bShift, bCat, bIdx, srchEHi_eq, srchBShift_eq, srchBCat_eq,
      srchBIdx_eq]; omega)
  have hm_lt_B : m < 2 ^ bW :=
    lt_trans (lt_two_pow_srchBIdx m) (Nat.pow_lt_pow_right (by omega) (by
      unfold bW; dsimp only [srchBFn_eq, srchEHi_eq]; omega))
  have hbIn_lt_B : bIn < 2 ^ bW :=
    lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (by
      unfold bW; dsimp only [srchBFn_eq, srchEHi_eq]; omega))
  have hbW_lt_B : bW < 2 ^ bW := Nat.lt_two_pow_self
  have hBst_bound : ∀ y : Fin m → Bool, subsetWeight (wSpec.wIn x) y < Bst := fun y => by
    have hle := subsetWeight_le_mul (fun e => Nat.le_of_lt (wSpec.wIn_lt x e)) y
    have hmul : m * 2 ^ bIn < 2 ^ bIdx * 2 ^ bIn :=
      Nat.mul_lt_mul_of_pos_right (lt_two_pow_srchBIdx m) (Nat.two_pow_pos _)
    rw [← pow_add, add_comm bIdx bIn] at hmul
    exact lt_of_le_of_lt hle hmul
  have hQok : ∀ s τ', s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen →
      (qWord s τ').length ≤ Qlen ∧
      M.QReaderSpecAt encSearchQSt (enc x) qWord s τ' (bW + 1) Smax Pmax :=
    fun s τ' hv => qOk_of_valid (kFn := kFn) wSpec x s τ' Bmax hB_base hv
  have hS_valid : ∀ (s : FixedCardSt) (τ' : Fin cLen → Bool),
      s.phase ≤ 99 → s.n = n → s.m = m → s.bIn = bIn → s.kVal = kFn n →
      s.mhi ≤ Mhi → s.bShiftPow ≤ Bsh → s.bStep ≤ Bst → s.blk ≤ m → s.e ≤ m →
      s.lo ≤ Mhi → s.hi ≤ Mhi → s.w0 ≤ Mhi → s.idx ≤ bW → s.acc ≤ Mhi →
      s.pow2 ≤ 2 ^ bW → s.retPhase ≤ 99 → s.qMode ≤ 5 →
      s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen →
      (encFixedCardSt s).length ≤ Smax ∧ (encSearchQSt (M.qInit (s, 0))).length ≤ Smax := by
    intro s τ' h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 hv
    refine ⟨length_encFixedCardSt_le s Bmax (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      length_encSearchQSt_qInit_zero_le wSpec x τ' s.toQParams Bmax hB_base (Or.inl hv)⟩
  have hv_def : ∀ (s : FixedCardSt),
      s.n = n → s.m = m → s.bIn = bIn →
      s.phase ≠ 2 → s.phase ≠ 4 → s.phase ≠ 6 → s.phase ≠ 9 → s.phase ≠ 13 → s.phase ≠ 22 →
      s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen := by
    intro s h1 h2 h3 p2 p4 p6 p9 p13 p22
    dsimp only [FixedCardSt.toQParams_eq]; rw [SearchQParams.valid_iff]
    simp only [p2, p4, p6, p9, p13, p22, or_self, ↓reduceIte, h1, h2, h3]
    exact ⟨rfl, rfl, rfl, Nat.one_lt_two_pow (by dsimp only [srchBFn_eq]; omega), Nat.two_pow_pos _,
      fun h => by omega, fun h _ => absurd rfl h⟩
  have hfinish : ∀ {T} {sF : FixedCardSt} {outF : List Bool},
      T ≤ Tmax → sF.phase = 99 → ValidSearchOutput encBits target outF →
      StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨M.init, τ₀, []⟩ ⟨sF, τ₀, outF⟩ T Smax Qlen (bW + 1) Pmax →
      ∃ T' ≤ Tmax,
        M.halted (M.run A qWord (enc x) τ₀ T').state = true ∧
        (∀ j < T', M.halted (M.run A qWord (enc x) τ₀ j).state = false) ∧
        ValidSearchOutput encBits target (M.run A qWord (enc x) τ₀ T').output ∧
        (M.run A qWord (enc x) τ₀ T').catTape = τ₀ ∧
        (∀ j ≤ T', (encFixedCardSt (M.run A qWord (enc x) τ₀ j).state).length ≤ Smax ∧
          (encSearchQSt (M.qInit ((M.run A qWord (enc x) τ₀ j).state, 0))).length ≤ Smax) ∧
        (∀ j < T', ∀ op, M.stepOp (M.run A qWord (enc x) τ₀ j).state = some op →
          op.IsOuterAllowed cLen ∧ op.scanPos ≤ Pmax) ∧
        (∀ j < T', M.stepOp (M.run A qWord (enc x) τ₀ j).state = none →
          (qWord (M.run A qWord (enc x) τ₀ j).state
            (M.run A qWord (enc x) τ₀ j).catTape).length ≤ Qlen ∧
          M.QReaderSpecAt encSearchQSt (enc x) qWord (M.run A qWord (enc x) τ₀ j).state
            (M.run A qWord (enc x) τ₀ j).catTape (bW + 1) Smax Pmax) := by
    intro T sF outF hT h99 hout hrun
    refine ⟨T, hT, ?_, hrun.notHalted, ?_, ?_, hrun.stateLen, hrun.opOk, hrun.qOk⟩
    · change M.halted ((M.step A qWord (enc x))^[T] ⟨M.init, τ₀, []⟩).state = true
      rw [hrun.reaches]; simp [M, fixedCardMachine_halted, h99]
    · change ValidSearchOutput encBits target ((M.step A qWord (enc x))^[T] ⟨M.init, τ₀, []⟩).output
      rw [hrun.reaches]; exact hout
    · change ((M.step A qWord (enc x))^[T] ⟨M.init, τ₀, []⟩).catTape = τ₀
      rw [hrun.reaches]
  -- Phase 0: measure input length `n` (`n + 1` steps) -> `s1_0`.
  let s0k (k : ℕ) : FixedCardSt := ⟨0, k, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have hS0k : ∀ k ≤ n, (encFixedCardSt (s0k k)).length ≤ Smax ∧
      (encSearchQSt (M.qInit (s0k k, 0))).length ≤ Smax := fun k hk =>
    ⟨length_encFixedCardSt_le _ Bmax (by dsimp [s0k]; omega) (by dsimp [s0k]; omega)
      (by dsimp [s0k]; omega) (by dsimp [s0k]; omega) (by dsimp [s0k]; omega)
      (by dsimp [s0k]; omega) (by dsimp [s0k]; omega) (by dsimp [s0k]; omega)
      (by dsimp [s0k]; omega) (by dsimp [s0k]; omega) (by dsimp [s0k]; omega)
      (by dsimp [s0k]; omega) (by dsimp [s0k]; omega) (by dsimp [s0k]; omega)
      (by dsimp [s0k]; omega) (by dsimp [s0k]; omega) (by dsimp [s0k]; omega)
      (by dsimp [s0k]; omega),
     length_encSearchQSt_qInit_zero_le wSpec x τ₀ _ Bmax hB_base
      (Or.inr ⟨by simp [s0k, FixedCardSt.toQParams_eq], by simp [s0k, FixedCardSt.toQParams_eq],
        by simp [s0k, FixedCardSt.toQParams_eq]⟩)⟩
  have hrun0_loop : ∀ k ≤ n,
      StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨M.init, τ₀, []⟩ ⟨s0k k, τ₀, []⟩ k Smax Qlen (bW + 1) Pmax := by
    intro k hk
    induction k with
    | zero => exact StepRun.refl (hS0k 0 (Nat.zero_le n))
    | succ k ih =>
      have hklt : k < n := by omega
      have h1 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s0k k, τ₀, []⟩ ⟨s0k (k + 1), τ₀, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
          simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, s0k,
            execCatOpSem_eq, List.getElem?_eq_getElem hklt])
          (by simp [M, fixedCardMachine_halted, s0k]) (hS0k k (by omega)) (hS0k (k + 1) hk)
          (fun op hop => by
            simp only [M, fixedCardMachine_stepOp, s0k, ↓reduceIte, Option.some.injEq] at hop
            subst hop; exact ⟨trivial, (le_of_lt hklt).trans (le_max_left _ _)⟩)
          (fun hnone => by simp [M, fixedCardMachine_stepOp, s0k] at hnone)
      exact (ih (by omega)).trans h1
  let s1k (k : ℕ) : FixedCardSt :=
    ⟨1, n, m, bIn, kFn n, 2 ^ k, 2 ^ min k bShift, 2 ^ min k (bIn + bIdx),
      0, 0, 0, 0, 0, k, 0, 0, 0, 0⟩
  have hS1k : ∀ k ≤ eHi, (encFixedCardSt (s1k k)).length ≤ Smax ∧
      (encSearchQSt (M.qInit (s1k k, 0))).length ≤ Smax := fun k hk =>
    hS_valid (s1k k) τ₀ (by dsimp [s1k]; omega) rfl rfl rfl rfl
      (Nat.pow_le_pow_right (by omega) hk) (Nat.pow_le_pow_right (by omega) (min_le_right _ _))
      (Nat.pow_le_pow_right (by omega) (min_le_right _ _)) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (by dsimp [s1k]; unfold bW; dsimp only [srchBFn_eq]; omega)
      (Nat.zero_le _) (Nat.zero_le _) (by dsimp [s1k]; omega)
      (by dsimp [s1k]; omega)
      (hv_def (s1k k) rfl rfl rfl (by dsimp [s1k]; omega) (by dsimp [s1k]; omega)
        (by dsimp [s1k]; omega) (by dsimp [s1k]; omega) (by dsimp [s1k]; omega)
        (by dsimp [s1k]; omega))
  have hrun0_exit : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
      ⟨s0k n, τ₀, []⟩ ⟨s1k 0, τ₀, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
    StepRun.single (by
      unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
      simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, s0k, s1k,
        execCatOpSem_eq, n, m, bIn])
      (by simp [M, fixedCardMachine_halted, s0k]) (hS0k n le_rfl) (hS1k 0 (Nat.zero_le _))
      (fun op hop => by
        simp only [M, fixedCardMachine_stepOp, s0k, ↓reduceIte, Option.some.injEq] at hop
        subst hop; exact ⟨trivial, le_max_left _ _⟩)
      (fun hnone => by simp [M, fixedCardMachine_stepOp, s0k] at hnone)
  -- Phase 1: compute powers `Mhi, Bsh, Bst` (`eHi + 1` steps) -> `s2`.
  have hrun1_loop : ∀ k ≤ eHi,
      StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨s1k 0, τ₀, []⟩ ⟨s1k k, τ₀, []⟩ k Smax Qlen (bW + 1) Pmax := by
    intro k hk
    induction k with
    | zero => exact StepRun.refl (hS1k 0 (Nat.zero_le _))
    | succ k ih =>
      have hklt : k < srchEHi m bIn := by change k < eHi; omega
      have h1 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s1k k, τ₀, []⟩ ⟨s1k (k + 1), τ₀, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
          simp only [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, s1k,
            show (1 : ℕ) ≠ 99 by decide, decide_false, Bool.false_eq_true,
            ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide,
            show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 6 by decide, show (1 : ℕ) ≠ 7 by decide,
            show (1 : ℕ) ≠ 8 by decide, show (1 : ℕ) ≠ 9 by decide, show (1 : ℕ) ≠ 10 by decide,
            show (1 : ℕ) ≠ 11 by decide, show (1 : ℕ) ≠ 12 by decide, show (1 : ℕ) ≠ 13 by decide,
            show (1 : ℕ) ≠ 14 by decide, show (1 : ℕ) ≠ 16 by decide, show (1 : ℕ) ≠ 19 by decide,
            show (1 : ℕ) ≠ 26 by decide, show (1 : ℕ) ≠ 27 by decide, show (1 : ℕ) ≠ 21 by decide,
            show (1 : ℕ) ≠ 22 by decide, show (1 : ℕ) ≠ 23 by decide, show (1 : ℕ) ≠ 24 by decide,
            show (1 : ℕ) ≠ 25 by decide, execCatOpSem_eq, hklt]
          congr 1; congr 1
          · rw [pow_succ']
          · by_cases hlt1 : k < srchBShift m
            · dsimp only [bShift]
              simp only [hlt1, ↓reduceIte, show min k (srchBShift m) = k by omega,
                show min (k + 1) (srchBShift m) = k + 1 by omega, pow_succ']
            · dsimp only [bShift]
              simp only [hlt1, ↓reduceIte, show min k (srchBShift m) = srchBShift m by omega,
                show min (k + 1) (srchBShift m) = srchBShift m by omega]
          · by_cases hlt2 : k < bIn + srchBIdx m
            · dsimp only [bIdx]
              simp only [hlt2, ↓reduceIte, show min k (bIn + srchBIdx m) = k by omega,
                show min (k + 1) (bIn + srchBIdx m) = k + 1 by omega, pow_succ']
            · dsimp only [bIdx]
              simp only [hlt2, ↓reduceIte,
                show min k (bIn + srchBIdx m) = bIn + srchBIdx m by omega,
                show min (k + 1) (bIn + srchBIdx m) = bIn + srchBIdx m by omega])
          (by simp [M, fixedCardMachine_halted, s1k]) (hS1k k (by omega)) (hS1k (k + 1) hk)
          (fun op hop => by
            simp only [M, fixedCardMachine_stepOp, s1k, show (1 : ℕ) ≠ 0 by decide,
              show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 6 by decide,
              show (1 : ℕ) ≠ 7 by decide, show (1 : ℕ) ≠ 8 by decide, show (1 : ℕ) ≠ 9 by decide,
              show (1 : ℕ) ≠ 10 by decide, show (1 : ℕ) ≠ 11 by decide, show (1 : ℕ) ≠ 12 by decide,
              show (1 : ℕ) ≠ 13 by decide, show (1 : ℕ) ≠ 14 by decide, show (1 : ℕ) ≠ 16 by decide,
              show (1 : ℕ) ≠ 19 by decide, show (1 : ℕ) ≠ 26 by decide, show (1 : ℕ) ≠ 27 by decide,
              show (1 : ℕ) ≠ 21 by decide, show (1 : ℕ) ≠ 22 by decide, show (1 : ℕ) ≠ 23 by decide,
              show (1 : ℕ) ≠ 24 by decide, show (1 : ℕ) ≠ 25 by decide, ↓reduceIte,
              Option.some.injEq] at hop
            subst hop; exact ⟨trivial, Nat.zero_le _⟩)
          (fun hnone => by simp [M, fixedCardMachine_stepOp, s1k] at hnone)
      exact (ih (by omega)).trans h1
  let s2 : FixedCardSt := ⟨2, n, m, bIn, kFn n, Mhi, Bsh, Bst, 0, 0, 0, 0, 0, eHi, 0, 0, 0, 0⟩
  have hv2 : s2.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen := by
    dsimp only [FixedCardSt.toQParams_eq]; rw [SearchQParams.valid_iff]
    simp only [s2, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, Nat.one_lt_two_pow (by dsimp only [srchBFn_eq]; omega),
      hBst_lt.trans hMhi_lt,
      fun h => by omega, fun h _ => absurd rfl h⟩
  have hS2 : (encFixedCardSt s2).length ≤ Smax ∧
      (encSearchQSt (M.qInit (s2, 0))).length ≤ Smax :=
    hS_valid s2 τ₀ (by dsimp [s2]; omega) rfl rfl rfl rfl le_rfl le_rfl le_rfl
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (by dsimp [s2]; unfold bW; dsimp only [srchBFn_eq]; omega) (Nat.zero_le _) (Nat.zero_le _)
      (by dsimp [s2]; omega) (by dsimp [s2]; omega) hv2
  have hs1e : s1k eHi = { s2 with phase := 1 } := by
    have h1 : min eHi bShift = bShift :=
      min_eq_right (by unfold eHi; dsimp only [srchEHi_eq]; omega)
    have h2 : min eHi (bIn + bIdx) = bIn + bIdx :=
      min_eq_right (by unfold eHi; dsimp only [srchEHi_eq]; omega)
    simp [s1k, s2, h1, h2, Mhi, Bsh, Bst]
  have hrun_to2 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
      ⟨M.init, τ₀, []⟩ ⟨s2, τ₀, []⟩ (n + 1 + eHi + 1) Smax Qlen (bW + 1) Pmax := by
    have h1exit : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨s1k eHi, τ₀, []⟩ ⟨s2, τ₀, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
      StepRun.single (by
        unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
        rw [hs1e]; simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next,
          s2, eHi, execCatOpSem_eq])
        (by simp [M, fixedCardMachine_halted, s1k]) (hS1k eHi le_rfl) hS2
        (fun op hop => by
          simp only [M, fixedCardMachine_stepOp, s1k, show (1 : ℕ) ≠ 0 by decide,
            show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 6 by decide,
            show (1 : ℕ) ≠ 7 by decide, show (1 : ℕ) ≠ 8 by decide, show (1 : ℕ) ≠ 9 by decide,
            show (1 : ℕ) ≠ 10 by decide, show (1 : ℕ) ≠ 11 by decide, show (1 : ℕ) ≠ 12 by decide,
            show (1 : ℕ) ≠ 13 by decide, show (1 : ℕ) ≠ 14 by decide, show (1 : ℕ) ≠ 16 by decide,
            show (1 : ℕ) ≠ 19 by decide, show (1 : ℕ) ≠ 26 by decide, show (1 : ℕ) ≠ 27 by decide,
            show (1 : ℕ) ≠ 21 by decide, show (1 : ℕ) ≠ 22 by decide, show (1 : ℕ) ≠ 23 by decide,
            show (1 : ℕ) ≠ 24 by decide, show (1 : ℕ) ≠ 25 by decide, ↓reduceIte,
            Option.some.injEq] at hop
          subst hop; exact ⟨trivial, Nat.zero_le _⟩)
        (fun hnone => by simp [M, fixedCardMachine_stepOp, s1k] at hnone)
    exact (((hrun0_loop n le_rfl).trans hrun0_exit).trans (hrun1_loop eHi le_rfl)).trans h1exit
  -- Phase 2: test `F.Nonempty`.
  have hmem2 : qWord s2 τ₀ ∈ A ↔ F.Nonempty := by
    dsimp only [qWord, A]; rw [searchQWord_of_valid (hv := hv2)]
    change encWeightedQuery enc mFn (fun l => srchBFn (mFn l) (bInFn l))
        (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb)
        (searchQueryOf wSpec x _ τ₀ hv2) ∈ _ ↔ _
    rw [mem_weightedDecisionOracle_iff, mem_weightedDecisionLang_searchQueryOf]
    have hW2 : searchQueryWeight (wSpec.wIn x) s2.toQParams τ₀ = wSpec.wIn x := by
      funext e; dsimp only [searchQueryWeight_eq, FixedCardSt.toQParams_eq]; simp [s2]
    have hthr2 : s2.toQParams.thr = Bst := by dsimp only [FixedCardSt.toQParams_eq]; simp [s2]
    rw [hW2, hthr2]
    exact ⟨fun ⟨y, hy, _⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, hy, (hBst_bound y).le⟩⟩
  by_cases hne : F.Nonempty
  · -- Nonempty `F`: `kFn n ≤ m`.
    have hk_le : kFn n ≤ m := by
      obtain ⟨y, hy⟩ := hne
      rw [← hcard x y hy]; dsimp only [hammingWeight_eq]
      calc ∑ i : Fin m, (if y i = true then 1 else 0)
          ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = m := by simp
    have hor2 : qWord s2 τ₀ ∈ A := hmem2.mpr hne
    by_cases hm0 : m = 0
    · -- Case `m = 0`: emit `[true]` in phase 25 and halt in phase 99.
      let s25 := { s2 with phase := 25 }
      let s99 := { s2 with phase := 99 }
      have hS25 : (encFixedCardSt s25).length ≤ Smax ∧
          (encSearchQSt (M.qInit (s25, 0))).length ≤ Smax :=
        hS_valid s25 τ₀ (by dsimp [s25, s2]; omega) rfl rfl rfl rfl le_rfl le_rfl le_rfl
          (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
          (by dsimp [s25,
            s2]; unfold bW; dsimp only [srchBFn_eq]; omega) (Nat.zero_le _) (Nat.zero_le _)
          (by dsimp [s25, s2]; omega) (by dsimp [s25, s2]; omega)
          (hv_def s25 rfl rfl rfl (by dsimp [s25, s2]; omega) (by dsimp [s25, s2]; omega)
            (by dsimp [s25, s2]; omega) (by dsimp [s25, s2]; omega) (by dsimp [s25, s2]; omega)
            (by dsimp [s25, s2]; omega))
      have hS99 : (encFixedCardSt s99).length ≤ Smax ∧
          (encSearchQSt (M.qInit (s99, 0))).length ≤ Smax :=
        hS_valid s99 τ₀ (by dsimp [s99, s2]; omega) rfl rfl rfl rfl le_rfl le_rfl le_rfl
          (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
          (by dsimp [s99,
            s2]; unfold bW; dsimp only [srchBFn_eq]; omega) (Nat.zero_le _) (Nat.zero_le _)
          (by dsimp [s99, s2]; omega) (by dsimp [s99, s2]; omega)
          (hv_def s99 rfl rfl rfl (by dsimp [s99, s2]; omega) (by dsimp [s99, s2]; omega)
            (by dsimp [s99, s2]; omega) (by dsimp [s99, s2]; omega) (by dsimp [s99, s2]; omega)
            (by dsimp [s99, s2]; omega))
      have hstep2 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s2, τ₀, []⟩ ⟨s25, τ₀, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          dsimp only [CatalyticImplicitOracleMachine.step_eq]
          have hh2 : M.halted s2 = false := by simp [M, fixedCardMachine_halted, s2]
          have ho2 : M.stepOp s2 = none := by simp [M, fixedCardMachine_stepOp, s2]
          simp only [hh2, ho2, Bool.false_eq_true, ↓reduceIte, decide_eq_true hor2]
          simp [M, fixedCardMachine_next, s2, s25, hm0])
          (by simp [M, fixedCardMachine_halted, s2]) hS2 hS25
          (fun op hop => by simp [M, fixedCardMachine_stepOp, s2] at hop)
          (fun _ => hQok s2 τ₀ hv2)
      have hstep25 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s25, τ₀, []⟩ ⟨s99, τ₀, [true]⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
          simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, s25, s99,
            s2, execCatOpSem_eq])
          (by simp [M, fixedCardMachine_halted, s25]) hS25 hS99
          (fun op hop => by
            have h25 : CatOp.emitBit true = op := by
              simpa [M, fixedCardMachine_stepOp, s25, s2] using hop
            subst h25; exact ⟨trivial, Nat.zero_le _⟩)
          (fun hnone => by simp [M, fixedCardMachine_stepOp, s25] at hnone)
      have hout_ok : ValidSearchOutput encBits target [true] := by
        obtain ⟨y₀, hy₀⟩ := hne
        have hmin₀ : IsMinWitness F (wSpec.wIn x) y₀ :=
          ⟨hy₀, fun z _ => by
            have hz : z = y₀ := funext fun i => absurd i.isLt (by omega)
            rw [hz]⟩
        have hlist : List.ofFn y₀ = [] := by
          apply List.eq_nil_of_length_eq_zero; simp [hm0]
        have htar : target [] := ⟨y₀, hlist.symm, hmin₀⟩
        dsimp only [ValidSearchOutput_eq]
        rw [ite_eq_left ⟨[], htar⟩]
        exact ⟨[], htar, rfl⟩
      exact hfinish (by unfold Tmax bW; dsimp only [srchBFn_eq]; omega) rfl hout_ok
        ((hrun_to2.trans hstep2).trans hstep25)
    · -- Main case: `F.Nonempty` and `0 < m`.
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      -- Compression invariant `CompInv blk τ eArr`.
      -- Launch from `phase 2` -> `phase 3` (`blk = 0`) and chain with `run_compress`!
      let s3start := { s2 with phase := 3, blk := 0 }
      have hS3start : (encFixedCardSt s3start).length ≤ Smax ∧
          (encSearchQSt (M.qInit (s3start, 0))).length ≤ Smax :=
        hS_valid s3start τ₀ (by dsimp [s3start, s2]; omega) rfl rfl rfl rfl le_rfl le_rfl le_rfl
          (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
          (by dsimp [s3start,
            s2]; unfold bW; dsimp only [srchBFn_eq]; omega) (Nat.zero_le _) (Nat.zero_le _)
          (by dsimp [s3start, s2]; omega) (by dsimp [s3start, s2]; omega)
          (hv_def s3start rfl rfl rfl (by dsimp [s3start, s2]; omega)
            (by dsimp [s3start, s2]; omega)
            (by dsimp [s3start, s2]; omega) (by dsimp [s3start, s2]; omega)
            (by dsimp [s3start, s2]; omega) (by dsimp [s3start, s2]; omega))
      have h2_3 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
          ⟨s2, τ₀, []⟩ ⟨s3start, τ₀, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
          simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, s2,
            s3start, hor2, hm0])
          (by simp [M, fixedCardMachine_halted, s2]) hS2 hS3start
          (fun op hop => by simp [M, fixedCardMachine_stepOp, s2] at hop)
          (fun _ => hQok s2 τ₀ hv2)
      have hinv0 : CompInv F (wSpec.wIn x) τ₀ 0 τ₀ (fun _ => 0) :=
        ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ _ => rfl,
          fun _ _ => rfl⟩
      obtain ⟨tComp, htComp, sEnd, outF, hEnd99, houtF, hrunComp⟩ :=
        fixedCard_run_compress hm hb wSpec R hcard x hcLen τ₀ hm_pos hne hk_le m 0 τ₀ (fun _ => 0)
          s3start (Nat.zero_add m) hm_pos rfl rfl rfl rfl rfl rfl
          rfl rfl rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
          (by change eHi ≤ srchBFn m bIn; unfold eHi; dsimp only [srchBFn_eq]; omega)
          (Nat.zero_le _) (Nat.zero_le _)
          (by dsimp [s3start, s2]; omega) (by dsimp [s3start, s2]; omega) hinv0
      have htComp' : tComp ≤
          m * (bW + m * (bCat + bIn + 6) + 4 * bCat + 16) +
          (bW + 4 * m + 10) + m * (bIdx + 2 * bW + 4 * bCat + 16) + 1 := htComp
      have hle_m : m * (bIdx + 2 * bW + 4 * bCat + 16) ≤ m * (bIdx + 2 * bW + 4 * bCat + 20) :=
        Nat.mul_le_mul_left m (by omega)
      exact hfinish (by dsimp only [Tmax, bW, bIdx, bCat, eHi,
        srchBFn_eq] at htComp' hle_m ⊢; omega)
        hEnd99 houtF ((hrun_to2.trans h2_3).trans hrunComp)
  · -- Empty `F`: `phase 2` halts immediately at `phase 99` with `out = []`.
    have hor2 : qWord s2 τ₀ ∉ A := mt hmem2.mp hne
    let s99 := { s2 with phase := 99 }
    have hS99 : (encFixedCardSt s99).length ≤ Smax ∧
        (encSearchQSt (M.qInit (s99, 0))).length ≤ Smax :=
      hS_valid s99 τ₀ (by dsimp [s99, s2]; omega) rfl rfl rfl rfl le_rfl le_rfl le_rfl
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
        (by dsimp [s99,
          s2]; unfold bW; dsimp only [srchBFn_eq]; omega) (Nat.zero_le _) (Nat.zero_le _)
        (by dsimp [s99, s2]; omega) (by dsimp [s99, s2]; omega)
        (hv_def s99 rfl rfl rfl (by dsimp [s99, s2]; omega) (by dsimp [s99, s2]; omega)
          (by dsimp [s99, s2]; omega) (by dsimp [s99, s2]; omega) (by dsimp [s99, s2]; omega)
          (by dsimp [s99, s2]; omega))
    have h2_99 : StepRun encFixedCardSt encSearchQSt M A qWord (enc x)
        ⟨s2, τ₀, []⟩ ⟨s99, τ₀, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
      StepRun.single (by
        unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
        simp [fixedCardMachine_halted, fixedCardMachine_stepOp, fixedCardMachine_next, s2, s99,
          hor2])
        (by simp [M, fixedCardMachine_halted, s2]) hS2 hS99
        (fun op hop => by simp [M, fixedCardMachine_stepOp, s2] at hop)
        (fun _ => hQok s2 τ₀ hv2)
    have hout_ok : ValidSearchOutput encBits target [] := by
      have hno : ¬ ∃ z, target z := by
        rintro ⟨_, y, _, hyMin⟩; exact hne ⟨y, hyMin.1⟩
      dsimp only [ValidSearchOutput_eq]; rw [ite_eq_right hno]; rfl
    exact hfinish (by unfold Tmax bW; dsimp only [srchBFn_eq]; omega) rfl hout_ok
      (hrun_to2.trans h2_99)

end FixedCardSimulation

/-! ### 4. Headline Fixed-Cardinality `CLP` Search-to-Decision Theorems (`search.tex:397-401`) -/

section FixedCardHeadlines

private theorem search_log2_evalPoly_le (p : Polynomial ℕ) :
    ∃ c : ℕ, ∀ n, Nat.log2 (p.eval n) + 1 ≤ c * (Nat.log2 n + 1) := by
  have hbound : ∃ A D : ℕ, ∀ n, p.eval n ≤ A * (n + 1) ^ D := by
    refine ⟨p.sum (fun _ c => c) + 1, p.natDegree, fun n => ?_⟩
    rw [Polynomial.eval_eq_sum]
    calc ∑ i ∈ p.support, p.coeff i * n ^ i
        ≤ ∑ i ∈ p.support, p.coeff i * (n + 1) ^ p.natDegree := by
          refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
          exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
            (Nat.pow_le_pow_right (Nat.succ_pos n) (Polynomial.le_natDegree_of_mem_supp i hi))
      _ = (∑ i ∈ p.support, p.coeff i) * (n + 1) ^ p.natDegree := (Finset.sum_mul ..).symm
      _ ≤ (p.sum (fun _ c => c) + 1) * (n + 1) ^ p.natDegree :=
          Nat.mul_le_mul_right _ (by simp [Polynomial.sum])
  obtain ⟨A, D, hAD⟩ := hbound
  refine ⟨Nat.size A + 2 * D + 2, fun n => ?_⟩
  have h1 := length_encNat_le_of_le_mul_pow (hAD n)
  have h2 := log2_succ_le_length_encNat (p.eval n)
  have h3 : (encNat (p.eval n + 1)).length ≤ (encNat (p.eval n)).length + 1 := by
    rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    by_cases h0 : p.eval n = 0
    · simp [h0]
    · have hlt : p.eval n + 1 < 2 ^ ((p.eval n).size + 1) := by
        have := Nat.lt_size_self (p.eval n); rw [pow_succ]; omega
      exact Nat.size_le.mpr hlt
  nlinarith

private theorem fixedCardMachine_poly_bounds {α : Type} {enc : α ↪ List Bool}
    {mFn bInFn kFn : ℕ → ℕ}
    (hm : Monotone mFn) (hb : Monotone bInFn)
    (hm_poly : ∃ pM : Polynomial ℕ, ∀ n, mFn n ≤ pM.eval n)
    (hb_log : ∃ cB : ℕ, ∀ n, bInFn n ≤ cB * (Nat.log2 n + 1))
    (hk_poly : ∃ pK : Polynomial ℕ, ∀ n, kFn n ≤ pK.eval n)
    (wSpec : InputWeightSpec α enc mFn bInFn)
    (R : α × List Bool → Prop)
    (hcard : ∀ x (y : Fin (mFn (enc x).length) → Bool),
      R (x, List.ofFn y) → hammingWeight y = kFn (enc x).length) :
    let M := fixedCardMachine mFn bInFn kFn wSpec.bitPos
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let Rmin : α → List Bool → Prop := fun x yList =>
      ∃ y : Fin (mFn (enc x).length) → Bool, yList = List.ofFn y ∧
        IsMinWitness {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)} (wSpec.wIn x) y
    ∃ (pCat pTime pQlen pTq pPos : Polynomial ℕ) (cS : ℕ),
      ∀ (x : α) (τ : Fin (pCat.eval (enc x).length) → Bool),
        let qWord := fun s τ' => searchQWord wSpec x s.toQParams τ'
        ∃ T ≤ pTime.eval (enc x).length,
          M.halted (M.run A qWord (enc x) τ T).state = true ∧
          (∀ j < T, M.halted (M.run A qWord (enc x) τ j).state = false) ∧
          ValidSearchOutput encBits (Rmin x) (M.run A qWord (enc x) τ T).output ∧
          (M.run A qWord (enc x) τ T).catTape = τ ∧
          (∀ j ≤ T, (encFixedCardSt (M.run A qWord (enc x) τ j).state).length ≤
              cS * (Nat.log2 (enc x).length + 1) ∧
            (encSearchQSt (M.qInit ((M.run A qWord (enc x) τ j).state, 0))).length ≤
              cS * (Nat.log2 (enc x).length + 1)) ∧
          (∀ j < T, ∀ op, M.stepOp (M.run A qWord (enc x) τ j).state = some op →
            op.IsOuterAllowed (pCat.eval (enc x).length) ∧
            op.scanPos ≤ pPos.eval (enc x).length) ∧
          (∀ j < T, M.stepOp (M.run A qWord (enc x) τ j).state = none →
            (qWord (M.run A qWord (enc x) τ j).state
              (M.run A qWord (enc x) τ j).catTape).length ≤ pQlen.eval (enc x).length ∧
            M.QReaderSpecAt encSearchQSt (enc x) qWord (M.run A qWord (enc x) τ j).state
              (M.run A qWord (enc x) τ j).catTape (pTq.eval (enc x).length)
              (cS * (Nat.log2 (enc x).length + 1)) (pPos.eval (enc x).length)) := by
  intro M A Rmin
  obtain ⟨pM, hpM⟩ := hm_poly
  obtain ⟨cB, hcB⟩ := hb_log
  obtain ⟨pK, hpK⟩ := hk_poly
  let pCat : Polynomial ℕ := pM * pM * (pM + Polynomial.C 4) + Polynomial.C 1
  let pBIn : Polynomial ℕ := Polynomial.C cB * (Polynomial.X + Polynomial.C 1)
  let pBW : Polynomial ℕ := Polynomial.C 3 * (pM + Polynomial.C 2) + pBIn + Polynomial.C 4
  let pBCat : Polynomial ℕ := pM + Polynomial.C 3
  let pQlen : Polynomial ℕ := Polynomial.X + pM * pBW + pBW
  let pTq : Polynomial ℕ := pBW + Polynomial.C 1
  let pPos : Polynomial ℕ := Polynomial.X + pCat
  let pTime : Polynomial ℕ := Polynomial.X + pBW + Polynomial.C 20 +
    pM * (pBW + pM * (pBCat + pBIn + Polynomial.C 6) + Polynomial.C 4 * pBCat + Polynomial.C 16) +
    pM * (pBCat + Polynomial.C 2 * pBW + Polynomial.C 4 * pBCat + Polynomial.C 20) +
    (pBW + Polynomial.C 4 * pM + Polynomial.C 12)
  obtain ⟨cCat, hcCat⟩ := search_log2_evalPoly_le (Polynomial.X + pCat + pK + Polynomial.C 100)
  obtain ⟨cM, hcM⟩ := search_log2_evalPoly_le (pM + Polynomial.C 1)
  let cS := 36 * (cCat + 3 * cM + cB + 12) + 54
  refine ⟨pCat, pTime, pQlen, pTq, pPos, cS, fun x τ => ?_⟩
  let n := (enc x).length
  let m := mFn n
  let bIn := bInFn n
  let bW := srchBFn m bIn
  have hm_le : m ≤ pM.eval n := hpM n
  have hbIdx_le : srchBIdx m ≤ m + 2 := by
    dsimp only [srchBIdx_eq]; have := Nat.log2_le_self (m + 1); omega
  have hbCat_le : srchBCat m ≤ pBCat.eval n := by
    have : pBCat.eval n = pM.eval n + 3 := by simp [pBCat]
    dsimp only [srchBCat_eq]; omega
  have hbIn_le : bIn ≤ pBIn.eval n := by
    have : pBIn.eval n = cB * (n + 1) := by simp [pBIn]
    have hlog := Nat.log2_le_self n
    have := hcB n
    have hmul := Nat.mul_le_mul_left cB (show Nat.log2 n + 1 ≤ n + 1 by omega)
    omega
  have hbW_le : bW ≤ pBW.eval n := by
    have : pBW.eval n = 3 * (pM.eval n + 2) + pBIn.eval n + 4 := by simp [pBW]
    unfold bW; dsimp only [srchBFn_eq, srchEHi_eq, srchBShift_eq, srchBCat_eq]; omega
  have hcLen :
      mFn (enc x).length * srchBlockLen (mFn (enc x).length) ≤ pCat.eval (enc x).length := by
    change m * srchBlockLen m ≤ pCat.eval n
    have hev : pCat.eval n = pM.eval n * pM.eval n * (pM.eval n + 4) + 1 := by simp [pCat]
    dsimp only [srchBlockLen_eq, srchBCat_eq]
    have h1 : m * (m * (srchBIdx m + 1)) ≤ pM.eval n * (pM.eval n * (pM.eval n + 4)) :=
      Nat.mul_le_mul hm_le (Nat.mul_le_mul hm_le (by omega))
    have h2 : pM.eval n * (pM.eval n * (pM.eval n + 4)) =
        pM.eval n * pM.eval n * (pM.eval n + 4) := (mul_assoc ..).symm
    omega
  obtain ⟨T, hT, hh, hpre, hout, hcat, hS, hOp, hQ⟩ :=
    fixedCardMachine_simulates hm hb wSpec R hcard x hcLen τ
  have hBmax_log : 36 * (Nat.log2 (max (max n (pCat.eval n))
      (max (2 ^ bW) (max (kFn n) 100))) + 1) + 18 ≤ cS * (Nat.log2 n + 1) := by
    have hlog_sum : Nat.log2 (n + pCat.eval n + kFn n + 100) + 1 ≤ cCat * (Nat.log2 n + 1) := by
      have h1 : n + pCat.eval n + kFn n + 100 ≤
          (Polynomial.X + pCat + pK + Polynomial.C 100).eval n := by
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        have := hpK n; omega
      exact (Nat.add_le_add_right (ComputableInSpace.nat_log2_mono h1) 1).trans (hcCat n)
    have hlog_m : Nat.log2 (m + 1) + 1 ≤ cM * (Nat.log2 n + 1) := by
      have h1 : m + 1 ≤ (pM + Polynomial.C 1).eval n := by simp; omega
      exact (Nat.add_le_add_right (ComputableInSpace.nat_log2_mono h1) 1).trans (hcM n)
    have hbW_log : bW ≤ (3 * cM + cB + 10) * (Nat.log2 n + 1) := by
      have := hcB n
      unfold bW; dsimp only [srchBFn_eq, srchEHi_eq, srchBShift_eq, srchBCat_eq, srchBIdx_eq]
      nlinarith
    have hlog_pow : Nat.log2 (2 ^ bW) ≤ bW := by
      have := Nat.log2_two_pow (n := bW); omega
    have hB_le : max (max n (pCat.eval n)) (max (2 ^ bW) (max (kFn n) 100)) ≤
        max (n + pCat.eval n + kFn n + 100) (2 ^ bW) :=
      max_le (max_le ((by omega : n ≤ _).trans (le_max_left _ _))
        ((by omega : pCat.eval n ≤ _).trans (le_max_left _ _)))
        (max_le (le_max_right _ _) (max_le ((by omega : kFn n ≤ _).trans (le_max_left _ _))
          ((by omega : 100 ≤ _).trans (le_max_left _ _))))
    dsimp only [cS]
    rcases le_total (n + pCat.eval n + kFn n + 100) (2 ^ bW) with hle | hle
    · rw [max_eq_right hle] at hB_le
      have := ComputableInSpace.nat_log2_mono hB_le; nlinarith
    · rw [max_eq_left hle] at hB_le
      have := ComputableInSpace.nat_log2_mono hB_le; nlinarith
  have hT_le : T ≤ pTime.eval n := by
    have hT' : T ≤ n + bW + 20 +
        m * (bW + m * (srchBCat m + bIn + 6) + 4 * srchBCat m + 16) +
        m * (srchBIdx m + 2 * bW + 4 * srchBCat m + 20) +
        (bW + 4 * m + 12) := hT
    have hev : pTime.eval n = n + pBW.eval n + 20 +
        pM.eval n * (pBW.eval n + pM.eval n * (pBCat.eval n + pBIn.eval n + 6) +
          4 * pBCat.eval n + 16) +
        pM.eval n * (pBCat.eval n + 2 * pBW.eval n + 4 * pBCat.eval n + 20) +
        (pBW.eval n + 4 * pM.eval n + 12) := by simp [pTime]
    have h1 : m * (bW + m * (srchBCat m + bIn + 6) + 4 * srchBCat m + 16) ≤
        pM.eval n * (pBW.eval n + pM.eval n * (pBCat.eval n + pBIn.eval n + 6) +
          4 * pBCat.eval n + 16) :=
      Nat.mul_le_mul hm_le (by
        have := Nat.mul_le_mul hm_le (show srchBCat m + bIn + 6 ≤
          pBCat.eval n + pBIn.eval n + 6 by omega)
        omega)
    have h2 : m * (srchBIdx m + 2 * bW + 4 * srchBCat m + 20) ≤
        pM.eval n * (pBCat.eval n + 2 * pBW.eval n + 4 * pBCat.eval n + 20) :=
      Nat.mul_le_mul hm_le (by
        have hidx_cat : srchBIdx m ≤ srchBCat m := by dsimp only [srchBCat_eq]; omega
        omega)
    omega
  have hPos_le : max n (pCat.eval n) ≤ pPos.eval n := by
    have : pPos.eval n = n + pCat.eval n := by simp [pPos]
    omega
  have hQlen_le : n + m * bW + bW ≤ pQlen.eval n := by
    have : pQlen.eval n = n + pM.eval n * pBW.eval n + pBW.eval n := by simp [pQlen]
    have := Nat.mul_le_mul hm_le hbW_le; omega
  have hTq_le : bW + 1 ≤ pTq.eval n := by
    have : pTq.eval n = pBW.eval n + 1 := by simp [pTq]
    omega
  refine ⟨T, hT_le, hh, hpre, hout, hcat,
    fun j hj => ⟨(hS j hj).1.trans hBmax_log, (hS j hj).2.trans hBmax_log⟩,
    fun j hj op hop => ⟨(hOp j hj op hop).1, (hOp j hj op hop).2.trans hPos_le⟩,
    fun j hj hnone => ⟨(hQ j hj hnone).1.trans hQlen_le, fun pos hpos => ?_⟩⟩
  obtain ⟨tq, htq, h1, h2, h3, h4, h5⟩ := (hQ j hj hnone).2 pos hpos
  exact ⟨tq, htq.trans hTq_le, h1, h2, h3, fun i hi => (h4 i hi).trans hBmax_log,
    fun i hi => ⟨(h5 i hi).1, (h5 i hi).2.1.trans hPos_le, (h5 i hi).2.2⟩⟩

/-- **Fixed-Cardinality Minimum-Weight Search in `CLP^{L_w}`** (`search.tex:397-401`):
whenever every valid witness `y : Fin (mFn n) → Bool` has fixed Hamming weight `kFn n`,
polynomially bounded input weights `wSpec.wIn x e < 2^{O(log n)}`, and logspace-computable
parameter functions `(mFn, bInFn, kFn)`, minimum-weight witness search reduces to
`WeightedDecisionOracle` in `CLP^{L_w}`. -/
theorem minWeightSearch_CLPSearchWithOracle_of_fixedCard {α : Type} {enc : α ↪ List Bool}
    {mFn bInFn kFn : ℕ → ℕ}
    (hm : Monotone mFn) (hb : Monotone bInFn)
    (hm_poly : ∃ pM : Polynomial ℕ, ∀ n, mFn n ≤ pM.eval n)
    (hb_log : ∃ cB : ℕ, ∀ n, bInFn n ≤ cB * (Nat.log2 n + 1))
    (hk_poly : ∃ pK : Polynomial ℕ, ∀ n, kFn n ≤ pK.eval n)
    (hmFn : ComputableInSpace mFn encNat encNat (fun n => (encNat n).length))
    (hbInFn : ComputableInSpace bInFn encNat encNat (fun n => (encNat n).length))
    (hkFn : ComputableInSpace kFn encNat encNat (fun n => (encNat n).length))
    (wSpec : InputWeightSpec α enc mFn bInFn)
    (R : α × List Bool → Prop)
    (hcard : ∀ x (y : Fin (mFn (enc x).length) → Bool),
      R (x, List.ofFn y) → hammingWeight y = kFn (enc x).length) :
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let Rmin : α → List Bool → Prop := fun x yList =>
      ∃ y : Fin (mFn (enc x).length) → Bool, yList = List.ofFn y ∧
        IsMinWitness {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)} (wSpec.wIn x) y
    CLPSearchWithOracle A Rmin enc encBits := by
  obtain ⟨hstepOp, hnext, hhalted, hqInit, hqAct, hqNext, hqHalt, hqOut⟩ :=
    fixedCardMachine_parts_inSpace hmFn hbInFn hkFn wSpec.bitPos_inSpace
  obtain ⟨pCat, pTime, pQlen, pTq, pPos, cS, hrun⟩ :=
    fixedCardMachine_poly_bounds hm hb hm_poly hb_log hk_poly wSpec R hcard
  exact (fixedCardMachine mFn bInFn kFn wSpec.bitPos).compile_CLPSearchWithOracle
    (encS := encFixedCardSt) (encR := encSearchQSt)
    hstepOp hnext hhalted hqInit hqAct hqNext hqHalt hqOut pCat pTime pQlen pTq pPos cS
    (fun x s τ => searchQWord wSpec x s.toQParams τ) hrun

/-- **Fixed-Cardinality Minimum-Weight Search in `CLP`** (`search.tex:397-401`):
when `WeightedDecisionOracle ∈ CLP`, fixed-cardinality minimum-weight search lies unconditionally
in `CLP` (no oracle!). -/
theorem minWeightSearch_CLPSearch_of_fixedCard {α : Type} {enc : α ↪ List Bool}
    {mFn bInFn kFn : ℕ → ℕ}
    (hm : Monotone mFn) (hb : Monotone bInFn)
    (hm_poly : ∃ pM : Polynomial ℕ, ∀ n, mFn n ≤ pM.eval n)
    (hb_log : ∃ cB : ℕ, ∀ n, bInFn n ≤ cB * (Nat.log2 n + 1))
    (hk_poly : ∃ pK : Polynomial ℕ, ∀ n, kFn n ≤ pK.eval n)
    (hmFn : ComputableInSpace mFn encNat encNat (fun n => (encNat n).length))
    (hbInFn : ComputableInSpace bInFn encNat encNat (fun n => (encNat n).length))
    (hkFn : ComputableInSpace kFn encNat encNat (fun n => (encNat n).length))
    (wSpec : InputWeightSpec α enc mFn bInFn)
    (R : α × List Bool → Prop)
    (hcard : ∀ x (y : Fin (mFn (enc x).length) → Bool),
      R (x, List.ofFn y) → hammingWeight y = kFn (enc x).length)
    (hA : WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R ∈
      CLP encBits) :
    let Rmin : α → List Bool → Prop := fun x yList =>
      ∃ y : Fin (mFn (enc x).length) → Bool, yList = List.ofFn y ∧
        IsMinWitness {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)} (wSpec.wIn x) y
    CLPSearch Rmin enc encBits := by
  obtain ⟨hstepOp, hnext, hhalted, hqInit, hqAct, hqNext, hqHalt, hqOut⟩ :=
    fixedCardMachine_parts_inSpace hmFn hbInFn hkFn wSpec.bitPos_inSpace
  obtain ⟨pCat, pTime, pQlen, pTq, pPos, cS, hrun⟩ :=
    fixedCardMachine_poly_bounds hm hb hm_poly hb_log hk_poly wSpec R hcard
  exact (fixedCardMachine mFn bInFn kFn wSpec.bitPos).compile_elim_CLPSearch
    (encS := encFixedCardSt) (encR := encSearchQSt)
    hstepOp hnext hhalted hqInit hqAct hqNext hqHalt hqOut pCat pTime pQlen pTq pPos cS
    (fun x s τ => searchQWord wSpec x s.toQParams τ) hrun hA

/-- **Fixed-Cardinality Minimum-Weight Search in `CL`** (`cor:srch` / `cor:srchalgos` corollary):
immediate consequence of `minWeightSearch_CLPSearch_of_fixedCard` via `CLPSearch.toCLSearch`. -/
theorem minWeightSearch_CLSearch_of_fixedCard {α : Type} {enc : α ↪ List Bool}
    {mFn bInFn kFn : ℕ → ℕ}
    (hm : Monotone mFn) (hb : Monotone bInFn)
    (hm_poly : ∃ pM : Polynomial ℕ, ∀ n, mFn n ≤ pM.eval n)
    (hb_log : ∃ cB : ℕ, ∀ n, bInFn n ≤ cB * (Nat.log2 n + 1))
    (hk_poly : ∃ pK : Polynomial ℕ, ∀ n, kFn n ≤ pK.eval n)
    (hmFn : ComputableInSpace mFn encNat encNat (fun n => (encNat n).length))
    (hbInFn : ComputableInSpace bInFn encNat encNat (fun n => (encNat n).length))
    (hkFn : ComputableInSpace kFn encNat encNat (fun n => (encNat n).length))
    (wSpec : InputWeightSpec α enc mFn bInFn)
    (R : α × List Bool → Prop)
    (hcard : ∀ x (y : Fin (mFn (enc x).length) → Bool),
      R (x, List.ofFn y) → hammingWeight y = kFn (enc x).length)
    (hA : WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R ∈
      CLP encBits) :
    let Rmin : α → List Bool → Prop := fun x yList =>
      ∃ y : Fin (mFn (enc x).length) → Bool, yList = List.ofFn y ∧
        IsMinWitness {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)} (wSpec.wIn x) y
    CLSearch Rmin enc encBits :=
  (minWeightSearch_CLPSearch_of_fixedCard hm hb hm_poly hb_log hk_poly hmFn hbInFn hkFn wSpec R
    hcard hA).toCLSearch

private theorem run_eq_of_qWord_oracle_iff {σ ρ : Type} (M : CatalyticImplicitOracleMachine σ ρ)
    {A B : Set (List Bool)} {cLen : ℕ}
    (qWord : σ → (Fin cLen → Bool) → List Bool)
    (hiff : ∀ s τ', qWord s τ' ∈ A ↔ qWord s τ' ∈ B)
    (inp : List Bool) (τ : Fin cLen → Bool) (j : ℕ) :
    M.run A qWord inp τ j = M.run B qWord inp τ j := by
  classical
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [CatalyticImplicitOracleMachine.run_succ, CatalyticImplicitOracleMachine.run_succ, ih]
    dsimp only [CatalyticImplicitOracleMachine.step_eq]
    by_cases hh : M.halted (M.run B qWord inp τ j).state = true
    · simp only [hh, ↓reduceIte]
    · simp only [hh]
      cases hso : M.stepOp (M.run B qWord inp τ j).state with
      | some op => rfl
      | none =>
        have hdec : decide (qWord (M.run B qWord inp τ j).state
            (M.run B qWord inp τ j).catTape ∈ A) =
          decide (qWord (M.run B qWord inp τ j).state
            (M.run B qWord inp τ j).catTape ∈ B) := decide_eq_decide.mpr (hiff _ _)
        dsimp only; rw [hdec]

/-- **Fixed-Cardinality Minimum-Weight Search in `CLP` from any agreeing `CLP` decider**:
if `B ∈ CLP encBits` rejects `[]` and agrees with `WeightedDecisionLang` on every valid encoded
weighted query, then fixed-cardinality minimum-weight search lies in `CLPSearch`. -/
theorem minWeightSearch_CLPSearch_of_fixedCard_agree {α : Type} {enc : α ↪ List Bool}
    {mFn bInFn kFn : ℕ → ℕ}
    (hm : Monotone mFn) (hb : Monotone bInFn)
    (hm_poly : ∃ pM : Polynomial ℕ, ∀ n, mFn n ≤ pM.eval n)
    (hb_log : ∃ cB : ℕ, ∀ n, bInFn n ≤ cB * (Nat.log2 n + 1))
    (hk_poly : ∃ pK : Polynomial ℕ, ∀ n, kFn n ≤ pK.eval n)
    (hmFn : ComputableInSpace mFn encNat encNat (fun n => (encNat n).length))
    (hbInFn : ComputableInSpace bInFn encNat encNat (fun n => (encNat n).length))
    (hkFn : ComputableInSpace kFn encNat encNat (fun n => (encNat n).length))
    (wSpec : InputWeightSpec α enc mFn bInFn)
    (R : α × List Bool → Prop)
    (hcard : ∀ x (y : Fin (mFn (enc x).length) → Bool),
      R (x, List.ofFn y) → hammingWeight y = kFn (enc x).length)
    {B : Set (List Bool)} (hB : B ∈ CLP encBits) (hB_nil : [] ∉ B)
    (hagree : ∀ q : WeightedQuery α enc mFn (fun l => srchBFn (mFn l) (bInFn l))
        (fun l => srchBFn (mFn l) (bInFn l)),
      encWeightedQuery enc mFn (fun l => srchBFn (mFn l) (bInFn l))
        (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) q ∈ B ↔
      q ∈ WeightedDecisionLang enc mFn (fun l => srchBFn (mFn l) (bInFn l))
        (fun l => srchBFn (mFn l) (bInFn l)) R) :
    let Rmin : α → List Bool → Prop := fun x yList =>
      ∃ y : Fin (mFn (enc x).length) → Bool, yList = List.ofFn y ∧
        IsMinWitness {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)} (wSpec.wIn x) y
    CLPSearch Rmin enc encBits := by
  obtain ⟨hstepOp, hnext, hhalted, hqInit, hqAct, hqNext, hqHalt, hqOut⟩ :=
    fixedCardMachine_parts_inSpace hmFn hbInFn hkFn wSpec.bitPos_inSpace
  obtain ⟨pCat, pTime, pQlen, pTq, pPos, cS, hrun⟩ :=
    fixedCardMachine_poly_bounds hm hb hm_poly hb_log hk_poly wSpec R hcard
  let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
    (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
  have hnilA : [] ∉ A := by
    rintro ⟨q, _, hq⟩
    have hlen := congrArg List.length hq
    change (encWeightedQueryFun enc mFn _ _ q).length = 0 at hlen
    rw [length_encWeightedQueryFun] at hlen
    dsimp only [srchBFn_eq, srchEHi_eq, srchBShift_eq, srchBCat_eq] at hlen; omega
  have hiff : ∀ (x : α) (s : FixedCardSt) (τ' : Fin (pCat.eval (enc x).length) → Bool),
      searchQWord wSpec x s.toQParams τ' ∈ A ↔ searchQWord wSpec x s.toQParams τ' ∈ B := by
    intro x s τ'
    by_cases hv : SearchQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn)
        x (pCat.eval (enc x).length) s.toQParams
    · rw [searchQWord_of_valid _ _ _ _ hv]
      let q := searchQueryOf wSpec x s.toQParams τ' hv
      change encWeightedQuery enc mFn (fun l => srchBFn (mFn l) (bInFn l))
        (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) q ∈ A ↔
        encWeightedQuery enc mFn (fun l => srchBFn (mFn l) (bInFn l))
        (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) q ∈ B
      rw [mem_weightedDecisionOracle_iff, hagree]
    · rw [searchQWord_of_not_valid _ _ _ _ hv]; exact ⟨fun h => absurd h hnilA,
      fun h => absurd h hB_nil⟩
  refine (fixedCardMachine mFn bInFn kFn wSpec.bitPos).compile_elim_CLPSearch
    (encS := encFixedCardSt) (encR := encSearchQSt)
    hstepOp hnext hhalted hqInit hqAct hqNext hqHalt hqOut pCat pTime pQlen pTq pPos cS
    (fun x s τ => searchQWord wSpec x s.toQParams τ) (fun x τ => ?_) hB
  have heq : ∀ j,
      (fixedCardMachine mFn bInFn kFn wSpec.bitPos).run A
        (fun s τ' => searchQWord wSpec x s.toQParams τ') (enc x) τ j =
      (fixedCardMachine mFn bInFn kFn wSpec.bitPos).run B
        (fun s τ' => searchQWord wSpec x s.toQParams τ') (enc x) τ j :=
    run_eq_of_qWord_oracle_iff _ _ (hiff x) (enc x) τ
  dsimp only [A] at heq
  simpa only [heq] using hrun x τ

/-- **Fixed-Cardinality Minimum-Weight Search in `CL` from any agreeing `CLP` decider**. -/
theorem minWeightSearch_CLSearch_of_fixedCard_agree {α : Type} {enc : α ↪ List Bool}
    {mFn bInFn kFn : ℕ → ℕ}
    (hm : Monotone mFn) (hb : Monotone bInFn)
    (hm_poly : ∃ pM : Polynomial ℕ, ∀ n, mFn n ≤ pM.eval n)
    (hb_log : ∃ cB : ℕ, ∀ n, bInFn n ≤ cB * (Nat.log2 n + 1))
    (hk_poly : ∃ pK : Polynomial ℕ, ∀ n, kFn n ≤ pK.eval n)
    (hmFn : ComputableInSpace mFn encNat encNat (fun n => (encNat n).length))
    (hbInFn : ComputableInSpace bInFn encNat encNat (fun n => (encNat n).length))
    (hkFn : ComputableInSpace kFn encNat encNat (fun n => (encNat n).length))
    (wSpec : InputWeightSpec α enc mFn bInFn)
    (R : α × List Bool → Prop)
    (hcard : ∀ x (y : Fin (mFn (enc x).length) → Bool),
      R (x, List.ofFn y) → hammingWeight y = kFn (enc x).length)
    {B : Set (List Bool)} (hB : B ∈ CLP encBits) (hB_nil : [] ∉ B)
    (hagree : ∀ q : WeightedQuery α enc mFn (fun l => srchBFn (mFn l) (bInFn l))
        (fun l => srchBFn (mFn l) (bInFn l)),
      encWeightedQuery enc mFn (fun l => srchBFn (mFn l) (bInFn l))
        (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) q ∈ B ↔
      q ∈ WeightedDecisionLang enc mFn (fun l => srchBFn (mFn l) (bInFn l))
        (fun l => srchBFn (mFn l) (bInFn l)) R) :
    let Rmin : α → List Bool → Prop := fun x yList =>
      ∃ y : Fin (mFn (enc x).length) → Bool, yList = List.ofFn y ∧
        IsMinWitness {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)} (wSpec.wIn x) y
    CLSearch Rmin enc encBits :=
  (minWeightSearch_CLPSearch_of_fixedCard_agree hm hb hm_poly hb_log hk_poly hmFn hbInFn hkFn
    wSpec R hcard hB hB_nil hagree).toCLSearch

end FixedCardHeadlines

end Papers.arxiv_2512_09374
