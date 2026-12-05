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

public import Papers.arxiv_2512_09374.SearchToDecisionBruteForce
public import Papers.arxiv_2512_09374.SearchToDecisionMachineInSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General `PSPACE` Catalytic Search-to-Decision Theorem (`thm:srch` & `cor:srch`)

Assembles the full exact simulation of `pspaceSearchMachine` and proves the main theorems of
Section 3 (`search.tex:125-297`):

* `Papers.arxiv_2512_09374.minWeightSearch_CLSearchWithOracle`: general `PSPACE`-verifiable
  minimum-weight witness search reduces to `WeightedDecisionOracle` in `CL^{L_w}`
  (`search.tex:237-250`).
* `Papers.arxiv_2512_09374.searchToWeightedDecision_CLSearchWithOracle` (**Theorem `thm:srch`**):
  unweighted specialization for any `PSPACE`-verifiable relation `R` (`search.tex:125-133`).
* `Papers.arxiv_2512_09374.minWeightSearch_CLSearch` &
  `Papers.arxiv_2512_09374.searchToWeightedDecision_CLSearch` (**Corollary `cor:srch`**):
  when `WeightedDecisionOracle ∈ CL`, both minimum-weight and unweighted search lie unconditionally
  in `CL` (`search.tex:252-297`).
-/

namespace Papers.arxiv_2512_09374

public section

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity

/-! ### 1. Full Exact Simulation of `pspaceSearchMachine` -/

section PspaceSimulation

private theorem pspace_stepOp_25 {k : ℕ} {spec : PspaceTmSpec k} {mFn bInFn sFn : ℕ → ℕ}
    {bitPos : ℕ × ℕ × ℕ → Option ℕ} {s : PspaceSrchSt} (hph : s.phase = 25) :
    (pspaceSearchMachine k spec mFn bInFn sFn bitPos).stepOp s = some (.emitBit true) := by
  rw [pspaceSearchMachine_stepOp]; dsimp only; rw [hph]; rfl

private theorem pspace_next_25 {k : ℕ} {spec : PspaceTmSpec k} {mFn bInFn sFn : ℕ → ℕ}
    {bitPos : ℕ × ℕ × ℕ → Option ℕ} {s : PspaceSrchSt} (hph : s.phase = 25) :
    (pspaceSearchMachine k spec mFn bInFn sFn bitPos).next (s, none) =
      { s with phase := 99 } := by
  rw [pspaceSearchMachine_next]; dsimp only; rw [hph]; rfl

private theorem pspace_run_phase01 {α : Type} {enc : α ↪ List Bool} {k : ℕ}
    (spec : PspaceTmSpec k) {mFn bInFn sFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (x : α) {cLen : ℕ} (τ₀ : Fin cLen → Bool) :
    let n := (enc x).length
    let m := mFn n
    let bIn := bInFn n
    let sVal := sFn n
    let bW := srchBFn m bIn
    let Bmax := pspaceBmax k spec.nSt n m bIn sVal cLen
    let Qlen := n + m * bW + bW
    let M := pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let qWord := fun s τ' => searchQWord wSpec x s.toQParams τ'
    let eHi := srchEHi m bIn
    let s2 : PspaceSrchSt :=
      ⟨2, n, m, bIn, sVal, 2 ^ eHi, 2 ^ srchBShift m, 2 ^ (bIn + srchBIdx m),
        0, 0, 0, 0, 0, eHi, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    s2.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen ∧
    ((encPspaceSrchSt s2).length ≤ 60 * (Nat.log2 Bmax + 1) + 30 ∧
      (encSearchQSt (M.qInit (s2, 0))).length ≤ 60 * (Nat.log2 Bmax + 1) + 30) ∧
    StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
      ⟨M.init, τ₀, []⟩ ⟨s2, τ₀, []⟩ (n + 1 + eHi + 1)
      (60 * (Nat.log2 Bmax + 1) + 30) Qlen (bW + 1) (max n cLen) := by
  intro n m bIn sVal bW Bmax Qlen M A qWord eHi s2
  set Smax := 60 * (Nat.log2 Bmax + 1) + 30
  set Pmax := max n cLen
  set bIdx := srchBIdx m
  set bShift := srchBShift m
  set Mhi := 2 ^ eHi
  set Bsh := 2 ^ bShift
  set Bst := 2 ^ (bIn + bIdx)
  have hB_base : max (max n cLen) (max (2 ^ bW) 4) ≤ Bmax := pspaceBmax_base_le ..
  have h100_le_B : 100 ≤ Bmax :=
    ((le_max_right (2 ^ bW) 100).trans (le_max_right _ _)).trans (le_max_left _ _)
  have h2bW_le_B : 2 ^ bW ≤ Bmax :=
    ((le_max_left (2 ^ bW) 100).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hn_le_B : n ≤ Bmax :=
    ((le_max_left n cLen).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hbW_le_B : bW ≤ Bmax := Nat.lt_two_pow_self.le.trans h2bW_le_B
  have hMhi_lt : Mhi < 2 ^ bW := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  have hBst_lt : Bst < Mhi := Nat.pow_lt_pow_right (by omega) (by
    dsimp only [eHi, bShift, bIdx, srchEHi_eq, srchBShift_eq, srchBCat_eq, srchBIdx_eq]; omega)
  have htm_zero : ∀ s : PspaceSrchSt,
      s.hasBest = 0 → s.bestW = 0 → s.tmSt = 0 → s.tmInPos = 0 → s.tmOut = 0 → s.inSym = 0 →
      s.headPack = 0 → s.symPack = 0 → s.wPack = 0 → s.dPack = 0 → s.powW = 0 → s.tIdx = 0 →
      PspaceTmRegsLe s Bmax := by
    intro s h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  let s0k (j : ℕ) : PspaceSrchSt :=
    ⟨0, j, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have hS0k : ∀ j ≤ n, (encPspaceSrchSt (s0k j)).length ≤ Smax ∧
      (encSearchQSt (M.qInit (s0k j, 0))).length ≤ Smax := fun j hj =>
    ⟨length_encPspaceSrchSt_le _ Bmax (by dsimp [s0k]; omega)
      (by dsimp [s0k]; exact hj.trans hn_le_B) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _),
     pspace_qInit_zero_le (k := k) (spec := spec) (sFn := sFn) wSpec x (s0k j) τ₀ Bmax hB_base
      (Or.inr ⟨by simp [s0k, PspaceSrchSt.toQParams_eq], by simp [s0k, PspaceSrchSt.toQParams_eq],
        by simp [s0k, PspaceSrchSt.toQParams_eq]⟩)⟩
  have hrun0_loop : ∀ j ≤ n,
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨M.init, τ₀, []⟩ ⟨s0k j, τ₀, []⟩ j Smax Qlen (bW + 1) Pmax := by
    intro j hj
    induction j with
    | zero => exact StepRun.refl (hS0k 0 (Nat.zero_le n))
    | succ j ih =>
      have hjlt : j < n := by omega
      have h1 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s0k j, τ₀, []⟩ ⟨s0k (j + 1), τ₀, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
          simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next,
            s0k, execCatOpSem_eq, List.getElem?_eq_getElem hjlt])
          (by simp [M, pspaceSearchMachine_halted, s0k]) (hS0k j (by omega)) (hS0k (j + 1) hj)
          (fun op hop => by
            simp only [M, pspaceSearchMachine_stepOp, s0k, ↓reduceIte, Option.some.injEq] at hop
            subst hop; exact ⟨trivial, (le_of_lt hjlt).trans (le_max_left _ _)⟩)
          (fun hnone => by simp [M, pspaceSearchMachine_stepOp, s0k] at hnone)
      exact (ih (by omega)).trans h1
  let s1k (j : ℕ) : PspaceSrchSt :=
    ⟨1, n, m, bIn, sVal, 2 ^ j, 2 ^ min j bShift, 2 ^ min j (bIn + bIdx),
      0, 0, 0, 0, 0, j, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have hS1k : ∀ j ≤ eHi, (encPspaceSrchSt (s1k j)).length ≤ Smax ∧
      (encSearchQSt (M.qInit (s1k j, 0))).length ≤ Smax := fun j hj =>
    pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x (s1k j) τ₀
      (by dsimp [s1k]; omega)
      rfl rfl rfl rfl (Nat.pow_le_pow_right (by omega) hj)
      (Nat.pow_le_pow_right (by omega) (min_le_right _ _))
      (Nat.pow_le_pow_right (by omega) (min_le_right _ _))
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      ((hj.trans (by unfold bW; dsimp only [srchBFn_eq]; omega)).trans hbW_le_B) (Nat.zero_le _)
        (Nat.zero_le _)
      (by dsimp [s1k]; omega) (by dsimp [s1k]; omega)
      (htm_zero _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (pspace_hv_def x (s1k j) rfl rfl rfl (by dsimp [s1k]; omega) (by dsimp [s1k]; omega)
        (by dsimp [s1k]; omega) (by dsimp [s1k]; omega) (by dsimp [s1k]; omega))
  have hrun0_exit : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
      ⟨s0k n, τ₀, []⟩ ⟨s1k 0, τ₀, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
    StepRun.single (by
      unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
      simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next, s0k,
        s1k, execCatOpSem_eq, n, m, bIn, sVal])
      (by simp [M, pspaceSearchMachine_halted, s0k]) (hS0k n le_rfl) (hS1k 0 (Nat.zero_le _))
      (fun op hop => by
        simp only [M, pspaceSearchMachine_stepOp, s0k, ↓reduceIte, Option.some.injEq] at hop
        subst hop; exact ⟨trivial, le_max_left _ _⟩)
      (fun hnone => by simp [M, pspaceSearchMachine_stepOp, s0k] at hnone)
  have hrun1_loop : ∀ j ≤ eHi,
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s1k 0, τ₀, []⟩ ⟨s1k j, τ₀, []⟩ j Smax Qlen (bW + 1) Pmax := by
    intro j hj
    induction j with
    | zero => exact StepRun.refl (hS1k 0 (Nat.zero_le _))
    | succ j ih =>
      have hjlt : j < srchEHi m bIn := by change j < eHi; omega
      have h1 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s1k j, τ₀, []⟩ ⟨s1k (j + 1), τ₀, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
          simp only [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp,
            pspaceSearchMachine_next, s1k, show (1 : ℕ) ≠
              99 by decide, decide_false, Bool.false_eq_true,
            ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide,
            show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 6 by decide, show (1 : ℕ) ≠ 7 by decide,
            show (1 : ℕ) ≠ 8 by decide, show (1 : ℕ) ≠ 9 by decide, show (1 : ℕ) ≠ 10 by decide,
            show (1 : ℕ) ≠ 11 by decide, show (1 : ℕ) ≠ 12 by decide, show (1 : ℕ) ≠ 13 by decide,
            show (1 : ℕ) ≠ 14 by decide, show (1 : ℕ) ≠ 16 by decide, show (1 : ℕ) ≠ 19 by decide,
            show (1 : ℕ) ≠ 40 by decide, show (1 : ℕ) ≠ 41 by decide, show (1 : ℕ) ≠ 25 by decide,
            show (1 : ℕ) ≠ 20 by decide, show (1 : ℕ) ≠ 22 by decide, show (1 : ℕ) ≠ 23 by decide,
            show (1 : ℕ) ≠ 24 by decide, show (1 : ℕ) ≠ 28 by decide, show (1 : ℕ) ≠ 29 by decide,
            show (1 : ℕ) ≠ 31 by decide, show (1 : ℕ) ≠ 32 by decide, show (1 : ℕ) ≠ 33 by decide,
            show (1 : ℕ) ≠ 34 by decide, show (1 : ℕ) ≠ 35 by decide, show (1 : ℕ) ≠ 36 by decide,
            show (1 : ℕ) ≠ 37 by decide, show (1 : ℕ) ≠ 38 by decide, show (1 : ℕ) ≠ 39 by decide,
            execCatOpSem_eq, hjlt]
          congr 1; congr 1
          · rw [pow_succ']
          · by_cases hlt1 : j < srchBShift m
            · dsimp only [bShift]
              simp only [hlt1, ↓reduceIte, show min j (srchBShift m) = j by omega,
                show min (j + 1) (srchBShift m) = j + 1 by omega, pow_succ']
            · dsimp only [bShift]
              simp only [hlt1, ↓reduceIte, show min j (srchBShift m) = srchBShift m by omega,
                show min (j + 1) (srchBShift m) = srchBShift m by omega]
          · by_cases hlt2 : j < bIn + srchBIdx m
            · dsimp only [bIdx]
              simp only [hlt2, ↓reduceIte, show min j (bIn + srchBIdx m) = j by omega,
                show min (j + 1) (bIn + srchBIdx m) = j + 1 by omega, pow_succ']
            · dsimp only [bIdx]
              simp only [hlt2, ↓reduceIte,
                show min j (bIn + srchBIdx m) = bIn + srchBIdx m by omega,
                show min (j + 1) (bIn + srchBIdx m) = bIn + srchBIdx m by omega])
          (by simp [M, pspaceSearchMachine_halted, s1k]) (hS1k j (by omega)) (hS1k (j + 1) hj)
          (fun op hop => by
            simp only [M, pspaceSearchMachine_stepOp, s1k, show (1 : ℕ) ≠ 0 by decide,
              show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 6 by decide,
              show (1 : ℕ) ≠ 7 by decide, show (1 : ℕ) ≠ 8 by decide, show (1 : ℕ) ≠ 9 by decide,
              show (1 : ℕ) ≠ 10 by decide, show (1 : ℕ) ≠ 11 by decide, show (1 : ℕ) ≠ 12 by decide,
              show (1 : ℕ) ≠ 13 by decide, show (1 : ℕ) ≠ 14 by decide, show (1 : ℕ) ≠ 16 by decide,
              show (1 : ℕ) ≠ 19 by decide, show (1 : ℕ) ≠ 40 by decide, show (1 : ℕ) ≠ 41 by decide,
              show (1 : ℕ) ≠ 25 by decide, show (1 : ℕ) ≠ 20 by decide, show (1 : ℕ) ≠ 22 by decide,
              show (1 : ℕ) ≠ 23 by decide, show (1 : ℕ) ≠ 24 by decide, show (1 : ℕ) ≠ 28 by decide,
              show (1 : ℕ) ≠ 29 by decide, show (1 : ℕ) ≠ 31 by decide, show (1 : ℕ) ≠ 32 by decide,
              show (1 : ℕ) ≠ 33 by decide, show (1 : ℕ) ≠ 34 by decide, show (1 : ℕ) ≠ 35 by decide,
              show (1 : ℕ) ≠ 36 by decide, show (1 : ℕ) ≠ 37 by decide, show (1 : ℕ) ≠ 38 by decide,
              show (1 : ℕ) ≠ 39 by decide, ↓reduceIte, Option.some.injEq] at hop
            subst hop; exact ⟨trivial, Nat.zero_le _⟩)
          (fun hnone => by simp [M, pspaceSearchMachine_stepOp, s1k] at hnone)
      exact (ih (by omega)).trans h1
  have hv2 : s2.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen := by
    dsimp only [PspaceSrchSt.toQParams_eq]; rw [SearchQParams.valid_iff]
    simp only [s2, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, Nat.one_lt_two_pow (by dsimp only [srchBFn_eq]; omega),
      hBst_lt.trans hMhi_lt,
      fun h => by omega, fun h _ => absurd rfl h⟩
  have hS2 : (encPspaceSrchSt s2).length ≤ Smax ∧ (encSearchQSt (M.qInit (s2, 0))).length ≤ Smax :=
    pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x s2 τ₀
      (by dsimp [s2]; omega) rfl rfl rfl rfl
      le_rfl le_rfl le_rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) ((by unfold bW; dsimp only [srchBFn_eq]; omega : eHi ≤
        bW).trans hbW_le_B) (Nat.zero_le _)
      (Nat.zero_le _) (by dsimp [s2]; omega) (by dsimp [s2]; omega)
      (htm_zero _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hv2
  have hs1e : s1k eHi = { s2 with phase := 1 } := by
    have h1 : min eHi bShift = bShift :=
      min_eq_right (by unfold eHi; dsimp only [srchEHi_eq]; omega)
    have h2 : min eHi (bIn + bIdx) = bIn + bIdx :=
      min_eq_right (by unfold eHi; dsimp only [srchEHi_eq]; omega)
    simp [s1k, s2, h1, h2, bShift, bIdx]
  have h1exit : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
      ⟨s1k eHi, τ₀, []⟩ ⟨s2, τ₀, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
    StepRun.single (by
      unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
      rw [hs1e]; simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp,
        pspaceSearchMachine_next, s2, eHi, execCatOpSem_eq])
      (by simp [M, pspaceSearchMachine_halted, s1k]) (hS1k eHi le_rfl) hS2
      (fun op hop => by
        simp only [M, pspaceSearchMachine_stepOp, s1k, show (1 : ℕ) ≠ 0 by decide,
          show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 6 by decide,
          show (1 : ℕ) ≠ 7 by decide, show (1 : ℕ) ≠ 8 by decide, show (1 : ℕ) ≠ 9 by decide,
          show (1 : ℕ) ≠ 10 by decide, show (1 : ℕ) ≠ 11 by decide, show (1 : ℕ) ≠ 12 by decide,
          show (1 : ℕ) ≠ 13 by decide, show (1 : ℕ) ≠ 14 by decide, show (1 : ℕ) ≠ 16 by decide,
          show (1 : ℕ) ≠ 19 by decide, show (1 : ℕ) ≠ 40 by decide, show (1 : ℕ) ≠ 41 by decide,
          show (1 : ℕ) ≠ 25 by decide, show (1 : ℕ) ≠ 20 by decide, show (1 : ℕ) ≠ 22 by decide,
          show (1 : ℕ) ≠ 23 by decide, show (1 : ℕ) ≠ 24 by decide, show (1 : ℕ) ≠ 28 by decide,
          show (1 : ℕ) ≠ 29 by decide, show (1 : ℕ) ≠ 31 by decide, show (1 : ℕ) ≠ 32 by decide,
          show (1 : ℕ) ≠ 33 by decide, show (1 : ℕ) ≠ 34 by decide, show (1 : ℕ) ≠ 35 by decide,
          show (1 : ℕ) ≠ 36 by decide, show (1 : ℕ) ≠ 37 by decide, show (1 : ℕ) ≠ 38 by decide,
          show (1 : ℕ) ≠ 39 by decide, ↓reduceIte, Option.some.injEq] at hop
        subst hop; exact ⟨trivial, Nat.zero_le _⟩)
      (fun hnone => by simp [M, pspaceSearchMachine_stepOp, s1k] at hnone)
  exact ⟨hv2, hS2, (((hrun0_loop n le_rfl).trans hrun0_exit).trans (hrun1_loop eHi le_rfl)).trans
    h1exit⟩

/-- Full exact simulation of `pspaceSearchMachine` on any instance `x` and initial catalytic tape
`τ₀`. -/
theorem pspaceSearchMachine_simulates {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (eSt : State ≃ Fin (Nat.card State))
    {mFn bInFn sFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (decR : α × List Bool → Bool) (hdecR : ∀ p, R p ↔ decR p = true)
    (x : α) {cLen : ℕ}
    (hcLen : pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length) *
      srchBlockLen (mFn (enc x).length) ≤ cLen)
    (τ₀ : Fin cLen → Bool)
    (htm_comp : ∀ y : Fin (mFn (enc x).length) → Bool, ∃ tLim,
      tm.ComputesInTimeAndSpace (encPair enc encBits (x, List.ofFn y)) [decR (x, List.ofFn y)]
        tLim (sFn (enc x).length)) :
    let spec := pspaceTmSpecOf tm eSt
    let n := (enc x).length
    let m := mFn n
    let bIn := bInFn n
    let bW := srchBFn m bIn
    let Bmax := pspaceBmax k spec.nSt n m bIn (sFn n) cLen
    let Qlen := n + m * bW + bW
    let M := pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let qWord := fun s τ' => searchQWord wSpec x s.toQParams τ'
    let target : List Bool → Prop := fun yList =>
      ∃ y : Fin m → Bool, yList = List.ofFn y ∧
        IsMinWitness {z : Fin m → Bool | R (x, List.ofFn z)} (wSpec.wIn x) y
    ∃ T : ℕ,
      M.halted (M.run A qWord (enc x) τ₀ T).state = true ∧
      (∀ j < T, M.halted (M.run A qWord (enc x) τ₀ j).state = false) ∧
      ValidSearchOutput encBits target (M.run A qWord (enc x) τ₀ T).output ∧
      (M.run A qWord (enc x) τ₀ T).catTape = τ₀ ∧
      (∀ j ≤ T, (encPspaceSrchSt (M.run A qWord (enc x) τ₀ j).state).length ≤
          60 * (Nat.log2 Bmax + 1) + 30 ∧
        (encSearchQSt (M.qInit ((M.run A qWord (enc x) τ₀ j).state, 0))).length ≤
          60 * (Nat.log2 Bmax + 1) + 30) ∧
      (∀ j < T, ∀ op, M.stepOp (M.run A qWord (enc x) τ₀ j).state = some op →
        op.IsOuterAllowed cLen ∧ op.scanPos ≤ max n cLen) ∧
      (∀ j < T, M.stepOp (M.run A qWord (enc x) τ₀ j).state = none →
        (qWord (M.run A qWord (enc x) τ₀ j).state
          (M.run A qWord (enc x) τ₀ j).catTape).length ≤ Qlen ∧
        M.QReaderSpecAt encSearchQSt (enc x) qWord (M.run A qWord (enc x) τ₀ j).state
          (M.run A qWord (enc x) τ₀ j).catTape (bW + 1)
          (60 * (Nat.log2 Bmax + 1) + 30) (max n cLen)) := by
  classical
  intro spec n m bIn bW Bmax Qlen M A qWord target
  set Smax := 60 * (Nat.log2 Bmax + 1) + 30
  set Pmax := max n cLen
  set F : Set (Fin m → Bool) := {z : Fin m → Bool | R (x, List.ofFn z)}
  set sVal := sFn n
  set N := pspaceNBlks k m sVal
  set bIdx := srchBIdx m
  set bShift := srchBShift m
  set eHi := srchEHi m bIn
  set Mhi := 2 ^ eHi
  set Bsh := 2 ^ bShift
  set Bst := 2 ^ (bIn + bIdx)
  have hB_base : max (max n cLen) (max (2 ^ bW) 4) ≤ Bmax := pspaceBmax_base_le ..
  have h100_le_B : 100 ≤ Bmax :=
    ((le_max_right (2 ^ bW) 100).trans (le_max_right _ _)).trans (le_max_left _ _)
  have h2bW_le_B : 2 ^ bW ≤ Bmax :=
    ((le_max_left (2 ^ bW) 100).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hn_le_B : n ≤ Bmax :=
    ((le_max_left n cLen).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hbW_le_B : bW ≤ Bmax := Nat.lt_two_pow_self.le.trans h2bW_le_B
  have hMhi_lt : Mhi < 2 ^ bW := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  have hBst_lt : Bst < Mhi := Nat.pow_lt_pow_right (by omega) (by
    dsimp only [eHi, bShift, bIdx, srchEHi_eq, srchBShift_eq, srchBCat_eq, srchBIdx_eq]; omega)
  have hBst_bound : ∀ y : Fin m → Bool, subsetWeight (wSpec.wIn x) y < Bst := fun y => by
    have hle := subsetWeight_le_mul (fun e => Nat.le_of_lt (wSpec.wIn_lt x e)) y
    have hmul : m * 2 ^ bIn < 2 ^ bIdx * 2 ^ bIn :=
      Nat.mul_lt_mul_of_pos_right (lt_two_pow_srchBIdx m) (Nat.two_pow_pos _)
    rw [← pow_add, add_comm bIdx bIn] at hmul
    exact lt_of_le_of_lt hle hmul
  have hQok : ∀ s τ', s.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen →
      (qWord s τ').length ≤ Qlen ∧
      M.QReaderSpecAt encSearchQSt (enc x) qWord s τ' (bW + 1) Smax Pmax :=
    fun s τ' hv => pspace_qOk_of_valid (k := k) (spec := spec) (sFn := sFn) wSpec x s τ' Bmax
      hB_base hv
  have htm_zero : ∀ s : PspaceSrchSt,
      s.hasBest = 0 → s.bestW = 0 → s.tmSt = 0 → s.tmInPos = 0 → s.tmOut = 0 → s.inSym = 0 →
      s.headPack = 0 → s.symPack = 0 → s.wPack = 0 → s.dPack = 0 → s.powW = 0 → s.tIdx = 0 →
      PspaceTmRegsLe s Bmax := by
    intro s h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  have hfinish : ∀ {T} {sF : PspaceSrchSt} {outF : List Bool},
      sF.phase = 99 → ValidSearchOutput encBits target outF →
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨M.init, τ₀, []⟩ ⟨sF, τ₀, outF⟩ T Smax Qlen (bW + 1) Pmax →
      ∃ T' : ℕ,
        M.halted (M.run A qWord (enc x) τ₀ T').state = true ∧
        (∀ j < T', M.halted (M.run A qWord (enc x) τ₀ j).state = false) ∧
        ValidSearchOutput encBits target (M.run A qWord (enc x) τ₀ T').output ∧
        (M.run A qWord (enc x) τ₀ T').catTape = τ₀ ∧
        (∀ j ≤ T', (encPspaceSrchSt (M.run A qWord (enc x) τ₀ j).state).length ≤ Smax ∧
          (encSearchQSt (M.qInit ((M.run A qWord (enc x) τ₀ j).state, 0))).length ≤ Smax) ∧
        (∀ j < T', ∀ op, M.stepOp (M.run A qWord (enc x) τ₀ j).state = some op →
          op.IsOuterAllowed cLen ∧ op.scanPos ≤ Pmax) ∧
        (∀ j < T', M.stepOp (M.run A qWord (enc x) τ₀ j).state = none →
          (qWord (M.run A qWord (enc x) τ₀ j).state
            (M.run A qWord (enc x) τ₀ j).catTape).length ≤ Qlen ∧
          M.QReaderSpecAt encSearchQSt (enc x) qWord (M.run A qWord (enc x) τ₀ j).state
            (M.run A qWord (enc x) τ₀ j).catTape (bW + 1) Smax Pmax) := by
    intro T sF outF h99 hout hrun
    refine ⟨T, ?_, hrun.notHalted, ?_, ?_, hrun.stateLen, hrun.opOk, hrun.qOk⟩
    · change M.halted ((M.step A qWord (enc x))^[T] ⟨M.init, τ₀, []⟩).state = true
      rw [hrun.reaches]; simp [M, pspaceSearchMachine_halted, h99]
    · change ValidSearchOutput encBits target ((M.step A qWord (enc x))^[T] ⟨M.init, τ₀, []⟩).output
      rw [hrun.reaches]; exact hout
    · change ((M.step A qWord (enc x))^[T] ⟨M.init, τ₀, []⟩).catTape = τ₀
      rw [hrun.reaches]
  -- Phase 0 & Phase 1: measure `n` and compute powers `Mhi`, `Bsh`, `Bst`.
  let s2 : PspaceSrchSt :=
    ⟨2, n, m, bIn, sVal, Mhi, Bsh, Bst, 0, 0, 0, 0, 0, eHi, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  obtain ⟨hv2, hS2, hrun_to2⟩ := pspace_run_phase01 spec hm hb wSpec R x τ₀
  -- Phase 2: test `F.Nonempty`.
  have hmem2 : qWord s2 τ₀ ∈ A ↔ F.Nonempty := by
    dsimp only [qWord, A]; rw [searchQWord_of_valid (hv := hv2)]
    change encWeightedQuery enc mFn (fun l => srchBFn (mFn l) (bInFn l))
        (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb)
        (searchQueryOf wSpec x _ τ₀ hv2) ∈ _ ↔ _
    rw [mem_weightedDecisionOracle_iff, mem_weightedDecisionLang_searchQueryOf]
    have hW2 : searchQueryWeight (wSpec.wIn x) s2.toQParams τ₀ = wSpec.wIn x := by
      funext e; dsimp only [searchQueryWeight_eq, PspaceSrchSt.toQParams_eq]; simp [s2]
    have hthr2 : s2.toQParams.thr = Bst := by dsimp only [PspaceSrchSt.toQParams_eq]; simp [s2]
    rw [hW2, hthr2]
    exact ⟨fun ⟨y, hy, _⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, hy, (hBst_bound y).le⟩⟩
  by_cases hne : F.Nonempty
  · have hor2 : qWord s2 τ₀ ∈ A := hmem2.mpr hne
    have hdec2 : decide (qWord s2 τ₀ ∈ A) = true := decide_eq_true hor2
    have hs2_ph : s2.phase = 2 := rfl
    have hs2_m : s2.m = m := rfl
    by_cases hm0 : m = 0
    · -- Case `m = 0`: emit `[true]` in phase 25 and halt in phase 99.
      let s25 := { s2 with phase := 25 }
      let s99 := { s2 with phase := 99 }
      have hs25_ph : s25.phase = 25 := rfl
      have hS25 : (encPspaceSrchSt s25).length ≤ Smax ∧
          (encSearchQSt (M.qInit (s25, 0))).length ≤ Smax :=
        pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x s25 τ₀
          (by dsimp [s25]; omega) rfl rfl rfl rfl le_rfl le_rfl le_rfl (Nat.zero_le _)
          (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
          ((by unfold bW; dsimp only [srchBFn_eq]; omega : eHi ≤ bW).trans hbW_le_B) (Nat.zero_le _)
          (Nat.zero_le _) (by dsimp [s25, s2]; omega) (by dsimp [s25, s2]; omega)
          (htm_zero _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          (pspace_hv_def x s25 rfl rfl rfl (by dsimp [s25]; omega) (by dsimp [s25]; omega)
            (by dsimp [s25]; omega) (by dsimp [s25]; omega) (by dsimp [s25]; omega))
      have hS99 : (encPspaceSrchSt s99).length ≤ Smax ∧
          (encSearchQSt (M.qInit (s99, 0))).length ≤ Smax :=
        pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x s99 τ₀
          (by dsimp [s99]; omega) rfl rfl rfl rfl le_rfl le_rfl le_rfl (Nat.zero_le _)
          (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
          ((by unfold bW; dsimp only [srchBFn_eq]; omega : eHi ≤ bW).trans hbW_le_B) (Nat.zero_le _)
          (Nat.zero_le _) (by dsimp [s99, s2]; omega) (by dsimp [s99, s2]; omega)
          (htm_zero _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          (pspace_hv_def x s99 rfl rfl rfl (by dsimp [s99]; omega) (by dsimp [s99]; omega)
            (by dsimp [s99]; omega) (by dsimp [s99]; omega) (by dsimp [s99]; omega))
      have h2_25 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s2, τ₀, []⟩ ⟨s25, τ₀, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
          simp only [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp,
            pspaceSearchMachine_next, hs2_ph, show ¬ (2 : ℕ) =
              99 by omega, decide_false, Bool.false_eq_true,
            ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hdec2,
            Option.getD_some, hs2_m, hm0, s25])
          (by simp only [M, pspaceSearchMachine_halted, hs2_ph, show ¬ (2 : ℕ) = 99 by omega,
            decide_false])
          hS2 hS25
          (fun op hop => by
            simp only [M, pspaceSearchMachine_stepOp, hs2_ph, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte,
              reduceCtorEq] at hop)
          (fun _ => hQok s2 τ₀ hv2)
      have h25op : M.stepOp s25 = some (.emitBit true) := pspace_stepOp_25 hs25_ph
      have h25next : M.next (s25, none) = s99 := pspace_next_25 hs25_ph
      have h25_99 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s25, τ₀, []⟩ ⟨s99, τ₀, [true]⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          dsimp only [CatalyticImplicitOracleMachine.step_eq]
          have hnh : M.halted s25 = false := by
            simp only [M, pspaceSearchMachine_halted, hs25_ph, show ¬ (25 : ℕ) = 99 by decide,
              decide_false]
          rw [hnh]; simp only [Bool.false_eq_true, ↓reduceIte, h25op, execCatOpSem_eq, h25next,
            List.nil_append])
          (by simp only [M, pspaceSearchMachine_halted, hs25_ph, show ¬ (25 : ℕ) = 99 by decide,
            decide_false])
          hS25 hS99
          (fun op hop => by
            rw [h25op, Option.some.injEq] at hop; subst hop; exact ⟨trivial, Nat.zero_le _⟩)
          (fun hnone => by rw [h25op] at hnone; cases hnone)
      have hout0 : ValidSearchOutput encBits target [true] := by
        obtain ⟨y0, hy0⟩ := hne
        have hmin0 : IsMinWitness F (wSpec.wIn x) y0 :=
          ⟨hy0, fun z _ => by
            have heq : y0 = z := funext fun i => Fin.elim0 (hm0 ▸ i)
            rw [heq]⟩
        have hnil : List.ofFn y0 = [] := by simp [hm0]
        have htar : target [] := ⟨y0, hnil.symm, hmin0⟩
        dsimp only [ValidSearchOutput_eq]; rw [ite_eq_left ⟨[], htar⟩]
        exact ⟨[], htar, rfl⟩
      exact hfinish (sF := s99) rfl hout0 ((hrun_to2.trans h2_25).trans h25_99)
    · -- Case `0 < m`: enter `phase 3`, run compression loop, and if needed brute-force.
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hN_pos : 0 < N := by unfold N; dsimp only [pspaceNBlks_eq]; omega
      let s3 := { s2 with phase := 3, blk := 0 }
      have hS3 : (encPspaceSrchSt s3).length ≤ Smax ∧
          (encSearchQSt (M.qInit (s3, 0))).length ≤ Smax :=
        pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x s3 τ₀
          (by dsimp [s3]; omega) rfl rfl rfl rfl le_rfl le_rfl le_rfl (Nat.zero_le _)
          (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
          ((by unfold bW; dsimp only [srchBFn_eq]; omega : eHi ≤ bW).trans hbW_le_B) (Nat.zero_le _)
          (Nat.zero_le _) (by dsimp [s3, s2]; omega) (by dsimp [s3, s2]; omega)
          (htm_zero _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          (pspace_hv_def x s3 rfl rfl rfl (by dsimp [s3]; omega) (by dsimp [s3]; omega)
            (by dsimp [s3]; omega) (by dsimp [s3]; omega) (by dsimp [s3]; omega))
      have h2_3 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s2, τ₀, []⟩ ⟨s3, τ₀, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
          simp only [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp,
            pspaceSearchMachine_next, hs2_ph, show ¬ (2 : ℕ) =
              99 by omega, decide_false, Bool.false_eq_true,
            ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hdec2,
            Option.getD_some, hs2_m, hm0, s3])
          (by simp only [M, pspaceSearchMachine_halted, hs2_ph, show ¬ (2 : ℕ) = 99 by omega,
            decide_false])
          hS2 hS3
          (fun op hop => by
            simp only [M, pspaceSearchMachine_stepOp, hs2_ph, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte,
              reduceCtorEq] at hop)
          (fun _ => hQok s2 τ₀ hv2)
      have hinv0 : CompInvN N F (wSpec.wIn x) τ₀ 0 τ₀ (fun _ => 0) :=
        ⟨Nat.zero_le N, fun _ h => absurd h (Nat.not_lt_zero _),
          fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
      rcases pspace_run_compress (k := k) (spec := spec) (sFn := sFn) hm hb wSpec R x hcLen τ₀
          hm_pos hne N 0 τ₀ (fun _ => 0) s3 (Nat.zero_add N) hN_pos rfl rfl rfl rfl rfl rfl rfl rfl
          rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
          ((by unfold bW; dsimp only [srchBFn_eq]; omega : eHi ≤
            bW).trans hbW_le_B) (Nat.zero_le _) (Nat.zero_le _)
          (by dsimp [s3, s2]; omega) (by dsimp [s3, s2]; omega)
          (htm_zero _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          hinv0 (fun _ h => absurd h (Nat.not_lt_zero _))
        with ⟨_, _, sEnd, outF, h99, houtF, hrunComp⟩ |
             ⟨_, _, s20, τ20, eArrF, h20ph, h20n, h20m, h20b, h20s, h20mhi, h20bsh, h20bst,
               h20blk, h20e, h20lo, h20hi, h20w0, h20idx, h20acc, h20pow, h20ret, h20qm, h20hb,
               h20bw, h20tm, h20inv, h20vr, hrunComp⟩
      · exact hfinish h99 houtF ((hrun_to2.trans h2_3).trans hrunComp)
      · obtain ⟨_, sEnd, outF, h99, houtF, hrunBF⟩ :=
          pspace_run_bruteforce tm eSt hm hb wSpec R decR hdecR x hcLen τ₀ τ20 eArrF hm_pos hne
            htm_comp h20inv h20vr s20 h20ph h20n h20m h20b h20s h20mhi h20bsh h20bst h20blk h20e
            h20lo h20hi h20w0 h20idx h20acc h20pow h20ret h20qm h20hb h20bw h20tm
        exact hfinish h99 houtF (((hrun_to2.trans h2_3).trans hrunComp).trans hrunBF)
  · -- Empty `F`: transition directly from `phase 2` to `phase 99` with `out = []`.
    have hor2 : qWord s2 τ₀ ∉ A := mt hmem2.mp hne
    have hdec2 : decide (qWord s2 τ₀ ∈ A) = false := decide_eq_false hor2
    have hs2_ph : s2.phase = 2 := rfl
    let s99 := { s2 with phase := 99 }
    have hS99 : (encPspaceSrchSt s99).length ≤ Smax ∧
        (encSearchQSt (M.qInit (s99, 0))).length ≤ Smax :=
      pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x s99 τ₀
        (by dsimp [s99]; omega) rfl rfl rfl rfl le_rfl le_rfl le_rfl (Nat.zero_le _)
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
        ((by unfold bW; dsimp only [srchBFn_eq]; omega : eHi ≤ bW).trans hbW_le_B) (Nat.zero_le _)
        (Nat.zero_le _) (by dsimp [s99, s2]; omega) (by dsimp [s99, s2]; omega)
        (htm_zero _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        (pspace_hv_def x s99 rfl rfl rfl (by dsimp [s99]; omega) (by dsimp [s99]; omega)
          (by dsimp [s99]; omega) (by dsimp [s99]; omega) (by dsimp [s99]; omega))
    have h2_99 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s2, τ₀, []⟩ ⟨s99, τ₀, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
      StepRun.single (by
        unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
        simp only [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next,
          hs2_ph, show ¬ (2 : ℕ) = 99 by omega, decide_false, Bool.false_eq_true,
          ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hdec2,
          Option.getD_some, show (0 : ℕ) ≠ 1 by omega, s99])
        (by simp only [M, pspaceSearchMachine_halted, hs2_ph, show ¬ (2 : ℕ) = 99 by omega,
          decide_false])
        hS2 hS99
        (fun op hop => by
          simp only [M, pspaceSearchMachine_stepOp, hs2_ph, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte,
            reduceCtorEq] at hop)
        (fun _ => hQok s2 τ₀ hv2)
    have houtEmpty : ValidSearchOutput encBits target [] := by
      have hno : ¬ ∃ b, target b := fun ⟨_, y, _, hyMin⟩ => hne ⟨y, hyMin.1⟩
      dsimp only [ValidSearchOutput_eq]; rw [ite_eq_right hno]; rfl
    exact hfinish (sF := s99) rfl houtEmpty (hrun_to2.trans h2_99)

end PspaceSimulation

/-! ### 2. Polynomial Resource Bounds & Headline Theorems (`thm:srch`, `cor:srch`) -/

section PspaceHeadlines

private theorem pspace_log2_poly_le (p : Polynomial ℕ) :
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

private theorem pspaceSearchMachine_poly_bounds {α : Type} {enc : α ↪ List Bool} {k : ℕ}
    {State : Type} (tm : MultiTapeTM k Bool State)
    (eSt : State ≃ Fin (Nat.card State))
    {mFn bInFn sFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (hm_poly : ∃ pM : Polynomial ℕ, ∀ n, mFn n ≤ pM.eval n)
    (hb_log : ∃ cB : ℕ, ∀ n, bInFn n ≤ cB * (Nat.log2 n + 1))
    (hs_poly : ∃ pS : Polynomial ℕ, ∀ n, sFn n ≤ pS.eval n)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (decR : α × List Bool → Bool) (hdecR : ∀ p, R p ↔ decR p = true)
    (htm_comp : ∀ x (y : Fin (mFn (enc x).length) → Bool), ∃ tLim,
      tm.ComputesInTimeAndSpace (encPair enc encBits (x, List.ofFn y)) [decR (x, List.ofFn y)]
        tLim (sFn (enc x).length)) :
    let spec := pspaceTmSpecOf tm eSt
    let M := pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let Rmin : α → List Bool → Prop := fun x yList =>
      ∃ y : Fin (mFn (enc x).length) → Bool, yList = List.ofFn y ∧
        IsMinWitness {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)} (wSpec.wIn x) y
    ∃ (pCat pQlen pTq pPos : Polynomial ℕ) (cS : ℕ),
      ∀ (x : α) (τ : Fin (pCat.eval (enc x).length) → Bool),
        ∃ T : ℕ,
          M.halted (M.run A (fun s τ' => searchQWord wSpec x s.toQParams τ') (enc x) τ T).state =
            true ∧
          (∀ j < T, M.halted
            (M.run A (fun s τ' => searchQWord wSpec x s.toQParams τ') (enc x) τ j).state =
            false) ∧
          ValidSearchOutput encBits (Rmin x)
            (M.run A (fun s τ' => searchQWord wSpec x s.toQParams τ') (enc x) τ T).output ∧
          (M.run A (fun s τ' => searchQWord wSpec x s.toQParams τ') (enc x) τ T).catTape = τ ∧
          (∀ j ≤ T, (encPspaceSrchSt
              (M.run A (fun s τ' => searchQWord wSpec x s.toQParams τ') (enc x) τ j).state).length ≤
              cS * (Nat.log2 (enc x).length + 1) ∧
            (encSearchQSt (M.qInit
              ((M.run A (fun s τ' => searchQWord wSpec x s.toQParams τ') (enc x) τ j).state,
                0))).length ≤ cS * (Nat.log2 (enc x).length + 1)) ∧
          (∀ j < T, ∀ op, M.stepOp
              (M.run A (fun s τ' => searchQWord wSpec x s.toQParams τ') (enc x) τ j).state =
              some op →
            op.IsOuterAllowed (pCat.eval (enc x).length) ∧
              op.scanPos ≤ pPos.eval (enc x).length) ∧
          (∀ j < T, M.stepOp
              (M.run A (fun s τ' => searchQWord wSpec x s.toQParams τ') (enc x) τ j).state =
              none →
            (searchQWord wSpec x
              (M.run A (fun s τ' => searchQWord wSpec x s.toQParams τ') (enc x) τ j).state.toQParams
              (M.run A (fun s τ' => searchQWord wSpec x s.toQParams τ') (enc x) τ j).catTape).length
                ≤ pQlen.eval (enc x).length ∧
            M.QReaderSpecAt encSearchQSt (enc x) (fun s τ' => searchQWord wSpec x s.toQParams τ')
              (M.run A (fun s τ' => searchQWord wSpec x s.toQParams τ') (enc x) τ j).state
              (M.run A (fun s τ' => searchQWord wSpec x s.toQParams τ') (enc x) τ j).catTape
              (pTq.eval (enc x).length)
              (cS * (Nat.log2 (enc x).length + 1)) (pPos.eval (enc x).length)) := by
  intro spec M A Rmin
  obtain ⟨pM, hpM⟩ := hm_poly
  obtain ⟨cB, hcB⟩ := hb_log
  obtain ⟨pS, hpS⟩ := hs_poly
  let pBCat : Polynomial ℕ := pM + Polynomial.C 4
  let pBIn : Polynomial ℕ := Polynomial.C cB * (Polynomial.X + Polynomial.C 1)
  let pBW : Polynomial ℕ := Polynomial.C 3 * pBCat + pBIn + Polynomial.C 6
  let pW : Polynomial ℕ := Polynomial.C 2 * pS + Polynomial.C 1
  let pN : Polynomial ℕ := Polynomial.C 2 * pM + Polynomial.C (2 * k) * pW
  let pCat : Polynomial ℕ := pN * (pM * pBCat)
  let pQlen : Polynomial ℕ := Polynomial.X + pM * pBW + pBW
  let pTq : Polynomial ℕ := pBW + Polynomial.C 1
  let pPos : Polynomial ℕ := Polynomial.X + pCat
  let pPoly : Polynomial ℕ :=
    Polynomial.X + pCat + Polynomial.C (100 + spec.nSt + 4 ^ k + k + 3) +
      Polynomial.C 2 * Polynomial.X + pM + pW ^ k + pW
  obtain ⟨cM, hcM⟩ := pspace_log2_poly_le (pM + Polynomial.C 1)
  obtain ⟨cP, hcP⟩ := pspace_log2_poly_le pPoly
  let cS : ℕ := 60 * (cP + 3 * cM + cB + 12) + 30
  refine ⟨pCat, pQlen, pTq, pPos, cS, fun x τ => ?_⟩
  let n := (enc x).length
  let m := mFn n
  let bIn := bInFn n
  let sVal := sFn n
  let bW := srchBFn m bIn
  have hm_le : m ≤ pM.eval n := hpM n
  have hs_le : sVal ≤ pS.eval n := hpS n
  have hW_le : 2 * sVal + 1 ≤ pW.eval n := by simp [pW]; omega
  have hbCat_le : srchBCat m ≤ pBCat.eval n := by
    have hlog : Nat.log2 (m + 1) ≤ m + 1 := Nat.log2_le_self (m + 1)
    dsimp only [srchBCat_eq, srchBIdx_eq]; simp [pBCat]; omega
  have hbIn_le : bIn ≤ pBIn.eval n := by
    have hlog : Nat.log2 n ≤ n := Nat.log2_le_self n
    have h1 := hcB n
    simp only [pBIn, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X]
    exact h1.trans (Nat.mul_le_mul_left cB (by omega))
  have hbW_le : bW ≤ pBW.eval n := by
    have hcat : srchBCat m ≤ pBCat.eval n := hbCat_le
    dsimp only [srchBCat_eq, srchBIdx_eq] at hcat
    dsimp only [bW]; dsimp only [srchBFn_eq, srchEHi_eq, srchBShift_eq, srchBCat_eq, srchBIdx_eq]
    simp [pBW]; omega
  have hN_le : pspaceNBlks k m sVal ≤ pN.eval n := by
    dsimp only [pspaceNBlks_eq]
    have hev : pN.eval n = 2 * pM.eval n + 2 * k * pW.eval n := by simp [pN]
    rw [hev]; have := Nat.mul_le_mul_left (2 * k) hW_le; omega
  have hcLen : pspaceNBlks k m sVal * srchBlockLen m ≤ pCat.eval n := by
    have hev : pCat.eval n = pN.eval n * (pM.eval n * pBCat.eval n) := by simp [pCat]
    rw [hev]; exact Nat.mul_le_mul hN_le (Nat.mul_le_mul hm_le hbCat_le)
  obtain ⟨T, hh, hpre, hout, hcat, hS, hOp, hQ⟩ :=
    pspaceSearchMachine_simulates tm eSt hm hb wSpec R decR hdecR x hcLen τ (htm_comp x)
  have hBmax_log : 60 * (Nat.log2 (pspaceBmax k spec.nSt n m bIn sVal (pCat.eval n)) + 1) + 30 ≤
      cS * (Nat.log2 n + 1) := by
    have hlogM : Nat.log2 (m + 1) + 1 ≤ cM * (Nat.log2 n + 1) := by
      have h1 : m + 1 ≤ (pM + Polynomial.C 1).eval n := by simp; omega
      exact (Nat.add_le_add_right (ComputableInSpace.nat_log2_mono h1) 1).trans (hcM n)
    have hbW_log : bW ≤ (3 * cM + cB + 10) * (Nat.log2 n + 1) := by
      have := hcB n
      dsimp only [bW]; dsimp only [srchBFn_eq, srchEHi_eq, srchBShift_eq, srchBCat_eq, srchBIdx_eq]
      nlinarith
    have hlog_pow : Nat.log2 (2 ^ bW) ≤ bW := by
      have := Nat.log2_two_pow (n := bW); omega
    have hWk_le : (2 * sVal + 1) ^ k ≤ (pW ^ k).eval n := by
      rw [Polynomial.eval_pow]; exact Nat.pow_le_pow_left hW_le k
    have hP_eval : pPoly.eval n = n + pCat.eval n + (100 + spec.nSt + 4 ^ k + k + 3) +
        2 * n + pM.eval n + (pW ^ k).eval n + pW.eval n := by simp [pPoly]
    have hB_le : pspaceBmax k spec.nSt n m bIn sVal (pCat.eval n) ≤
        max (pPoly.eval n) (2 ^ bW) := by
      dsimp only [pspaceBmax_eq]
      generalize (4 : ℕ) ^ k = c4k at hP_eval ⊢
      refine max_le
        (max_le (max_le ((by rw [hP_eval]; omega : n ≤ pPoly.eval n).trans (le_max_left _ _))
            ((by rw [hP_eval]; omega : pCat.eval n ≤ pPoly.eval n).trans (le_max_left _ _)))
          (max_le (le_max_right _ _)
            ((by rw [hP_eval]; omega : 100 ≤ pPoly.eval n).trans (le_max_left _ _))))
        (max_le (max_le ((by rw [hP_eval]; omega : spec.nSt ≤ pPoly.eval n).trans (le_max_left _ _))
            ((by rw [hP_eval]; omega : 2 * n + 2 + m ≤ pPoly.eval n).trans (le_max_left _ _)))
          (max_le (max_le ((by rw [hP_eval]; omega : c4k ≤ pPoly.eval n).trans (le_max_left _ _))
              ((by rw [hP_eval]; omega : (2 * sVal + 1) ^ k ≤ pPoly.eval n).trans
                (le_max_left _ _)))
            (max_le ((by rw [hP_eval]; omega : 2 * sVal + 1 ≤ pPoly.eval n).trans
                (le_max_left _ _))
              ((by rw [hP_eval]; omega : k + 1 ≤ pPoly.eval n).trans (le_max_left _ _)))))
    have hlogP := hcP n
    dsimp only [cS]
    rcases le_total (pPoly.eval n) (2 ^ bW) with hle | hle
    · rw [max_eq_right hle] at hB_le
      have := ComputableInSpace.nat_log2_mono hB_le; nlinarith
    · rw [max_eq_left hle] at hB_le
      have := ComputableInSpace.nat_log2_mono hB_le; nlinarith
  have hPos_le : max n (pCat.eval n) ≤ pPos.eval n := by
    have : pPos.eval n = n + pCat.eval n := by simp [pPos]
    omega
  have hQlen_le : n + m * bW + bW ≤ pQlen.eval n := by
    have : pQlen.eval n = n + pM.eval n * pBW.eval n + pBW.eval n := by simp [pQlen]
    have := Nat.mul_le_mul hm_le hbW_le; omega
  have hTq_le : bW + 1 ≤ pTq.eval n := by
    have : pTq.eval n = pBW.eval n + 1 := by simp [pTq]
    omega
  refine ⟨T, hh, hpre, hout, hcat,
    fun j hj => ⟨(hS j hj).1.trans hBmax_log, (hS j hj).2.trans hBmax_log⟩,
    fun j hj op hop => ⟨(hOp j hj op hop).1, (hOp j hj op hop).2.trans hPos_le⟩,
    fun j hj hnone => ⟨(hQ j hj hnone).1.trans hQlen_le, fun pos hpos => ?_⟩⟩
  obtain ⟨tq, htq, h1, h2, h3, h4, h5⟩ := (hQ j hj hnone).2 pos hpos
  exact ⟨tq, htq.trans hTq_le, h1, h2, h3, fun i hi => (h4 i hi).trans hBmax_log,
    fun i hi => ⟨(h5 i hi).1, (h5 i hi).2.1.trans hPos_le, (h5 i hi).2.2⟩⟩

private theorem pspace_verifier_extract {α : Type} {enc : α ↪ List Bool} {mFn : ℕ → ℕ}
    (hm_poly : ∃ pM : Polynomial ℕ, ∀ n, mFn n ≤ pM.eval n)
    (hmFn : ComputableInSpace mFn encNat encNat (fun n => (encNat n).length))
    {R : α × List Bool → Prop} (hR : {p : α × List Bool | R p} ∈ PSPACE (encPair enc encBits)) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State)
      (decR : α × List Bool → Bool) (sFn : ℕ → ℕ),
      (∀ p, R p ↔ decR p = true) ∧
      (∃ pS : Polynomial ℕ, ∀ n, sFn n ≤ pS.eval n) ∧
      ComputableInSpace sFn encNat encNat (fun n => (encNat n).length) ∧
      (∀ x (y : Fin (mFn (enc x).length) → Bool), ∃ tLim,
        tm.ComputesInTimeAndSpace (encPair enc encBits (x, List.ofFn y)) [decR (x, List.ofFn y)]
          tLim (sFn (enc x).length)) := by
  obtain ⟨decR, ⟨t, s, hs_poly, ⟨k, State, hFin, tm, htm⟩, _⟩, hdecR⟩ := mem_PSPACE.mp hR
  obtain ⟨d, hd⟩ := hs_poly
  rw [Filter.EventuallyLE, Filter.eventually_atTop] at hd
  obtain ⟨N, hN⟩ := hd
  let C : ℕ := (Finset.range (N + 1)).sup s + 1
  have hCd : ∀ u, s u ≤ C * (u + 1) ^ d := fun u => by
    by_cases hu : N ≤ u
    · have h1 : s u ≤ u ^ d := hN u hu
      have h2 : u ^ d ≤ (u + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ u) d
      have h3 : 1 ≤ C := by dsimp [C]; omega
      calc s u ≤ (u + 1) ^ d := h1.trans h2
        _ = 1 * (u + 1) ^ d := (one_mul _).symm
        _ ≤ C * (u + 1) ^ d := Nat.mul_le_mul_right _ h3
    · have hmem : u ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have h1 : s u ≤ C := (Finset.le_sup hmem).trans (Nat.le_succ _)
      have h2 : 1 ≤ (u + 1) ^ d := Nat.one_le_pow d (u + 1) (Nat.succ_pos u)
      calc s u ≤ C := h1
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * (u + 1) ^ d := Nat.mul_le_mul_left C h2
  obtain ⟨pM, hpM⟩ := hm_poly
  let sFn : ℕ → ℕ := fun n => C * (2 * n + 2 + mFn n) ^ d
  have hs_poly' : ∃ pS : Polynomial ℕ, ∀ n, sFn n ≤ pS.eval n := by
    refine ⟨Polynomial.C C * (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + pM) ^ d, fun n => ?_⟩
    simp only [sFn, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X]
    exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by have := hpM n; omega) d)
  have hsFn_inSpace : ComputableInSpace sFn encNat encNat (fun n => (encNat n).length) := by
    have hid : ComputableInSpace (id : ℕ → ℕ) encNat encNat (fun n => (encNat n).length) :=
      ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
    exact (budget_natMul (budget_const (encB := encNat) C)
      (budget_natPow (budget_natAdd (budget_natAdd (budget_natMul (budget_const (encB := encNat) 2)
        hid) (budget_const (encB := encNat) 2)) hmFn) d)).of_enc_eq fun _ => rfl
  refine ⟨k, State, hFin, tm, decR, sFn, hdecR, hs_poly', hsFn_inSpace, fun x y => ?_⟩
  refine ⟨t (x, List.ofFn y), ?_⟩
  have hcomp := htm (x, List.ofFn y)
  have hlen : (encPair enc encBits (x, List.ofFn y)).length =
      2 * (enc x).length + 1 + mFn (enc x).length := by
    rw [encPair_apply, List.length_append, length_frame]; simp [encBits]
  have hs_le : s (encPair enc encBits (x, List.ofFn y)).length ≤ sFn (enc x).length := by
    have h1 := hCd (encPair enc encBits (x, List.ofFn y)).length
    rw [hlen] at h1 ⊢
    dsimp only [sFn]
    exact h1.trans_eq (show C * (2 * (enc x).length + 1 + mFn (enc x).length + 1) ^ d =
      C * (2 * (enc x).length + 2 + mFn (enc x).length) ^ d from
      congrArg (fun u => C * u ^ d) (by omega))
  exact ⟨hcomp.1, hcomp.2.1, hcomp.2.2.mono hs_le⟩

/-- **Minimum-Weight Search in `CL^{L_w}` for any `PSPACE`-verifiable relation**
(`thm:srch` weighted version, `search.tex:237-250`): given any relation `R ∈ PSPACE`, polynomially
bounded monotone logspace-computable witness length `mFn`, logspace-computable `bInFn = O(log n)`,
and input weights `wSpec`, minimum-weight witness search reduces to `WeightedDecisionOracle` in
catalytic logspace (`CL^{L_w}`). -/
theorem minWeightSearch_CLSearchWithOracle {α : Type} {enc : α ↪ List Bool}
    {mFn bInFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (hm_poly : ∃ pM : Polynomial ℕ, ∀ n, mFn n ≤ pM.eval n)
    (hb_log : ∃ cB : ℕ, ∀ n, bInFn n ≤ cB * (Nat.log2 n + 1))
    (hmFn : ComputableInSpace mFn encNat encNat (fun n => (encNat n).length))
    (hbInFn : ComputableInSpace bInFn encNat encNat (fun n => (encNat n).length))
    (wSpec : InputWeightSpec α enc mFn bInFn)
    (R : α × List Bool → Prop)
    (hR : {p : α × List Bool | R p} ∈ PSPACE (encPair enc encBits)) :
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let Rmin : α → List Bool → Prop := fun x yList =>
      ∃ y : Fin (mFn (enc x).length) → Bool, yList = List.ofFn y ∧
        IsMinWitness {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)} (wSpec.wIn x) y
    CLSearchWithOracle A Rmin enc encBits := by
  classical
  obtain ⟨k, State, hFin, tm, decR, sFn, hdecR, hs_poly, hsFn_inSpace, htm_comp⟩ :=
    pspace_verifier_extract hm_poly hmFn hR
  have : Finite State := hFin
  let eSt : State ≃ Fin (Nat.card State) := Finite.equivFin State
  let spec := pspaceTmSpecOf tm eSt
  obtain ⟨htr1, htr2, htr3, htr4, htr5⟩ := pspaceTmSpecOf_inSpace tm eSt
  obtain ⟨hstepOp, hnext, hhalted, hqInit, hqAct, hqNext, hqHalt, hqOut⟩ :=
    pspaceSearchMachine_parts_inSpace (k := k) (spec := spec) hmFn hbInFn hsFn_inSpace
      wSpec.bitPos_inSpace htr1 htr2 htr3 htr4 htr5
  obtain ⟨pCat, pQlen, pTq, pPos, cS, hrun⟩ :=
    pspaceSearchMachine_poly_bounds tm eSt hm hb hm_poly hb_log hs_poly wSpec R decR hdecR htm_comp
  exact (pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos).compile_CLSearchWithOracle
    (encS := encPspaceSrchSt) (encR := encSearchQSt)
    hstepOp hnext hhalted hqInit hqAct hqNext hqHalt hqOut pCat pQlen pTq pPos cS
    (fun x s τ => searchQWord wSpec x s.toQParams τ) hrun

/-- **Theorem `thm:srch` (`search.tex:125-133`)**: for any `PSPACE`-verifiable relation `R` with
polynomially bounded monotone logspace-computable witness length `mFn`, the search problem for `R`
reduces to its weighted decision oracle `L_w` in catalytic logspace (`CL^{L_w}`). -/
theorem searchToWeightedDecision_CLSearchWithOracle {α : Type} {enc : α ↪ List Bool}
    {mFn : ℕ → ℕ} (hm : Monotone mFn)
    (hm_poly : ∃ pM : Polynomial ℕ, ∀ n, mFn n ≤ pM.eval n)
    (hmFn : ComputableInSpace mFn encNat encNat (fun n => (encNat n).length))
    (R : α × List Bool → Prop)
    (hR : {p : α × List Bool | R p} ∈ PSPACE (encPair enc encBits)) :
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) 0)
      (fun l => srchBFn (mFn l) 0) hm (srchBFn_mono hm monotone_const)
      (srchBFn_mono hm monotone_const) R
    let Rsrch : α → List Bool → Prop := fun x yList =>
      yList.length = mFn (enc x).length ∧ R (x, yList)
    CLSearchWithOracle A Rsrch enc encBits := by
  have h := minWeightSearch_CLSearchWithOracle hm (bInFn := fun _ => 0) monotone_const hm_poly
    ⟨0, fun _ => by simp⟩ hmFn (budget_const (encB := encNat) 0)
    (InputWeightSpec.zero α enc mFn) R hR
  have hpred : ∀ x yList,
      (∃ y : Fin (mFn (enc x).length) → Bool, yList = List.ofFn y ∧
        IsMinWitness {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}
          ((InputWeightSpec.zero α enc mFn).wIn x) y) ↔
      (yList.length = mFn (enc x).length ∧ R (x, yList)) := by
    intro x yList
    constructor
    · rintro ⟨y, rfl, hyMin⟩
      exact ⟨List.length_ofFn, hyMin.1⟩
    · rintro ⟨hlen, hRxy⟩
      have hw0 : ∀ i, (InputWeightSpec.zero α enc mFn).wIn x i = 0 := fun i =>
        Nat.lt_one_iff.mp ((InputWeightSpec.zero α enc mFn).wIn_lt x i)
      refine ⟨fun i => yList[i.val]'(by omega), ?_, ?_, fun z _ => by
        simp [subsetWeight_eq, hw0]⟩
      · refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simp
      · have heq : List.ofFn (fun i : Fin (mFn (enc x).length) => yList[i.val]'(by omega)) =
            yList := List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simp
        change R (x, _); rw [heq]; exact hRxy
  have hfn : (fun x yList => ∃ y : Fin (mFn (enc x).length) → Bool, yList = List.ofFn y ∧
      IsMinWitness {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}
        ((InputWeightSpec.zero α enc mFn).wIn x) y) =
      (fun x yList => yList.length = mFn (enc x).length ∧ R (x, yList)) := by
    funext x yList; exact propext (hpred x yList)
  simpa only [hfn] using h

/-- **Minimum-Weight Search in `CL` (`cor:srch` weighted version)**: when `WeightedDecisionOracle`
lies in `CL`, minimum-weight witness search for any `PSPACE`-verifiable relation lies
unconditionally in `CL`. -/
theorem minWeightSearch_CLSearch {α : Type} {enc : α ↪ List Bool}
    {mFn bInFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (hm_poly : ∃ pM : Polynomial ℕ, ∀ n, mFn n ≤ pM.eval n)
    (hb_log : ∃ cB : ℕ, ∀ n, bInFn n ≤ cB * (Nat.log2 n + 1))
    (hmFn : ComputableInSpace mFn encNat encNat (fun n => (encNat n).length))
    (hbInFn : ComputableInSpace bInFn encNat encNat (fun n => (encNat n).length))
    (wSpec : InputWeightSpec α enc mFn bInFn)
    (R : α × List Bool → Prop)
    (hR : {p : α × List Bool | R p} ∈ PSPACE (encPair enc encBits))
    (hA : WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R ∈
      CL encBits) :
    let Rmin : α → List Bool → Prop := fun x yList =>
      ∃ y : Fin (mFn (enc x).length) → Bool, yList = List.ofFn y ∧
        IsMinWitness {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)} (wSpec.wIn x) y
    CLSearch Rmin enc encBits := by
  classical
  obtain ⟨k, State, hFin, tm, decR, sFn, hdecR, hs_poly, hsFn_inSpace, htm_comp⟩ :=
    pspace_verifier_extract hm_poly hmFn hR
  have : Finite State := hFin
  let eSt : State ≃ Fin (Nat.card State) := Finite.equivFin State
  let spec := pspaceTmSpecOf tm eSt
  obtain ⟨htr1, htr2, htr3, htr4, htr5⟩ := pspaceTmSpecOf_inSpace tm eSt
  obtain ⟨hstepOp, hnext, hhalted, hqInit, hqAct, hqNext, hqHalt, hqOut⟩ :=
    pspaceSearchMachine_parts_inSpace (k := k) (spec := spec) hmFn hbInFn hsFn_inSpace
      wSpec.bitPos_inSpace htr1 htr2 htr3 htr4 htr5
  obtain ⟨pCat, pQlen, pTq, pPos, cS, hrun⟩ :=
    pspaceSearchMachine_poly_bounds tm eSt hm hb hm_poly hb_log hs_poly wSpec R decR hdecR htm_comp
  exact (pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos).compile_elim_CLSearch
    (encS := encPspaceSrchSt) (encR := encSearchQSt)
    hstepOp hnext hhalted hqInit hqAct hqNext hqHalt hqOut pCat pQlen pTq pPos cS
    (fun x s τ => searchQWord wSpec x s.toQParams τ) hrun hA

/-- **Corollary `cor:srch` (`search.tex:252-297`)**: for any `PSPACE`-verifiable relation `R` whose
weighted decision oracle `L_w` lies in `CL`, the search problem for `R` lies unconditionally in
`CL`. -/
theorem searchToWeightedDecision_CLSearch {α : Type} {enc : α ↪ List Bool}
    {mFn : ℕ → ℕ} (hm : Monotone mFn)
    (hm_poly : ∃ pM : Polynomial ℕ, ∀ n, mFn n ≤ pM.eval n)
    (hmFn : ComputableInSpace mFn encNat encNat (fun n => (encNat n).length))
    (R : α × List Bool → Prop)
    (hR : {p : α × List Bool | R p} ∈ PSPACE (encPair enc encBits))
    (hA : WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) 0)
      (fun l => srchBFn (mFn l) 0) hm (srchBFn_mono hm monotone_const)
      (srchBFn_mono hm monotone_const) R ∈ CL encBits) :
    let Rsrch : α → List Bool → Prop := fun x yList =>
      yList.length = mFn (enc x).length ∧ R (x, yList)
    CLSearch Rsrch enc encBits := by
  have h := minWeightSearch_CLSearch hm (bInFn := fun _ => 0) monotone_const hm_poly
    ⟨0, fun _ => by simp⟩ hmFn (budget_const (encB := encNat) 0)
    (InputWeightSpec.zero α enc mFn) R hR hA
  have hpred : ∀ x yList,
      (∃ y : Fin (mFn (enc x).length) → Bool, yList = List.ofFn y ∧
        IsMinWitness {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}
          ((InputWeightSpec.zero α enc mFn).wIn x) y) ↔
      (yList.length = mFn (enc x).length ∧ R (x, yList)) := by
    intro x yList
    constructor
    · rintro ⟨y, rfl, hyMin⟩
      exact ⟨List.length_ofFn, hyMin.1⟩
    · rintro ⟨hlen, hRxy⟩
      have hw0 : ∀ i, (InputWeightSpec.zero α enc mFn).wIn x i = 0 := fun i =>
        Nat.lt_one_iff.mp ((InputWeightSpec.zero α enc mFn).wIn_lt x i)
      refine ⟨fun i => yList[i.val]'(by omega), ?_, ?_, fun z _ => by
        simp [subsetWeight_eq, hw0]⟩
      · refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simp
      · have heq : List.ofFn (fun i : Fin (mFn (enc x).length) => yList[i.val]'(by omega)) =
            yList := List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simp
        change R (x, _); rw [heq]; exact hRxy
  have hfn : (fun x yList => ∃ y : Fin (mFn (enc x).length) → Bool, yList = List.ofFn y ∧
      IsMinWitness {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)}
        ((InputWeightSpec.zero α enc mFn).wIn x) y) =
      (fun x yList => yList.length = mFn (enc x).length ∧ R (x, yList)) := by
    funext x yList; exact propext (hpred x yList)
  simpa only [hfn] using h

end PspaceHeadlines

end

end Papers.arxiv_2512_09374
