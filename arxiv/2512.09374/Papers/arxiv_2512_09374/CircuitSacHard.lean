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

public import Papers.arxiv_2512_09374.CircuitSacHardQM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logspace Reduction from `LogCFL` to Layered `SAC^1` Proof-Tree Existence (`proposition_sachard`)

Formalizes `Proposition \ref{sachard}` (`prelims.tex:43-45`): for every language `L ∈ LogCFL enc`,
there is a deterministic logarithmic-space reduction `f : α → WeightedCircuitInst`
(`ComputableInLogSpace f enc encWeightedCircuitInst`) producing a polynomial-size,
logarithmic-depth normal-form layered semi-unbounded circuit such that
`a ∈ L ↔ f a ∈ SAC1ProofTreeExist` (existence of a `ProofTree` rooted at `targetGate`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.AuxPDA
open Cslib Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Circuits.Boolean.AuxPDACompiler

section SacHardTrace

private abbrev sacRedBound (k mStack mState cSpace At Dt n : ℕ) : ℕ :=
  let s := cSpace * (Nat.log2 n + 1)
  let P3 := 3 ^ (2 * s + 1)
  let tVal := At * (n + 1) ^ Dt
  balancedGateCount (surfCard mStack mState k n s) (compiledRounds tVal) +
    P3 ^ k + P3 + 4 * tVal + k + 20

private abbrev sacRedSmax (k mStack mState cSpace At Dt n : ℕ) : ℕ :=
  256 * (Nat.log2 (sacRedBound k mStack mState cSpace At Dt n) + 1) + 256

/-- Stages 0–3 of `sacRedQM`: parameter setup, header emission, and gate-record emission. -/
private theorem sacRedQM_stage0123 {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) {cSpace At Dt : ℕ} (_hcS : 1 ≤ cSpace) (_hAt : 1 ≤ At)
    (x : List Bool) :
    let n := x.length
    let s := cSpace * (Nat.log2 n + 1)
    let P3 := 3 ^ (2 * s + 1)
    let R := compiledRounds (At * (n + 1) ^ Dt)
    let S := surfCard mStack mState k n s
    let N := balancedGateCount S R
    let QM := sacRedQM M eStack eState cSpace At Dt
    let I := sacCircuitInst M eStack eState cSpace At Dt x
    let paramsF : SacRedParams :=
      ((n, s, P3, R, S, N), (initSurfaceCode mStack mState k n s (eState M.q₀).val,
        Nat.log2 N + 1, Nat.log2 (2 * R + 4) + 1))
    ∃ t, QMTrace QM x encSacRedState (sacRedSmax k mStack mState cSpace At Dt n) QM.init
      (paramsF, ((4, 0, 0, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0))
      (I.headerBits ++ I.gateBits) t := by
  intro n s P3 R S N QM I paramsF
  let tVal := At * (n + 1) ^ Dt
  let B := N + P3 ^ k + P3 + 4 * tVal + k + 20
  let Smax := sacRedSmax k mStack mState cSpace At Dt n
  have hR_eq : R = compiledRounds tVal := rfl
  set q0 := (eState M.q₀).val
  set startID := initSurfaceCode mStack mState k n s q0
  set bitsN := Nat.log2 N + 1
  set bitsLay := Nat.log2 (2 * R + 4) + 1
  set C := auxPDACircuit M eStack eState x s tVal
  have hSpos : 0 < S := surfCard_pos mStack mState k n s
  have hNpos : 0 < N := by dsimp only [N]; unfold balancedGateCount; omega
  have hWpos : 0 < 2 * s + 1 := Nat.succ_pos _
  have hP3pos : 0 < P3 := Nat.pow_pos (by decide)
  have hnS : n + 2 ≤ S := n_add_two_le_surfCard mStack mState k n s
  have hSN : S + 3 ≤ N := le_balancedGateCount S R
  have hB1 : 1 ≤ B := by omega
  have hS_B : S ≤ B := by omega
  have hN_B : N ≤ B := by omega
  have hn_B : n ≤ B := by omega
  have hP3_B : P3 ≤ B := by omega
  have hP3k_B : P3 ^ k ≤ B := by omega
  have hk_B : k ≤ B := by omega
  have hW_P3 : 2 * s + 1 ≤ P3 :=
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by decide) _)
  have hW_B : 2 * s + 1 ≤ B := hW_P3.trans hP3_B
  have hs_B : s ≤ B := by omega
  have hL0_B : Nat.log2 n + 1 ≤ B := by have := Nat.log2_le_self n; omega
  have hR_le_N : 2 * R + 4 ≤ N := by
    have hS2 : 4 ≤ S * S := by nlinarith
    have h1 : 2 + (R + 1) * (S * S) ≤ N := by dsimp only [N]; unfold balancedGateCount; omega
    have h2 : (R + 1) * 4 ≤ (R + 1) * (S * S) := Nat.mul_le_mul_left _ hS2
    omega
  have hR_B : R ≤ B := by omega
  have h2R4_B : 2 * R + 4 ≤ B := hR_le_N.trans hN_B
  have hStartLt : startID < S := by
    dsimp only [startID, q0, n]
    rw [← surfaceEquivFin_init M eStack eState x s]
    exact (surfaceEquivFin eStack eState x s (initBoundedSurface M.withEmptyStackHalt x s)).isLt
  have hStart_B : startID ≤ B := hStartLt.le.trans hS_B
  have hBN_B : bitsN ≤ B := by have := Nat.log2_le_self N; dsimp only [bitsN]; omega
  have hBL_B : bitsLay ≤ B := by have := Nat.log2_le_self (2 * R + 4); dsimp only [bitsLay]; omega
  have hB_tVal : 4 * tVal + 3 ≤ B := by omega
  have hP3Init_bd : Pow3Bound B (pow3VecStart 1 1 0) := by
    rw [Pow3Bound_iff, pow3VecStart_eq]; simp; omega
  have hSzF : ∀ (stg sub i j cur bR pU pY : ℕ) (iU : Option Bool) (pSt : Pow3VecState),
      stg ≤ B → sub ≤ B → i ≤ B → j ≤ B → cur ≤ B → bR ≤ B → pU ≤ B → pY ≤ B →
      Pow3Bound B pSt →
      (encSacRedState (paramsF, ((stg, sub, i, j, cur, bR), (pU, pY, iU), pSt))).length ≤ Smax :=
    sacRed_hSzF M eStack eState cSpace At Dt x
  -- Stage 0: discover `n = x.length`.
  have hStg0 : ∃ t0, QMTrace QM x encSacRedState Smax QM.init
      (((n, 0, 1, 0, 0, 0), (0, 0, 0)),
        ((1, 0, n, 1, 0, 0), (0, 0, none), pow3VecStart 1 1 0)) [] t0 := by
    have hcnt : ∀ (rem pos : ℕ), pos + rem = n →
        ∃ t, QMTrace QM x encSacRedState Smax
          (((pos, 0, 1, 0, 0, 0), (0, 0, 0)),
            ((0, 0, 0, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0))
          (((n, 0, 1, 0, 0, 0), (0, 0, 0)),
            ((1, 0, n, 1, 0, 0), (0, 0, none), pow3VecStart 1 1 0)) [] t := by
      intro rem
      induction rem with
      | zero =>
        intro pos hp
        have hpe : pos = n := by omega
        subst hpe
        have hsz0 : (encSacRedState (((n, 0, 1, 0, 0, 0), (0, 0, 0)),
            ((0, 0, 0, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0))).length ≤ Smax :=
          sacRed_state_len_le hB1 _ (by
            intro z hz
            simp only [List.mem_cons, List.not_mem_nil, or_false, pow3VecStart_eq] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
        have hsz1 : (encSacRedState (((n, 0, 1, 0, 0, 0), (0, 0, 0)),
            ((1, 0, n, 1, 0, 0), (0, 0, none), pow3VecStart 1 1 0))).length ≤ Smax :=
          sacRed_state_len_le hB1 _ (by
            intro z hz
            simp only [List.mem_cons, List.not_mem_nil, or_false, pow3VecStart_eq] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
        have hrd : QM.read x (((n, 0, 1, 0, 0, 0), (0, 0, 0)),
            ((0, 0, 0, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0)) = none := by
          simp [QM, QueryMachine.read, sacRedQM_query, sacRedQuery_eq, n]
        refine ⟨1, (QMTrace.refl hsz1).step
          (s₁ := (((n, 0, 1, 0, 0, 0), (0, 0, 0)),
            ((0, 0, 0, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0))) (e := [])
          (by simp [QM, sacRedQM_halted, sacRedHalted_eq]) hsz0
          (by rw [hrd]; simp [QM, sacRedQM_next, sacRedNext_eq])
          (by simp [QM, sacRedQM_emit, sacRedEmit_eq])⟩
      | succ r ih =>
        intro pos hp
        obtain ⟨t, ht⟩ := ih (pos + 1) (by omega)
        have hlt : pos < x.length := by omega
        have hsz0 : (encSacRedState (((pos, 0, 1, 0, 0, 0), (0, 0, 0)),
            ((0, 0, 0, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0))).length ≤ Smax :=
          sacRed_state_len_le hB1 _ (by
            intro z hz
            simp only [List.mem_cons, List.not_mem_nil, or_false, pow3VecStart_eq] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
        have hrd : QM.read x (((pos, 0, 1, 0, 0, 0), (0, 0, 0)),
            ((0, 0, 0, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0)) = some x[pos] := by
          simp [QM, QueryMachine.read, sacRedQM_query, sacRedQuery_eq, List.getElem?_eq_getElem hlt]
        exact ⟨t + 1, by
          simpa only [List.nil_append] using ht.step
            (s₁ := (((pos, 0, 1, 0, 0, 0), (0, 0, 0)),
              ((0, 0, 0, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0))) (e := [])
            (by simp [QM, sacRedQM_halted, sacRedHalted_eq]) hsz0
            (by rw [hrd]; simp [QM, sacRedQM_next, sacRedNext_eq])
            (by simp [QM, sacRedQM_emit, sacRedEmit_eq])⟩
    exact hcnt n 0 (by omega)
  -- Stage 1: compute `s`, `P3`, `R`, `S`, `N`, `startID`, `bitsN`, `bitsLay` and enter Stage 2.
  have hStg1 : ∃ t1, QMTrace QM x encSacRedState Smax
      (((n, 0, 1, 0, 0, 0), (0, 0, 0)),
        ((1, 0, n, 1, 0, 0), (0, 0, none), pow3VecStart 1 1 0))
      (paramsF, ((2, 0, 0, 0, N, 0), (0, 0, none), pow3VecStart 1 1 0)) [] t1 := by
    have hSz1 : ∀ (a2 a3 a4 a5 a6 a7 a8 a9 sub i j : ℕ),
        a2 ≤ B → a3 ≤ B → a4 ≤ B → a5 ≤ B → a6 ≤ B → a7 ≤ B → a8 ≤ B → a9 ≤ B →
        sub ≤ 4 → i ≤ B → j ≤ B →
        (encSacRedState (((n, a2, a3, a4, a5, a6), (a7, a8, a9)),
          ((1, sub, i, j, 0, 0), (0, 0, none), pow3VecStart 1 1 0))).length ≤ Smax := by
      intro a2 a3 a4 a5 a6 a7 a8 a9 sub i j h2 h3 h4 h5 h6 h7 h8 h9 hsub hi hj
      exact sacRed_state_len_le hB1 _ (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false, pow3VecStart_eq] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    -- Substage 1.0: `L0 = Nat.log2 n + 1`
    obtain ⟨t10, h10⟩ := log2_halving_loop (M := QM) (w := x) (encS := encSacRedState)
      (Smax := Smax)
      (fun i j => (((n, 0, 1, 0, 0, 0), (0, 0, 0)),
        ((1, 0, i, j, 0, 0), (0, 0, none), pow3VecStart 1 1 0))) n
      (fun i j hi => ⟨by simp [QM, sacRedQM_halted, sacRedHalted_eq],
        by simp [QM, sacRedQM_next, sacRedNext_eq, hi], by simp [QM, sacRedQM_emit, sacRedEmit_eq]⟩)
      (fun i j hi hj => hSz1 0 1 0 0 0 0 0 0 0 i j (by omega) hB1 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (hi.trans hn_B) (hj.trans hL0_B))
    -- Substage 1.1: `P3 = 3 ^ (2 * s + 1)`
    have h11 : ∃ t, QMTrace QM x encSacRedState Smax
        (((n, s, 1, 0, 0, 0), (0, 0, 0)),
          ((1, 1, 2 * s + 1, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0))
        (((n, s, P3, 0, 0, 0), (0, 0, 0)),
          ((1, 2, 4 * tVal + 3, 1, 0, 0), (0, 0, none), pow3VecStart 1 1 0)) [] t := by
      have hpow : ∀ (rem pCur : ℕ), rem ≤ 2 * s + 1 → pCur * 3 ^ rem = P3 →
          ∃ t, QMTrace QM x encSacRedState Smax
            (((n, s, pCur, 0, 0, 0), (0, 0, 0)),
              ((1, 1, rem, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0))
            (((n, s, P3, 0, 0, 0), (0, 0, 0)),
              ((1, 2, 4 * tVal + 3, 1, 0, 0), (0, 0, none), pow3VecStart 1 1 0)) [] t := by
        intro rem
        induction rem with
        | zero =>
          intro pCur _ hp
          have hpEq : pCur = P3 := by simpa using hp
          subst hpEq
          exact ⟨1, (QMTrace.refl (hSz1 s P3 0 0 0 0 0 0 2 (4 * tVal + 3) 1 hs_B hP3_B
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            hB_tVal hB1)).step
            (s₁ := (((n, s, P3, 0, 0, 0), (0, 0, 0)),
              ((1, 1, 0, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0))) (e := [])
            (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
            (hSz1 s P3 0 0 0 0 0 0 1 0 0 hs_B hP3_B (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega))
            (by simp [QM, sacRedQM_next, sacRedNext_eq, tVal]) (by simp [QM, sacRedQM_emit,
              sacRedEmit_eq])⟩
        | succ r ih =>
          intro pCur hrem hp
          have hpLe : pCur ≤ P3 := by
            have h1 : 1 ≤ 3 ^ (r + 1) := Nat.one_le_pow _ _ (by decide)
            have : pCur ≤ pCur * 3 ^ (r + 1) := Nat.le_mul_of_pos_right pCur h1
            omega
          obtain ⟨t, ht⟩ := ih (3 * pCur) (by omega) (by rw [← hp, pow_succ']; ring)
          exact ⟨t + 1, by
            simpa only [List.nil_append] using ht.step
              (s₁ := (((n, s, pCur, 0, 0, 0), (0, 0, 0)),
                ((1, 1, r + 1, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0))) (e := [])
              (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
              (hSz1 s pCur 0 0 0 0 0 0 1 (r + 1) 0 hs_B (hpLe.trans hP3_B) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) (by omega) (hrem.trans hW_B)
                (by omega))
              (by simp [QM, sacRedQM_next, sacRedNext_eq]) (by simp [QM, sacRedQM_emit,
                sacRedEmit_eq])⟩
      exact hpow (2 * s + 1) 1 le_rfl (by simp [P3])
    -- Substage 1.2: `R = compiledRounds tVal`
    obtain ⟨t12, h12⟩ := log2_halving_loop (M := QM) (w := x) (encS := encSacRedState)
      (Smax := Smax)
      (fun i j => (((n, s, P3, 0, 0, 0), (0, 0, 0)),
        ((1, 2, i, j, 0, 0), (0, 0, none), pow3VecStart 1 1 0))) (4 * tVal + 3)
      (fun i j hi => ⟨by simp [QM, sacRedQM_halted, sacRedHalted_eq],
        by simp [QM, sacRedQM_next, sacRedNext_eq, hi], by simp [QM, sacRedQM_emit, sacRedEmit_eq]⟩)
      (fun i j hi hj => hSz1 s P3 0 0 0 0 0 0 2 i j hs_B hP3_B (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (hi.trans hB_tVal)
        (hj.trans (by
          have : Nat.log2 (4 * tVal + 3) + 1 ≤ R := by
            rw [hR_eq]; unfold compiledRounds roundsForSize; omega
          exact this.trans hR_B)))
    -- Substage 1.3: `bitsN = Nat.log2 N + 1`
    obtain ⟨t13, h13⟩ := log2_halving_loop (M := QM) (w := x) (encS := encSacRedState)
      (Smax := Smax)
      (fun i j => (((n, s, P3, R, S, N), (startID, 0, 0)),
        ((1, 3, i, j, 0, 0), (0, 0, none), pow3VecStart 1 1 0))) N
      (fun i j hi => ⟨by simp [QM, sacRedQM_halted, sacRedHalted_eq],
        by simp [QM, sacRedQM_next, sacRedNext_eq, hi], by simp [QM, sacRedQM_emit, sacRedEmit_eq]⟩)
      (fun i j hi hj => hSz1 s P3 R S N startID 0 0 3 i j hs_B hP3_B hR_B hS_B hN_B hStart_B
        (by omega) (by omega) (by omega) (hi.trans hN_B) (hj.trans hBN_B))
    -- Substage 1.4: `bitsLay = Nat.log2 (2 * R + 4) + 1`
    obtain ⟨t14, h14⟩ := log2_halving_loop (M := QM) (w := x) (encS := encSacRedState)
      (Smax := Smax)
      (fun i j => (((n, s, P3, R, S, N), (startID, bitsN, 0)),
        ((1, 4, i, j, 0, 0), (0, 0, none), pow3VecStart 1 1 0))) (2 * R + 4)
      (fun i j hi => ⟨by simp [QM, sacRedQM_halted, sacRedHalted_eq],
        by simp [QM, sacRedQM_next, sacRedNext_eq, hi], by simp [QM, sacRedQM_emit, sacRedEmit_eq]⟩)
      (fun i j hi hj => hSz1 s P3 R S N startID bitsN 0 4 i j hs_B hP3_B hR_B hS_B hN_B hStart_B
        hBN_B (by omega) (by omega) (hi.trans h2R4_B) (hj.trans hBL_B))
    obtain ⟨t11, h11⟩ := h11
    -- Stitch 1.0 → 1.1 → 1.2 → 1.3 → 1.4 → Stage 2.
    have hStep10 : QMTrace QM x encSacRedState Smax
        (((n, 0, 1, 0, 0, 0), (0, 0, 0)),
          ((1, 0, if n = 0 then 0 else 1, Nat.log2 n + 1, 0, 0), (0, 0, none), pow3VecStart 1 1 0))
        (((n, s, 1, 0, 0, 0), (0, 0, 0)),
          ((1, 1, 2 * s + 1, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0)) [] 1 :=
      (QMTrace.refl (hSz1 s 1 0 0 0 0 0 0 1 (2 * s + 1) 0 hs_B hB1 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) hW_B (by omega))).step
        (s₁ := (((n, 0, 1, 0, 0, 0), (0, 0, 0)),
          ((1, 0, if n = 0 then 0 else 1, Nat.log2 n + 1, 0, 0), (0, 0, none), pow3VecStart 1 1 0)))
        (e := [])
        (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
        (hSz1 0 1 0 0 0 0 0 0 0 (if n = 0 then 0 else 1) (Nat.log2 n + 1) (by omega) hB1
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by split_ifs <;> omega) hL0_B)
        (by
          have hnot1 : ¬ 1 < (if n = 0 then 0 else 1) := by split_ifs <;> omega
          simp [QM, sacRedQM_next, sacRedNext_eq, hnot1, s])
        (by simp [QM, sacRedQM_emit, sacRedEmit_eq])
    have hStep12 : QMTrace QM x encSacRedState Smax
        (((n, s, P3, 0, 0, 0), (0, 0, 0)),
          ((1, 2, if 4 * tVal + 3 = 0 then 0 else 1, Nat.log2 (4 * tVal + 3) + 1, 0, 0),
            (0, 0, none), pow3VecStart 1 1 0))
        (((n, s, P3, R, S, N), (startID, 0, 0)),
          ((1, 3, N, 1, 0, 0), (0, 0, none), pow3VecStart 1 1 0)) [] 1 :=
      (QMTrace.refl (hSz1 s P3 R S N startID 0 0 3 N 1 hs_B hP3_B hR_B hS_B hN_B hStart_B
        (by omega) (by omega) (by omega) hN_B hB1)).step
        (s₁ := (((n, s, P3, 0, 0, 0), (0, 0, 0)),
          ((1, 2, if 4 * tVal + 3 = 0 then 0 else 1, Nat.log2 (4 * tVal + 3) + 1, 0, 0),
            (0, 0, none), pow3VecStart 1 1 0))) (e := [])
        (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
        (hSz1 s P3 0 0 0 0 0 0 2 (if 4 * tVal + 3 = 0 then 0 else 1) (Nat.log2 (4 * tVal + 3) + 1)
          hs_B hP3_B (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by split_ifs <;> omega)
          (by
            have : Nat.log2 (4 * tVal + 3) + 1 ≤ R := by
              rw [hR_eq]; unfold compiledRounds roundsForSize; omega
            exact this.trans hR_B))
        (by
          have hSC : surfCardOfP3 mStack mState k n s P3 = S := surfCardOfP3_eq mStack mState k n s
          simp [QM, sacRedQM_next, sacRedNext_eq, hR_eq, compiledRounds, roundsForSize, hSC, N,
            startID,
            q0])
        (by simp [QM, sacRedQM_emit, sacRedEmit_eq])
    have hStep13 : QMTrace QM x encSacRedState Smax
        (((n, s, P3, R, S, N), (startID, 0, 0)),
          ((1, 3, if N = 0 then 0 else 1, bitsN, 0, 0), (0, 0, none), pow3VecStart 1 1 0))
        (((n, s, P3, R, S, N), (startID, bitsN, 0)),
          ((1, 4, 2 * R + 4, 1, 0, 0), (0, 0, none), pow3VecStart 1 1 0)) [] 1 :=
      (QMTrace.refl (hSz1 s P3 R S N startID bitsN 0 4 (2 * R + 4) 1 hs_B hP3_B hR_B hS_B hN_B
        hStart_B hBN_B (by omega) (by omega) h2R4_B hB1)).step
        (s₁ := (((n, s, P3, R, S, N), (startID, 0, 0)),
          ((1, 3, if N = 0 then 0 else 1, bitsN, 0, 0), (0, 0, none), pow3VecStart 1 1 0)))
        (e := [])
        (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
        (hSz1 s P3 R S N startID 0 0 3 (if N = 0 then 0 else 1) bitsN hs_B hP3_B hR_B hS_B hN_B
          hStart_B (by omega) (by omega) (by omega) (by split_ifs <;> omega) hBN_B)
        (by
          have hnot1 : ¬ 1 < (if N = 0 then 0 else 1) := by split_ifs <;> omega
          simp [QM, sacRedQM_next, sacRedNext_eq, hnot1])
        (by simp [QM, sacRedQM_emit, sacRedEmit_eq])
    have hStep14 : QMTrace QM x encSacRedState Smax
        (((n, s, P3, R, S, N), (startID, bitsN, 0)),
          ((1, 4, if 2 * R + 4 = 0 then 0 else 1, bitsLay, 0, 0), (0, 0, none),
            pow3VecStart 1 1 0))
        (paramsF, ((2, 0, 0, 0, N, 0), (0, 0, none), pow3VecStart 1 1 0)) [] 1 :=
      (QMTrace.refl (hSzF 2 0 0 0 N 0 0 0 none _ (by omega) (by omega) (by omega) (by omega) hN_B
        (by omega) (by omega) (by omega) hP3Init_bd)).step
        (s₁ := (((n, s, P3, R, S, N), (startID, bitsN, 0)),
          ((1, 4, if 2 * R + 4 = 0 then 0 else 1, bitsLay, 0, 0), (0, 0, none),
            pow3VecStart 1 1 0))) (e := [])
        (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
        (hSz1 s P3 R S N startID bitsN 0 4 (if 2 * R + 4 = 0 then 0 else 1) bitsLay hs_B hP3_B
          hR_B hS_B hN_B hStart_B hBN_B (by omega) (by omega) (by split_ifs <;> omega) hBL_B)
        (by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, startID, q0, bitsN, bitsLay])
        (by simp [QM, sacRedQM_emit, sacRedEmit_eq])
    exact ⟨_, by
      simpa only [List.nil_append] using
        (((((h10.trans hStep10).trans h11).trans h12).trans hStep12).trans h13).trans
          ((hStep13.trans h14).trans hStep14)⟩
  -- Stage 2: emit `I.headerBits`.
  have hStg2 : ∃ t2, QMTrace QM x encSacRedState Smax
      (paramsF, ((2, 0, 0, 0, N, 0), (0, 0, none), pow3VecStart 1 1 0))
      (paramsF, ((3, 0, 0, 0, (balancedGateInfo S R startID 0).1, bitsLay),
        (0, 0, none), pow3VecStart 1 1 0))
      I.headerBits t2 := by
    have hFrame : ∀ (idx cur : ℕ), idx ≤ 9 → cur ≤ B →
        ∃ t, QMTrace QM x encSacRedState Smax
          (paramsF, ((2, 0, idx, 0, cur, 0), (0, 0, none), pow3VecStart 1 1 0))
          (if idx < 9 then
            (paramsF, ((2, 0, idx + 1, 0, sacHdrVal N bitsN R bitsLay (idx + 1), 0),
              (0, 0, none), pow3VecStart 1 1 0))
          else
            (paramsF, ((3, 0, 0, 0, (balancedGateInfo S R startID 0).1, bitsLay),
              (0, 0, none), pow3VecStart 1 1 0)))
          (frame (encNat cur)) t := by
      intro idx cur hidx
      induction cur using Nat.strong_induction_on with
      | ind cur ih =>
        intro hcurB
        by_cases h0 : cur = 0
        · subst h0
          have hbg0 : (balancedGateInfo S R startID 0).1 = 0 := by
            rw [balancedGateInfo_zero]
          have hExitSz : (encSacRedState (if idx < 9 then
              (paramsF, ((2, 0, idx + 1, 0, sacHdrVal N bitsN R bitsLay (idx + 1), 0),
                (0, 0, none), pow3VecStart 1 1 0))
            else
              (paramsF, ((3, 0, 0, 0, (balancedGateInfo S R startID 0).1, bitsLay),
                (0, 0, none), pow3VecStart 1 1 0)))).length ≤ Smax := by
            have h20_B : 20 ≤ B := by dsimp only [B]; omega
            split_ifs with hlt
            · have hHdrB : sacHdrVal N bitsN R bitsLay (idx + 1) ≤ B :=
                sacHdrVal_le hN_B hBN_B h2R4_B hBL_B (by omega)
              exact hSzF 2 0 (idx + 1) 0 (sacHdrVal N bitsN R bitsLay (idx + 1)) 0 0 0 none _
                (by omega) (by omega) (by omega) (by omega) hHdrB (by omega) (by omega) (by omega)
                hP3Init_bd
            · exact hSzF 3 0 0 0 (balancedGateInfo S R startID 0).1 bitsLay 0 0 none _
                (by omega) (by omega) (by omega) (by omega) (by rw [hbg0]; exact Nat.zero_le B)
                hBL_B (by omega) (by omega) hP3Init_bd
          refine ⟨1, ?_⟩
          have hNext0 : QM.next ((paramsF, ((2, 0, idx, 0, 0, 0), (0, 0, none),
              pow3VecStart 1 1 0)), QM.read x (paramsF, ((2, 0, idx, 0, 0, 0), (0, 0, none),
              pow3VecStart 1 1 0))) =
              if idx < 9 then
                (paramsF, ((2, 0, idx + 1, 0, sacHdrVal N bitsN R bitsLay (idx + 1), 0),
                  (0, 0, none), pow3VecStart 1 1 0))
              else
                (paramsF, ((3, 0, 0, 0, (balancedGateInfo S R startID 0).1, bitsLay),
                  (0, 0, none), pow3VecStart 1 1 0)) := by
            by_cases hlt : idx < 9 <;>
              simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, hlt, startID, q0, bitsN, bitsLay]
          have htr := (QMTrace.refl hExitSz).step
            (s₁ := (paramsF, ((2, 0, idx, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0)))
            (e := [false])
            (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
            (hSzF 2 0 idx 0 0 0 0 0 none _ (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) hP3Init_bd)
            hNext0
            (by simp [QM, sacRedQM_emit, sacRedEmit_eq, paramsF])
          simpa [frame, encNat_apply] using htr
        · have hpos : 0 < cur := Nat.pos_of_ne_zero h0
          have hlt : cur / 2 < cur := Nat.div_lt_self hpos (by decide)
          obtain ⟨t, ht⟩ := ih (cur / 2) hlt (hlt.le.trans hcurB)
          have htr := ht.step
            (s₁ := (paramsF, ((2, 0, idx, 0, cur, 0), (0, 0, none), pow3VecStart 1 1 0)))
            (e := [true, decide (cur % 2 = 1)])
            (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
            (hSzF 2 0 idx 0 cur 0 0 0 none _ (by omega) (by omega) (by omega) (by omega) hcurB
              (by omega) (by omega) (by omega) hP3Init_bd)
            (by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, hpos])
            (by simp [QM, sacRedQM_emit, sacRedEmit_eq, paramsF, hpos])
          rw [frame_encNat_bits cur]; simp only [hpos, ↓reduceIte]
          exact ⟨t + 1, htr⟩
    obtain ⟨t0, h0⟩ := hFrame 0 N (by omega) hN_B
    obtain ⟨t1, h1⟩ := hFrame 1 bitsN (by omega) hBN_B
    obtain ⟨t2, h2⟩ := hFrame 2 (2 * R + 4) (by omega) h2R4_B
    obtain ⟨t3, h3⟩ := hFrame 3 bitsLay (by omega) hBL_B
    obtain ⟨t4, h4⟩ := hFrame 4 (2 * R + 4) (by omega) h2R4_B
    obtain ⟨t5, h5⟩ := hFrame 5 2 (by omega) (by omega)
    obtain ⟨t6, h6⟩ := hFrame 6 (N - 1) (by omega) (by omega)
    obtain ⟨t7, h7⟩ := hFrame 7 0 (by omega) (by omega)
    obtain ⟨t8, h8⟩ := hFrame 8 1 (by omega) (by omega)
    obtain ⟨t9, h9⟩ := hFrame 9 0 (by omega) (by omega)
    simp only [show (0 : ℕ) < 9 by decide, show (1 : ℕ) < 9 by decide, show (2 : ℕ) < 9 by decide,
      show (3 : ℕ) < 9 by decide, show (4 : ℕ) < 9 by decide, show (5 : ℕ) < 9 by decide,
      show (6 : ℕ) < 9 by decide, show (7 : ℕ) < 9 by decide, show (8 : ℕ) < 9 by decide,
      Nat.lt_irrefl, ↓reduceIte, sacHdrVal_eq] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hcomb := ((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans
      h7).trans h8).trans h9
    have hHdrEq : frame (encNat N) ++ frame (encNat bitsN) ++ frame (encNat (2 * R + 4)) ++
        frame (encNat bitsLay) ++ frame (encNat (2 * R + 4)) ++ frame (encNat 2) ++
        frame (encNat (N - 1)) ++ frame (encNat 0) ++ frame (encNat 1) ++ frame (encNat 0) =
        I.headerBits := by
      rw [WeightedCircuitInst.headerBits_eq]
      have h1' : I.numGates = N := rfl
      have h2' : I.bitsN = bitsN := rfl
      have h3' : I.maxLayer = 2 * R + 4 := rfl
      have h4' : I.bitsLay = bitsLay := rfl
      have h5' : I.targetLayer = 2 * R + 4 := rfl
      have h6' : I.evalMode = 2 := rfl
      have h7' : I.targetGate = N - 1 := by
        change (auxPDAOutputGate mStack mState k x.length s tVal).val = N - 1
        exact balancedOutputGate_val_eq_pred S R
      have h8' : I.targetW = 0 := rfl
      have h9' : I.wBits = 1 := rfl
      rw [h1', h2', h3', h4', h5', h6', h7', h8', h9']
    rw [hHdrEq] at hcomb
    exact ⟨_, hcomb⟩
  -- Stage 3: emit `I.gateBits`.
  have hGateInfoEq : ∀ g : Fin N,
      balancedGateInfo S R startID g.val = gateKindTuple I.toCircuit g := fun g => by
    have hCeq : I.toCircuit = C :=
      WeightedCircuitInst.ofCircuit_toCircuit C
        (auxPDACircuit_inNormalForm M eStack eState x s tVal) _ _ _ _ _ _ _ _ _ _
    rw [hCeq]
    have hStartEq : startID = (surfaceEquivFin eStack eState x s
        (initBoundedSurface M.withEmptyStackHalt x s)).val :=
      (surfaceEquivFin_init M eStack eState x s).symm
    rw [hStartEq]
    exact balancedGateInfo_eq_gateKindTuple _ _ _ _ g
  have hStg3 : ∃ t3, QMTrace QM x encSacRedState Smax
      (paramsF, ((3, 0, 0, 0, (balancedGateInfo S R startID 0).1, bitsLay),
        (0, 0, none), pow3VecStart 1 1 0))
      (paramsF, ((4, 0, 0, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0))
      I.gateBits t3 := by
    have hWord : ∀ (sub g w cur : ℕ) (sNext : SacRedState),
        sub ≤ 3 → g < N → 1 ≤ w → w ≤ B → cur ≤ B → (encSacRedState sNext).length ≤ Smax →
        QM.next ((paramsF, ((3, sub, g, 0, cur / 2 ^ (w - 1), 1), (0, 0, none),
          pow3VecStart 1 1 0)), QM.read x (paramsF, ((3, sub, g, 0, cur / 2 ^ (w - 1), 1),
          (0, 0, none), pow3VecStart 1 1 0))) = sNext →
        ∃ t, QMTrace QM x encSacRedState Smax
          (paramsF, ((3, sub, g, 0, cur, w), (0, 0, none), pow3VecStart 1 1 0))
          sNext (encodeHashWord w cur) t := by
      intro sub g w
      induction w with
      | zero => intro _ _ _ _ h1; omega
      | succ w ih =>
        intro cur sNext hsub hg _ hwB hcurB hszN hnx
        cases w with
        | zero =>
          simp only [Nat.sub_self, pow_zero, Nat.div_one] at hnx
          refine ⟨1, ?_⟩
          have htr := (QMTrace.refl hszN).step
            (s₁ := (paramsF, ((3, sub, g, 0, cur, 1), (0, 0, none), pow3VecStart 1 1 0)))
            (e := [decide (cur % 2 = 1)])
            (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
            (hSzF 3 sub g 0 cur 1 0 0 none _ (by omega) (by omega) (hg.le.trans hN_B) (by omega)
              hcurB hwB (by omega) (by omega) hP3Init_bd)
            hnx (by simp [QM, sacRedQM_emit, sacRedEmit_eq, paramsF])
          simpa [encodeHashWord_eq, encodeHashWord_succ] using htr
        | succ w =>
          have hdiv : cur / 2 / 2 ^ w = cur / 2 ^ (w + 1) := by
            rw [Nat.div_div_eq_div_mul, pow_succ']
          obtain ⟨t, ht⟩ := ih (cur / 2) sNext hsub hg (by omega) (by omega)
            ((Nat.div_le_self cur 2).trans hcurB) hszN (by
              simpa only [Nat.add_sub_cancel, hdiv] using hnx)
          have htr := ht.step
            (s₁ := (paramsF, ((3, sub, g, 0, cur, w + 2), (0, 0, none), pow3VecStart 1 1 0)))
            (e := [decide (cur % 2 = 1)])
            (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
            (hSzF 3 sub g 0 cur (w + 2) 0 0 none _ (by omega) (by omega) (hg.le.trans hN_B)
              (by omega) hcurB hwB (by omega) (by omega) hP3Init_bd)
            (by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF])
            (by simp [QM, sacRedQM_emit, sacRedEmit_eq, paramsF])
          rw [encodeHashWord_succ]
          exact ⟨t + 1, htr⟩
    have hOneGate : ∀ (g : ℕ) (hg : g < N),
        ∃ t, QMTrace QM x encSacRedState Smax
          (paramsF, ((3, 0, g, 0, (balancedGateInfo S R startID g).1, bitsLay),
            (0, 0, none), pow3VecStart 1 1 0))
          (if g + 1 < N then
            (paramsF, ((3, 0, g + 1, 0, (balancedGateInfo S R startID (g + 1)).1, bitsLay),
              (0, 0, none), pow3VecStart 1 1 0))
          else
            (paramsF, ((4, 0, 0, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0)))
          (I.gateRecordBits g) t := by
      intro g hg
      set gf : Fin N := ⟨g, hg⟩
      have hInfo := hGateInfoEq gf
      rcases hgi : balancedGateInfo S R startID g with ⟨gl, gt, gc1, gc2⟩
      have hgtEq : gateKindTuple I.toCircuit gf = (gl, gt, gc1, gc2) := hInfo.symm.trans hgi
      obtain ⟨hgl, hgtB, hgc1B, hgc2B⟩ := gateKindTuple_bounds I.toCircuit gf hgtEq
      have hgl_B : gl ≤ B := by
        rw [hgl]; exact (I.hlayer gf).trans h2R4_B
      have hgt_B : gt ≤ B := by omega
      have hgc1_B : gc1 ≤ B := hgc1B.le.trans hN_B
      have hgc2_B : gc2 ≤ B := hgc2B.le.trans hN_B
      have hExitSz : (encSacRedState (if g + 1 < N then
          (paramsF, ((3, 0, g + 1, 0, (balancedGateInfo S R startID (g + 1)).1, bitsLay),
            (0, 0, none), pow3VecStart 1 1 0))
        else (paramsF, ((4, 0, 0, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0)))).length ≤ Smax := by
        split_ifs with hlt
        · have hInfo' := hGateInfoEq ⟨g + 1, hlt⟩
          rcases hgi' : balancedGateInfo S R startID (g + 1) with ⟨gl', gt', gc1', gc2'⟩
          obtain ⟨hgl', _, _, _⟩ := gateKindTuple_bounds I.toCircuit ⟨g + 1, hlt⟩
            (hInfo'.symm.trans hgi')
          exact hSzF 3 0 (g + 1) 0 gl' bitsLay 0 0 none _ (by omega) (by omega)
            (hlt.le.trans hN_B) (by omega) (by rw [hgl']; exact (I.hlayer _).trans h2R4_B)
            hBL_B (by omega) (by omega) hP3Init_bd
        · exact hSzF 4 0 0 0 0 0 0 0 none _ (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) hP3Init_bd
      obtain ⟨t0, h0⟩ := hWord 0 g bitsLay gl
        (paramsF, ((3, 1, g, 0, gt, 3), (0, 0, none), pow3VecStart 1 1 0))
        (by omega) hg (Nat.succ_pos _) hBL_B hgl_B
        (hSzF 3 1 g 0 gt 3 0 0 none _ (by omega) (by omega) (hg.le.trans hN_B) (by omega) hgt_B
          (by omega) (by omega) (by omega) hP3Init_bd)
        (by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, startID, q0, hgi])
      obtain ⟨t1, h1⟩ := hWord 1 g 3 gt
        (paramsF, ((3, 2, g, 0, gc1, bitsN), (0, 0, none), pow3VecStart 1 1 0))
        (by omega) hg (by decide) (by omega) hgt_B
        (hSzF 3 2 g 0 gc1 bitsN 0 0 none _ (by omega) (by omega) (hg.le.trans hN_B) (by omega)
          hgc1_B hBN_B (by omega) (by omega) hP3Init_bd)
        (by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, startID, q0, bitsN, hgi])
      obtain ⟨t2, h2⟩ := hWord 2 g bitsN gc1
        (paramsF, ((3, 3, g, 0, gc2, bitsN), (0, 0, none), pow3VecStart 1 1 0))
        (by omega) hg (Nat.succ_pos _) hBN_B hgc1_B
        (hSzF 3 3 g 0 gc2 bitsN 0 0 none _ (by omega) (by omega) (hg.le.trans hN_B) (by omega)
          hgc2_B hBN_B (by omega) (by omega) hP3Init_bd)
        (by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, startID, q0, bitsN, hgi])
      obtain ⟨t3, h3⟩ := hWord 3 g bitsN gc2 _ (by omega) hg (Nat.succ_pos _) hBN_B hgc2_B hExitSz
        (by
          simp only [QM, sacRedQM_next, sacRedNext_eq, paramsF, startID, q0, bitsLay, Nat.lt_irrefl,
            ↓reduceIte, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide])
      have hRec : encodeHashWord bitsLay gl ++ encodeHashWord 3 gt ++
          encodeHashWord bitsN gc1 ++ encodeHashWord bitsN gc2 = I.gateRecordBits g := by
        rw [WeightedCircuitInst.gateRecordBits_eq]
        have hg' : g < I.numGates := hg
        simp only [hg', ↓reduceDIte]
        have heq : gateKindTuple I.toCircuit ⟨g, hg'⟩ = (gl, gt, gc1, gc2) := hgtEq
        rw [heq]; rfl
      refine ⟨t0 + t1 + t2 + t3, ?_⟩
      rw [← hRec]
      exact ((h0.trans h1).trans h2).trans h3
    have hLoopG : ∀ (rem g : ℕ), g + rem = N → 1 ≤ rem →
        ∃ t, QMTrace QM x encSacRedState Smax
          (paramsF, ((3, 0, g, 0, (balancedGateInfo S R startID g).1, bitsLay),
            (0, 0, none), pow3VecStart 1 1 0))
          (paramsF, ((4, 0, 0, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0))
          (((List.range rem).map (fun d => g + d)).flatMap I.gateRecordBits) t := by
      intro rem
      induction rem with
      | zero => intro _ _ h1; omega
      | succ r ih =>
        intro g hg _
        obtain ⟨t1, h1⟩ := hOneGate g (by omega)
        cases r with
        | zero =>
          have hnot : ¬ g + 1 < N := by omega
          simp only [hnot, ↓reduceIte] at h1
          exact ⟨t1, by simpa using h1⟩
        | succ r =>
          have hlt : g + 1 < N := by omega
          simp only [hlt, ↓reduceIte] at h1
          obtain ⟨t2, h2⟩ := ih (g + 1) (by omega) (by omega)
          have hEq : ((List.range (r + 1 + 1)).map (fun d => g + d)).flatMap I.gateRecordBits =
              I.gateRecordBits g ++
                ((List.range (r + 1)).map (fun d => g + 1 + d)).flatMap I.gateRecordBits := by
            rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons, add_zero, List.map_map]
            congr 2; apply List.map_congr_left; intro d _; simp; omega
          rw [hEq]
          exact ⟨t1 + t2, h1.trans h2⟩
    obtain ⟨t, ht⟩ := hLoopG N 0 (by omega) hNpos
    have hGbEq : ((List.range N).map (fun d => 0 + d)).flatMap I.gateRecordBits = I.gateBits := by
      rw [WeightedCircuitInst.gateBits_eq]
      have hEqN : I.numGates = N := rfl
      rw [hEqN]; simp
    rw [hGbEq] at ht
    exact ⟨t, ht⟩
  obtain ⟨t0, h0⟩ := hStg0
  obtain ⟨t1, h1⟩ := hStg1
  obtain ⟨t2, h2⟩ := hStg2
  obtain ⟨t3, h3⟩ := hStg3
  exact ⟨_, by simpa only [List.nil_append] using ((h0.trans h1).trans h2).trans h3⟩

/-- Stages 4–5 of `sacRedQM`: OR-adjacency emission, zero-weight emission, and halting. -/
private theorem sacRedQM_stage45 {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (cSpace At Dt : ℕ) (x : List Bool) :
    let n := x.length
    let s := cSpace * (Nat.log2 n + 1)
    let P3 := 3 ^ (2 * s + 1)
    let R := compiledRounds (At * (n + 1) ^ Dt)
    let S := surfCard mStack mState k n s
    let N := balancedGateCount S R
    let QM := sacRedQM M eStack eState cSpace At Dt
    let I := sacCircuitInst M eStack eState cSpace At Dt x
    let paramsF : SacRedParams :=
      ((n, s, P3, R, S, N), (initSurfaceCode mStack mState k n s (eState M.q₀).val,
        Nat.log2 N + 1, Nat.log2 (2 * R + 4) + 1))
    ∃ t auxEnd pStEnd, QMTrace QM x encSacRedState (sacRedSmax k mStack mState cSpace At Dt n)
      (paramsF, ((4, 0, 0, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0))
      (paramsF, ((6, 0, 0, 0, 0, 0), auxEnd, pStEnd))
      (I.orBits ++ I.weightBits) t := by
  intro n s P3 R S N QM I paramsF
  let tVal := At * (n + 1) ^ Dt
  let B := N + P3 ^ k + P3 + 4 * tVal + k + 20
  let Smax := sacRedSmax k mStack mState cSpace At Dt n
  set C := auxPDACircuit M eStack eState x s tVal
  have hNpos : 0 < N := by dsimp only [N]; unfold balancedGateCount; omega
  have hWpos : 0 < 2 * s + 1 := Nat.succ_pos _
  have hP3pos : 0 < P3 := Nat.pow_pos (by decide)
  have h20_B : 20 ≤ B := by dsimp only [B]; omega
  have hB1 : 1 ≤ B := by omega
  have hN_B : N ≤ B := by omega
  have hP3_B : P3 ≤ B := by omega
  have hP3k_B : P3 ^ k ≤ B := by omega
  have hk_B : k ≤ B := by omega
  have hW_P3 : 2 * s + 1 ≤ P3 :=
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by decide) _)
  have hW_B : 2 * s + 1 ≤ B := hW_P3.trans hP3_B
  have hP3Init_bd : Pow3Bound B (pow3VecStart 1 1 0) := by
    rw [Pow3Bound_iff, pow3VecStart_eq]; simp; omega
  have hSzF : ∀ (stg sub i j cur bR pU pY : ℕ) (iU : Option Bool) (pSt : Pow3VecState),
      stg ≤ B → sub ≤ B → i ≤ B → j ≤ B → cur ≤ B → bR ≤ B → pU ≤ B → pY ≤ B →
      Pow3Bound B pSt →
      (encSacRedState (paramsF, ((stg, sub, i, j, cur, bR), (pU, pY, iU), pSt))).length ≤ Smax :=
    sacRed_hSzF M eStack eState cSpace At Dt x
  let orBit (g c : ℕ) : Bool :=
    if hg : g < I.numGates then if hc : c < I.numGates then I.orChild ⟨g, hg⟩ ⟨c, hc⟩ else false
    else false
  -- Stage 4: emit `I.orBits`.
  have hStg4 : ∃ t4 auxEnd pStEnd,
      QMTrace QM x encSacRedState Smax
        (paramsF, ((4, 0, 0, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0))
        (paramsF, ((5, 0, 0, 0, 0, 0), auxEnd, pStEnd)) I.orBits t4 ∧
      auxEnd.1 ≤ B ∧ auxEnd.2.1 ≤ B ∧ Pow3Bound B pStEnd := by
    have hCell : ∀ (g c : ℕ) (hg : g < N) (hc : c < N) (pU pY : ℕ) (iU : Option Bool)
        (pSt : Pow3VecState), pU ≤ B → pY ≤ B → Pow3Bound B pSt →
        ∃ t pU' pY' iU' pSt',
          QMTrace QM x encSacRedState Smax
            (paramsF, ((4, 0, g, c, 0, 0), (pU, pY, iU), pSt))
            (paramsF, (((sacAdvOr N g c).1, (sacAdvOr N g c).2.1, (sacAdvOr N g c).2.2.1,
              (sacAdvOr N g c).2.2.2, 0, 0), (pU', pY', iU'), pSt'))
            [orBit g c] t ∧
          pU' ≤ B ∧ pY' ≤ B ∧ Pow3Bound B pSt' := by
      intro g c hg hc pU pY iU pSt hpU hpY hpSt
      set stA := (sacAdvOr N g c).1; set subA := (sacAdvOr N g c).2.1
      set iA := (sacAdvOr N g c).2.2.1; set jA := (sacAdvOr N g c).2.2.2
      have hAdvB : stA ≤ B ∧ subA ≤ B ∧ iA ≤ B ∧ jA ≤ B := by
        dsimp only [stA, subA, iA, jA]; rw [sacAdvOr_eq]
        split_ifs <;> dsimp only <;> refine ⟨by omega, by omega, by omega, by omega⟩
      have hCeq : I.toCircuit = C :=
        WeightedCircuitInst.ofCircuit_toCircuit C
          (auxPDACircuit_inNormalForm M eStack eState x s tVal) _ _ _ _ _ _ _ _ _ _
      have horIff : orBit g c = true ↔ C.orChild ⟨g, hg⟩ ⟨c, hc⟩ := by
        have hgI : g < I.numGates := hg
        have hcI : c < I.numGates := hc
        simp only [orBit, hgI, hcI, ↓reduceDIte]
        rw [← hCeq]; rfl
      set cl := balancedOrClassify S R g c
      let e := surfaceEquivFin (k := k) eStack eState x s
      have hSpec := balancedOrClassify_spec
        (e (initBoundedSurface M.withEmptyStackHalt x s))
        (fun v => (e.symm v).IsAcceptingEmpty)
        (fun u v => M.withEmptyStackHalt.BoundedStayStep (e.symm u) (e.symm v))
        (fun u u' v' v => M.withEmptyStackHalt.BoundedPushPopStep
          (e.symm u) (e.symm u') (e.symm v') (e.symm v))
        ⟨g, hg⟩ ⟨c, hc⟩
      have hCOr : C.orChild ⟨g, hg⟩ ⟨c, hc⟩ ↔
          (balancedCircuitFin (e (initBoundedSurface M.withEmptyStackHalt x s))
            (fun v => (e.symm v).IsAcceptingEmpty)
            (fun u v => M.withEmptyStackHalt.BoundedStayStep (e.symm u) (e.symm v))
            (fun u u' v' v => M.withEmptyStackHalt.BoundedPushPopStep
              (e.symm u) (e.symm u') (e.symm v') (e.symm v)) R).orChild ⟨g, hg⟩ ⟨c, hc⟩ := Iff.rfl
      have hClRan : cl = 0 ∨ cl = 1 ∨ cl = 2 ∨ cl = 3 ∨ cl = 4 := by
        have := balancedOrClassify_le_four S R g c; omega
      rcases hClRan with h0 | h1 | h2 | h3 | h4
      · have hF : orBit g c = false :=
          Bool.eq_false_iff.mpr fun ht => hSpec.1 h0 (horIff.mp ht)
        refine ⟨1, pU, pY, iU, pSt, ?_, hpU, hpY, hpSt⟩
        rw [hF]
        exact (QMTrace.refl (M := QM) (w := x) (hSzF stA subA iA jA 0 0 pU pY iU pSt hAdvB.1
          hAdvB.2.1 hAdvB.2.2.1 hAdvB.2.2.2 (by omega) (by omega) hpU hpY hpSt)).step
          (s₁ := (paramsF, ((4, 0, g, c, 0, 0), (pU, pY, iU), pSt))) (e := [false])
          (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
          (hSzF 4 0 g c 0 0 pU pY iU pSt (by omega) (by omega) (hg.le.trans hN_B)
            (hc.le.trans hN_B) (by omega) (by omega) hpU hpY hpSt)
          (by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, show balancedOrClassify S R g c =
            0 from h0,
            stA, subA, iA, jA])
          (by simp [QM, sacRedQM_emit, sacRedEmit_eq, paramsF, show balancedOrClassify S R g c =
            0 from h0])
      · have hT : orBit g c = true := horIff.mpr (hSpec.2.1 h1)
        refine ⟨1, pU, pY, iU, pSt, ?_, hpU, hpY, hpSt⟩
        rw [hT]
        exact (QMTrace.refl (M := QM) (w := x) (hSzF stA subA iA jA 0 0 pU pY iU pSt hAdvB.1
          hAdvB.2.1 hAdvB.2.2.1 hAdvB.2.2.2 (by omega) (by omega) hpU hpY hpSt)).step
          (s₁ := (paramsF, ((4, 0, g, c, 0, 0), (pU, pY, iU), pSt))) (e := [true])
          (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
          (hSzF 4 0 g c 0 0 pU pY iU pSt (by omega) (by omega) (hg.le.trans hN_B)
            (hc.le.trans hN_B) (by omega) (by omega) hpU hpY hpSt)
          (by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, show balancedOrClassify S R g c =
            1 from h1,
            stA, subA, iA, jA])
          (by simp [QM, sacRedQM_emit, sacRedEmit_eq, paramsF, show balancedOrClassify S R g c =
            1 from h1])
      · obtain ⟨hu, hv, hStayIff⟩ := hSpec.2.2.1 h2
        set u := (g - 2) / S; set v := (g - 2) % S
        set wpU := surfWp mStack mState k n s u
        have hwpU_B : wpU ≤ B := by
          have hlt : wpU < (2 * s + 1) ^ k := Nat.mod_lt _ (by positivity)
          have hle : (2 * s + 1) ^ k ≤ P3 ^ k := Nat.pow_le_pow_left hW_P3 k
          omega
        obtain ⟨tP, pEnd, hTrP, hDoneP, hAnsP, hBdP⟩ := pow3Vec_qmTrace
          (M := QM) (w := x) (encS := encSacRedState) (Smax := Smax)
          (k := k) (W := 2 * s + 1) (P3 := P3) (wpCode := wpU) (B := B)
          (fun ps => (paramsF, ((4, 1, g, c, 0, 0), (pU, pY, iU), ps)))
          hWpos rfl hB1 hW_B hP3_B hk_B hwpU_B hP3k_B
          (fun ps hps => hSzF 4 1 g c 0 0 pU pY iU ps (by omega) (by omega) (hg.le.trans hN_B)
            (hc.le.trans hN_B) (by omega) (by omega) hpU hpY hps)
          (fun ps hd => ⟨by simp [QM, sacRedQM_halted, sacRedHalted_eq],
            by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, hd],
            by simp [QM, sacRedQM_emit, sacRedEmit_eq, paramsF]⟩)
        have hpCU_B : pow3VecAns pEnd ≤ B := hBdP.2.2.2.2.2.2.2
        have hStep0 : QMTrace QM x encSacRedState Smax
            (paramsF, ((4, 0, g, c, 0, 0), (pU, pY, iU), pSt))
            (paramsF, ((4, 1, g, c, 0, 0), (pU, pY, iU), pow3VecStart (2 * s + 1) P3 wpU)) [] 1 :=
          (QMTrace.refl (M := QM) (w := x) (hTrP.2.2.1 0 (Nat.zero_le _))).step
            (s₁ := (paramsF, ((4, 0, g, c, 0, 0), (pU, pY, iU), pSt))) (e := [])
            (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
            (hSzF 4 0 g c 0 0 pU pY iU pSt (by omega) (by omega) (hg.le.trans hN_B)
              (hc.le.trans hN_B) (by omega) (by omega) hpU hpY hpSt)
            (by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF,
              show balancedOrClassify S R g c = 2 from h2, wpU, u])
            (by simp [QM, sacRedQM_emit, sacRedEmit_eq, paramsF,
              show balancedOrClassify S R g c = 2 from h2])
        have hStep1 : QMTrace QM x encSacRedState Smax
            (paramsF, ((4, 1, g, c, 0, 0), (pU, pY, iU), pEnd))
            (paramsF, ((4, 2, g, c, 0, 0), (pow3VecAns pEnd, pY, iU), pEnd)) [] 1 :=
          (QMTrace.refl (M := QM) (w := x) (hSzF 4 2 g c 0 0 (pow3VecAns pEnd) pY iU pEnd
            (by omega) (by omega) (hg.le.trans hN_B) (hc.le.trans hN_B) (by omega) (by omega)
            hpCU_B hpY hBdP)).step
            (s₁ := (paramsF, ((4, 1, g, c, 0, 0), (pU, pY, iU), pEnd))) (e := [])
            (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
            (hSzF 4 1 g c 0 0 pU pY iU pEnd (by omega) (by omega) (hg.le.trans hN_B)
              (hc.le.trans hN_B) (by omega) (by omega) hpU hpY hBdP)
            (by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, hDoneP])
            (by simp [QM, sacRedQM_emit, sacRedEmit_eq, paramsF])
        have hReadU : QM.read x (paramsF, ((4, 2, g, c, 0, 0), (pow3VecAns pEnd, pY, iU), pEnd)) =
            (e.symm ⟨u, hu⟩).inputSymbol := by
          simp only [QM, QueryMachine.read, sacRedQM_query, sacRedQuery_eq, paramsF, ↓reduceIte]
          exact surface_inputSymbol_eq_read eStack eState x s ⟨u, hu⟩
        have hStayVal : stayStepBool M eStack eState n s P3 u v (pow3VecAns pEnd)
            (QM.read x (paramsF, ((4, 2, g, c, 0, 0), (pow3VecAns pEnd, pY, iU), pEnd))) =
            orBit g c := by
          rw [hReadU, hAnsP]
          apply Bool.eq_iff_iff.mpr
          rw [horIff, hCOr, hStayIff]
          have hsIff := stayStepBool_iff M eStack eState x s ⟨u, hu⟩ ⟨v, hv⟩
          simpa only [Fin.ext_iff, n, P3, wpU, e] using hsIff
        have hStep2 : QMTrace QM x encSacRedState Smax
            (paramsF, ((4, 2, g, c, 0, 0), (pow3VecAns pEnd, pY, iU), pEnd))
            (paramsF, ((stA, subA, iA, jA, 0, 0), (pow3VecAns pEnd, pY, iU), pEnd))
            [orBit g c] 1 :=
          (QMTrace.refl (M := QM) (w := x) (hSzF stA subA iA jA 0 0 (pow3VecAns pEnd) pY iU pEnd
            hAdvB.1 hAdvB.2.1 hAdvB.2.2.1 hAdvB.2.2.2 (by omega) (by omega) hpCU_B hpY hBdP)).step
            (s₁ := (paramsF, ((4, 2, g, c, 0, 0), (pow3VecAns pEnd, pY, iU), pEnd)))
            (e := [orBit g c])
            (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
            (hSzF 4 2 g c 0 0 (pow3VecAns pEnd) pY iU pEnd (by omega) (by omega)
              (hg.le.trans hN_B) (hc.le.trans hN_B) (by omega) (by omega) hpCU_B hpY hBdP)
            (by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, stA, subA, iA, jA])
            (by simp only [QM, sacRedQM_emit, sacRedEmit_eq, paramsF, ↓reduceIte,
              show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
              show (2 : ℕ) ≠ 0 by decide]; exact congrArg (fun b => [b]) hStayVal)
        exact ⟨_, pow3VecAns pEnd, pY, iU, pEnd, by
          simpa only [List.nil_append] using ((hStep0.trans hTrP).trans hStep1).trans hStep2,
          hpCU_B, hpY, hBdP⟩
      · obtain ⟨hu, hv, hx, hy, hPPIff⟩ := hSpec.2.2.2.1 h3
        set d3 := g - (2 + (R + 1) * (S * S))
        set uv := d3 / (S * S); set xy := d3 % (S * S)
        set u := uv / S; set v := uv % S; set xG := xy / S; set y := xy % S
        set wpU := surfWp mStack mState k n s u
        set wpY := surfWp mStack mState k n s y
        have hwpU_B : wpU ≤ B := by
          have := Nat.mod_lt ((((u / 3) / (mStack + 1)) / (mState + 2)) / (n + 2))
            (by positivity : 0 < (2 * s + 1) ^ k)
          have hle : (2 * s + 1) ^ k ≤ P3 ^ k := Nat.pow_le_pow_left hW_P3 k
          dsimp only [wpU]; rw [surfWp_eq]; omega
        have hwpY_B : wpY ≤ B := by
          have := Nat.mod_lt ((((y / 3) / (mStack + 1)) / (mState + 2)) / (n + 2))
            (by positivity : 0 < (2 * s + 1) ^ k)
          have hle : (2 * s + 1) ^ k ≤ P3 ^ k := Nat.pow_le_pow_left hW_P3 k
          dsimp only [wpY]; rw [surfWp_eq]; omega
        obtain ⟨tPU, pEndU, hTrPU, hDonePU, hAnsPU, hBdPU⟩ := pow3Vec_qmTrace
          (M := QM) (w := x) (encS := encSacRedState) (Smax := Smax)
          (k := k) (W := 2 * s + 1) (P3 := P3) (wpCode := wpU) (B := B)
          (fun ps => (paramsF, ((4, 3, g, c, 0, 0), (pU, pY, iU), ps)))
          hWpos rfl hB1 hW_B hP3_B hk_B hwpU_B hP3k_B
          (fun ps hps => hSzF 4 3 g c 0 0 pU pY iU ps (by omega) (by omega) (hg.le.trans hN_B)
            (hc.le.trans hN_B) (by omega) (by omega) hpU hpY hps)
          (fun ps hd => ⟨by simp [QM, sacRedQM_halted, sacRedHalted_eq],
            by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, hd],
            by simp [QM, sacRedQM_emit, sacRedEmit_eq, paramsF]⟩)
        have hpCU_B : pow3VecAns pEndU ≤ B := hBdPU.2.2.2.2.2.2.2
        obtain ⟨tPY, pEndY, hTrPY, hDonePY, hAnsPY, hBdPY⟩ := pow3Vec_qmTrace
          (M := QM) (w := x) (encS := encSacRedState) (Smax := Smax)
          (k := k) (W := 2 * s + 1) (P3 := P3) (wpCode := wpY) (B := B)
          (fun ps => (paramsF, ((4, 4, g, c, 0, 0), (pow3VecAns pEndU, pY, iU), ps)))
          hWpos rfl hB1 hW_B hP3_B hk_B hwpY_B hP3k_B
          (fun ps hps => hSzF 4 4 g c 0 0 (pow3VecAns pEndU) pY iU ps (by omega) (by omega)
            (hg.le.trans hN_B) (hc.le.trans hN_B) (by omega) (by omega) hpCU_B hpY hps)
          (fun ps hd => ⟨by simp [QM, sacRedQM_halted, sacRedHalted_eq],
            by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, hd],
            by simp [QM, sacRedQM_emit, sacRedEmit_eq, paramsF]⟩)
        have hpCY_B : pow3VecAns pEndY ≤ B := hBdPY.2.2.2.2.2.2.2
        have hStep0 : QMTrace QM x encSacRedState Smax
            (paramsF, ((4, 0, g, c, 0, 0), (pU, pY, iU), pSt))
            (paramsF, ((4, 3, g, c, 0, 0), (pU, pY, iU), pow3VecStart (2 * s + 1) P3 wpU)) [] 1 :=
          (QMTrace.refl (M := QM) (w := x) (hTrPU.2.2.1 0 (Nat.zero_le _))).step
            (s₁ := (paramsF, ((4, 0, g, c, 0, 0), (pU, pY, iU), pSt))) (e := [])
            (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
            (hSzF 4 0 g c 0 0 pU pY iU pSt (by omega) (by omega) (hg.le.trans hN_B)
              (hc.le.trans hN_B) (by omega) (by omega) hpU hpY hpSt)
            (by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF,
              show balancedOrClassify S R g c = 3 from h3, wpU, u, uv, d3])
            (by simp [QM, sacRedQM_emit, sacRedEmit_eq, paramsF,
              show balancedOrClassify S R g c = 3 from h3])
        have hStep1 : QMTrace QM x encSacRedState Smax
            (paramsF, ((4, 3, g, c, 0, 0), (pU, pY, iU), pEndU))
            (paramsF, ((4, 4, g, c, 0, 0), (pow3VecAns pEndU, pY, iU),
              pow3VecStart (2 * s + 1) P3 wpY)) [] 1 :=
          (QMTrace.refl (M := QM) (w := x) (hTrPY.2.2.1 0 (Nat.zero_le _))).step
            (s₁ := (paramsF, ((4, 3, g, c, 0, 0), (pU, pY, iU), pEndU))) (e := [])
            (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
            (hSzF 4 3 g c 0 0 pU pY iU pEndU (by omega) (by omega) (hg.le.trans hN_B)
              (hc.le.trans hN_B) (by omega) (by omega) hpU hpY hBdPU)
            (by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, hDonePU, wpY, y, xy, d3])
            (by simp [QM, sacRedQM_emit, sacRedEmit_eq, paramsF])
        have hStep2 : QMTrace QM x encSacRedState Smax
            (paramsF, ((4, 4, g, c, 0, 0), (pow3VecAns pEndU, pY, iU), pEndY))
            (paramsF, ((4, 5, g, c, 0, 0), (pow3VecAns pEndU, pow3VecAns pEndY, iU), pEndY))
            [] 1 :=
          (QMTrace.refl (M := QM) (w := x) (hSzF 4 5 g c 0 0 (pow3VecAns pEndU)
            (pow3VecAns pEndY) iU pEndY (by omega) (by omega) (hg.le.trans hN_B)
            (hc.le.trans hN_B) (by omega) (by omega) hpCU_B hpCY_B hBdPY)).step
            (s₁ := (paramsF, ((4, 4, g, c, 0, 0), (pow3VecAns pEndU, pY, iU), pEndY))) (e := [])
            (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
            (hSzF 4 4 g c 0 0 (pow3VecAns pEndU) pY iU pEndY (by omega) (by omega)
              (hg.le.trans hN_B) (hc.le.trans hN_B) (by omega) (by omega) hpCU_B hpY hBdPY)
            (by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, hDonePY])
            (by simp [QM, sacRedQM_emit, sacRedEmit_eq, paramsF])
        have hReadU : QM.read x (paramsF, ((4, 5, g, c, 0, 0),
            (pow3VecAns pEndU, pow3VecAns pEndY, iU), pEndY)) =
            (e.symm ⟨u, hu⟩).inputSymbol := by
          simp only [QM, QueryMachine.read, sacRedQM_query, sacRedQuery_eq, paramsF, ↓reduceIte,
            show (5 : ℕ) ≠ 2 by decide]
          exact surface_inputSymbol_eq_read eStack eState x s ⟨u, hu⟩
        set symU := (e.symm ⟨u, hu⟩).inputSymbol
        have hStep3 : QMTrace QM x encSacRedState Smax
            (paramsF, ((4, 5, g, c, 0, 0), (pow3VecAns pEndU, pow3VecAns pEndY, iU), pEndY))
            (paramsF, ((4, 6, g, c, 0, 0), (pow3VecAns pEndU, pow3VecAns pEndY, symU), pEndY))
            [] 1 :=
          (QMTrace.refl (M := QM) (w := x) (hSzF 4 6 g c 0 0 (pow3VecAns pEndU)
            (pow3VecAns pEndY) symU pEndY (by omega) (by omega) (hg.le.trans hN_B)
            (hc.le.trans hN_B) (by omega) (by omega) hpCU_B hpCY_B hBdPY)).step
            (s₁ := (paramsF, ((4, 5, g, c, 0, 0), (pow3VecAns pEndU, pow3VecAns pEndY, iU), pEndY)))
            (e := [])
            (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
            (hSzF 4 5 g c 0 0 (pow3VecAns pEndU) (pow3VecAns pEndY) iU pEndY
              (by omega) (by omega) (hg.le.trans hN_B) (hc.le.trans hN_B) (by omega) (by omega)
              hpCU_B hpCY_B hBdPY)
            (by rw [hReadU]; simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, symU])
            (by simp [QM, sacRedQM_emit, sacRedEmit_eq, paramsF])
        have hReadY : QM.read x (paramsF, ((4, 6, g, c, 0, 0),
            (pow3VecAns pEndU, pow3VecAns pEndY, symU), pEndY)) =
            (e.symm ⟨y, hy⟩).inputSymbol := by
          simp only [QM, QueryMachine.read, sacRedQM_query, sacRedQuery_eq, paramsF, ↓reduceIte,
            show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 5 by decide]
          exact surface_inputSymbol_eq_read eStack eState x s ⟨y, hy⟩
        have hPPVal : pushPopStepBool M eStack eState n s P3 u v xG y
            (pow3VecAns pEndU) (pow3VecAns pEndY) symU
            (QM.read x (paramsF, ((4, 6, g, c, 0, 0),
              (pow3VecAns pEndU, pow3VecAns pEndY, symU), pEndY))) =
            orBit g c := by
          rw [hReadY, hAnsPU, hAnsPY]
          apply Bool.eq_iff_iff.mpr
          rw [horIff, hCOr, hPPIff]
          have hpIff := pushPopStepBool_iff M eStack eState x s ⟨u, hu⟩ ⟨v, hv⟩ ⟨xG, hx⟩ ⟨y, hy⟩
          simpa only [Fin.ext_iff, n, P3, wpU, wpY, symU, e] using hpIff
        have hStep4 : QMTrace QM x encSacRedState Smax
            (paramsF, ((4, 6, g, c, 0, 0), (pow3VecAns pEndU, pow3VecAns pEndY, symU), pEndY))
            (paramsF, ((stA, subA, iA, jA, 0, 0),
              (pow3VecAns pEndU, pow3VecAns pEndY, symU), pEndY))
            [orBit g c] 1 :=
          (QMTrace.refl (M := QM) (w := x) (hSzF stA subA iA jA 0 0 (pow3VecAns pEndU)
            (pow3VecAns pEndY) symU pEndY hAdvB.1 hAdvB.2.1 hAdvB.2.2.1 hAdvB.2.2.2 (by omega)
            (by omega) hpCU_B hpCY_B hBdPY)).step
            (s₁ := (paramsF, ((4, 6, g, c, 0, 0), (pow3VecAns pEndU, pow3VecAns pEndY, symU),
              pEndY))) (e := [orBit g c])
            (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
            (hSzF 4 6 g c 0 0 (pow3VecAns pEndU) (pow3VecAns pEndY) symU pEndY
              (by omega) (by omega) (hg.le.trans hN_B) (hc.le.trans hN_B) (by omega) (by omega)
              hpCU_B hpCY_B hBdPY)
            (by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, stA, subA, iA, jA])
            (by
              simp only [QM, sacRedQM_emit, sacRedEmit_eq, paramsF, ↓reduceIte,
                show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
                show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 2 by decide]
              exact congrArg (fun b => [b]) hPPVal)
        exact ⟨_, pow3VecAns pEndU, pow3VecAns pEndY, symU, pEndY, by
          simpa only [List.nil_append] using
            (((((hStep0.trans hTrPU).trans hStep1).trans hTrPY).trans hStep2).trans hStep3).trans
              hStep4,
          hpCU_B, hpCY_B, hBdPY⟩
      · obtain ⟨hv, hAccIff⟩ := hSpec.2.2.2.2 h4
        have ho8 : N - 1 - S =
            2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
              R * ((S * S) * (S * S)) + R * (((S * S) * (S * S)) * (S * S)) +
              R * (((S * S) * (S * S)) * S) + R * (((S * S) * (S * S)) * S) := by
          dsimp only [N]; unfold balancedGateCount; omega
        have hAccVal : acceptSurfaceBool mStack mState (c - (N - 1 - S)) = orBit g c := by
          rw [ho8]
          apply Bool.eq_iff_iff.mpr
          rw [horIff, hCOr, hAccIff]
          exact acceptSurfaceBool_iff eStack eState x s ⟨_, hv⟩
        refine ⟨1, pU, pY, iU, pSt, ?_, hpU, hpY, hpSt⟩
        exact (QMTrace.refl (M := QM) (w := x) (hSzF stA subA iA jA 0 0 pU pY iU pSt hAdvB.1
          hAdvB.2.1 hAdvB.2.2.1 hAdvB.2.2.2 (by omega) (by omega) hpU hpY hpSt)).step
          (s₁ := (paramsF, ((4, 0, g, c, 0, 0), (pU, pY, iU), pSt))) (e := [orBit g c])
          (by simp [QM, sacRedQM_halted, sacRedHalted_eq])
          (hSzF 4 0 g c 0 0 pU pY iU pSt (by omega) (by omega) (hg.le.trans hN_B)
            (hc.le.trans hN_B) (by omega) (by omega) hpU hpY hpSt)
          (by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, show balancedOrClassify S R g c =
            4 from h4,
            stA, subA, iA, jA])
          (by
            simp only [QM, sacRedQM_emit, sacRedEmit_eq, paramsF, ↓reduceIte,
              show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
              show balancedOrClassify S R g c = 4 from h4,
              show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide]
            exact congrArg (fun b => [b]) hAccVal)
    have hRow : ∀ (g : ℕ) (_hg : g < N) (remC c : ℕ), c + remC = N → 1 ≤ remC →
        ∀ (pU pY : ℕ) (iU : Option Bool) (pSt : Pow3VecState),
          pU ≤ B → pY ≤ B → Pow3Bound B pSt →
          ∃ t pU' pY' iU' pSt',
            QMTrace QM x encSacRedState Smax
              (paramsF, ((4, 0, g, c, 0, 0), (pU, pY, iU), pSt))
              (if g + 1 < N then
                (paramsF, ((4, 0, g + 1, 0, 0, 0), (pU', pY', iU'), pSt'))
              else
                (paramsF, ((5, 0, 0, 0, 0, 0), (pU', pY', iU'), pSt')))
              ((List.range remC).map fun d => orBit g (c + d)) t ∧
            pU' ≤ B ∧ pY' ≤ B ∧ Pow3Bound B pSt' := by
      intro g hg remC
      induction remC with
      | zero => intro _ _ h1; omega
      | succ r ih =>
        intro c hc _ pU pY iU pSt hpU hpY hpSt
        have hcLt : c < N := by omega
        obtain ⟨t1, pU1, pY1, iU1, pSt1, h1, hpU1, hpY1, hpSt1⟩ :=
          hCell g c hg hcLt pU pY iU pSt hpU hpY hpSt
        cases r with
        | zero =>
          have hnotC : ¬ c + 1 < N := by omega
          simp only [sacAdvOr_eq, hnotC, ↓reduceIte] at h1
          refine ⟨t1, pU1, pY1, iU1, pSt1, ?_, hpU1, hpY1, hpSt1⟩
          have hlist : ((List.range 1).map fun d => orBit g (c + d)) = [orBit g c] := by simp
          rw [hlist]
          split_ifs at h1 ⊢ <;> exact h1
        | succ r =>
          have hltC : c + 1 < N := by omega
          simp only [sacAdvOr_eq, hltC, ↓reduceIte] at h1
          obtain ⟨t2, pU2, pY2, iU2, pSt2, h2, hpU2, hpY2, hpSt2⟩ :=
            ih (c + 1) (by omega) (by omega) pU1 pY1 iU1 pSt1 hpU1 hpY1 hpSt1
          have hlist : ((List.range (r + 1 + 1)).map fun d => orBit g (c + d)) =
              [orBit g c] ++ ((List.range (r + 1)).map fun d => orBit g (c + 1 + d)) := by
            rw [List.range_succ_eq_map, List.map_cons, List.singleton_append, List.map_map]
            simp only [add_zero, List.cons.injEq, true_and]
            apply List.map_congr_left; intro d _
            simp only [Function.comp_apply, show c + (d + 1) = c + 1 + d by omega]
          rw [hlist]
          exact ⟨t1 + t2, pU2, pY2, iU2, pSt2, h1.trans h2, hpU2, hpY2, hpSt2⟩
    have hRows : ∀ (remG g : ℕ), g + remG = N → 1 ≤ remG →
        ∀ (pU pY : ℕ) (iU : Option Bool) (pSt : Pow3VecState),
          pU ≤ B → pY ≤ B → Pow3Bound B pSt →
          ∃ t pU' pY' iU' pSt',
            QMTrace QM x encSacRedState Smax
              (paramsF, ((4, 0, g, 0, 0, 0), (pU, pY, iU), pSt))
              (paramsF, ((5, 0, 0, 0, 0, 0), (pU', pY', iU'), pSt'))
              (((List.range remG).map (fun d => g + d)).flatMap fun g' =>
                (List.range N).map (orBit g')) t ∧
            pU' ≤ B ∧ pY' ≤ B ∧ Pow3Bound B pSt' := by
      intro remG
      induction remG with
      | zero => intro _ _ h1; omega
      | succ r ih =>
        intro g hg _ pU pY iU pSt hpU hpY hpSt
        have hgLt : g < N := by omega
        obtain ⟨t1, pU1, pY1, iU1, pSt1, h1, hpU1, hpY1, hpSt1⟩ :=
          hRow g hgLt N 0 (by omega) hNpos pU pY iU pSt hpU hpY hpSt
        have hRowOut : ((List.range N).map fun d => orBit g (0 + d)) =
            (List.range N).map (orBit g) := by
          apply List.map_congr_left; intro d _; simp
        rw [hRowOut] at h1
        cases r with
        | zero =>
          have hnotG : ¬ g + 1 < N := by omega
          simp only [hnotG, ↓reduceIte] at h1
          exact ⟨t1, pU1, pY1, iU1, pSt1, by simpa using h1, hpU1, hpY1, hpSt1⟩
        | succ r =>
          have hltG : g + 1 < N := by omega
          simp only [hltG, ↓reduceIte] at h1
          obtain ⟨t2, pU2, pY2, iU2, pSt2, h2, hpU2, hpY2, hpSt2⟩ :=
            ih (g + 1) (by omega) (by omega) pU1 pY1 iU1 pSt1 hpU1 hpY1 hpSt1
          have hEq : (((List.range (r + 1 + 1)).map (fun d => g + d)).flatMap fun g' =>
              (List.range N).map (orBit g')) =
              ((List.range N).map (orBit g)) ++
              (((List.range (r + 1)).map (fun d => g + 1 + d)).flatMap fun g' =>
                (List.range N).map (orBit g')) := by
            rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons, add_zero, List.map_map]
            congr 2; apply List.map_congr_left; intro d _; simp; omega
          rw [hEq]
          exact ⟨t1 + t2, pU2, pY2, iU2, pSt2, h1.trans h2, hpU2, hpY2, hpSt2⟩
    obtain ⟨t4, pU', pY', iU', pSt', h4, hpU', hpY', hpSt'⟩ :=
      hRows N 0 (by omega) hNpos 0 0 none _ (by omega) (by omega) hP3Init_bd
    have hOrEq : (((List.range N).map (fun d => 0 + d)).flatMap fun g' =>
        (List.range N).map (orBit g')) = I.orBits := by
      have h0 : (List.range N).map (fun d => 0 + d) = List.range N := by simp
      rw [h0]; rfl
    rw [hOrEq] at h4
    exact ⟨t4, (pU', pY', iU'), pSt', h4, hpU', hpY', hpSt'⟩
  -- Stage 5: emit `I.weightBits = List.replicate N false` and enter Stage 6 (halted).
  obtain ⟨t4, auxEnd, pStEnd, h4, hAE1, hAE2, hPSE⟩ := hStg4
  have hStg5 : ∃ t5, QMTrace QM x encSacRedState Smax
      (paramsF, ((5, 0, 0, 0, 0, 0), auxEnd, pStEnd))
      (paramsF, ((6, 0, 0, 0, 0, 0), auxEnd, pStEnd))
      I.weightBits t5 := by
    have hLoop5 : ∀ (rem g : ℕ), g + rem = N → 1 ≤ rem →
        ∃ t, QMTrace QM x encSacRedState Smax
          (paramsF, ((5, 0, g, 0, 0, 0), auxEnd, pStEnd))
          (paramsF, ((6, 0, 0, 0, 0, 0), auxEnd, pStEnd))
          (List.replicate rem false) t := by
      intro rem
      induction rem with
      | zero => intro _ _ h1; omega
      | succ r ih =>
        intro g hg _
        have hszG := hSzF 5 0 g 0 0 0 auxEnd.1 auxEnd.2.1 auxEnd.2.2 pStEnd
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hAE1 hAE2 hPSE
        cases r with
        | zero =>
          have hnot : ¬ g + 1 < N := by omega
          have hsz6 := hSzF 6 0 0 0 0 0 auxEnd.1 auxEnd.2.1 auxEnd.2.2 pStEnd
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hAE1 hAE2 hPSE
          exact ⟨1, (QMTrace.refl (M := QM) (w := x) hsz6).step
            (s₁ := (paramsF, ((5, 0, g, 0, 0, 0), auxEnd, pStEnd))) (e := [false])
            (by simp [QM, sacRedQM_halted, sacRedHalted_eq]) hszG
            (by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, hnot])
            (by simp [QM, sacRedQM_emit, sacRedEmit_eq, paramsF])⟩
        | succ r =>
          have hlt : g + 1 < N := by omega
          obtain ⟨t, ht⟩ := ih (g + 1) (by omega) (by omega)
          exact ⟨t + 1, ht.step
            (s₁ := (paramsF, ((5, 0, g, 0, 0, 0), auxEnd, pStEnd))) (e := [false])
            (by simp [QM, sacRedQM_halted, sacRedHalted_eq]) hszG
            (by simp [QM, sacRedQM_next, sacRedNext_eq, paramsF, hlt])
            (by simp [QM, sacRedQM_emit, sacRedEmit_eq, paramsF])⟩
    obtain ⟨t5, h5⟩ := hLoop5 N 0 (by omega) hNpos
    have hWtEq : List.replicate N false = I.weightBits := by
      rw [WeightedCircuitInst.weightBits_eq]
      have h1' : I.numGates = N := rfl
      have h2' : I.wBits = 1 := rfl
      have h3' : ∀ g : Fin I.numGates, I.weightFn g = 0 := fun _ => rfl
      rw [h2']
      have hmap : ∀ (L : List ℕ),
          L.flatMap (fun g => encodeHashWord 1
            (if h : g < I.numGates then I.weightFn ⟨g, h⟩ else 0)) =
          List.replicate L.length false := by
        intro L
        induction L with
        | nil => rfl
        | cons a as ih =>
          simp only [List.flatMap_cons, List.length_cons, List.replicate_succ, ih]
          split_ifs with h
          · rw [h3']; rfl
          · rfl
      rw [hmap, List.length_range, h1']
    rw [hWtEq] at h5
    exact ⟨t5, h5⟩
  obtain ⟨t5, h5⟩ := hStg5
  exact ⟨t4 + t5, auxEnd, pStEnd, h4.trans h5⟩

/-- Trace of the full `sacRedQM` run on any input word `x : List Bool`. -/
private theorem sacRedQM_trace {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) {cSpace At Dt : ℕ} (hcS : 1 ≤ cSpace) (hAt : 1 ≤ At)
    (x : List Bool) :
    let QM := sacRedQM M eStack eState cSpace At Dt
    ∃ t sEnd, QMTrace QM x encSacRedState (sacRedSmax k mStack mState cSpace At Dt x.length)
      QM.init sEnd (sacCircuitInst M eStack eState cSpace At Dt x).encodeBits t ∧
      QM.halted sEnd = true := by
  intro QM
  obtain ⟨t1, h1⟩ := sacRedQM_stage0123 M eStack eState hcS hAt x
  obtain ⟨t2, auxEnd, pStEnd, h2⟩ := sacRedQM_stage45 M eStack eState cSpace At Dt x
  have hAll := h1.trans h2
  have hEncEq :
      ((sacCircuitInst M eStack eState cSpace At Dt x).headerBits ++
        (sacCircuitInst M eStack eState cSpace At Dt x).gateBits) ++
      ((sacCircuitInst M eStack eState cSpace At Dt x).orBits ++
        (sacCircuitInst M eStack eState cSpace At Dt x).weightBits) =
      (sacCircuitInst M eStack eState cSpace At Dt x).encodeBits := by
    simp [WeightedCircuitInst.encodeBits_eq, List.append_assoc]
  rw [hEncEq] at hAll
  exact ⟨_, _, hAll, by simp [QM, sacRedQM_halted, sacRedHalted_eq]⟩

end SacHardTrace

/-! ### 4. Polynomial Size, Log-Depth, and `Proposition \ref{sachard}` (`prelims.tex:43-45`) -/

section SacHardMain

private theorem log2_le_of_mul_pow {B C D n : ℕ} (h : B ≤ C * (n + 1) ^ D) :
    Nat.log2 B + 1 ≤ (D + Nat.log2 C + 4) * (Nat.log2 n + 1) := by
  have hL0 : 1 ≤ Nat.log2 n + 1 := Nat.succ_pos _
  have hn1_lt : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hC_lt : C < 2 ^ (Nat.log2 C + 1) := Nat.lt_log2_self
  have hBlt : B < 2 ^ (Nat.log2 C + 1 + D * (Nat.log2 n + 1)) := by
    calc B ≤ C * (n + 1) ^ D := h
      _ ≤ C * (2 ^ (Nat.log2 n + 1)) ^ D :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left hn1_lt D)
      _ = C * 2 ^ (D * (Nat.log2 n + 1)) := by rw [← pow_mul, mul_comm (Nat.log2 n + 1) D]
      _ < 2 ^ (Nat.log2 C + 1) * 2 ^ (D * (Nat.log2 n + 1)) :=
          Nat.mul_lt_mul_of_pos_right hC_lt (by positivity)
      _ = 2 ^ (Nat.log2 C + 1 + D * (Nat.log2 n + 1)) := (pow_add ..).symm
  have hlgB : Nat.log2 B ≤ Nat.log2 C + D * (Nat.log2 n + 1) := by
    by_cases hB0 : B = 0
    · simp [hB0]
    · rw [Nat.log2_eq_log_two]
      exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hB0 (by
        have : Nat.log2 C + 1 + D * (Nat.log2 n + 1) =
            Nat.log2 C + D * (Nat.log2 n + 1) + 1 := by omega
        rwa [this] at hBlt))
  have hmul : (D + Nat.log2 C + 4) * (Nat.log2 n + 1) =
      D * (Nat.log2 n + 1) + (Nat.log2 C + 4) * (Nat.log2 n + 1) := by ring
  have h2 : Nat.log2 C + 1 ≤ (Nat.log2 C + 4) * (Nat.log2 n + 1) := by nlinarith
  omega

/-- Uniform polynomial upper bound on `B(n)` (and hence on `numGates`, `S`, `P3`, `tVal`)
for `sacCircuitInst`. -/
private theorem sacCircuit_poly_bounds (k mStack mState cSpace At Dt : ℕ) :
    ∃ (C_B D_B : ℕ), 1 ≤ C_B ∧
      ∀ n : ℕ,
        let B := sacRedBound k mStack mState cSpace At Dt n
        B ≤ C_B * (n + 1) ^ D_B ∧
        Nat.log2 B + 1 ≤ (D_B + Nat.log2 C_B + 4) * (Nat.log2 n + 1) := by
  have h3le4 : (3 : ℕ) ≤ 4 := by decide
  let eP3 := 4 * cSpace + 2
  have hP3_poly : ∀ n : ℕ, 3 ^ (2 * (cSpace * (Nat.log2 n + 1)) + 1) ≤ 3 * (2 * (n + 1)) ^ eP3 := by
    intro n
    have h2L : 2 ^ (Nat.log2 n + 1) ≤ 2 * (n + 1) := by
      rw [pow_succ']
      by_cases h0 : n = 0
      · simp [h0]
      · have := Nat.log2_self_le h0; omega
    calc 3 ^ (2 * (cSpace * (Nat.log2 n + 1)) + 1)
        = 3 * 3 ^ (2 * cSpace * (Nat.log2 n + 1)) := by
            rw [pow_succ', show 2 * (cSpace * (Nat.log2 n + 1)) =
              2 * cSpace * (Nat.log2 n + 1) by ring]
      _ ≤ 3 * 4 ^ (2 * cSpace * (Nat.log2 n + 1)) :=
            Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h3le4 _)
      _ = 3 * (2 ^ (Nat.log2 n + 1)) ^ (4 * cSpace) := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul]; congr 2; ring
      _ ≤ 3 * (2 * (n + 1)) ^ (4 * cSpace) :=
            Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h2L _)
      _ ≤ 3 * (2 * (n + 1)) ^ eP3 :=
            Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by omega) (by dsimp only [eP3]; omega))
  obtain ⟨cS, hcS_eq⟩ : ∃ x, x = 3 * (mStack + 1) * (mState + 2) * 2 * (3 * 2 ^ eP3) ^ (2 * k) :=
    ⟨_, rfl⟩
  obtain ⟨dS, hdS_eq⟩ : ∃ x, x = 1 + 2 * k * eP3 := ⟨_, rfl⟩
  have hS_poly : ∀ n : ℕ,
      surfCard mStack mState k n (cSpace * (Nat.log2 n + 1)) ≤ cS * (n + 1) ^ dS := by
    intro n
    set s := cSpace * (Nat.log2 n + 1)
    set P3 := 3 ^ (2 * s + 1)
    have hWle : 2 * s + 1 ≤ P3 := by
      dsimp only [P3]
      calc 2 * s + 1 ≤ 2 ^ (2 * s + 1) := Nat.lt_two_pow_self.le
        _ ≤ 3 ^ (2 * s + 1) := Nat.pow_le_pow_left (by decide) _
    have hP3' : P3 ≤ 3 * 2 ^ eP3 * (n + 1) ^ eP3 := by
      have h1 := hP3_poly n
      rw [mul_pow] at h1
      exact h1.trans_eq (mul_assoc 3 (2 ^ eP3) ((n + 1) ^ eP3)).symm
    have hWkPk : (2 * s + 1) ^ k * P3 ^ k ≤ (3 * 2 ^ eP3) ^ (2 * k) * (n + 1) ^ (2 * k * eP3) := by
      calc (2 * s + 1) ^ k * P3 ^ k ≤ P3 ^ k * P3 ^ k :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hWle k)
        _ = P3 ^ (2 * k) := by rw [two_mul, pow_add]
        _ ≤ (3 * 2 ^ eP3 * (n + 1) ^ eP3) ^ (2 * k) := Nat.pow_le_pow_left hP3' _
        _ = (3 * 2 ^ eP3) ^ (2 * k) * (n + 1) ^ (2 * k * eP3) := by
            rw [mul_pow, ← pow_mul, mul_comm eP3 (2 * k)]
    have hn2 : n + 2 ≤ 2 * (n + 1) := by omega
    rw [surfCard_eq]
    calc 3 * ((mStack + 1) * ((mState + 2) * ((n + 2) * ((2 * s + 1) ^ k * P3 ^ k))))
        ≤ 3 * ((mStack + 1) * ((mState + 2) * ((2 * (n + 1)) *
            ((3 * 2 ^ eP3) ^ (2 * k) * (n + 1) ^ (2 * k * eP3))))) := by
          gcongr
      _ = cS * (n + 1) ^ dS := by
          rw [hcS_eq, hdS_eq, pow_add (n + 1) 1 (2 * k * eP3), pow_one]; ring
  obtain ⟨D_B, hDB_eq⟩ : ∃ x, x = 6 * dS + Dt + 2 * k * eP3 + eP3 + 2 := ⟨_, rfl⟩
  obtain ⟨aN, haN_eq⟩ : ∃ x, x = 6 * (24 * At + 40) * (cS + 1) ^ 6 := ⟨_, rfl⟩
  obtain ⟨aP3k, haP3k_eq⟩ : ∃ x, x = (3 * 2 ^ eP3) ^ k := ⟨_, rfl⟩
  obtain ⟨aP3, haP3_eq⟩ : ∃ x, x = 3 * 2 ^ eP3 := ⟨_, rfl⟩
  obtain ⟨C_B, hCB_eq⟩ : ∃ x, x = aN + aP3k + aP3 + 4 * At + (k + 40) := ⟨_, rfl⟩
  have hCB1 : 1 ≤ C_B := by omega
  refine ⟨C_B, D_B, hCB1, fun n => ?_⟩
  set s := cSpace * (Nat.log2 n + 1)
  set P3 := 3 ^ (2 * s + 1)
  set tVal := At * (n + 1) ^ Dt
  set R := compiledRounds tVal
  set S := surfCard mStack mState k n s
  set N := balancedGateCount S R
  set B := N + P3 ^ k + P3 + 4 * tVal + k + 20
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hS1 : S + 1 ≤ (cS + 1) * (n + 1) ^ dS := by
    have h1 : S ≤ cS * (n + 1) ^ dS := hS_poly n
    have h2 : 1 ≤ (n + 1) ^ dS := Nat.one_le_pow _ _ hn1
    rw [Nat.add_mul, one_mul]; omega
  have hR1 : R + 1 ≤ (24 * At + 40) * (n + 1) ^ Dt := by
    dsimp only [R]; unfold compiledRounds roundsForSize
    have hlg : Nat.log2 (4 * tVal + 3) ≤ 4 * tVal + 3 := Nat.log2_le_self _
    have hpow : 1 ≤ (n + 1) ^ Dt := Nat.one_le_pow _ _ hn1
    have ht : 4 * tVal = 4 * At * (n + 1) ^ Dt := by dsimp only [tVal]; ring
    rw [Nat.add_mul]
    linarith only [hlg, hpow, ht]
  have hN_le : N ≤ aN * (n + 1) ^ (6 * dS + Dt) := by
    calc N ≤ 6 * (R + 1) * (S + 1) ^ 6 := balancedGateCount_le S R
      _ ≤ 6 * ((24 * At + 40) * (n + 1) ^ Dt) * ((cS + 1) * (n + 1) ^ dS) ^ 6 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 hR1) (Nat.pow_le_pow_left hS1 6)
      _ = aN * (n + 1) ^ (6 * dS + Dt) := by
          rw [mul_pow, ← pow_mul, pow_add, haN_eq]; ring
  have hP3' : P3 ≤ aP3 * (n + 1) ^ eP3 := by
    have h1 := hP3_poly n; rw [mul_pow] at h1; rw [haP3_eq]
    exact h1.trans_eq (mul_assoc 3 (2 ^ eP3) ((n + 1) ^ eP3)).symm
  have hP3k' : P3 ^ k ≤ aP3k * (n + 1) ^ (k * eP3) := by
    calc P3 ^ k ≤ (aP3 * (n + 1) ^ eP3) ^ k := Nat.pow_le_pow_left hP3' k
      _ = aP3k * (n + 1) ^ (k * eP3) := by
          rw [mul_pow, ← pow_mul, mul_comm eP3 k, haP3_eq, haP3k_eq]
  have hB_le : B ≤ C_B * (n + 1) ^ D_B := by
    have hpow : ∀ e ≤ D_B, (n + 1) ^ e ≤ (n + 1) ^ D_B := fun e he => Nat.pow_le_pow_right hn1 he
    have hke : k * eP3 ≤ 2 * k * eP3 := by nlinarith
    have h1 := hN_le.trans (Nat.mul_le_mul_left aN (hpow (6 * dS + Dt) (by omega)))
    have h2 := hP3k'.trans (Nat.mul_le_mul_left aP3k (hpow (k * eP3) (by omega)))
    have h3 := hP3'.trans (Nat.mul_le_mul_left aP3 (hpow eP3 (by omega)))
    have h4 : 4 * tVal ≤ 4 * At * (n + 1) ^ D_B := by
      have : 4 * tVal = 4 * At * (n + 1) ^ Dt := by dsimp only [tVal]; ring
      rw [this]; exact Nat.mul_le_mul_left _ (hpow Dt (by omega))
    have h5 : k + 20 ≤ (k + 40) * (n + 1) ^ D_B := by
      have h1p : 1 ≤ (n + 1) ^ D_B := Nat.one_le_pow _ _ hn1
      calc k + 20 ≤ k + 40 := by omega
        _ = (k + 40) * 1 := (mul_one _).symm
        _ ≤ (k + 40) * (n + 1) ^ D_B := Nat.mul_le_mul_left _ h1p
    set P := (n + 1) ^ D_B
    have hdist : C_B * P = aN * P + aP3k * P + aP3 * P + 4 * At * P + (k + 40) * P := by
      rw [hCB_eq]; simp only [Nat.add_mul]
    have hBdef : B = N + P3 ^ k + P3 + 4 * tVal + (k + 20) := by dsimp only [B]; omega
    linarith only [h1, h2, h3, h4, h5, hdist, hBdef]
  exact ⟨hB_le, log2_le_of_mul_pow hB_le⟩

/-- **Proposition `sachard` (`prelims.tex:43-45`)**:
Given a layered normal-form `SAC^1` circuit, checking for the existence of a proof tree
(`SAC1ProofTreeExist`) is `LogCFL`-hard under deterministic logarithmic-space reductions
(`ComputableInLogSpace`), with polynomial gate count and logarithmic depth. -/
theorem proposition_sachard {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ LogCFL enc) :
    ∃ (f : α → WeightedCircuitInst) (dL : ℕ),
      1 ≤ dL ∧
      ComputableInLogSpace f enc encWeightedCircuitInst ∧
      PolyBounded (fun a => (enc a).length) (fun a => (f a).numGates) ∧
      (∀ a, (f a).maxLayer ≤ dL * (Nat.log2 (enc a).length + 1) ∧
        (f a).maxLayer ≤ dL * (Nat.log2 (f a).numGates + 1) ∧
        (a ∈ L ↔ f a ∈ SAC1ProofTreeExist)) := by
  classical
  obtain ⟨k, StackSym, State, hFinS, hFinQ, M, c0, tFn, hPoly, hDec⟩ := hL
  cases nonempty_fintype StackSym
  cases nonempty_fintype State
  obtain ⟨At0, Dt, hAtBound⟩ := hPoly.exists_le
  let eStack := Fintype.equivFin StackSym
  let eState := Fintype.equivFin State
  let mStack := Fintype.card StackSym
  let mState := Fintype.card State
  let cSpace := c0 + 1
  let At := At0 + 1
  let f : α → WeightedCircuitInst := fun a => sacCircuitInst M eStack eState cSpace At Dt (enc a)
  let QM := sacRedQM M eStack eState cSpace At Dt
  obtain ⟨C_B, D_B, hCB1, hBpoly⟩ := sacCircuit_poly_bounds k mStack mState cSpace At Dt
  let cLog := 256 * (D_B + Nat.log2 C_B + 4) + 256
  have hTrace : ∀ a : α, ∃ t sEnd,
      QMTrace QM (enc a) encSacRedState (cLog * (Nat.log2 (enc a).length + 1)) QM.init sEnd
        (encWeightedCircuitInst (f a)) t ∧ QM.halted sEnd = true := by
    intro a
    obtain ⟨t, sEnd, htr, hhalt⟩ := sacRedQM_trace M eStack eState (cSpace := cSpace) (At := At)
      (Dt := Dt) (by omega) (by omega) (enc a)
    have hlogB := (hBpoly (enc a).length).2
    have hSle : 256 * (Nat.log2 (balancedGateCount
        (surfCard mStack mState k (enc a).length (cSpace * (Nat.log2 (enc a).length + 1)))
        (compiledRounds (At * ((enc a).length + 1) ^ Dt)) +
        (3 ^ (2 * (cSpace * (Nat.log2 (enc a).length + 1)) + 1)) ^ k +
        3 ^ (2 * (cSpace * (Nat.log2 (enc a).length + 1)) + 1) +
        4 * (At * ((enc a).length + 1) ^ Dt) + k + 20) + 1) + 256 ≤
        cLog * (Nat.log2 (enc a).length + 1) := by
      have hL1 : 1 ≤ Nat.log2 (enc a).length + 1 := Nat.succ_pos _
      have h1 := Nat.mul_le_mul_left 256 hlogB
      have h2 : 256 ≤ 256 * (Nat.log2 (enc a).length + 1) := Nat.le_mul_of_pos_right 256 hL1
      have hmul : cLog * (Nat.log2 (enc a).length + 1) =
          256 * ((D_B + Nat.log2 C_B + 4) * (Nat.log2 (enc a).length + 1)) +
          256 * (Nat.log2 (enc a).length + 1) := by dsimp only [cLog]; ring
      rw [hmul]
      exact Nat.add_le_add h1 h2
    exact ⟨t, sEnd, ⟨htr.1, htr.2.1, fun i hi => (htr.2.2.1 i hi).trans hSle, htr.2.2.2⟩, hhalt⟩
  let timeFn : α → ℕ := fun a => (hTrace a).choose
  have hRed : ComputableInLogSpace f enc encWeightedCircuitInst := by
    refine QM.computableInLogSpace (encS := encSacRedState)
      (to_computableInSpace_len (sacRedQuery_ptls mStack mState))
      (to_computableInSpace_len (sacRedNext_ptls k mStack mState (eState M.q₀).val cSpace At Dt))
      (to_computableInSpace_len (sacRedEmit_ptls M eStack eState))
      (to_computableInSpace_len sacRedHalted_ptls)
      (ComputableInSpace.budget_const [])
      timeFn ?_ ?_ ?_ ⟨cLog, fun a t ht => ?_⟩
    · intro a
      obtain ⟨sEnd, htr, hhalt⟩ := (hTrace a).choose_spec
      change QM.halted (QM.runFrom (enc a) QM.init (timeFn a)) = true
      rw [htr.1]; exact hhalt
    · intro a t ht
      obtain ⟨sEnd, htr, _⟩ := (hTrace a).choose_spec
      exact htr.2.1 t ht
    · intro a
      obtain ⟨sEnd, htr, _⟩ := (hTrace a).choose_spec
      rw [QueryMachine.output_eq_of_not_halted QM (enc a) htr.2.1]
      change encWeightedCircuitInst (f a) = _ ++ []
      rw [List.append_nil]
      exact htr.2.2.2.symm
    · obtain ⟨sEnd, htr, _⟩ := (hTrace a).choose_spec
      exact htr.2.2.1 t ht
  have hNumPoly : PolyBounded (fun a => (enc a).length) (fun a => (f a).numGates) :=
    PolyBounded.of_forall_le C_B D_B fun a => by
      have h1 := (hBpoly (enc a).length).1
      have h2 : (f a).numGates ≤
          balancedGateCount
            (surfCard mStack mState k (enc a).length (cSpace * (Nat.log2 (enc a).length + 1)))
            (compiledRounds (At * ((enc a).length + 1) ^ Dt)) +
          (3 ^ (2 * (cSpace * (Nat.log2 (enc a).length + 1)) + 1)) ^ k +
          3 ^ (2 * (cSpace * (Nat.log2 (enc a).length + 1)) + 1) +
          4 * (At * ((enc a).length + 1) ^ Dt) + k + 20 := by
        change balancedGateCount
          (surfCard mStack mState k (enc a).length (cSpace * (Nat.log2 (enc a).length + 1)))
          (compiledRounds (At * ((enc a).length + 1) ^ Dt)) ≤ _
        exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
          ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
      exact h2.trans h1
  let dL := 12 * (Nat.log2 (4 * At + 4) + Dt + 4) + 10
  refine ⟨f, dL, by dsimp only [dL]; omega, hRed, hNumPoly, fun a => ?_⟩
  set n := (enc a).length
  set s := cSpace * (Nat.log2 n + 1)
  set tVal := At * (n + 1) ^ Dt
  have hMaxEq : (f a).maxLayer = 2 * compiledRounds tVal + 4 := rfl
  have hDepth : (f a).maxLayer ≤ dL * (Nat.log2 n + 1) := by
    rw [hMaxEq]; unfold compiledRounds roundsForSize
    have hL1 : 1 ≤ Nat.log2 n + 1 := Nat.succ_pos _
    have hn1 : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    have h4At : 4 * tVal + 3 < 2 ^ (Nat.log2 (4 * At + 4) + 1 + Dt * (Nat.log2 n + 1)) := by
      have hAtLt : 4 * At + 4 < 2 ^ (Nat.log2 (4 * At + 4) + 1) := Nat.lt_log2_self
      have hpow1 : 1 ≤ (n + 1) ^ Dt := Nat.one_le_pow _ _ (Nat.succ_pos n)
      calc 4 * tVal + 3 ≤ (4 * At + 4) * (n + 1) ^ Dt := by dsimp only [tVal]; nlinarith
        _ ≤ (4 * At + 4) * (2 ^ (Nat.log2 n + 1)) ^ Dt :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn1 Dt)
        _ = (4 * At + 4) * 2 ^ (Dt * (Nat.log2 n + 1)) := by
            rw [← pow_mul, mul_comm (Nat.log2 n + 1) Dt]
        _ < 2 ^ (Nat.log2 (4 * At + 4) + 1) * 2 ^ (Dt * (Nat.log2 n + 1)) :=
            Nat.mul_lt_mul_of_pos_right hAtLt (by positivity)
        _ = 2 ^ (Nat.log2 (4 * At + 4) + 1 + Dt * (Nat.log2 n + 1)) := (pow_add ..).symm
    have hlg : Nat.log2 (4 * tVal + 3) ≤ Nat.log2 (4 * At + 4) + Dt * (Nat.log2 n + 1) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) (by
        have : Nat.log2 (4 * At + 4) + 1 + Dt * (Nat.log2 n + 1) =
            Nat.log2 (4 * At + 4) + Dt * (Nat.log2 n + 1) + 1 := by omega
        rwa [this] at h4At))
    dsimp only [dL]; nlinarith
  have hNge : n ≤ (f a).numGates := by
    have h1 := n_add_two_le_surfCard mStack mState k n s
    have h2 := le_balancedGateCount (surfCard mStack mState k n s) (compiledRounds tVal)
    change n ≤ balancedGateCount (surfCard mStack mState k n s) (compiledRounds tVal)
    omega
  have hDepthG : (f a).maxLayer ≤ dL * (Nat.log2 (f a).numGates + 1) := by
    have hlgMono : Nat.log2 n ≤ Nat.log2 (f a).numGates := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hNge
    exact hDepth.trans (Nat.mul_le_mul_left dL (Nat.succ_le_succ hlgMono))
  refine ⟨hDepth, hDepthG, ?_⟩
  obtain ⟨hSp, hTm, hAcc⟩ := hDec a
  have hSp' : M.RunsInSpace (enc a) s := hSp.mono (by dsimp only [s, cSpace]; nlinarith)
  have hTm' : M.RunsInTime (enc a) tVal := hTm.mono (by
    have h1 := hAtBound a
    have h2 : 1 ≤ (n + 1) ^ Dt := Nat.one_le_pow _ _ (Nat.succ_pos n)
    dsimp only [tVal, At, n]; nlinarith)
  have hEval := auxPDACircuit_eval_iff M eStack eState (enc a) hSp' hTm'
  rw [hAcc, ← hEval]
  rw [SAC1ProofTreeExist_eq]
  simp only [Set.mem_ofPred_eq]
  have hToC : (f a).toCircuit = auxPDACircuit M eStack eState (enc a) s tVal :=
    WeightedCircuitInst.ofCircuit_toCircuit (auxPDACircuit M eStack eState (enc a) s tVal)
      (auxPDACircuit_inNormalForm M eStack eState (enc a) s tVal) _ _ _ _ _ _ _ _ _ _
  have hTGlt : (f a).targetGate < (f a).numGates :=
    (auxPDAOutputGate mStack mState k n s tVal).isLt
  have hTGeq : (⟨(f a).targetGate, hTGlt⟩ : Fin (f a).numGates) =
      auxPDAOutputGate (Fintype.card StackSym) (Fintype.card State) k (enc a).length s tVal :=
    Fin.eta _ _
  rw [hToC]
  refine ⟨fun hev => ⟨hTGlt, hTGeq.symm ▸ (eval_iff_nonempty_proofTree _ _).mp hev⟩,
    fun ⟨_, hne⟩ => (eval_iff_nonempty_proofTree _ _).mpr ?_⟩
  exact hTGeq ▸ hne

end SacHardMain

end Papers.arxiv_2512_09374
