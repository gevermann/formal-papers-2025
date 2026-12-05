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

public import Papers.arxiv_2512_09374.SearchToDecisionTmSimInit
import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `PSPACE` Verifier TM Simulation Trace (`phases 22..29` and `pspace_run_tm`)

Proves `pspace_run_tm`: simulates a `k`-tape `PSPACE` verifier `tm` on
`frame (enc x) ++ List.ofFn y` inside VRAM bits `2 * m .. 2 * m + 2 * k * (2 * s + 1) - 1`,
preserving `CompInvN N` and VRAM bits `0 .. 2 * m - 1` (`y` and `yBest`).
-/

namespace Papers.arxiv_2512_09374

public section

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

section TmSimTrace

private theorem pspace_run_tm_step {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (eSt : State ≃ Fin (Nat.card State))
    {mFn bInFn sFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (x : α) {cLen : ℕ}
    (hcLen : pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length) *
      srchBlockLen (mFn (enc x).length) ≤ cLen)
    (τ₀ τ τU : Fin cLen → Bool) (eArr : ℕ → ℕ)
    (hm_pos : 0 < mFn (enc x).length) (y : Fin (mFn (enc x).length) → Bool)
    (hvy : ∀ i : Fin (mFn (enc x).length),
      τ ⟨srchVramPos (mFn (enc x).length) i.val,
        lt_of_lt_of_le (srchVramPos_lt hm_pos (by unfold pspaceNBlks; omega)) hcLen⟩ = y i)
    (u : ℕ) (q : State)
    (hq_st : (tm.runFrom (tm.initCfg (encPair enc encBits (x, List.ofFn y))) u).state = some q)
    (hfit_u : (tm.runFrom (tm.initCfg (encPair enc encBits (x, List.ofFn y))) u).storage.FitsIn
      (fun _ => sFn (enc x).length))
    (hfit_u1 :
      (tm.runFrom (tm.initCfg (encPair enc encBits (x, List.ofFn y))) (u + 1)).storage.FitsIn
      (fun _ => sFn (enc x).length))
    (sU : PspaceSrchSt)
    (hUph : sU.phase = 22) (hUn : sU.n = (enc x).length) (hUm : sU.m = mFn (enc x).length)
    (hUb : sU.bIn = bInFn (enc x).length) (hUs : sU.sVal = sFn (enc x).length)
    (hUmhi : sU.mhi = 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hUbsh : sU.bShiftPow = 2 ^ srchBShift (mFn (enc x).length))
    (hUbst : sU.bStep = 2 ^ (bInFn (enc x).length + srchBIdx (mFn (enc x).length)))
    (hUblk : sU.blk = pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length))
    (hUe : sU.e ≤ mFn (enc x).length)
    (hUlo : sU.lo ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hUhi : sU.hi ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hUw0 : sU.w0 ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hUidx : sU.idx ≤ pspaceBmax k (pspaceTmSpecOf tm eSt).nSt (enc x).length
      (mFn (enc x).length) (bInFn (enc x).length) (sFn (enc x).length) cLen)
    (hUacc : sU.acc ≤ 2 ^ srchEHi (mFn (enc x).length) (bInFn (enc x).length))
    (hUpow : sU.pow2 ≤ pspaceBmax k (pspaceTmSpecOf tm eSt).nSt (enc x).length
      (mFn (enc x).length) (bInFn (enc x).length) (sFn (enc x).length) cLen)
    (hUret : sU.retPhase ≤ 99) (hUqm : sU.qMode ≤ 5)
    (hUst : sU.tmSt = (eSt q).val)
    (hUin : sU.tmInPos =
      (tm.runFrom (tm.initCfg (encPair enc encBits (x, List.ofFn y))) u).inputPos.val)
    (hUout : sU.tmOut =
      encTmOut (tm.runFrom (tm.initCfg (encPair enc encBits (x, List.ofFn y))) u).output)
    (hUhp : sU.headPack = packBase (2 * sFn (enc x).length + 1) (fun t : Fin k =>
      ((tm.runFrom (tm.initCfg (encPair enc encBits (x, List.ofFn y))) u).workTapePos t +
        (sFn (enc x).length : ℤ)).toNat))
    (hUtm : PspaceTmRegsLe sU (pspaceBmax k (pspaceTmSpecOf tm eSt).nSt (enc x).length
      (mFn (enc x).length) (bInFn (enc x).length) (sFn (enc x).length) cLen))
    (hUinv : CompInvN (pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length))
      {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)} (wSpec.wIn x) τ₀
      (pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length)) τU eArr)
    (hUv : ∀ v (hv : v < 2 * mFn (enc x).length),
      τU ⟨srchVramPos (mFn (enc x).length) v,
        lt_of_lt_of_le (srchVramPos_lt hm_pos (by unfold pspaceNBlks; omega)) hcLen⟩ =
      τ ⟨srchVramPos (mFn (enc x).length) v,
        lt_of_lt_of_le (srchVramPos_lt hm_pos (by unfold pspaceNBlks; omega)) hcLen⟩)
    (hUmatch : TmTapeMatch (mFn (enc x).length) (sFn (enc x).length)
      (tm.runFrom (tm.initCfg (encPair enc encBits (x, List.ofFn y))) u) τU hcLen hm_pos) :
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
    let stCode1 : ℕ := match (tm.runFrom (tm.initCfg inp) (u + 1)).state with
      | none => spec.nSt | some q' => (eSt q').val
    ∃ (tStep : ℕ) (sNext : PspaceSrchSt) (τNext : Fin cLen → Bool),
      sNext.phase = 22 ∧ sNext.n = n ∧ sNext.m = m ∧ sNext.bIn = bIn ∧ sNext.sVal = sVal ∧
      sNext.mhi = 2 ^ srchEHi m bIn ∧ sNext.bShiftPow = 2 ^ srchBShift m ∧
      sNext.bStep = 2 ^ (bIn + srchBIdx m) ∧ sNext.blk = N ∧ sNext.e = sU.e ∧
      sNext.lo ≤ 2 ^ srchEHi m bIn ∧ sNext.hi = sU.hi ∧ sNext.w0 = sU.w0 ∧
      sNext.idx = sU.idx ∧ sNext.acc = sU.acc ∧ sNext.pow2 ≤ Bmax ∧
      sNext.retPhase = sU.retPhase ∧ sNext.qMode = sU.qMode ∧
      sNext.hasBest = sU.hasBest ∧ sNext.bestW = sU.bestW ∧
      sNext.tmSt = stCode1 ∧
      sNext.tmInPos = (tm.runFrom (tm.initCfg inp) (u + 1)).inputPos.val ∧
      sNext.tmOut = encTmOut (tm.runFrom (tm.initCfg inp) (u + 1)).output ∧
      sNext.headPack = packBase W (fun t : Fin k =>
        ((tm.runFrom (tm.initCfg inp) (u + 1)).workTapePos t + (sVal : ℤ)).toNat) ∧
      PspaceTmRegsLe sNext Bmax ∧
      CompInvN N {z : Fin m → Bool | R (x, List.ofFn z)} (wSpec.wIn x) τ₀ N τNext eArr ∧
      (∀ v (hv : v < 2 * m),
        τNext ⟨srchVramPos m v,
          lt_of_lt_of_le (srchVramPos_lt hm_pos (by change v < 2 * m + 2 * k * W; omega)) hcLen⟩ =
        τ ⟨srchVramPos m v,
          lt_of_lt_of_le (srchVramPos_lt hm_pos (by change v < 2 * m + 2 * k * W; omega)) hcLen⟩) ∧
      TmTapeMatch m sVal (tm.runFrom (tm.initCfg inp) (u + 1)) τNext hcLen hm_pos ∧
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨sU, τU, []⟩ ⟨sNext, τNext, []⟩ tStep Smax Qlen (bW + 1) Pmax := by
  classical
  intro spec n m bIn bW sVal W N Bmax Smax Qlen Pmax M A qWord inp stCode1
  set Mhi := 2 ^ srchEHi m bIn
  have hinp_eq : inp = frame (enc x) ++ List.ofFn y := by
    dsimp only [inp]; rw [encPair_apply]; rfl
  have hinp_len : inp.length = 2 * n + 1 + m := by
    rw [hinp_eq, List.length_append, length_frame, List.length_ofFn]
  have h1_le_Mhi : 1 ≤ Mhi := Nat.one_le_two_pow
  have hbl_pos : 1 ≤ srchBlockLen m := by
    dsimp only [srchBlockLen_eq, srchBCat_eq, srchBIdx_eq]; exact Nat.mul_pos hm_pos (by omega)
  have hN_le_cLen : N ≤ cLen := (Nat.le_mul_of_pos_right N hbl_pos).trans hcLen
  obtain ⟨_, h100_le_B, hnSt_le_B, hinLen_le_B, h4k_le_B, hWk_le_B, _, hk_le_B, h3k_le_B⟩ :=
    pspaceBmax_bounds k spec.nSt n m bIn sVal cLen
  have hW_pos : 0 < W := by dsimp only [W]; omega
  have hnSt_eq : spec.nSt = Nat.card State := pspaceTmSpecOf_nSt tm eSt
  have hst_ne : sU.tmSt ≠ spec.nSt := by rw [hUst, hnSt_eq]; exact (eSt q).isLt.ne
  set cfg := tm.runFrom (tm.initCfg inp) u
  have hcfg_next : tm.runFrom (tm.initCfg inp) (u + 1) =
      (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg := by
    rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom]
    exact tm.step_of_state hq_st
  set act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
  have hhead_u : ∀ t : Fin k,
      (cfg.workTapePos t + (sVal : ℤ)).toNat < W ∧
      ((cfg.workTapePos t + (sVal : ℤ)).toNat : ℤ) - (sVal : ℤ) = cfg.workTapePos t := by
    intro t
    have hle : (cfg.workTapePos t).natAbs ≤ sVal := hfit_u.pos_le t
    dsimp only [W]; omega
  have hhead_u1 : ∀ t : Fin k,
      ((tm.runFrom (tm.initCfg inp) (u + 1)).workTapePos t + (sVal : ℤ)).toNat < W ∧
      (((tm.runFrom (tm.initCfg inp) (u + 1)).workTapePos t + (sVal : ℤ)).toNat : ℤ) - (sVal : ℤ) =
        (tm.runFrom (tm.initCfg inp) (u + 1)).workTapePos t := by
    intro t
    have hle : ((tm.runFrom (tm.initCfg inp) (u + 1)).workTapePos t).natAbs ≤ sVal :=
      hfit_u1.pos_le t
    dsimp only [W]; omega
  let headU (t : Fin k) : ℕ := (cfg.workTapePos t + (sVal : ℤ)).toNat
  let headU1 (t : Fin k) : ℕ :=
    ((tm.runFrom (tm.initCfg inp) (u + 1)).workTapePos t + (sVal : ℤ)).toNat
  have hS_gen : ∀ (s' : PspaceSrchSt) (τ' : Fin cLen → Bool),
      s'.phase ∈ ({22, 23, 24, 28, 29} : Set ℕ) →
      s'.n = n → s'.m = m → s'.bIn = bIn → s'.sVal = sVal →
      s'.mhi = Mhi → s'.bShiftPow = 2 ^ srchBShift m → s'.bStep = 2 ^ (bIn + srchBIdx m) →
      s'.blk = N → s'.e ≤ m → s'.lo ≤ Mhi → s'.hi ≤ Mhi → s'.w0 ≤ Mhi →
      s'.idx ≤ Bmax → s'.acc ≤ Mhi → s'.pow2 ≤ Bmax → s'.retPhase ≤ 99 → s'.qMode ≤ 5 →
      PspaceTmRegsLe s' Bmax →
      (encPspaceSrchSt s').length ≤ Smax ∧ (encSearchQSt (M.qInit (s', 0))).length ≤ Smax := by
    intro s' τ' hph' hn' hm' hb' hs' hmhi' hbsh' hbst' hblk' he' hlo' hhi' hw0' hidx' hacc' hpow'
      hret' hqm' htm'
    have hph_le : s'.phase ≤ 99 := by rcases hph' with h | h | h | h | h <;> rw [h] <;> decide
    have hv' : s'.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen :=
      pspace_hv_def x s' hn' hm' hb'
        (by rcases hph' with h | h | h | h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h | h | h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h | h | h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h | h | h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h | h | h | h <;> rw [h] <;> decide)
    exact pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x s' τ' hph_le hn' hm' hb' hs'
      hmhi'.le hbsh'.le hbst'.le (hblk'.symm ▸ hN_le_cLen) he' hlo' hhi' hw0' hidx' hacc' hpow'
      hret' hqm' htm' hv'
  -- Phase 22: read `cfg.inputSymbol` -> `phase 23`.
  let s23 (j : ℕ) (lo' : ℕ) : PspaceSrchSt :=
    { sU with
      phase := 23,
      lo := lo',
      inSym := encOptBool cfg.inputSymbol,
      tIdx := j,
      symPack := ∑ t : Fin k, if t.val < j then encOptBool (cfg.workTapeSymbols t) * 3 ^ t.val
        else 0,
      pow2 := 3 ^ j,
      powW := W ^ j }
  have hsym_lt : ∀ j ≤ k,
      (∑ t : Fin k, if t.val < j then encOptBool (cfg.workTapeSymbols t) * 3 ^ t.val else 0) <
        3 ^ k := fun j _ =>
    lt_of_le_of_lt (Finset.sum_le_sum fun t _ => by split_ifs <;> omega)
      (packBase_lt (r := 3) fun t => encOptBool_lt_three (cfg.workTapeSymbols t))
  have hS23 : ∀ (ph j lo' : ℕ), (ph = 23 ∨ ph = 24) → j ≤ k → lo' ≤ Mhi →
      (encPspaceSrchSt { s23 j lo' with phase := ph }).length ≤ Smax ∧
      (encSearchQSt (M.qInit ({ s23 j lo' with phase := ph }, 0))).length ≤ Smax := by
    intro ph j lo' hph' hj hlo'
    exact hS_gen { s23 j lo' with phase := ph } τU
      (by rcases hph' with rfl | rfl <;> simp)
      hUn hUm hUb hUs hUmhi hUbsh hUbst hUblk hUe hlo' hUhi hUw0 hUidx hUacc
      ((Nat.pow_le_pow_right (by omega) hj).trans h3k_le_B) hUret hUqm
      ⟨hUtm.1, hUtm.2.1, hUtm.2.2.1, hUtm.2.2.2.1, hUtm.2.2.2.2.1,
        (encOptBool_lt_three _).le.trans (by omega), hUtm.2.2.2.2.2.2.1,
        (hsym_lt j hj).le.trans h3k_le_B, hUtm.2.2.2.2.2.2.2.2.1,
        hUtm.2.2.2.2.2.2.2.2.2.1, (Nat.pow_le_pow_right hW_pos hj).trans hWk_le_B,
        hj.trans hk_le_B⟩
  have h22_23 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
      ⟨sU, τU, []⟩ ⟨s23 0 sU.lo, τU, []⟩ 1 Smax Qlen (bW + 1) Pmax := by
    have hstep22 : M.step A qWord (enc x) ⟨sU, τU, []⟩ = ⟨s23 0 sU.lo, τU, []⟩ ∧
        (∀ op, M.stepOp sU = some op → op.IsOuterAllowed cLen ∧ op.scanPos ≤ Pmax) ∧
        M.stepOp sU ≠ none := by
      by_cases hbd : sU.tmInPos = 0 ∨ 2 * n + 2 + m ≤ sU.tmInPos
      · have hbd' : sU.tmInPos = 0 ∨ 2 * (enc x).length + 2 + mFn (enc x).length ≤ sU.tmInPos :=
          hbd
        have hbd_cfg : cfg.inputPos.val = 0 ∨ cfg.inputPos.val = inp.length + 1 := by
          have hlt : cfg.inputPos.val < 2 * n + 1 + m + 2 := hinp_len ▸ cfg.inputPos.isLt
          rcases hbd with h0 | hhi
          · exact Or.inl (by omega)
          · exact Or.inr (by have := hinp_len; omega)
        have hsym0 : cfg.inputSymbol = none := inputSymbol_eq_none_of_boundary hbd_cfg
        refine ⟨?_, fun op hop => ?_, ?_⟩
        · unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
          simp only [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp,
            pspaceSearchMachine_next, hUph, hUn, hUm, hst_ne, hbd', show (22 : ℕ) ≠
              99 by decide, decide_false,
            Bool.false_eq_true, ↓reduceIte, show (22 : ℕ) ≠ 0 by decide,
            show (22 : ℕ) ≠ 1 by decide, show (22 : ℕ) ≠ 2 by decide,
            show (22 : ℕ) ≠ 3 by decide, show (22 : ℕ) ≠ 4 by decide,
            show (22 : ℕ) ≠ 5 by decide, show (22 : ℕ) ≠ 6 by decide,
            show (22 : ℕ) ≠ 7 by decide, show (22 : ℕ) ≠ 8 by decide,
            show (22 : ℕ) ≠ 9 by decide, show (22 : ℕ) ≠ 10 by decide,
            show (22 : ℕ) ≠ 11 by decide, show (22 : ℕ) ≠ 12 by decide,
            show (22 : ℕ) ≠ 13 by decide, show (22 : ℕ) ≠ 14 by decide,
            show (22 : ℕ) ≠ 15 by decide, show (22 : ℕ) ≠ 16 by decide,
            show (22 : ℕ) ≠ 17 by decide, show (22 : ℕ) ≠ 18 by decide,
            show (22 : ℕ) ≠ 19 by decide, show (22 : ℕ) ≠ 40 by decide,
            show (22 : ℕ) ≠ 41 by decide, show (22 : ℕ) ≠ 25 by decide,
            show (22 : ℕ) ≠ 20 by decide, show (22 : ℕ) ≠ 21 by decide, execCatOpSem_eq, s23,
            hsym0, encOptBool_none, Nat.not_lt_zero, Finset.sum_const_zero, pow_zero]
        · dsimp only [M] at hop; rw [pspaceSearchMachine_stepOp] at hop
          simp only [hUph, hUn, hUm, hst_ne, hbd', show (22 : ℕ) ≠ 0 by decide,
            show (22 : ℕ) ≠ 2 by decide, show (22 : ℕ) ≠ 4 by decide,
            show (22 : ℕ) ≠ 6 by decide, show (22 : ℕ) ≠ 7 by decide,
            show (22 : ℕ) ≠ 8 by decide, show (22 : ℕ) ≠ 9 by decide,
            show (22 : ℕ) ≠ 10 by decide, show (22 : ℕ) ≠ 11 by decide,
            show (22 : ℕ) ≠ 12 by decide, show (22 : ℕ) ≠ 13 by decide,
            show (22 : ℕ) ≠ 14 by decide, show (22 : ℕ) ≠ 16 by decide,
            show (22 : ℕ) ≠ 19 by decide, show (22 : ℕ) ≠ 40 by decide,
            show (22 : ℕ) ≠ 41 by decide, show (22 : ℕ) ≠ 25 by decide,
            show (22 : ℕ) ≠ 20 by decide, ↓reduceIte, Option.some.injEq] at hop
          subst hop; exact ⟨trivial, Nat.zero_le _⟩
        · dsimp only [M]; simp [pspaceSearchMachine_stepOp, hUph, hUn, hUm, hst_ne, hbd']
      · have hbd' : ¬ (sU.tmInPos = 0 ∨ 2 * (enc x).length + 2 + mFn (enc x).length ≤ sU.tmInPos) :=
          hbd
        set p := sU.tmInPos - 1
        have hp_lt : p < inp.length := by rw [hinp_len]; omega
        have hsym_inner : cfg.inputSymbol = some (inp[p]'hp_lt) :=
          inputSymbolInner p (by omega) hp_lt
        by_cases hlt2n : p < 2 * n
        · have hlt2n' : sU.tmInPos - 1 < 2 * (enc x).length := hlt2n
          have hltf : p < (frame (enc x)).length := by
            dsimp only [n] at hlt2n; rw [length_frame]; omega
          have hinp_p : inp[p]'hp_lt = (frame (enc x))[p]'hltf := by
            simp only [hinp_eq, List.getElem_append_left hltf]
          have hfr_p := frame_getElem_lt (enc x) p hlt2n
          by_cases hev : p % 2 = 0
          · have hev' : (sU.tmInPos - 1) % 2 = 0 := hev
            have hsym_t : cfg.inputSymbol = some true := by
              rw [hsym_inner, hinp_p, hfr_p]; simp [hev]
            refine ⟨?_, fun op hop => ?_, ?_⟩
            · unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
              simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp,
                pspaceSearchMachine_next, hUph, hUn, hUm, hst_ne, hbd', hlt2n', hev',
                  execCatOpSem_eq,
                  s23, hsym_t,
                encOptBool_some_true]
            · dsimp only [M] at hop; rw [pspaceSearchMachine_stepOp] at hop
              have hop_eq : CatOp.nop = op := by
                simpa [hUph, hUn, hUm, hst_ne, hbd', hlt2n', hev'] using hop
              subst hop_eq; exact ⟨trivial, Nat.zero_le _⟩
            · dsimp only [M]; simp [pspaceSearchMachine_stepOp, hUph, hUn, hUm, hst_ne, hbd',
              hlt2n', hev']
          · have hev' : ¬ (sU.tmInPos - 1) % 2 = 0 := hev
            have hdiv_lt : (sU.tmInPos - 1) / 2 < (enc x).length := by omega
            have hsym_b : cfg.inputSymbol = some ((enc x)[(sU.tmInPos - 1) / 2]'hdiv_lt) := by
              rw [hsym_inner, hinp_p, hfr_p]; simp [hev, p]
            refine ⟨?_, fun op hop => ?_, ?_⟩
            · unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
              simp only [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp,
                pspaceSearchMachine_next, hUph, hUn, hUm, hst_ne, hbd', hlt2n', hev',
                show (22 : ℕ) ≠ 99 by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
                show (22 : ℕ) ≠ 0 by decide, show (22 : ℕ) ≠ 1 by decide,
                show (22 : ℕ) ≠ 2 by decide, show (22 : ℕ) ≠ 3 by decide,
                show (22 : ℕ) ≠ 4 by decide, show (22 : ℕ) ≠ 5 by decide,
                show (22 : ℕ) ≠ 6 by decide, show (22 : ℕ) ≠ 7 by decide,
                show (22 : ℕ) ≠ 8 by decide, show (22 : ℕ) ≠ 9 by decide,
                show (22 : ℕ) ≠ 10 by decide, show (22 : ℕ) ≠ 11 by decide,
                show (22 : ℕ) ≠ 12 by decide, show (22 : ℕ) ≠ 13 by decide,
                show (22 : ℕ) ≠ 14 by decide, show (22 : ℕ) ≠ 15 by decide,
                show (22 : ℕ) ≠ 16 by decide, show (22 : ℕ) ≠ 17 by decide,
                show (22 : ℕ) ≠ 18 by decide, show (22 : ℕ) ≠ 19 by decide,
                show (22 : ℕ) ≠ 40 by decide, show (22 : ℕ) ≠ 41 by decide,
                show (22 : ℕ) ≠ 25 by decide, show (22 : ℕ) ≠ 20 by decide,
                show (22 : ℕ) ≠ 21 by decide, execCatOpSem_eq, List.getElem?_eq_getElem hdiv_lt,
                Option.getD_some, s23, hsym_b, Nat.not_lt_zero, Finset.sum_const_zero, pow_zero]
              cases (enc x)[(sU.tmInPos - 1) / 2]'hdiv_lt <;> rfl
            · dsimp only [M] at hop; rw [pspaceSearchMachine_stepOp] at hop
              have hop_eq : CatOp.readInput ((sU.tmInPos - 1) / 2) = op := by
                simpa [hUph, hUn, hUm, hst_ne, hbd', hlt2n', hev'] using hop
              subst hop_eq; exact ⟨trivial, (le_of_lt hdiv_lt).trans (le_max_left _ _)⟩
            · dsimp only [M]; simp [pspaceSearchMachine_stepOp, hUph, hUn, hUm, hst_ne, hbd',
              hlt2n', hev']
        · have hlt2n' : ¬ sU.tmInPos - 1 < 2 * (enc x).length := hlt2n
          by_cases heq2n : p = 2 * n
          · have heq2n' : sU.tmInPos - 1 = 2 * (enc x).length := heq2n
            have hinp_p : inp[p]'hp_lt = false := by
              have hltf : p < (frame (enc x)).length := by
                dsimp only [n] at heq2n; rw [length_frame]; omega
              have h1 : inp[p]'hp_lt = (frame (enc x))[p]'hltf := by
                simp only [hinp_eq, List.getElem_append_left hltf]
              rw [h1]
              have h2 : (frame (enc x))[p]'hltf =
                  (frame (enc x))[2 * (enc x).length]'(by rw [length_frame]; omega) := by
                congr 1
              rw [h2]; exact frame_getElem_end (enc x)
            have hsym_f : cfg.inputSymbol = some false := by rw [hsym_inner, hinp_p]
            refine ⟨?_, fun op hop => ?_, ?_⟩
            · unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
              simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp,
                pspaceSearchMachine_next, hUph, hUn, hUm, hst_ne, hbd', heq2n', execCatOpSem_eq,
                  s23,
                  hsym_f,
                encOptBool_some_false]
            · dsimp only [M] at hop; rw [pspaceSearchMachine_stepOp] at hop
              have hop_eq : CatOp.nop = op := by
                simpa [hUph, hUn, hUm, hst_ne, hbd', heq2n'] using hop
              subst hop_eq; exact ⟨trivial, Nat.zero_le _⟩
            · dsimp only [M]; simp [pspaceSearchMachine_stepOp, hUph, hUn, hUm, hst_ne, hbd',
              heq2n']
          · have heq2n' : ¬ sU.tmInPos - 1 = 2 * (enc x).length := heq2n
            have hyi : p - (2 * n + 1) < m := by rw [hinp_len] at hp_lt; omega
            have haddr : srchVramPos m (p - (2 * n + 1)) < cLen :=
              lt_of_lt_of_le (srchVramPos_lt hm_pos (by change _ < 2 * m + 2 * k * W; omega)) hcLen
            have haddr' : srchVramPos (mFn (enc x).length)
                (sU.tmInPos - 1 - (2 * (enc x).length + 1)) < cLen := haddr
            have hinp_p : inp[p]'hp_lt = y ⟨p - (2 * n + 1), hyi⟩ := by
              have hge : (frame (enc x)).length ≤ p := by
                dsimp only [n] at hlt2n heq2n; rw [length_frame]; omega
              have h1 : inp[p]'hp_lt =
                  (List.ofFn y)[p - (frame (enc x)).length]'(by
                    rw [length_frame, List.length_ofFn]; exact hyi) := by
                simp only [hinp_eq, List.getElem_append_right hge]
              rw [h1, List.getElem_ofFn]
              congr 1; exact Fin.ext (by simp [length_frame, n])
            have hτ_bit : τU ⟨srchVramPos (mFn (enc x).length)
                  (sU.tmInPos - 1 - (2 * (enc x).length + 1)), haddr'⟩ =
                y ⟨p - (2 * n + 1), hyi⟩ :=
              (hUv (p - (2 * n + 1)) (by dsimp only [m, n] at hyi ⊢; omega)).trans
                (hvy ⟨p - (2 * n + 1), hyi⟩)
            have hsym_y : cfg.inputSymbol =
                some (τU ⟨srchVramPos (mFn (enc x).length)
                  (sU.tmInPos - 1 - (2 * (enc x).length + 1)), haddr'⟩) := by
              rw [hsym_inner, hinp_p, hτ_bit]
            refine ⟨?_, fun op hop => ?_, ?_⟩
            · unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
              simp only [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp,
                pspaceSearchMachine_next, hUph, hUn, hUm, hst_ne, hbd', hlt2n', heq2n',
                show (22 : ℕ) ≠ 99 by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
                show (22 : ℕ) ≠ 0 by decide, show (22 : ℕ) ≠ 1 by decide,
                show (22 : ℕ) ≠ 2 by decide, show (22 : ℕ) ≠ 3 by decide,
                show (22 : ℕ) ≠ 4 by decide, show (22 : ℕ) ≠ 5 by decide,
                show (22 : ℕ) ≠ 6 by decide, show (22 : ℕ) ≠ 7 by decide,
                show (22 : ℕ) ≠ 8 by decide, show (22 : ℕ) ≠ 9 by decide,
                show (22 : ℕ) ≠ 10 by decide, show (22 : ℕ) ≠ 11 by decide,
                show (22 : ℕ) ≠ 12 by decide, show (22 : ℕ) ≠ 13 by decide,
                show (22 : ℕ) ≠ 14 by decide, show (22 : ℕ) ≠ 15 by decide,
                show (22 : ℕ) ≠ 16 by decide, show (22 : ℕ) ≠ 17 by decide,
                show (22 : ℕ) ≠ 18 by decide, show (22 : ℕ) ≠ 19 by decide,
                show (22 : ℕ) ≠ 40 by decide, show (22 : ℕ) ≠ 41 by decide,
                show (22 : ℕ) ≠ 25 by decide, show (22 : ℕ) ≠ 20 by decide,
                show (22 : ℕ) ≠ 21 by decide, execCatOpSem_eq, haddr', ↓reduceDIte,
                Option.getD_some, s23, hsym_y, Nat.not_lt_zero, Finset.sum_const_zero, pow_zero]
              cases τU ⟨srchVramPos (mFn (enc x).length)
                (sU.tmInPos - 1 - (2 * (enc x).length + 1)), haddr'⟩ <;> rfl
            · dsimp only [M] at hop; rw [pspaceSearchMachine_stepOp] at hop
              have hop_eq : CatOp.readCat (srchVramPos (mFn (enc x).length)
                  (sU.tmInPos - 1 - (2 * (enc x).length + 1))) = op := by
                simpa [hUph, hUn, hUm, hst_ne, hbd', hlt2n', heq2n'] using hop
              subst hop_eq; exact ⟨haddr', (le_of_lt haddr').trans (le_max_right _ _)⟩
            · dsimp only [M]
              simp [pspaceSearchMachine_stepOp, hUph, hUn, hUm, hst_ne, hbd', hlt2n', heq2n']
    exact StepRun.single hstep22.1 (by simp [M, pspaceSearchMachine_halted, hUph])
      (hS_gen sU τU (by simp [hUph]) hUn hUm hUb hUs hUmhi hUbsh hUbst hUblk hUe hUlo
        hUhi hUw0 hUidx hUacc hUpow hUret hUqm hUtm)
      (hS23 23 0 sU.lo (Or.inl rfl) (Nat.zero_le k) hUlo)
      hstep22.2.1 (fun h => absurd h hstep22.2.2)
  -- Phase 23/24: read all `k` work-tape head symbols into `symPack`.
  have h23_loop : ∀ j ≤ k, ∃ loj ≤ Mhi,
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s23 0 sU.lo, τU, []⟩ ⟨s23 j loj, τU, []⟩ (2 * j) Smax Qlen (bW + 1) Pmax := by
    intro j hj
    induction j with
    | zero =>
      exact ⟨sU.lo, hUlo, StepRun.refl (hS23 23 0 sU.lo (Or.inl rfl) (Nat.zero_le k) hUlo)⟩
    | succ j ihj =>
      obtain ⟨loj, hloj, hrunj⟩ := ihj (by omega)
      have hjlt : j < k := by omega
      let tj : Fin k := ⟨j, hjlt⟩
      let pj : Fin W := ⟨headU tj, (hhead_u tj).1⟩
      have hpos_eq : (sU.headPack / W ^ j) % W = pj.val := by
        rw [hUhp]; exact packBase_div_mod (fun t => (hhead_u t).1) tj
      have h2s : 2 * sU.sVal + 1 = W := by rw [hUs]
      have hUm' : sU.m = m := hUm
      have haddr0 : srchVramPos m (2 * m + 2 * (j * W + pj.val)) < cLen :=
        lt_of_lt_of_le (srchVramPos_lt hm_pos (vram_tm_lt_N tj pj 0 (by omega))) hcLen
      have haddr1 : srchVramPos m (2 * m + 2 * (j * W + pj.val) + 1) < cLen :=
        lt_of_lt_of_le (srchVramPos_lt hm_pos (vram_tm_lt_N tj pj 1 (by omega))) hcLen
      set b0 := τU ⟨srchVramPos m (2 * m + 2 * (j * W + pj.val)), haddr0⟩
      set b1 := τU ⟨srchVramPos m (2 * m + 2 * (j * W + pj.val) + 1), haddr1⟩
      have hb0_le : (if b0 then (1 : ℕ) else 0) ≤ Mhi := by split_ifs <;> omega
      obtain ⟨hst1, hnh1, hop1, hne1⟩ := psBF_step23_loop (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τU) (out := []) (s := s23 j loj) rfl (by dsimp [s23]; omega)
        (by simpa [s23, hUm', h2s, hpos_eq] using haddr0)
      have hstep1 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s23 j loj, τU, []⟩ ⟨{ s23 j (if b0 then 1 else 0) with phase := 24 }, τU, []⟩
          1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          rw [hst1]; congr 1; dsimp only [s23]; congr 1
          have hfeq : (⟨srchVramPos sU.m (2 * sU.m + 2 * (j * (2 * sU.sVal + 1) +
                (sU.headPack / W ^ j) % (2 * sU.sVal + 1))),
              by simpa [hUm', h2s, hpos_eq] using haddr0⟩ : Fin cLen) =
              ⟨srchVramPos m (2 * m + 2 * (j * W + pj.val)), haddr0⟩ :=
            Fin.ext (by simp [hUm', h2s, hpos_eq])
          rw [hfeq])
          hnh1 (hS23 23 j loj (Or.inl rfl) (by omega) hloj)
          (hS23 24 j (if b0 then 1 else 0) (Or.inr rfl) (by omega) hb0_le)
          (fun op h => by
            rw [hop1 op h]; simp only [s23, hUm', h2s, hpos_eq]
            exact ⟨haddr0, (le_of_lt haddr0).trans (le_max_right _ _)⟩)
          (fun h => absurd h hne1)
      obtain ⟨hst2, hnh2, hop2, hne2⟩ := psBF_step24 (k := k) (spec := spec) (mFn := mFn)
        (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
        (inp := enc x) (τ := τU) (out := [])
        (s := { s23 j (if b0 then 1 else 0) with phase := 24 })
        rfl (by simpa [s23, hUm', h2s, hpos_eq] using haddr1)
      have hmatch_j : (if b0 then some b1 else none) = cfg.workTapeSymbols tj := by
        have hm1' := hUmatch tj pj
        dsimp only [pj, headU] at hm1'
        rw [(hhead_u tj).2] at hm1'
        exact hm1'
      have hcell_eq : (if (if b0 then (1 : ℕ) else 0) = 0 then 0
          else if (if b1 then (1 : ℕ) else 0) = 0 then 1 else 2) =
          encOptBool (cfg.workTapeSymbols tj) := by
        rw [cellSym_eq_encOptBool, hmatch_j]
      have hsum_step :
          (∑ t : Fin k, if t.val < j then encOptBool (cfg.workTapeSymbols t) * 3 ^ t.val
            else 0) +
            encOptBool (cfg.workTapeSymbols tj) * 3 ^ j =
          ∑ t : Fin k, if t.val < j + 1 then encOptBool (cfg.workTapeSymbols t) * 3 ^ t.val
            else 0 := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun t : Fin k => if t.val < j + 1 then encOptBool (cfg.workTapeSymbols t) * 3 ^ t.val
            else 0) (Finset.mem_univ tj)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun t : Fin k => if t.val < j then encOptBool (cfg.workTapeSymbols t) * 3 ^ t.val
            else 0) (Finset.mem_univ tj)
        have hrest : ∑ t ∈ Finset.univ.erase tj,
            (if t.val < j + 1 then encOptBool (cfg.workTapeSymbols t) * 3 ^ t.val else 0) =
            ∑ t ∈ Finset.univ.erase tj,
            (if t.val < j then encOptBool (cfg.workTapeSymbols t) * 3 ^ t.val else 0) :=
          Finset.sum_congr rfl fun t ht => by
            have hne : t.val ≠ j := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
            have hiff : t.val < j + 1 ↔ t.val < j := by omega
            simp [hiff]
        rw [← h1, ← h2, hrest]; simp [tj]; omega
      have hstep2 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨{ s23 j (if b0 then 1 else 0) with phase := 24 }, τU, []⟩
          ⟨s23 (j + 1) (if b0 then 1 else 0), τU, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
        StepRun.single (by
          rw [hst2]; congr 1; dsimp only [s23]; congr 1
          · rw [pow_succ']
          · have hfeq : (⟨srchVramPos sU.m (2 * sU.m + 2 * (j * (2 * sU.sVal + 1) +
                  (sU.headPack / W ^ j) % (2 * sU.sVal + 1)) + 1),
                by simpa [hUm', h2s, hpos_eq] using haddr1⟩ : Fin cLen) =
                ⟨srchVramPos m (2 * m + 2 * (j * W + pj.val) + 1), haddr1⟩ :=
              Fin.ext (by simp [hUm', h2s, hpos_eq])
            rw [hfeq, hcell_eq, hsum_step]
          · rw [h2s, pow_succ])
          hnh2 (hS23 24 j (if b0 then 1 else 0) (Or.inr rfl) (by omega) hb0_le)
          (hS23 23 (j + 1) (if b0 then 1 else 0) (Or.inl rfl) hj hb0_le)
          (fun op h => by
            rw [hop2 op h]; simp only [s23, hUm', h2s, hpos_eq]
            exact ⟨haddr1, (le_of_lt haddr1).trans (le_max_right _ _)⟩)
          (fun h => absurd h hne2)
      exact ⟨if b0 then 1 else 0, hb0_le,
        by simpa [Nat.mul_succ, Nat.add_assoc] using (hrunj.trans hstep1).trans hstep2⟩
  obtain ⟨lok, hlok, hrun23⟩ := h23_loop k le_rfl
  -- Phase 23 exit -> Phase 28 (apply transition lookup).
  have hsym_full : (s23 k lok).symPack =
      packBase 3 (fun t => encOptBool (cfg.workTapeSymbols t)) := by
    dsimp only [s23]; dsimp only [packBase_eq]
    exact Finset.sum_congr rfl fun t _ => by simp [t.isLt]
  obtain ⟨hspSt, hspIn, hspOut, hspW, hspD⟩ :=
    pspaceTmSpecOf_spec tm eSt q cfg.inputSymbol cfg.workTapeSymbols
  let wCode (t : Fin k) : ℕ := encOptOptBool (act.workTapes t).1
  let dCode (t : Fin k) : ℕ := encSign (act.workTapes t).2
  let headMix (j : ℕ) (t : Fin k) : ℕ := if t.val < j then headU1 t else headU t
  let s28 (j : ℕ) : PspaceSrchSt :=
    { s23 k lok with
      phase := 28,
      tmSt := stCode1,
      tmInPos := (tm.runFrom (tm.initCfg inp) (u + 1)).inputPos.val,
      tmOut := encTmOut (tm.runFrom (tm.initCfg inp) (u + 1)).output,
      headPack := packBase W (headMix j),
      wPack := packBase 4 wCode / 4 ^ j,
      dPack := packBase 3 dCode / 3 ^ j,
      tIdx := j,
      powW := W ^ j }
  have hst_le : stCode1 ≤ Bmax := by
    dsimp only [stCode1]; cases (tm.runFrom (tm.initCfg inp) (u + 1)).state with
    | none => exact hnSt_le_B
    | some q' => exact (eSt q').isLt.le.trans (hnSt_eq ▸ hnSt_le_B)
  have hin_le : (tm.runFrom (tm.initCfg inp) (u + 1)).inputPos.val ≤ Bmax := by
    have hlt : (tm.runFrom (tm.initCfg inp) (u + 1)).inputPos.val < 2 * n + 1 + m + 2 :=
      hinp_len ▸ (tm.runFrom (tm.initCfg inp) (u + 1)).inputPos.isLt
    omega
  have hout_le : encTmOut (tm.runFrom (tm.initCfg inp) (u + 1)).output ≤ Bmax :=
    (encTmOut_le_three _).trans (by omega)
  have hS28 : ∀ (ph j : ℕ) (τ' : Fin cLen → Bool), (ph = 28 ∨ ph = 29 ∨ ph = 22) → j ≤ k →
      (encPspaceSrchSt { s28 j with phase := ph }).length ≤ Smax ∧
      (encSearchQSt (M.qInit ({ s28 j with phase := ph }, 0))).length ≤ Smax := by
    intro ph j τ' hph' hj
    have hhp_le : packBase W (headMix j) ≤ Bmax :=
      (packBase_lt fun t => by
        dsimp only [headMix]; split_ifs
        · exact (hhead_u1 t).1
        · exact (hhead_u t).1).le.trans hWk_le_B
    have hwp_le : packBase 4 wCode / 4 ^ j ≤ Bmax :=
      ((Nat.div_le_self _ _).trans
        (packBase_lt fun t => encOptOptBool_lt_four _).le).trans h4k_le_B
    have hdp_le : packBase 3 dCode / 3 ^ j ≤ Bmax :=
      ((Nat.div_le_self _ _).trans
        (packBase_lt fun t => encSign_lt_three _).le).trans h3k_le_B
    exact hS_gen { s28 j with phase := ph } τ'
      (by rcases hph' with rfl | rfl | rfl <;> simp)
      hUn hUm hUb hUs hUmhi hUbsh hUbst hUblk hUe hlok hUhi hUw0 hUidx hUacc
      h3k_le_B hUret hUqm
      ⟨hUtm.1, hUtm.2.1, hst_le, hin_le, hout_le,
        (encOptBool_lt_three _).le.trans (by omega), hhp_le,
        (hsym_lt k le_rfl).le.trans h3k_le_B, hwp_le, hdp_le,
        (Nat.pow_le_pow_right hW_pos hj).trans hWk_le_B, hj.trans hk_le_B⟩
  have h23_28 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
      ⟨s23 k lok, τU, []⟩ ⟨s28 0, τU, []⟩ 1 Smax Qlen (bW + 1) Pmax := by
    obtain ⟨hst, hnh, hop, hne'⟩ := psBF_step23_exit (k := k) (spec := spec) (mFn := mFn)
      (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
      (inp := enc x) (τ := τU) (out := []) (s := s23 k lok) rfl (by dsimp [s23]; omega)
    have hkey_eq : ((s23 k lok).tmSt * 3 + (s23 k lok).inSym) * 3 ^ k + (s23 k lok).symPack =
        ((eSt q).val * 3 + encOptBool cfg.inputSymbol) * 3 ^ k +
          packBase 3 (fun t => encOptBool (cfg.workTapeSymbols t)) := by
      rw [hsym_full]; simp [s23, hUst]
    have hst_next : spec.trNextSt (((s23 k lok).tmSt * 3 + (s23 k lok).inSym) * 3 ^ k +
        (s23 k lok).symPack) = stCode1 := by
      rw [hkey_eq, hspSt]; dsimp only [stCode1]; rw [hcfg_next]; rfl
    have hin_next : moveInPosNat (2 * (s23 k lok).n + 1 + (s23 k lok).m) (s23 k lok).tmInPos
        (spec.trInDir (((s23 k lok).tmSt * 3 + (s23 k lok).inSym) * 3 ^ k +
          (s23 k lok).symPack)) = (tm.runFrom (tm.initCfg inp) (u + 1)).inputPos.val := by
      rw [hkey_eq, hspIn, hcfg_next]; dsimp only [s23, act]
      rw [hUn, hUm, hUin, ← hinp_len, moveInPosNat_eq]; rfl
    have hout_next : updateTmOut (s23 k lok).tmOut
        (spec.trOut (((s23 k lok).tmSt * 3 + (s23 k lok).inSym) * 3 ^ k +
          (s23 k lok).symPack)) =
        encTmOut (tm.runFrom (tm.initCfg inp) (u + 1)).output := by
      rw [hkey_eq, hspOut, hcfg_next]; dsimp only [s23, act]
      rw [hUout, updateTmOut_eq]; rfl
    have hwp_next : spec.trWritePack (((s23 k lok).tmSt * 3 + (s23 k lok).inSym) * 3 ^ k +
        (s23 k lok).symPack) = packBase 4 wCode / 4 ^ 0 := by
      rw [hkey_eq, hspW, pow_zero, Nat.div_one]
    have hdp_next : spec.trDirPack (((s23 k lok).tmSt * 3 + (s23 k lok).inSym) * 3 ^ k +
        (s23 k lok).symPack) = packBase 3 dCode / 3 ^ 0 := by
      rw [hkey_eq, hspD, pow_zero, Nat.div_one]
    have hhp_0 : (s23 k lok).headPack = packBase W (headMix 0) := by
      dsimp only [s23]; rw [hUhp]; congr 1
    exact StepRun.single (by
      rw [hst]; congr 1; dsimp only [s28]
      simp only [hst_next, hin_next, hout_next, hwp_next, hdp_next, hhp_0, pow_zero])
      hnh (hS23 23 k lok (Or.inl rfl) le_rfl hlok) (hS28 28 0 τU (Or.inl rfl) (Nat.zero_le k))
      (fun op h => by rw [hop op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne')
  -- Phase 28/29: write updated cells & advance heads for `tIdx = 0 .. k - 1`.
  have h28_loop : ∀ j ≤ k, ∃ τj : Fin cLen → Bool,
      CompInvN N {z : Fin m → Bool | R (x, List.ofFn z)} (wSpec.wIn x) τ₀ N τj eArr ∧
      (∀ v (hv : v < 2 * m),
        τj ⟨srchVramPos m v,
          lt_of_lt_of_le (srchVramPos_lt hm_pos (by change v < 2 * m + 2 * k * W; omega)) hcLen⟩ =
        τ ⟨srchVramPos m v,
          lt_of_lt_of_le (srchVramPos_lt hm_pos (by change v < 2 * m + 2 * k * W; omega)) hcLen⟩) ∧
      (∀ (t : Fin k) (p : Fin W),
        let idx0 := 2 * m + 2 * (t.val * W + p.val)
        let h0 : srchVramPos m idx0 < cLen :=
          lt_of_lt_of_le (srchVramPos_lt hm_pos (vram_tm_lt_N t p 0 (by omega))) hcLen
        let h1 : srchVramPos m (idx0 + 1) < cLen :=
          lt_of_lt_of_le (srchVramPos_lt hm_pos (vram_tm_lt_N t p 1 (by omega))) hcLen
        (if τj ⟨srchVramPos m idx0, h0⟩ then some (τj ⟨srchVramPos m (idx0 + 1), h1⟩)
         else none) =
        (if t.val < j then (tm.runFrom (tm.initCfg inp) (u + 1)).workTapes t
         else cfg.workTapes t) ((p.val : ℤ) - (sVal : ℤ))) ∧
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s28 0, τU, []⟩ ⟨s28 j, τj, []⟩ (2 * j) Smax Qlen (bW + 1) Pmax := by
    intro j hj
    induction j with
    | zero =>
      exact ⟨τU, hUinv, hUv, fun t p => by simpa using hUmatch t p,
        StepRun.refl (hS28 28 0 τU (Or.inl rfl) (Nat.zero_le k))⟩
    | succ j ihj =>
      obtain ⟨τj, hinvj, hvj, hmatchj, hrunj⟩ := ihj (by omega)
      have hjlt : j < k := by omega
      let tj : Fin k := ⟨j, hjlt⟩
      let pj : Fin W := ⟨headU tj, (hhead_u tj).1⟩
      have hpos_eq : (packBase W (headMix j) / W ^ j) % W = pj.val := by
        rw [packBase_div_mod (fun t => by
          dsimp only [headMix]; split_ifs
          · exact (hhead_u1 t).1
          · exact (hhead_u t).1) tj]
        simp [headMix, tj, pj]
      have hwc_eq : (packBase 4 wCode / 4 ^ j) % 4 = wCode tj :=
        packBase_div_mod (fun t => encOptOptBool_lt_four _) tj
      have hdc_eq : (packBase 3 dCode / 3 ^ j) % 3 = dCode tj :=
        packBase_div_mod (fun t => encSign_lt_three _) tj
      have hnewPos_eq : (if dCode tj = 0 then pj.val - 1 else if dCode tj = 2 then pj.val + 1
          else pj.val) = headU1 tj := by
        have hnext_pos : (tm.runFrom (tm.initCfg inp) (u + 1)).workTapePos tj =
            cfg.workTapePos tj + ((act.workTapes tj).2.cast : ℤ) := by
          rw [hcfg_next]; rfl
        have hcur_b := (hhead_u tj).2
        have hnxt_b := (hhead_u1 tj).2
        have hcur_l := (hhead_u tj).1
        have hnxt_l := (hhead_u1 tj).1
        cases hd : (act.workTapes tj).2 with
        | neg =>
          have : dCode tj = 0 := by dsimp only [dCode]; rw [hd]; exact encSign_neg
          have hc : (SignType.neg.cast : ℤ) = -1 := rfl
          rw [hd, hc] at hnext_pos; simp only [this, ↓reduceIte]
          dsimp only [pj, headU, headU1] at *; omega
        | zero =>
          have : dCode tj = 1 := by dsimp only [dCode]; rw [hd]; exact encSign_zero
          have hc : (SignType.zero.cast : ℤ) = 0 := rfl
          rw [hd, hc] at hnext_pos; simp only [this, show (1 : ℕ) ≠ 0 by decide,
            show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]; dsimp only [pj, headU, headU1] at *; omega
        | pos =>
          have : dCode tj = 2 := by dsimp only [dCode]; rw [hd]; exact encSign_pos
          have hc : (SignType.pos.cast : ℤ) = 1 := rfl
          rw [hd, hc] at hnext_pos; simp only [this, show (2 : ℕ) ≠ 0 by decide,
            ↓reduceIte]; dsimp only [pj, headU, headU1] at *; omega
      have hhp_upd : packBase W (headMix j) - pj.val * W ^ j + headU1 tj * W ^ j =
          packBase W (headMix (j + 1)) := by
        have h1 : headMix j tj = pj.val := by simp [headMix, tj, pj]
        rw [← h1, packBase_update (headMix j) tj (headU1 tj)]
        congr 1; funext t
        by_cases ht : t = tj
        · subst ht; simp [headMix, tj]
        · have hne : t.val ≠ j := fun h => ht (Fin.ext h)
          have hiff : t.val < j + 1 ↔ t.val < j := by omega
          rw [Function.update_of_ne ht]; simp [headMix, hiff]
      have hidx0_lt : 2 * m + 2 * (j * W + pj.val) < N := vram_tm_lt_N tj pj 0 (by omega)
      have hidx1_lt : 2 * m + 2 * (j * W + pj.val) + 1 < N := vram_tm_lt_N tj pj 1 (by omega)
      have haddr0 : srchVramPos m (2 * m + 2 * (j * W + pj.val)) < cLen :=
        lt_of_lt_of_le (srchVramPos_lt hm_pos hidx0_lt) hcLen
      have haddr1 : srchVramPos m (2 * m + 2 * (j * W + pj.val) + 1) < cLen :=
        lt_of_lt_of_le (srchVramPos_lt hm_pos hidx1_lt) hcLen
      let τa : Fin cLen → Bool :=
        if wCode tj = 0 then τj
        else Function.update τj ⟨srchVramPos m (2 * m + 2 * (j * W + pj.val)), haddr0⟩
          (decide (2 ≤ wCode tj))
      let τb : Fin cLen → Bool :=
        if wCode tj = 0 then τa
        else Function.update τa ⟨srchVramPos m (2 * m + 2 * (j * W + pj.val) + 1), haddr1⟩
          (decide (wCode tj = 3))
      have h2s : 2 * sU.sVal + 1 = W := by rw [hUs]
      have hUm' : sU.m = m := hUm
      have hstep1 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨s28 j, τj, []⟩ ⟨{ s28 j with phase := 29 }, τa, []⟩ 1 Smax Qlen (bW + 1) Pmax := by
        refine StepRun.single ?_ (by simp [M, pspaceSearchMachine_halted, s28])
          (hS28 28 j τj (Or.inl rfl) (by omega))
          (hS28 29 j τa (Or.inr (Or.inl rfl)) (by omega))
          (fun op hop => ?_) (fun hnone => ?_)
        · unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
          by_cases hw0 : wCode tj = 0
          · simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next,
              s28, hjlt, hwc_eq, hw0, τa, execCatOpSem_eq]
          · simp [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp, pspaceSearchMachine_next,
              s28, s23, hUm', h2s, hjlt, hpos_eq, hwc_eq, hw0, τa, execCatOpSem_eq, haddr0]
        · dsimp only [M] at hop; rw [pspaceSearchMachine_stepOp] at hop
          by_cases hw0 : wCode tj = 0
          · have hop_eq : CatOp.nop = op := by simpa [s28, hjlt, hwc_eq, hw0] using hop
            subst hop_eq; exact ⟨trivial, Nat.zero_le _⟩
          · have hop_eq : CatOp.writeCat (srchVramPos m (2 * m + 2 * (j * W + pj.val)))
                (decide (2 ≤ wCode tj)) = op := by
              simpa [s28, s23, hUm', h2s, hjlt, hpos_eq, hwc_eq, hw0] using hop
            subst hop_eq; exact ⟨haddr0, (le_of_lt haddr0).trans (le_max_right _ _)⟩
        · dsimp only [M] at hnone; rw [pspaceSearchMachine_stepOp] at hnone
          by_cases hw0 : wCode tj = 0 <;>
            simp [s28, hjlt, hwc_eq, hw0] at hnone
      have hstep2 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
          ⟨{ s28 j with phase := 29 }, τa, []⟩ ⟨s28 (j + 1), τb, []⟩
          1 Smax Qlen (bW + 1) Pmax := by
        refine StepRun.single ?_ (by simp [M, pspaceSearchMachine_halted, s28])
          (hS28 29 j τa (Or.inr (Or.inl rfl)) (by omega))
          (hS28 28 (j + 1) τb (Or.inl rfl) hj)
          (fun op hop => ?_) (fun hnone => ?_)
        · unfold M; dsimp only [CatalyticImplicitOracleMachine.step_eq]
          by_cases hw0 : wCode tj = 0
          · simp only [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp,
              pspaceSearchMachine_next, s28, s23, h2s, hpos_eq, hwc_eq, hdc_eq, hw0, τb,
              hnewPos_eq,
              hhp_upd, Nat.div_div_eq_div_mul, ← pow_succ, execCatOpSem_eq,
              show (29 : ℕ) ≠ 99 by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
              show (29 : ℕ) ≠ 0 by decide, show (29 : ℕ) ≠ 1 by decide,
              show (29 : ℕ) ≠ 2 by decide, show (29 : ℕ) ≠ 3 by decide,
              show (29 : ℕ) ≠ 4 by decide, show (29 : ℕ) ≠ 5 by decide,
              show (29 : ℕ) ≠ 6 by decide, show (29 : ℕ) ≠ 7 by decide,
              show (29 : ℕ) ≠ 8 by decide, show (29 : ℕ) ≠ 9 by decide,
              show (29 : ℕ) ≠ 10 by decide, show (29 : ℕ) ≠ 11 by decide,
              show (29 : ℕ) ≠ 12 by decide, show (29 : ℕ) ≠ 13 by decide,
              show (29 : ℕ) ≠ 14 by decide, show (29 : ℕ) ≠ 15 by decide,
              show (29 : ℕ) ≠ 16 by decide, show (29 : ℕ) ≠ 17 by decide,
              show (29 : ℕ) ≠ 18 by decide, show (29 : ℕ) ≠ 19 by decide,
              show (29 : ℕ) ≠ 40 by decide, show (29 : ℕ) ≠ 41 by decide,
              show (29 : ℕ) ≠ 25 by decide, show (29 : ℕ) ≠ 20 by decide,
              show (29 : ℕ) ≠ 21 by decide, show (29 : ℕ) ≠ 22 by decide,
              show (29 : ℕ) ≠ 23 by decide, show (29 : ℕ) ≠ 24 by decide,
              show (29 : ℕ) ≠ 28 by decide]
          · simp only [pspaceSearchMachine_halted, pspaceSearchMachine_stepOp,
              pspaceSearchMachine_next, s28, s23, hUm', h2s, hpos_eq, hwc_eq, hdc_eq, hw0, τb,
              hnewPos_eq,
              hhp_upd, Nat.div_div_eq_div_mul, ← pow_succ, execCatOpSem_eq, haddr1, ↓reduceDIte,
              show (29 : ℕ) ≠ 99 by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
              show (29 : ℕ) ≠ 0 by decide, show (29 : ℕ) ≠ 1 by decide,
              show (29 : ℕ) ≠ 2 by decide, show (29 : ℕ) ≠ 3 by decide,
              show (29 : ℕ) ≠ 4 by decide, show (29 : ℕ) ≠ 5 by decide,
              show (29 : ℕ) ≠ 6 by decide, show (29 : ℕ) ≠ 7 by decide,
              show (29 : ℕ) ≠ 8 by decide, show (29 : ℕ) ≠ 9 by decide,
              show (29 : ℕ) ≠ 10 by decide, show (29 : ℕ) ≠ 11 by decide,
              show (29 : ℕ) ≠ 12 by decide, show (29 : ℕ) ≠ 13 by decide,
              show (29 : ℕ) ≠ 14 by decide, show (29 : ℕ) ≠ 15 by decide,
              show (29 : ℕ) ≠ 16 by decide, show (29 : ℕ) ≠ 17 by decide,
              show (29 : ℕ) ≠ 18 by decide, show (29 : ℕ) ≠ 19 by decide,
              show (29 : ℕ) ≠ 40 by decide, show (29 : ℕ) ≠ 41 by decide,
              show (29 : ℕ) ≠ 25 by decide, show (29 : ℕ) ≠ 20 by decide,
              show (29 : ℕ) ≠ 21 by decide, show (29 : ℕ) ≠ 22 by decide,
              show (29 : ℕ) ≠ 23 by decide, show (29 : ℕ) ≠ 24 by decide,
              show (29 : ℕ) ≠ 28 by decide]
        · dsimp only [M] at hop; rw [pspaceSearchMachine_stepOp] at hop
          by_cases hw0 : wCode tj = 0
          · have hop_eq : CatOp.nop = op := by simpa [s28, hwc_eq, hw0] using hop
            subst hop_eq; exact ⟨trivial, Nat.zero_le _⟩
          · have hop_eq : CatOp.writeCat (srchVramPos m (2 * m + 2 * (j * W + pj.val) + 1))
                (decide (wCode tj = 3)) = op := by
              simpa [s28, s23, hUm', h2s, hpos_eq, hwc_eq, hw0] using hop
            subst hop_eq; exact ⟨haddr1, (le_of_lt haddr1).trans (le_max_right _ _)⟩
        · dsimp only [M] at hnone; rw [pspaceSearchMachine_stepOp] at hnone
          by_cases hw0 : wCode tj = 0 <;> simp [s28, hwc_eq, hw0] at hnone
      have hinv_b : CompInvN N {z : Fin m → Bool | R (x, List.ofFn z)} (wSpec.wIn x) τ₀ N τb
          eArr := by
        by_cases hw0 : wCode tj = 0
        · simpa [τb, τa, hw0] using hinvj
        · simp only [τb, τa, hw0, ↓reduceIte]
          exact compInvN_update_vram hm_pos
            (compInvN_update_vram hm_pos hinvj _ hidx0_lt haddr0 _) _ hidx1_lt haddr1 _
      have hv_b : ∀ v (hv : v < 2 * m),
          τb ⟨srchVramPos m v,
            lt_of_lt_of_le (srchVramPos_lt hm_pos (by change v < 2 * m + 2 * k * W; omega)) hcLen⟩ =
          τ ⟨srchVramPos m v,
            lt_of_lt_of_le (srchVramPos_lt hm_pos (by change v < 2 * m + 2 * k * W; omega))
              hcLen⟩ := by
        intro v hv
        by_cases hw0 : wCode tj = 0
        · simp only [τb, τa, hw0, ↓reduceIte]; exact hvj v hv
        · simp only [τb, τa, hw0, ↓reduceIte]
          have hne1 : (⟨srchVramPos m v,
              lt_of_lt_of_le (srchVramPos_lt hm_pos (by change v < 2 * m + 2 * k * W; omega))
                hcLen⟩ : Fin cLen) ≠ ⟨srchVramPos m (2 * m + 2 * (j * W + pj.val) + 1), haddr1⟩ :=
            fun h => vram_pos_ne hm_pos (by omega) (congrArg Fin.val h)
          have hne0 : (⟨srchVramPos m v,
              lt_of_lt_of_le (srchVramPos_lt hm_pos (by change v < 2 * m + 2 * k * W; omega))
                hcLen⟩ : Fin cLen) ≠ ⟨srchVramPos m (2 * m + 2 * (j * W + pj.val)), haddr0⟩ :=
            fun h => vram_pos_ne hm_pos (by omega) (congrArg Fin.val h)
          rw [Function.update_of_ne hne1, Function.update_of_ne hne0]; exact hvj v hv
      have hmatch_b : ∀ (t : Fin k) (p : Fin W),
          let idx0 := 2 * m + 2 * (t.val * W + p.val)
          let h0 : srchVramPos m idx0 < cLen :=
            lt_of_lt_of_le (srchVramPos_lt hm_pos (vram_tm_lt_N t p 0 (by omega))) hcLen
          let h1 : srchVramPos m (idx0 + 1) < cLen :=
            lt_of_lt_of_le (srchVramPos_lt hm_pos (vram_tm_lt_N t p 1 (by omega))) hcLen
          (if τb ⟨srchVramPos m idx0, h0⟩ then some (τb ⟨srchVramPos m (idx0 + 1), h1⟩)
           else none) =
          (if t.val < j + 1 then (tm.runFrom (tm.initCfg inp) (u + 1)).workTapes t
           else cfg.workTapes t) ((p.val : ℤ) - (sVal : ℤ)) := by
        intro t p
        dsimp only
        by_cases htp : t = tj ∧ p = pj
        · rcases htp with ⟨rfl, rfl⟩
          have hwt_next : (tm.runFrom (tm.initCfg inp) (u + 1)).workTapes tj
              ((pj.val : ℤ) - (sVal : ℤ)) =
              match (act.workTapes tj).1 with
              | none => cfg.workTapes tj ((pj.val : ℤ) - (sVal : ℤ))
              | some sym => sym := by
            rw [hcfg_next, Action.apply_workTapes]; dsimp only
            cases (act.workTapes tj).1 with
            | none => rfl
            | some sym => simp only [pj, headU, (hhead_u tj).2, Function.update_self]
          simp only [tj, Nat.lt_succ_self, ↓reduceIte, hwt_next]
          cases hsym : (act.workTapes tj).1 with
          | none =>
            have hw0 : wCode tj = 0 := by simp [wCode, hsym, encOptOptBool_none]
            simp only [τb, τa, hw0, ↓reduceIte]
            simpa [tj] using hmatchj tj pj
          | some o =>
            have hne_pair : (⟨srchVramPos m (2 * m + 2 * (j * W + pj.val)), haddr0⟩ :
                Fin cLen) ≠ ⟨srchVramPos m (2 * m + 2 * (j * W + pj.val) + 1), haddr1⟩ :=
              fun h => vram_pos_ne hm_pos (by omega) (congrArg Fin.val h)
            cases o with
            | none =>
              have hw1 : wCode tj = 1 := by simp [wCode, hsym, encOptOptBool_some_none]
              simp [τb, τa, hw1, Function.update_of_ne hne_pair]
            | some b =>
              cases b with
              | false =>
                have hw2 : wCode tj = 2 := by simp [wCode, hsym, encOptOptBool_some_some_false]
                simp [τb, τa, hw2, Function.update_of_ne hne_pair]
              | true =>
                have hw3 : wCode tj = 3 := by simp [wCode, hsym, encOptOptBool_some_some_true]
                simp [τb, τa, hw3, Function.update_of_ne hne_pair]
        · have hpair_ne : t.val * W + p.val ≠ j * W + pj.val := by
            intro heq
            have hq : t.val = j := by
              have h1 : (t.val * W + p.val) / W = t.val := by
                rw [mul_comm t.val W, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt p.isLt, add_zero]
              have h2 : (j * W + pj.val) / W = j := by
                rw [mul_comm j W, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt pj.isLt, add_zero]
              rw [← h1, ← h2, heq]
            have hr : p.val = pj.val := by
              have h1 : (t.val * W + p.val) % W = p.val := by
                rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.isLt]
              have h2 : (j * W + pj.val) % W = pj.val := by
                rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt pj.isLt]
              rw [← h1, ← h2, heq]
            exact htp ⟨Fin.ext hq, Fin.ext hr⟩
          have htau0 : τb ⟨srchVramPos m (2 * m + 2 * (t.val * W + p.val)),
                lt_of_lt_of_le (srchVramPos_lt hm_pos (vram_tm_lt_N t p 0 (by omega))) hcLen⟩ =
              τj ⟨srchVramPos m (2 * m + 2 * (t.val * W + p.val)),
                lt_of_lt_of_le (srchVramPos_lt hm_pos (vram_tm_lt_N t p 0 (by omega))) hcLen⟩ := by
            by_cases hw0 : wCode tj = 0
            · simp [τb, τa, hw0]
            · simp only [τb, τa, hw0, ↓reduceIte]
              rw [Function.update_of_ne (fun h =>
                    vram_pos_ne hm_pos (by omega) (congrArg Fin.val h)),
                  Function.update_of_ne (fun h =>
                    vram_pos_ne hm_pos (by omega) (congrArg Fin.val h))]
          have htau1 : τb ⟨srchVramPos m (2 * m + 2 * (t.val * W + p.val) + 1),
                lt_of_lt_of_le (srchVramPos_lt hm_pos (vram_tm_lt_N t p 1 (by omega))) hcLen⟩ =
              τj ⟨srchVramPos m (2 * m + 2 * (t.val * W + p.val) + 1),
                lt_of_lt_of_le (srchVramPos_lt hm_pos (vram_tm_lt_N t p 1 (by omega))) hcLen⟩ := by
            by_cases hw0 : wCode tj = 0
            · simp [τb, τa, hw0]
            · simp only [τb, τa, hw0, ↓reduceIte]
              rw [Function.update_of_ne (fun h =>
                    vram_pos_ne hm_pos (by omega) (congrArg Fin.val h)),
                  Function.update_of_ne (fun h =>
                    vram_pos_ne hm_pos (by omega) (congrArg Fin.val h))]
          rw [htau0, htau1, hmatchj t p]
          by_cases hteq : t = tj
          · subst hteq
            have hp_ne : p ≠ pj := fun h => htp ⟨rfl, h⟩
            have hz_ne : (p.val : ℤ) - (sVal : ℤ) ≠ cfg.workTapePos tj := by
              rw [← (hhead_u tj).2]
              intro hz; exact hp_ne (Fin.ext (by dsimp only [pj, headU]; omega))
            simp only [tj, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte]
            rw [hcfg_next, Action.apply_workTapes]; dsimp only
            cases (act.workTapes tj).1 with
            | none => rfl
            | some sym => dsimp only; exact (Function.update_of_ne hz_ne _ _).symm
          · have hne : t.val ≠ j := fun h => hteq (Fin.ext h)
            have hiff : t.val < j + 1 ↔ t.val < j := by omega
            simp [hiff]
      exact ⟨τb, hinv_b, hv_b, hmatch_b,
        by simpa [Nat.mul_succ, Nat.add_assoc] using (hrunj.trans hstep1).trans hstep2⟩
  obtain ⟨τNext, hinvNext, hvNext, hmatchNext, hrun28⟩ := h28_loop k le_rfl
  obtain ⟨hst28e, hnh28e, hop28e, hne28e⟩ := psBF_step28_exit (k := k) (spec := spec)
    (mFn := mFn) (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
    (inp := enc x) (τ := τNext) (out := []) (s := s28 k) rfl (by dsimp [s28]; omega)
  have h28_22 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
      ⟨s28 k, τNext, []⟩ ⟨{ s28 k with phase := 22 }, τNext, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
    StepRun.single hst28e hnh28e (hS28 28 k τNext (Or.inl rfl) le_rfl)
      (hS28 22 k τNext (Or.inr (Or.inr rfl)) le_rfl)
      (fun op h => by rw [hop28e op h]; exact ⟨trivial, Nat.zero_le _⟩)
      (fun h => absurd h hne28e)
  have hhp_next : ({ s28 k with phase := 22 }).headPack = packBase W headU1 := by
    dsimp only [s28]; congr 1; funext t; simp [headMix, t.isLt]
  have htm_next : PspaceTmRegsLe { s28 k with phase := 22 } Bmax := by
    refine ⟨hUtm.1, hUtm.2.1, hst_le, hin_le, hout_le,
      (encOptBool_lt_three _).le.trans (by omega), ?_,
      (hsym_lt k le_rfl).le.trans h3k_le_B,
      ((Nat.div_le_self _ _).trans
        (packBase_lt fun t => encOptOptBool_lt_four _).le).trans h4k_le_B,
      ((Nat.div_le_self _ _).trans
        (packBase_lt fun t => encSign_lt_three _).le).trans h3k_le_B,
      hWk_le_B, hk_le_B⟩
    exact (packBase_lt fun t => by
      dsimp only [headMix]; split_ifs
      · exact (hhead_u1 t).1
      · exact (hhead_u t).1).le.trans hWk_le_B
  exact ⟨_, { s28 k with phase := 22 }, τNext, rfl, hUn, hUm, hUb, hUs, hUmhi, hUbsh, hUbst,
    hUblk, rfl, hlok, rfl, rfl, rfl, rfl, h3k_le_B, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hhp_next,
    htm_next, hinvNext, hvNext, fun t p => by simpa [t.isLt] using hmatchNext t p,
    (((h22_23.trans hrun23).trans h23_28).trans hrun28).trans h28_22⟩

/-- Simulates the deterministic `k`-tape `PSPACE` verifier `tm` on `frame (enc x) ++ List.ofFn y`
inside VRAM bits `2 * m .. 2 * m + 2 * k * (2 * s + 1) - 1`, from `phase 20` (`idx = 0`) to
`phase 30`, preserving `CompInvN N` and VRAM bits `0 .. 2 * m - 1`. -/
theorem pspace_run_tm {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (eSt : State ≃ Fin (Nat.card State))
    {mFn bInFn sFn : ℕ → ℕ} (hm : Monotone mFn) (hb : Monotone bInFn)
    (wSpec : InputWeightSpec α enc mFn bInFn) (R : α × List Bool → Prop)
    (x : α) {cLen : ℕ}
    (hcLen : pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length) *
      srchBlockLen (mFn (enc x).length) ≤ cLen)
    (τ₀ τ : Fin cLen → Bool) (eArr : ℕ → ℕ)
    (hm_pos : 0 < mFn (enc x).length)
    (y : Fin (mFn (enc x).length) → Bool)
    (hvy : ∀ i : Fin (mFn (enc x).length),
      τ ⟨srchVramPos (mFn (enc x).length) i.val,
        lt_of_lt_of_le (srchVramPos_lt hm_pos (by unfold pspaceNBlks; omega)) hcLen⟩ = y i)
    (hinv : CompInvN (pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length))
      {z : Fin (mFn (enc x).length) → Bool | R (x, List.ofFn z)} (wSpec.wIn x) τ₀
      (pspaceNBlks k (mFn (enc x).length) (sFn (enc x).length)) τ eArr)
    {outB : Bool} {tLim : ℕ}
    (hcomp : tm.ComputesInTimeAndSpace (encPair enc encBits (x, List.ofFn y)) [outB]
      tLim (sFn (enc x).length))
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
    let N := pspaceNBlks k m (sFn n)
    let Bmax := pspaceBmax k spec.nSt n m bIn (sFn n) cLen
    let Smax := 60 * (Nat.log2 Bmax + 1) + 30
    let Qlen := n + m * bW + bW
    let Pmax := max n cLen
    let M := pspaceSearchMachine k spec mFn bInFn sFn wSpec.bitPos
    let A := WeightedDecisionOracle enc mFn (fun l => srchBFn (mFn l) (bInFn l))
      (fun l => srchBFn (mFn l) (bInFn l)) hm (srchBFn_mono hm hb) (srchBFn_mono hm hb) R
    let qWord := fun s τ' => searchQWord wSpec x s.toQParams τ'
    ∃ (tRun : ℕ) (s30 : PspaceSrchSt) (τ30 : Fin cLen → Bool),
      s30.phase = 30 ∧ s30.n = n ∧ s30.m = m ∧ s30.bIn = bIn ∧ s30.sVal = sFn n ∧
      s30.mhi = 2 ^ srchEHi m bIn ∧ s30.bShiftPow = 2 ^ srchBShift m ∧
      s30.bStep = 2 ^ (bIn + srchBIdx m) ∧ s30.blk = N ∧ s30.e = 0 ∧
      s30.lo ≤ 2 ^ srchEHi m bIn ∧ s30.hi = s20.hi ∧ s30.w0 = s20.w0 ∧
      s30.idx ≤ Bmax ∧ s30.acc = 0 ∧ s30.pow2 ≤ Bmax ∧
      s30.retPhase = s20.retPhase ∧ s30.qMode = s20.qMode ∧
      s30.hasBest = s20.hasBest ∧ s30.bestW = s20.bestW ∧
      s30.tmOut = encTmOut [outB] ∧ PspaceTmRegsLe s30 Bmax ∧
      CompInvN N {z : Fin m → Bool | R (x, List.ofFn z)} (wSpec.wIn x) τ₀ N τ30 eArr ∧
      (∀ v (hv : v < 2 * m),
        τ30 ⟨srchVramPos m v,
          lt_of_lt_of_le (srchVramPos_lt hm_pos
            (by dsimp only [pspaceNBlks_eq]; dsimp only [m, n] at hv ⊢; omega))
            hcLen⟩ =
        τ ⟨srchVramPos m v,
          lt_of_lt_of_le (srchVramPos_lt hm_pos
            (by dsimp only [pspaceNBlks_eq]; dsimp only [m, n] at hv ⊢; omega))
            hcLen⟩) ∧
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s20, τ, []⟩ ⟨s30, τ30, []⟩ tRun Smax Qlen (bW + 1) Pmax := by
  classical
  intro spec n m bIn bW N Bmax Smax Qlen Pmax M A qWord
  set sVal := sFn n
  set W := 2 * sVal + 1
  set Mhi := 2 ^ srchEHi m bIn
  set inp := encPair enc encBits (x, List.ofFn y)
  have hbl_pos : 1 ≤ srchBlockLen m := by
    dsimp only [srchBlockLen_eq, srchBCat_eq, srchBIdx_eq]; exact Nat.mul_pos hm_pos (by omega)
  have hN_le_cLen : N ≤ cLen := (Nat.le_mul_of_pos_right N hbl_pos).trans hcLen
  obtain ⟨tInit, s22, τInit, h22ph, h22n, h22m, h22b, h22s, h22mhi, h22bsh, h22bst, h22blk,
    h22e, h22lo, h22hi, h22w0, h22idx, h22acc, h22pow, h22ret, h22qm, h22hb, h22bw,
    h22st, h22in, h22out, h22hp, h22tm, h22inv, h22v, h22match, hrunInit⟩ :=
    pspace_run_tm_init tm eSt hm hb wSpec R x hcLen τ₀ τ eArr hm_pos y hinv s20
      hph hn1 hm1 hb1 hs1 hmhi1 hbsh1 hbst1 hblk1 he1 hlo1 hhi1 hw01 hidx1 hacc1 hpow1
      hret1 hqm1 htm1
  have hex_halt : ∃ u, (tm.runFrom (tm.initCfg inp) u).state = none := by
    obtain ⟨u, hu, _⟩ := hcomp.1; exact ⟨u, hu⟩
  set u₀ := Nat.find hex_halt
  have hu₀_halt : (tm.runFrom (tm.initCfg inp) u₀).state = none := Nat.find_spec hex_halt
  have hu₀_min : ∀ u < u₀, (tm.runFrom (tm.initCfg inp) u).state ≠ none :=
    fun u hu => Nat.find_min hex_halt hu
  have hu₀_out : (tm.runFrom (tm.initCfg inp) u₀).output = [outB] := by
    obtain ⟨u, hu, hout⟩ := hcomp.1
    rcases le_total u₀ u with hle | hle
    · rw [← hout, tm.runFrom_eq_of_halt _ hle hu₀_halt]
    · rw [tm.runFrom_eq_of_halt _ hle hu, hout]
  have hfits : ∀ u : ℕ, (tm.runFrom (tm.initCfg inp) u).storage.FitsIn (fun _ => sVal) := by
    intro u
    let p := MultiTapeNTM.ComputationPath.ofDeterministic tm inp u
    have hsp : p.space ≤ sVal := hcomp.2.2 p
    have hper : ∀ i : Fin k, p.spaceUsedByTape i ≤ sVal := fun i =>
      (Finset.single_le_sum (fun j _ => Nat.zero_le (p.spaceUsedByTape j))
        (Finset.mem_univ i)).trans hsp
    have hfit := Storage.FitsIn_mono hper p.storage_fitsIn
    simpa [p, MultiTapeTM.computationPath_last_eq_runFrom,
      MultiTapeNTM.ComputationPath.ofDeterministic] using hfit
  let stCode (u : ℕ) : ℕ := match (tm.runFrom (tm.initCfg inp) u).state with
    | none => spec.nSt | some q => (eSt q).val
  have htm_loop : ∀ u ≤ u₀, ∃ (tU : ℕ) (sU : PspaceSrchSt) (τU : Fin cLen → Bool),
      sU.phase = 22 ∧ sU.n = n ∧ sU.m = m ∧ sU.bIn = bIn ∧ sU.sVal = sVal ∧
      sU.mhi = Mhi ∧ sU.bShiftPow = 2 ^ srchBShift m ∧ sU.bStep = 2 ^ (bIn + srchBIdx m) ∧
      sU.blk = N ∧ sU.e ≤ m ∧ sU.lo ≤ Mhi ∧ sU.hi = s20.hi ∧ sU.w0 = s20.w0 ∧
      sU.idx ≤ Bmax ∧ sU.acc ≤ Mhi ∧ sU.pow2 ≤ Bmax ∧
      sU.retPhase = s20.retPhase ∧ sU.qMode = s20.qMode ∧
      sU.hasBest = s20.hasBest ∧ sU.bestW = s20.bestW ∧
      sU.tmSt = stCode u ∧ sU.tmInPos = (tm.runFrom (tm.initCfg inp) u).inputPos.val ∧
      sU.tmOut = encTmOut (tm.runFrom (tm.initCfg inp) u).output ∧
      sU.headPack = packBase W (fun t : Fin k =>
        ((tm.runFrom (tm.initCfg inp) u).workTapePos t + (sVal : ℤ)).toNat) ∧
      PspaceTmRegsLe sU Bmax ∧
      CompInvN N {z : Fin m → Bool | R (x, List.ofFn z)} (wSpec.wIn x) τ₀ N τU eArr ∧
      (∀ v (hv : v < 2 * m),
        τU ⟨srchVramPos m v,
          lt_of_lt_of_le (srchVramPos_lt hm_pos (by change v < 2 * m + 2 * k * W; omega)) hcLen⟩ =
        τ ⟨srchVramPos m v,
          lt_of_lt_of_le (srchVramPos_lt hm_pos (by change v < 2 * m + 2 * k * W; omega)) hcLen⟩) ∧
      TmTapeMatch m sVal (tm.runFrom (tm.initCfg inp) u) τU hcLen hm_pos ∧
      StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
        ⟨s20, τ, []⟩ ⟨sU, τU, []⟩ tU Smax Qlen (bW + 1) Pmax := by
    intro u hu
    induction u with
    | zero =>
      have hst0 : (eSt tm.q₀).val = stCode 0 := by
        simp [stCode, MultiTapeTM.runFrom, MultiTapeNTM.initCfg, Cfg.init]
      exact ⟨tInit, s22, τInit, h22ph, h22n, h22m, h22b, h22s, h22mhi, h22bsh, h22bst, h22blk,
        h22e, h22lo, h22hi, h22w0, h22idx, h22acc, h22pow, h22ret, h22qm, h22hb, h22bw,
        h22st.trans hst0, h22in, h22out, h22hp, h22tm, h22inv, h22v, h22match, hrunInit⟩
    | succ u ih =>
      obtain ⟨tU, sU, τU, hUph, hUn, hUm, hUb, hUs, hUmhi, hUbsh, hUbst, hUblk, hUe, hUlo, hUhi,
        hUw0, hUidx, hUacc, hUpow, hUret, hUqm, hUhb, hUbw, hUst, hUin, hUout, hUhp, hUtm, hUinv,
        hUv, hUmatch, hUrun⟩ := ih (by omega)
      obtain ⟨q, hq_st⟩ := Option.ne_none_iff_exists'.mp (hu₀_min u (by omega))
      have hUst' : sU.tmSt = (eSt q).val := by rw [hUst]; dsimp only [stCode]; rw [hq_st]
      obtain ⟨tStep, sNext, τNext, hNph, hNn, hNm, hNb, hNs, hNmhi, hNbsh, hNbst, hNblk, hNe,
        hNlo, hNhi, hNw0, hNidx, hNacc, hNpow, hNret, hNqm, hNhb, hNbw, hNst, hNin, hNout, hNhp,
        hNtm, hNinv, hNv, hNmatch, hNrun⟩ :=
        pspace_run_tm_step tm eSt hm hb wSpec R x hcLen τ₀ τ τU eArr hm_pos y hvy u q hq_st
          (hfits u) (hfits (u + 1)) sU hUph hUn hUm hUb hUs hUmhi hUbsh hUbst hUblk hUe hUlo
          (hUhi.symm ▸ hhi1) (hUw0.symm ▸ hw01) hUidx hUacc hUpow (hUret.symm ▸ hret1)
          (hUqm.symm ▸ hqm1) hUst' hUin hUout hUhp hUtm hUinv hUv hUmatch
      exact ⟨_, sNext, τNext, hNph, hNn, hNm, hNb, hNs, hNmhi, hNbsh, hNbst, hNblk,
        hNe.symm ▸ hUe, hNlo, hNhi.trans hUhi, hNw0.trans hUw0, hNidx.symm ▸ hUidx,
        hNacc.symm ▸ hUacc, hNpow, hNret.trans hUret, hNqm.trans hUqm, hNhb.trans hUhb,
        hNbw.trans hUbw, hNst, hNin, hNout, hNhp, hNtm, hNinv, hNv, hNmatch, hUrun.trans hNrun⟩
  obtain ⟨tU, sU, τU, hUph, hUn, hUm, hUb, hUs, hUmhi, hUbsh, hUbst, hUblk, hUe, hUlo, hUhi, hUw0,
    hUidx, hUacc, hUpow, hUret, hUqm, hUhb, hUbw, hUst, _, hUout, _, hUtm, hUinv, hUv, _, hUrun⟩ :=
    htm_loop u₀ le_rfl
  have hUst_halt : sU.tmSt = spec.nSt := by rw [hUst]; dsimp only [stCode]; rw [hu₀_halt]
  have hUout_eq : sU.tmOut = encTmOut [outB] := by rw [hUout, hu₀_out]
  obtain ⟨hst22h, hnh22h, hop22h, hne22h⟩ := psBF_step22_halt (k := k) (spec := spec) (mFn := mFn)
    (bInFn := bInFn) (sFn := sFn) (bitPos := wSpec.bitPos) (A := A) (qWord := qWord)
    (inp := enc x) (τ := τU) (out := []) (s := sU) hUph hUst_halt
  let s30 := { sU with phase := 30, e := 0, acc := 0 }
  have hS_exit : ∀ (s' : PspaceSrchSt), (s'.phase = 22 ∨ s'.phase = 30) →
      s'.n = n → s'.m = m → s'.bIn = bIn → s'.sVal = sVal →
      s'.mhi = Mhi → s'.bShiftPow = 2 ^ srchBShift m → s'.bStep = 2 ^ (bIn + srchBIdx m) →
      s'.blk = N → s'.e ≤ m → s'.lo ≤ Mhi → s'.hi ≤ Mhi → s'.w0 ≤ Mhi →
      s'.idx ≤ Bmax → s'.acc ≤ Mhi → s'.pow2 ≤ Bmax → s'.retPhase ≤ 99 → s'.qMode ≤ 5 →
      PspaceTmRegsLe s' Bmax →
      (encPspaceSrchSt s').length ≤ Smax ∧ (encSearchQSt (M.qInit (s', 0))).length ≤ Smax := by
    intro s' hph' hn' hm' hb' hs' hmhi' hbsh' hbst' hblk' he' hlo' hhi' hw0' hidx' hacc' hpow'
      hret' hqm' htm'
    have hph_le : s'.phase ≤ 99 := by rcases hph' with h | h <;> rw [h] <;> decide
    have hv' : s'.toQParams.Valid (enc := enc) (mFn := mFn) (bInFn := bInFn) x cLen :=
      pspace_hv_def x s' hn' hm' hb'
        (by rcases hph' with h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h <;> rw [h] <;> decide)
        (by rcases hph' with h | h <;> rw [h] <;> decide)
    exact pspace_hS_valid (k := k) (spec := spec) (sFn := sFn) wSpec x s' τU hph_le hn' hm' hb' hs'
      hmhi'.le hbsh'.le hbst'.le (hblk'.symm ▸ hN_le_cLen) he' hlo' hhi' hw0' hidx' hacc' hpow'
      hret' hqm' htm' hv'
  have h22_30 : StepRun encPspaceSrchSt encSearchQSt M A qWord (enc x)
      ⟨sU, τU, []⟩ ⟨s30, τU, []⟩ 1 Smax Qlen (bW + 1) Pmax :=
    StepRun.single hst22h hnh22h
      (hS_exit sU (Or.inl hUph) hUn hUm hUb hUs hUmhi hUbsh hUbst hUblk hUe hUlo
        (hUhi.symm ▸ hhi1) (hUw0.symm ▸ hw01) hUidx hUacc hUpow (hUret.symm ▸ hret1)
        (hUqm.symm ▸ hqm1) hUtm)
      (hS_exit s30 (Or.inr rfl) hUn hUm hUb hUs hUmhi hUbsh hUbst hUblk (Nat.zero_le m) hUlo
        (hUhi.symm ▸ hhi1) (hUw0.symm ▸ hw01) hUidx (Nat.zero_le Mhi) hUpow (hUret.symm ▸ hret1)
        (hUqm.symm ▸ hqm1) hUtm)
      (fun op h => by rw [hop22h op h]; exact ⟨trivial, Nat.zero_le _⟩) (fun h => absurd h hne22h)
  exact ⟨_, s30, τU, rfl, hUn, hUm, hUb, hUs, hUmhi, hUbsh, hUbst, hUblk, rfl, hUlo, hUhi, hUw0,
    hUidx, rfl, hUpow, hUret, hUqm, hUhb, hUbw, hUout_eq, hUtm, hUinv, hUv, hUrun.trans h22_30⟩

end TmSimTrace

end

end Papers.arxiv_2512_09374
