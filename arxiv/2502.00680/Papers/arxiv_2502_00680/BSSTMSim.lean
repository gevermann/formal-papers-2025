module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import Papers.arxiv_2502_00680.BSSTMSimOps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Simulation of Multi-Tape Turing Machines on Rational BSS Machines

This module assembles the full multi-tape Turing machine simulation (`emitTMPhase_sim`) on rational
BSS machines, together with the oracle-query continuation (`emitOracleQueryCont`,
`emitOracleQueryCont_sim`) and the top-level closure theorem
`polyTime_oracleQuery_mem_ExistsRWithOracle` used in Theorem 2(a).

## Main definitions

* `Papers.arxiv_2502_00680.oqRIdx`
* `Papers.arxiv_2502_00680.emitOracleQueryCont`

## Main results

* `Papers.arxiv_2502_00680.emitTMPhase_sim`
* `Papers.arxiv_2502_00680.emitOracleQueryCont_sim`
* `Papers.arxiv_2502_00680.polyTime_oracleQuery_mem_ExistsRWithOracle`
-/

public section

namespace Papers.arxiv_2502_00680

open Turing Turing.MultiTapeTM

private theorem simRWSym_ne_of_lt11 {k r a : ℕ} (ha : a < 11) : simRWSym k r ≠ a :=
  simRWSym_ne_of_lt (by omega)

private theorem emitActOutput_sim' {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base k n outLen : ℕ} {outOpt : Option Bool}
    (hBlk : CodeBlockAt M base (emitActOutput base k outOpt))
    (c : BSSConfig) (H : ℕ)
    (hhalted : c.halted = none) (hpc : c.pc = base)
    (hrZero : c.regs simRZero = 0) (hrOne : c.regs simROne = 1)
    (hrHead : c.regs simRHead = (c.head : ℝ)) (hrLen : c.regs simRLen = (n : ℝ))
    (hrOut : c.regs simROutLen = (outLen : ℝ))
    (hHd : c.head ≤ H) (hOC : outCell n k outLen ≤ H) :
    ∃ (steps : ℕ) (head' : ℕ) (regs' : ℕ → ℝ) (tape' : ℕ → ℝ),
      steps ≤ 12 * H + 12 ∧ head' ≤ H ∧ regs' simRHead = (head' : ℝ) ∧
      regs' simROutLen = ((outLen + outOpt.toList.length : ℕ) : ℝ) ∧
      (∀ reg, reg ≠ simRHead → reg ≠ simRTgt → reg ≠ simRTmp → reg ≠ simRTmp2 →
        reg ≠ simROutLen → regs' reg = c.regs reg) ∧
      (outOpt = none → tape' = c.tape) ∧
      (∀ b, outOpt = some b →
        tape' = Function.update c.tape (outCell n k outLen) (if b then 1 else 0)) ∧
      BSSSteps M.toReal A steps c
        { c with pc := base + 16, head := head', regs := regs', tape := tape' } := by
  obtain ⟨s, hd, rg, tp, h1, h2, h3, h4, h5, h6, h7⟩ :=
    emitActOutput_sim hBlk c H hhalted hpc hrZero hrOne hrHead hrLen hrOut hHd hOC
  refine ⟨s, hd, rg, tp, h1, h2, h3, h4, h5, ?_, ?_, h7⟩
  · cases outOpt with
    | none => intro _; exact h6
    | some _ => intro h; cases h
  · cases outOpt with
    | none => intro _ h; cases h
    | some b => intro b' h; cases h; exact h6

/-- One full TM step simulated by `emitTMPhase`: starting at `loopPC = 7 + k` on a non-halted TM
configuration `tmCfg` (`tmCfg.state = some q`), `emitTMPhase` advances to `tm.step tmCfg`, jumping
back to `loopPC` if `(tm.step tmCfg).state.isSome` or to `tmPhaseDonePC e` if halted. -/
private theorem emitTMPhase_one_step {k N : ℕ} {State : Type} (e : State ≃ Fin N)
    (tm : MultiTapeTM k Bool State) (M : RationalBSSMachine) (A : Set (List ℝ))
    (hBlk : CodeBlockAt M 0 (emitTMPhase e tm))
    {w : List Bool} {tmCfg : Cfg k Bool State w} {q : State} {c : BSSConfig} {H : ℕ}
    (hq : tmCfg.state = some q)
    (hInv : TMSimInv e w tmCfg c) (hpc : c.pc = 7 + k)
    (hHd : c.head ≤ H) (hLenH : w.length ≤ H)
    (hOutH : outCell w.length k tmCfg.output.length ≤ H)
    (hWorkH : ∀ r : Fin k, workCell w.length k r (tmCfg.workTapePos r) ≤ H) :
    ∃ (steps : ℕ) (c' : BSSConfig),
      steps ≤ (2 * k + 2) * (12 * H + 14) + 5 * (k + 2) * (allTMKeys (k := k) e).length + 30 ∧
      c'.pc = (if (tm.step tmCfg).state.isSome then 7 + k else tmPhaseDonePC (k := k) e) ∧
      c'.head ≤ H ∧
      c'.wit = c.wit ∧ c'.qlen = c.qlen ∧ c'.qtape = c.qtape ∧
      TMSimInv e w (tm.step tmCfg) c' ∧
      BSSSteps M.toReal A steps c c' := by
  classical
  let loopPC := 7 + k
  let dispBase := loopPC + 17 + 18 * k
  let keys := allTMKeys (k := k) e
  let donePC := tmPhaseDonePC (k := k) e
  -- Extract sub-blocks from `emitTMPhase`.
  have hReadInBlk : CodeBlockAt M loopPC (emitReadInput loopPC) := by
    have h1 := ((hBlk.append_left).append_left).append_right
    simpa [emitTMInit_length, loopPC] using h1
  have hReadWorkBlk : CodeBlockAt M (loopPC + 17) (emitReadAllWork (loopPC + 17) k) := by
    have h1 := (hBlk.append_left).append_right
    simpa [emitTMInit_length, emitReadInput_length, loopPC, Nat.add_assoc] using h1
  have hDispBlk : CodeBlockAt M dispBase
      (keys.zipIdx.flatMap fun p =>
        emitKeyBlock e tm (dispBase + p.2 * keyBlockSize k) loopPC donePC p.1) :=
    hBlk.emitTMPhase_disp e tm
  -- Phase A: read input symbol into `simRInSym`
  obtain ⟨sIn, c1, hsIn, hpc1, hHd1, hrInSym1, hW1, hQ1, hQt1, hInv1, hst1⟩ :=
    emitReadInput_sim e M A hReadInBlk hInv hpc
  have hHd1H : c1.head ≤ H := hHd1.trans (max_le hHd hLenH)
  -- Phase B: read all `k` work tape symbols into `simRWSym k 0 .. k-1`
  obtain ⟨sWk, c2, hsWk, hpc2, hHd2, hrInSym2, hrWSym2, hW2, hQ2, hQt2, hInv2, hst2⟩ :=
    emitReadAllWork_sim e M A hReadWorkBlk hInv1 hpc1 hHd1H hWorkH
  have hrInSym2' : c2.regs simRInSym = (symCode tmCfg.inputSymbol : ℝ) := hrInSym2.trans hrInSym1
  -- Phase C: scan `keys` until hitting `(q, tmCfg.inputSymbol, tmCfg.workTapeSymbols)`!
  let targetKey : State × Option Bool × (Fin k → Option Bool) :=
    (q, tmCfg.inputSymbol, tmCfg.workTapeSymbols)
  have hMem : targetKey ∈ keys := mem_allTMKeys e q tmCfg.inputSymbol tmCfg.workTapeSymbols
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hMem
  -- Helper: testing all `k + 2` fields of key `key` starting at `kb`.
  have hKeyTest : ∀ (i : ℕ) (hi : i < keys.length) (cK : BSSConfig),
      cK.pc = dispBase + i * keyBlockSize k →
      cK.regs simRInSym = (symCode tmCfg.inputSymbol : ℝ) →
      (∀ r : Fin k, cK.regs (simRWSym k r.val) = (symCode (tmCfg.workTapeSymbols r) : ℝ)) →
      TMSimInv e w tmCfg cK →
      ∃ (sT : ℕ) (regsT : ℕ → ℝ),
        sT ≤ 5 * (k + 2) ∧
        (∀ reg, reg ≠ simRTmp → regsT reg = cK.regs reg) ∧
        BSSSteps M.toReal A sT cK
          { cK with
            pc := if keys[i] = targetKey then dispBase + i * keyBlockSize k + 5 * (k + 2)
                  else dispBase + (i + 1) * keyBlockSize k
            regs := regsT } := by
    intro i hi cK hpcK hInK hWK hInvK
    let kb := dispBase + i * keyBlockSize k
    let nextK := dispBase + (i + 1) * keyBlockSize k
    have hNextEq : kb + keyBlockSize k = nextK := by dsimp [kb, nextK]; ring
    have hKB : CodeBlockAt M kb (emitKeyBlock e tm kb loopPC donePC keys[i]) := by
      have := codeBlockAt_flatMap_const (l := keys)
        (f := fun key b => emitKeyBlock e tm b loopPC donePC key)
        (fun key b => emitKeyBlock_length ..) hDispBlk hi
      exact this
    obtain ⟨hhaltedK, hr0K, _, _, _, _, _, hrStK, _, _, _, _, _⟩ := hInvK
    -- Extract the 3 test sub-blocks (`checkState`, `checkIn`, `checkWork`)
    have hTestBlk := (((hKB.append_left).append_left).append_left).append_left
    have hChkSt : CodeBlockAt M kb
        (emitEqTest kb simRState simRZero simRTmp ((e keys[i].1).val : ℚ) (kb + 5) nextK) := by
      simpa [hNextEq] using (hTestBlk.append_left).append_left
    have hChkIn : CodeBlockAt M (kb + 5)
        (emitEqTest (kb + 5) simRInSym simRZero simRTmp (symCode keys[i].2.1) (kb + 10) nextK) := by
      have := (hTestBlk.append_left).append_right
      simpa [emitEqTest_length, hNextEq] using this
    have hChkWk : CodeBlockAt M (kb + 10)
        ((List.finRange k).flatMap fun r =>
          emitEqTest (kb + 10 + 5 * r.val) (simRWSym k r.val) simRZero simRTmp
            (symCode (keys[i].2.2 r)) (kb + 10 + 5 * (r.val + 1)) nextK) := by
      have := hTestBlk.append_right
      simpa [List.length_append, emitEqTest_length, hNextEq, Nat.add_assoc] using this
    -- Test 1: state
    obtain ⟨s1, regs1, hs1, hpres1, hstS1⟩ :=
      emitEqTest_spec hChkSt (by decide) (by decide) cK hhaltedK hpcK hr0K
    by_cases hqEq : keys[i].1 = q
    · have hstMatch : cK.regs simRState = (((e keys[i].1).val : ℚ) : ℝ) := by
        rw [hrStK q hq, hqEq]; simp
      rw [ite_eq_left hstMatch] at hstS1
      -- Test 2: input symbol
      let cK1 : BSSConfig := { cK with pc := kb + 5, regs := regs1 }
      obtain ⟨s2, regs2, hs2, hpres2, hstS2⟩ :=
        emitEqTest_spec hChkIn (by decide) (by decide) cK1 hhaltedK rfl
          (by dsimp only [cK1]; rw [hpres1 simRZero (by decide)]; exact hr0K)
      by_cases hinEq : keys[i].2.1 = tmCfg.inputSymbol
      · have hinMatch : cK1.regs simRInSym = (symCode keys[i].2.1 : ℝ) := by
          simp [cK1, hpres1 simRInSym (by decide), hInK, hinEq]
        rw [ite_eq_left hinMatch] at hstS2
        -- Test 3..k+2: work tape symbols
        have hWorkLoop : ∀ m (hm : m ≤ k),
            ∃ (sW : ℕ) (regsW : ℕ → ℝ),
              sW ≤ 5 * m ∧
              (∀ reg, reg ≠ simRTmp → regsW reg = regs2 reg) ∧
              BSSSteps M.toReal A sW { cK with pc := kb + 10, regs := regs2 }
                { cK with
                  pc := if ∀ r : Fin k, r.val < m → keys[i].2.2 r = tmCfg.workTapeSymbols r
                        then kb + 10 + 5 * m else nextK
                  regs := regsW } := by
          intro m
          induction m with
          | zero =>
            intro _
            refine ⟨0, regs2, by omega, fun _ _ => rfl, ?_⟩
            simp [BSSSteps.refl]
          | succ m ih =>
            intro hm
            obtain ⟨sW, regsW, hsW, hpresW, hstW⟩ := ih (by omega)
            by_cases hPrevAll : ∀ r : Fin k, r.val < m → keys[i].2.2 r = tmCfg.workTapeSymbols r
            · rw [ite_eq_left hPrevAll] at hstW
              let r : Fin k := ⟨m, hm⟩
              have hChkR : CodeBlockAt M (kb + 10 + 5 * m)
                  (emitEqTest (kb + 10 + 5 * m) (simRWSym k m) simRZero simRTmp
                    (symCode (keys[i].2.2 r)) (kb + 10 + 5 * (m + 1)) nextK) := by
                have := codeBlockAt_finRange_const (f := fun r : Fin k =>
                  emitEqTest (kb + 10 + 5 * r.val) (simRWSym k r.val) simRZero simRTmp
                    (symCode (keys[i].2.2 r)) (kb + 10 + 5 * (r.val + 1)) nextK)
                  (fun _ => emitEqTest_length ..) hChkWk r
                simpa [r, Nat.mul_comm] using this
              let cKm : BSSConfig := { cK with pc := kb + 10 + 5 * m, regs := regsW }
              obtain ⟨sR, regsR, hsR, hpresR, hstR⟩ :=
                emitEqTest_spec hChkR (simRWSym_ne_of_lt11 (by decide))
                  (by decide) cKm hhaltedK rfl
                  (by
                    dsimp only [cKm]
                    rw [hpresW simRZero (by decide), hpres2 simRZero (by decide)]
                    dsimp only [cK1]
                    rw [hpres1 simRZero (by decide)]
                    exact hr0K)
              have hregM : cKm.regs (simRWSym k m) = (symCode (tmCfg.workTapeSymbols r) : ℝ) := by
                have hne : simRWSym k m ≠ simRTmp := simRWSym_ne_of_lt11 (by decide)
                dsimp only [cKm]
                rw [hpresW _ hne, hpres2 _ hne]
                dsimp only [cK1]
                rw [hpres1 _ hne]
                simpa [r] using hWK r
              have hiff : (cKm.regs (simRWSym k m) = (symCode (keys[i].2.2 r) : ℝ)) ↔
                  (∀ r' : Fin k, r'.val < m + 1 → keys[i].2.2 r' = tmCfg.workTapeSymbols r') := by
                rw [hregM, symCode_cast_eq_iff, eq_comm]
                constructor
                · intro hmEq r' hr'
                  by_cases hlt : r'.val < m
                  · exact hPrevAll r' hlt
                  · have : r' = r := Fin.ext (by dsimp only [r]; omega); subst this; exact hmEq
                · intro hall; exact hall r (by dsimp only [r]; omega)
              refine ⟨sW + sR, regsR, by omega,
                fun reg hr => (hpresR reg hr).trans (hpresW reg hr), ?_⟩
              have hstAll := hstW.trans hstR
              by_cases hc : cKm.regs (simRWSym k m) = (symCode (keys[i].2.2 r) : ℝ)
              · rw [ite_eq_left hc] at hstAll
                rw [ite_eq_left (hiff.mp hc)]
                exact hstAll
              · rw [ite_eq_right hc] at hstAll
                rw [ite_eq_right (mt hiff.mpr hc)]
                exact hstAll
            · rw [ite_eq_right hPrevAll] at hstW
              have hNotAll : ¬ (∀ r : Fin k, r.val < m + 1 →
                keys[i].2.2 r = tmCfg.workTapeSymbols r) :=
                fun h => hPrevAll fun r hr => h r (by omega)
              rw [ite_eq_right hNotAll]
              exact ⟨sW, regsW, by omega, hpresW, hstW⟩
        obtain ⟨sW, regsW, hsW, hpresW, hstW⟩ := hWorkLoop k le_rfl
        have hEqIff : (∀ r : Fin k, r.val < k → keys[i].2.2 r = tmCfg.workTapeSymbols r) ↔
            keys[i] = targetKey := by
          constructor
          · intro hall
            exact Prod.ext hqEq (Prod.ext hinEq (funext fun r => hall r r.isLt))
          · intro h r _; rw [h]
        have hpcEq : kb + 10 + 5 * k = kb + 5 * (k + 2) := by omega
        refine ⟨s1 + s2 + sW, regsW, by omega,
          fun reg hr => (hpresW reg hr).trans ((hpres2 reg hr).trans (hpres1 reg hr)), ?_⟩
        have hstAll := (hstS1.trans hstS2).trans hstW
        by_cases hAll : ∀ r : Fin k, r.val < k → keys[i].2.2 r = tmCfg.workTapeSymbols r
        · rw [ite_eq_left hAll, hpcEq] at hstAll
          rwa [ite_eq_left (hEqIff.mp hAll)]
        · rw [ite_eq_right hAll] at hstAll
          rwa [ite_eq_right (mt hEqIff.mpr hAll)]
      · have hinNe : cK1.regs simRInSym ≠ (symCode keys[i].2.1 : ℝ) := by
          simp only [cK1, hpres1 simRInSym (by decide), hInK, ne_eq, symCode_cast_eq_iff]
          exact Ne.symm hinEq
        have hkeyNe : keys[i] ≠ targetKey := fun h => hinEq (by rw [h])
        rw [ite_eq_right hinNe] at hstS2
        rw [ite_eq_right hkeyNe]
        exact ⟨s1 + s2, regs2, by omega,
          fun reg hr => (hpres2 reg hr).trans (hpres1 reg hr), hstS1.trans hstS2⟩
    · have hstNe : cK.regs simRState ≠ (((e keys[i].1).val : ℚ) : ℝ) := by
        rw [hrStK q hq]
        intro heq
        have hval : (e q).val = (e keys[i].1).val := by exact_mod_cast heq
        exact hqEq (e.injective (Fin.ext hval.symm))
      have hkeyNe : keys[i] ≠ targetKey := fun h => hqEq (by rw [h])
      rw [ite_eq_right hstNe] at hstS1
      rw [ite_eq_right hkeyNe]
      exact ⟨s1, regs1, by omega, hpres1, hstS1⟩
  -- Scan keys `0, 1, ..., idx` until hitting the first index `m ≤ idx` with `keys[m] = targetKey`!
  have hScan : ∃ (m : ℕ) (hm : m < keys.length) (sScan : ℕ) (regsS : ℕ → ℝ),
      keys[m] = targetKey ∧
      sScan ≤ 5 * (k + 2) * (m + 1) ∧
      (∀ reg, reg ≠ simRTmp → regsS reg = c2.regs reg) ∧
      BSSSteps M.toReal A sScan c2
        { c2 with pc := dispBase + m * keyBlockSize k + 5 * (k + 2), regs := regsS } := by
    have hAux : ∀ n (hn : n ≤ idx),
        (∃ (m : ℕ) (hm : m < keys.length) (sScan : ℕ) (regsS : ℕ → ℝ),
          m < n ∧ keys[m] = targetKey ∧
          sScan ≤ 5 * (k + 2) * (m + 1) ∧
          (∀ reg, reg ≠ simRTmp → regsS reg = c2.regs reg) ∧
          BSSSteps M.toReal A sScan c2
            { c2 with pc := dispBase + m * keyBlockSize k + 5 * (k + 2), regs := regsS }) ∨
        (∃ (sScan : ℕ) (regsS : ℕ → ℝ),
          sScan ≤ 5 * (k + 2) * n ∧
          (∀ reg, reg ≠ simRTmp → regsS reg = c2.regs reg) ∧
          BSSSteps M.toReal A sScan c2
            { c2 with pc := dispBase + n * keyBlockSize k, regs := regsS }) := by
      intro n
      induction n with
      | zero =>
        intro _
        right
        have hpc2' : c2.pc = dispBase + 0 * keyBlockSize k := by dsimp only [dispBase]; omega
        have hc2eq : { c2 with pc := dispBase + 0 * keyBlockSize k, regs := c2.regs } = c2 := by
          cases c2; simp only [BSSConfig.mk.injEq, and_true]; exact hpc2'.symm
        exact ⟨0, c2.regs, by omega, fun _ _ => rfl,
          by rw [hc2eq]; exact BSSSteps.refl M.toReal A c2⟩
      | succ n ih =>
        intro hn
        rcases ih (by omega) with ⟨m, hm, sS, rS, hmn, hkm, hsS, hprS, hstS⟩ | ⟨sS, rS, hsS, hprS,
          hstS⟩
        · exact Or.inl ⟨m, hm, sS, rS, by omega, hkm, hsS, hprS, hstS⟩
        · let cN : BSSConfig := { c2 with pc := dispBase + n * keyBlockSize k, regs := rS }
          have hInvN : TMSimInv e w tmCfg cN := by
            obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hInv2
            refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h9, h10, h11, h12⟩
            · dsimp only [cN]; rw [hprS simRZero (by decide)]; exact h1
            · dsimp only [cN]; rw [hprS simROne (by decide)]; exact h2
            · dsimp only [cN]; rw [hprS simRHead (by decide)]; exact h3
            · dsimp only [cN]; rw [hprS simRLen (by decide)]; exact h4
            · dsimp only [cN]; rw [hprS simRInPos (by decide)]; exact h5
            · dsimp only [cN]; rw [hprS simROutLen (by decide)]; exact h6
            · intro q' hq'; dsimp only [cN]; rw [hprS simRState (by decide)]; exact h7 q' hq'
            · intro r
              dsimp only [cN]
              rw [hprS (simRWPos r.val) (simRWPos_ne_of_lt (by decide))]; exact h8 r
          obtain ⟨sT, rT, hsT, hprT, hstT⟩ :=
            hKeyTest n (by omega) cN rfl
              (by dsimp only [cN]; rw [hprS simRInSym (by decide)]; exact hrInSym2')
              (fun r => by
                dsimp only [cN]
                rw [hprS (simRWSym k r.val) (simRWSym_ne_of_lt11 (by decide))]
                exact hrWSym2 r)
              hInvN
          by_cases hhit : keys[n]'(by omega) = targetKey
          · rw [ite_eq_left hhit] at hstT
            left
            refine ⟨n, by omega, sS + sT, rT, by omega, hhit, ?_,
              fun reg hr => (hprT reg hr).trans (hprS reg hr), hstS.trans hstT⟩
            calc sS + sT ≤ 5 * (k + 2) * n + 5 * (k + 2) := Nat.add_le_add hsS hsT
              _ = 5 * (k + 2) * (n + 1) := by ring
          · rw [ite_eq_right hhit] at hstT
            right
            refine ⟨sS + sT, rT, ?_,
              fun reg hr => (hprT reg hr).trans (hprS reg hr), hstS.trans hstT⟩
            calc sS + sT ≤ 5 * (k + 2) * n + 5 * (k + 2) := Nat.add_le_add hsS hsT
              _ = 5 * (k + 2) * (n + 1) := by ring
    rcases hAux idx le_rfl with ⟨m, hm, sS, rS, _, hkm, hsS, hprS, hstS⟩ | ⟨sS, rS, hsS, hprS, hstS⟩
    · exact ⟨m, hm, sS, rS, hkm, hsS, hprS, hstS⟩
    · let cI : BSSConfig := { c2 with pc := dispBase + idx * keyBlockSize k, regs := rS }
      have hInvI : TMSimInv e w tmCfg cI := by
        obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hInv2
        refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h9, h10, h11, h12⟩
        · dsimp only [cI]; rw [hprS simRZero (by decide)]; exact h1
        · dsimp only [cI]; rw [hprS simROne (by decide)]; exact h2
        · dsimp only [cI]; rw [hprS simRHead (by decide)]; exact h3
        · dsimp only [cI]; rw [hprS simRLen (by decide)]; exact h4
        · dsimp only [cI]; rw [hprS simRInPos (by decide)]; exact h5
        · dsimp only [cI]; rw [hprS simROutLen (by decide)]; exact h6
        · intro q' hq'; dsimp only [cI]; rw [hprS simRState (by decide)]; exact h7 q' hq'
        · intro r
          dsimp only [cI]
          rw [hprS (simRWPos r.val) (simRWPos_ne_of_lt (by decide))]; exact h8 r
      obtain ⟨sT, rT, hsT, hprT, hstT⟩ :=
        hKeyTest idx hidx_lt cI rfl
          (by dsimp only [cI]; rw [hprS simRInSym (by decide)]; exact hrInSym2')
          (fun r => by
            dsimp only [cI]
            rw [hprS (simRWSym k r.val) (simRWSym_ne_of_lt11 (by decide))]
            exact hrWSym2 r)
          hInvI
      rw [ite_eq_left hidx_eq] at hstT
      refine ⟨idx, hidx_lt, sS + sT, rT, hidx_eq, ?_,
        fun reg hr => (hprT reg hr).trans (hprS reg hr), hstS.trans hstT⟩
      calc sS + sT ≤ 5 * (k + 2) * idx + 5 * (k + 2) := Nat.add_le_add hsS hsT
        _ = 5 * (k + 2) * (idx + 1) := by ring
  obtain ⟨m, hm, sScan, regsS, hkm, hsScan, hpresS, hstScan⟩ := hScan
  -- Phase D: execute the action block of `keys[m] = targetKey`!
  let kb := dispBase + m * keyBlockSize k
  let actBase := kb + 5 * (k + 2)
  let act := tm.tr q tmCfg.inputSymbol tmCfg.workTapeSymbols
  have hKB : CodeBlockAt M kb (emitKeyBlock e tm kb loopPC donePC targetKey) := by
    have := codeBlockAt_flatMap_const (l := keys)
      (f := fun key b => emitKeyBlock e tm b loopPC donePC key)
      (fun key b => emitKeyBlock_length ..) hDispBlk hm
    rwa [hkm] at this
  have hLenTest :
      (emitEqTest kb simRState simRZero simRTmp ((e targetKey.1).val : ℚ) (kb + 5) (kb +
        keyBlockSize k) ++
       emitEqTest (kb + 5) simRInSym simRZero simRTmp (symCode targetKey.2.1) (kb + 10) (kb +
         keyBlockSize k) ++
       (List.finRange k).flatMap fun r =>
         emitEqTest (kb + 10 + 5 * r.val) (simRWSym k r.val) simRZero simRTmp
           (symCode (targetKey.2.2 r)) (kb + 10 + 5 * (r.val + 1)) (kb + keyBlockSize k)).length =
      5 * (k + 2) := by
    have hCW : ((List.finRange k).flatMap fun r =>
        emitEqTest (kb + 10 + 5 * r.val) (simRWSym k r.val) simRZero simRTmp
          (symCode (targetKey.2.2 r)) (kb + 10 + 5 * (r.val + 1)) (kb + keyBlockSize k)).length =
            5 * k := by
      rw [List.length_flatMap]
      have hm' : ((List.finRange k).map fun r =>
          (emitEqTest (kb + 10 + 5 * r.val) (simRWSym k r.val) simRZero simRTmp
            (symCode (targetKey.2.2 r)) (kb + 10 + 5 * (r.val + 1)) (kb + keyBlockSize k)).length) =
          List.replicate k 5 := by
        apply List.ext_getElem (by simp); intro i _ _; simp [emitEqTest_length]
      rw [hm', List.sum_replicate, smul_eq_mul, mul_comm]
    simp only [List.length_append, emitEqTest_length, hCW]; omega
  have hLenDW : ((List.finRange k).flatMap fun r =>
      emitActWorkOne (actBase + 3 + 20 * r.val) k r (act.workTapes r)).length = 20 * k := by
    rw [List.length_flatMap]
    have hm' : ((List.finRange k).map fun r =>
        (emitActWorkOne (actBase + 3 + 20 * r.val) k r (act.workTapes r)).length) =
        List.replicate k 20 := by
      apply List.ext_getElem (by simp); intro i _ _; simp [emitActWorkOne_length]
    rw [hm', List.sum_replicate, smul_eq_mul, mul_comm]
  have hDoInBlk : CodeBlockAt M actBase (emitMoveInPos actBase act.inputTape) := by
    have h1 := (((hKB.append_left).append_left).append_left).append_right
    rw [hLenTest] at h1
    exact h1
  have hDoWorkBlk : CodeBlockAt M (actBase + 3)
      ((List.finRange k).flatMap fun r => emitActWorkOne (actBase + 3 +
        20 * r.val) k r (act.workTapes r)) := by
    have h1 := ((hKB.append_left).append_left).append_right
    rw [List.length_append, hLenTest, emitMoveInPos_length, ← Nat.add_assoc] at h1
    exact h1
  have hDoOutBlk : CodeBlockAt M (actBase + 3 + 20 * k) (emitActOutput (actBase + 3 +
    20 * k) k act.output) := by
    have h1 := (hKB.append_left).append_right
    rw [List.length_append, List.length_append, hLenTest, emitMoveInPos_length] at h1
    change CodeBlockAt M (kb + (5 * (k + 2) + 3 +
        ((List.finRange k).flatMap fun r =>
          emitActWorkOne (actBase + 3 + 20 * r.val) k r (act.workTapes r)).length))
        (emitActOutput (actBase + 3 + 20 * k) k act.output) at h1
    rw [hLenDW, ← Nat.add_assoc, ← Nat.add_assoc] at h1
    exact h1
  have hDoNextBlk : CodeBlockAt M (actBase + 3 + 20 * k + 16)
      (match act.state with
       | some q' => [.const simRState ((e q').val : ℚ) loopPC]
       | none => [.copy simRTmp simRZero donePC]) := by
    have h1 := hKB.append_right
    rw [List.length_append, List.length_append, List.length_append, hLenTest,
      emitMoveInPos_length, emitActOutput_length] at h1
    change CodeBlockAt M (kb + (5 * (k + 2) + 3 +
        ((List.finRange k).flatMap fun r =>
          emitActWorkOne (actBase + 3 + 20 * r.val) k r (act.workTapes r)).length + 16))
        (match act.state with
         | some q' => [.const simRState ((e q').val : ℚ) loopPC]
         | none => [.copy simRTmp simRZero donePC]) at h1
    rw [hLenDW, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc] at h1
    exact h1
  obtain ⟨hhalted2, hr02, hr12, hrH2, hrL2, hrIn2, hrOut2, hrSt2, hrWP2, htp02, htpIn2, htpOut2,
    htpW2⟩ := hInv2
  let c3 : BSSConfig := { c2 with pc := actBase, regs := regsS }
  -- D1: Move input head
  obtain ⟨sMvIn, regsM, hsMvIn, hrInM, hpresM, hstMvIn⟩ :=
    emitMoveInPos_sim hDoInBlk c3 tmCfg.inputPos hhalted2 rfl
      (by dsimp only [c3]; rw [hpresS simRZero (by decide)]; exact hr02)
      (by dsimp only [c3]; rw [hpresS simROne (by decide)]; exact hr12)
      (by dsimp only [c3]; rw [hpresS simRLen (by decide)]; exact hrL2)
      (by dsimp only [c3]; rw [hpresS simRInPos (by decide)]; exact hrIn2)
  let c4 : BSSConfig := { c2 with pc := actBase + 3, regs := regsM }
  -- D2: Write & move all `k` work tapes
  have hWorkAct : ∀ j (hj : j ≤ k),
      ∃ (sWA : ℕ) (headW : ℕ) (regsW : ℕ → ℝ) (tapeW : ℕ → ℝ),
        sWA ≤ j * (12 * H + 13) ∧ headW ≤ H ∧
        regsW simRZero = 0 ∧ regsW simROne = 1 ∧ regsW simRHead = (headW : ℝ) ∧
        regsW simRLen = (w.length : ℝ) ∧
        regsW simRInPos = ((moveInputPos tmCfg.inputPos act.inputTape).val : ℝ) ∧
        regsW simROutLen = (tmCfg.output.length : ℝ) ∧
        (∀ r : Fin k, regsW (simRWPos r.val) =
          if r.val < j then ((tmCfg.workTapePos r + (act.workTapes r).2 : ℤ) : ℝ)
          else (tmCfg.workTapePos r : ℝ)) ∧
        tapeW 0 = (w.length : ℝ) ∧
        (∀ i (hi : i < w.length), tapeW (i + 1) = if w[i] then 1 else 0) ∧
        (∀ l (hl : l < tmCfg.output.length), tapeW (outCell w.length k l) =
          if tmCfg.output[l] then 1 else 0) ∧
        (∀ r : Fin k, ∀ z : ℤ, tapeW (workCell w.length k r z) =
          if r.val < j then (symCode ((act.apply tmCfg).workTapes r z) : ℝ)
          else (symCode (tmCfg.workTapes r z) : ℝ)) ∧
        BSSSteps M.toReal A sWA c4
          { c2 with pc := actBase + 3 + 20 * j, head := headW, regs := regsW, tape := tapeW } := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, c2.head, regsM, c2.tape, by omega, hHd2,
        by
          rw [hpresM simRZero (by decide) (by decide)]
          dsimp only [c3]; rw [hpresS simRZero (by decide), hr02],
        by
          rw [hpresM simROne (by decide) (by decide)]
          dsimp only [c3]; rw [hpresS simROne (by decide), hr12],
        by
          rw [hpresM simRHead (by decide) (by decide)]
          dsimp only [c3]; rw [hpresS simRHead (by decide), hrH2],
        by
          rw [hpresM simRLen (by decide) (by decide)]
          dsimp only [c3]; rw [hpresS simRLen (by decide), hrL2],
        hrInM,
        by
          rw [hpresM simROutLen (by decide) (by decide)]
          dsimp only [c3]; rw [hpresS simROutLen (by decide), hrOut2],
        fun r => by
          simp only [Nat.not_lt_zero, ↓reduceIte]
          rw [hpresM _ (simRWPos_ne_of_lt (by decide)) (simRWPos_ne_of_lt (by decide))]
          dsimp only [c3]
          rw [hpresS _ (simRWPos_ne_of_lt (by decide)), hrWP2 r],
        htp02, htpIn2, htpOut2, fun r z => by simp [htpW2 r z],
        BSSSteps.refl ..⟩
    | succ j ih =>
      intro hj
      obtain ⟨sP, hdP, rgP, tpP, hsP, hHdP, hr0P, hr1P, hrHP, hrLP, hrInP, hrOutP, hrWPP,
        htp0P, htpInP, htpOutP, htpWP, hstP⟩ := ih (by omega)
      let r : Fin k := ⟨j, hj⟩
      have hBlkR : CodeBlockAt M (actBase + 3 + 20 * j)
          (emitActWorkOne (actBase + 3 + 20 * j) k r (act.workTapes r)) := by
        have := codeBlockAt_finRange_const
          (f := fun r : Fin k => emitActWorkOne (actBase + 3 + 20 * r.val) k r (act.workTapes r))
          (fun r => emitActWorkOne_length ..) hDoWorkBlk r
        simpa [r, Nat.mul_comm] using this
      let cP : BSSConfig := { c2 with pc := actBase + 3 + 20 * j, head := hdP, regs := rgP, tape :=
        tpP }
      have hrPosP : cP.regs (simRWPos r.val) = (tmCfg.workTapePos r : ℝ) := by
        simpa [cP, r] using hrWPP r
      obtain ⟨sR, hdR, rgR, tpR, hsR, hHdR, hrHR, hrPosR, hpresR, htpR, hstR⟩ :=
        emitActWorkOne_sim hBlkR cP (tmCfg.workTapePos r) H hhalted2 rfl hr0P hr1P hrHP hrLP
          hrPosP hHdP (hWorkH r)
      dsimp only [cP] at hpresR htpR
      have hpc20 : actBase + 3 + 20 * j + 20 = actBase + 3 + 20 * (j + 1) := by omega
      rw [hpc20] at hstR
      refine ⟨sP + sR, hdR, rgR, tpR, ?_, hHdR,
        by rw [hpresR simRZero (by decide) (by decide) (by decide) (by decide)
          (simRWPos_ne_of_lt (by decide)).symm, hr0P],
        by rw [hpresR simROne (by decide) (by decide) (by decide) (by decide)
          (simRWPos_ne_of_lt (by decide)).symm, hr1P],
        hrHR,
        by rw [hpresR simRLen (by decide) (by decide) (by decide) (by decide)
          (simRWPos_ne_of_lt (by decide)).symm, hrLP],
        by rw [hpresR simRInPos (by decide) (by decide) (by decide) (by decide)
          (simRWPos_ne_of_lt (by decide)).symm, hrInP],
        by rw [hpresR simROutLen (by decide) (by decide) (by decide) (by decide)
          (simRWPos_ne_of_lt (by decide)).symm, hrOutP],
        ?_, ?_, ?_, ?_, ?_, hstP.trans hstR⟩
      · calc sP + sR ≤ j * (12 * H + 13) + (12 * H + 13) := Nat.add_le_add hsP hsR
          _ = (j + 1) * (12 * H + 13) := by ring
      · intro r'
        by_cases hreq : r'.val = j
        · have : r' = r := Fin.ext hreq; subst this
          simp only [r, Nat.lt_succ_self, ↓reduceIte]; exact hrPosR
        · have hne : simRWPos r'.val ≠ simRWPos r.val := fun h => hreq (simRWPos_injective h)
          rw [hpresR _ (simRWPos_ne_of_lt (by decide)) (simRWPos_ne_of_lt (by decide))
            (simRWPos_ne_of_lt (by decide)) (simRWPos_ne_of_lt (by decide)) hne, hrWPP r']
          have hiff : r'.val < j + 1 ↔ r'.val < j := by omega
          simp [hiff]
      · cases hopt : (act.workTapes r).1 with
        | none => rw [hopt] at htpR; rw [htpR, htp0P]
        | some s =>
          rw [hopt] at htpR; rw [htpR]
          have hne : (0 : ℕ) ≠ workCell w.length k r (tmCfg.workTapePos r) := by
            have := workCell_gt_n w.length k r (tmCfg.workTapePos r); omega
          rw [Function.update_of_ne hne, htp0P]
      · intro i hi
        cases hopt : (act.workTapes r).1 with
        | none => rw [hopt] at htpR; rw [htpR, htpInP i hi]
        | some s =>
          rw [hopt] at htpR; rw [htpR]
          have hne : i + 1 ≠ workCell w.length k r (tmCfg.workTapePos r) := by
            have := workCell_gt_n w.length k r (tmCfg.workTapePos r); omega
          rw [Function.update_of_ne hne, htpInP i hi]
      · intro l hl
        cases hopt : (act.workTapes r).1 with
        | none => rw [hopt] at htpR; rw [htpR, htpOutP l hl]
        | some s =>
          rw [hopt] at htpR; rw [htpR]
          rw [Function.update_of_ne (outCell_ne_workCell w.length k l r (tmCfg.workTapePos r)),
            htpOutP l hl]
      · intro r' z'
        by_cases hreq : r'.val = j
        · have : r' = r := Fin.ext hreq; subst this
          simp only [r, Nat.lt_succ_self, ↓reduceIte, Action.apply]
          cases hopt : (act.workTapes r).1 with
          | none =>
            rw [hopt] at htpR; rw [htpR, htpWP r z']
            simp [r]
          | some s =>
            rw [hopt] at htpR; rw [htpR]
            by_cases hz : z' = tmCfg.workTapePos r
            · subst hz; simp [r]
            · have hne : workCell w.length k r z' ≠ workCell w.length k r (tmCfg.workTapePos r) :=
                fun h => hz (workCell_injective w.length k h).2
              rw [Function.update_of_ne hne]
              simp [r, hz, htpWP r z']
        · have hiff : r'.val < j + 1 ↔ r'.val < j := by omega
          simp only [hiff]
          cases hopt : (act.workTapes r).1 with
          | none => rw [hopt] at htpR; rw [htpR, htpWP r' z']
          | some s =>
            rw [hopt] at htpR; rw [htpR]
            have hne : workCell w.length k r' z' ≠ workCell w.length k r (tmCfg.workTapePos r) :=
              fun h => hreq (congrArg Fin.val (workCell_injective w.length k h).1)
            rw [Function.update_of_ne hne, htpWP r' z']
  obtain ⟨sWA, hdW, rgW, tpW, hsWA, hHdW, hr0W, hr1W, hrHW, hrLW, hrInW, hrOutW, hrWPW,
    htp0W, htpInW, htpOutW, htpWW, hstWA⟩ := hWorkAct k le_rfl
  let c5 : BSSConfig := { c2 with pc := actBase + 3 + 20 * k, head := hdW, regs := rgW, tape :=
    tpW }
  -- D3: Output append
  obtain ⟨sOut, hdO, rgO, tpO, hsOut, hHdO, hrHO, hrOutO, hpresO, htpO_none, htpO_some, hstOut⟩ :=
    emitActOutput_sim' hDoOutBlk c5 H hhalted2 rfl hr0W hr1W hrHW hrLW hrOutW hHdW hOutH
  dsimp only [c5] at hpresO htpO_none htpO_some
  let c6 : BSSConfig :=
    { c2 with pc := actBase + 3 + 20 * k + 16, head := hdO, regs := rgO, tape := tpO }
  -- D4: Next state transition (`loopPC` or `donePC`)
  have hNextAt := hDoNextBlk.at_offset (j := 0) (by cases act.state <;> simp)
  have hStepEq : tm.step tmCfg = act.apply tmCfg := MultiTapeTM.step_of_state hq
  have hPresO : ∀ reg, reg ≠ simRHead → reg ≠ simRTgt → reg ≠ simRTmp → reg ≠ simRTmp2 →
      reg ≠ simROutLen → rgO reg = rgW reg := hpresO
  have htpO_cases :
      (act.output = none → tpO = tpW) ∧
      (∀ b, act.output = some b →
        tpO = Function.update tpW (outCell w.length k tmCfg.output.length)
          (if b then 1 else 0)) := ⟨htpO_none, htpO_some⟩
  have hBuildInv : ∀ (regsF : ℕ → ℝ) (pcF : ℕ),
      (∀ reg, reg ≠ simRState → reg ≠ simRTmp → regsF reg = rgO reg) →
      (∀ q', (act.apply tmCfg).state = some q' → regsF simRState = ((e q').val : ℝ)) →
      TMSimInv e w (tm.step tmCfg)
        { c2 with pc := pcF, head := hdO, regs := regsF, tape := tpO } := by
    intro regsF pcF hpresF hstF
    rw [hStepEq]
    refine ⟨hhalted2, ?_, ?_, ?_, ?_, ?_, ?_, hstF, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [hpresF simRZero (by decide) (by decide),
        hPresO simRZero (by decide) (by decide) (by decide) (by decide) (by decide), hr0W]
    · dsimp only
      rw [hpresF simROne (by decide) (by decide),
        hPresO simROne (by decide) (by decide) (by decide) (by decide) (by decide), hr1W]
    · dsimp only
      rw [hpresF simRHead (by decide) (by decide), hrHO]
    · dsimp only
      rw [hpresF simRLen (by decide) (by decide),
        hPresO simRLen (by decide) (by decide) (by decide) (by decide) (by decide), hrLW]
    · dsimp only
      rw [hpresF simRInPos (by decide) (by decide),
        hPresO simRInPos (by decide) (by decide) (by decide) (by decide) (by decide), hrInW]
      rfl
    · dsimp only
      rw [hpresF simROutLen (by decide) (by decide), hrOutO]
      simp [Action.apply]
    · intro r
      dsimp only
      rw [hpresF (simRWPos r.val) (simRWPos_ne_of_lt (by decide))
        (simRWPos_ne_of_lt (by decide)),
        hPresO (simRWPos r.val) (simRWPos_ne_of_lt (by decide))
          (simRWPos_ne_of_lt (by decide))
          (simRWPos_ne_of_lt (by decide)) (simRWPos_ne_of_lt (by decide))
          (simRWPos_ne_of_lt (by decide))]
      simpa [r.isLt, Action.apply] using hrWPW r
    · dsimp only
      rcases Option.eq_none_or_eq_some act.output with hopt | ⟨b, hopt⟩
      · rw [htpO_cases.1 hopt, htp0W]
      · rw [htpO_cases.2 b hopt]
        have hne : (0 : ℕ) ≠ outCell w.length k tmCfg.output.length := by
          have := outCell_gt_n w.length k tmCfg.output.length; omega
        rw [Function.update_of_ne hne, htp0W]
    · intro i hi
      dsimp only
      rcases Option.eq_none_or_eq_some act.output with hopt | ⟨b, hopt⟩
      · rw [htpO_cases.1 hopt, htpInW i hi]
      · rw [htpO_cases.2 b hopt]
        have hne : i + 1 ≠ outCell w.length k tmCfg.output.length := by
          have := outCell_gt_n w.length k tmCfg.output.length; omega
        rw [Function.update_of_ne hne, htpInW i hi]
    · intro j hj
      dsimp only
      simp only [Action.apply] at hj ⊢
      rcases Option.eq_none_or_eq_some act.output with hopt | ⟨b, hopt⟩
      · simp only [hopt, Option.toList_none, List.append_nil] at hj ⊢
        rw [htpO_cases.1 hopt, htpOutW j hj]
      · simp only [hopt, Option.toList_some, List.length_append, List.length_singleton] at hj
        simp only [hopt, Option.toList_some]
        rw [htpO_cases.2 b hopt]
        by_cases hjlt : j < tmCfg.output.length
        · have hne : outCell w.length k j ≠ outCell w.length k tmCfg.output.length :=
            fun h => (Nat.ne_of_lt hjlt) (outCell_injective w.length k h)
          rw [Function.update_of_ne hne, List.getElem_append_left hjlt, htpOutW j hjlt]
        · have hjeq : j = tmCfg.output.length := by omega
          subst hjeq
          simp [List.getElem_append_right (le_refl _)]
    · intro r z
      dsimp only
      rcases Option.eq_none_or_eq_some act.output with hopt | ⟨b, hopt⟩
      · rw [htpO_cases.1 hopt]; simpa [r.isLt] using htpWW r z
      · rw [htpO_cases.2 b hopt,
          Function.update_of_ne (outCell_ne_workCell w.length k tmCfg.output.length r z).symm]
        simpa [r.isLt] using htpWW r z
  have hStepBound : sIn + sWk + sScan + sMvIn + sWA + sOut + 1 ≤
      (2 * k + 2) * (12 * H + 14) + 5 * (k + 2) * keys.length + 30 := by
    have hm1 : m + 1 ≤ keys.length := hm
    have hsScan' : sScan ≤ 5 * (k + 2) * keys.length :=
      hsScan.trans (Nat.mul_le_mul_left _ hm1)
    have h1' : sIn ≤ 12 * H + 18 := by omega
    have h2' : sOut ≤ 12 * H + 14 := by omega
    have h3' : sWk ≤ k * (12 * H + 14) := hsWk.trans (Nat.mul_le_mul_left k (by omega))
    have h4' : sWA ≤ k * (12 * H + 14) := hsWA.trans (Nat.mul_le_mul_left k (by omega))
    have hsum : (12 * H + 14) + k * (12 * H + 14) + k * (12 * H + 14) + (12 * H + 14) =
        (2 * k + 2) * (12 * H + 14) := by ring
    omega
  cases hstAct : act.state with
  | some q' =>
    rw [hstAct] at hNextAt
    simp only [Nat.add_zero, List.getElem_cons_zero, BSSInstr.map_const, Rat.cast_natCast]
      at hNextAt
    let regsF := Function.update rgO simRState ((e q').val : ℝ)
    let cF : BSSConfig := { c2 with pc := loopPC, head := hdO, regs := regsF, tape := tpO }
    have hstNext : BSSSteps M.toReal A 1 c6 cF :=
      BSSSteps.one_of_step (BSSMachine.step_const (by exact hhalted2) (by exact hNextAt))
    have hIsSome : (tm.step tmCfg).state.isSome = true := by
      rw [hStepEq]; simp [Action.apply, hstAct]
    refine ⟨sIn + sWk + sScan + sMvIn + sWA + sOut + 1, cF, hStepBound,
      by simp [cF, hIsSome, loopPC], hHdO, hW2.trans hW1, hQ2.trans hQ1, hQt2.trans hQt1,
      hBuildInv regsF loopPC (fun reg hne _ => Function.update_of_ne hne _ _)
        (fun q'' hq'' => by
          simp only [Action.apply, hstAct, Option.some.injEq] at hq''
          subst hq''; simp [regsF]),
      (((((hst1.trans hst2).trans hstScan).trans hstMvIn).trans
        hstWA).trans hstOut).trans hstNext⟩
  | none =>
    rw [hstAct] at hNextAt
    simp only [Nat.add_zero, List.getElem_cons_zero, BSSInstr.map_copy] at hNextAt
    have hr0O : rgO simRZero = 0 := by
      rw [hPresO simRZero (by decide) (by decide) (by decide) (by decide) (by decide), hr0W]
    let regsF := Function.update rgO simRTmp 0
    let cF : BSSConfig := { c2 with pc := donePC, head := hdO, regs := regsF, tape := tpO }
    have hstNext : BSSSteps M.toReal A 1 c6 cF := by
      apply BSSSteps.one_of_step
      rw [BSSMachine.step_copy (by exact hhalted2) (by exact hNextAt)]
      simp [c6, hr0O, cF, regsF]
    have hIsSome : (tm.step tmCfg).state.isSome = false := by
      rw [hStepEq]; simp [Action.apply, hstAct]
    refine ⟨sIn + sWk + sScan + sMvIn + sWA + sOut + 1, cF, hStepBound,
      by simp [cF, hIsSome, donePC], hHdO, hW2.trans hW1, hQ2.trans hQ1, hQt2.trans hQt1,
      hBuildInv regsF donePC (fun reg _ hne => Function.update_of_ne hne _ _)
        (fun q'' hq'' => by simp [Action.apply, hstAct] at hq''),
      (((((hst1.trans hst2).trans hstScan).trans hstMvIn).trans
        hstWA).trans hstOut).trans hstNext⟩

/-- After `t` steps from `tm.initCfg w`, every work-tape head position has magnitude at most `t`,
and the output tape length is at most `t`. -/
theorem runFrom_workTapePos_and_output_le {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (w : List Bool) (t : ℕ) :
    (∀ r : Fin k, ((tm.runFrom (tm.initCfg w) t).workTapePos r).natAbs ≤ t) ∧
    (tm.runFrom (tm.initCfg w) t).output.length ≤ t := by
  induction t with
  | zero =>
    change (∀ r : Fin k, ((tm.initCfg w).workTapePos r).natAbs ≤ 0) ∧
      (tm.initCfg w).output.length ≤ 0
    simp [MultiTapeNTM.initCfg]
  | succ t ih =>
    cases hst : (tm.runFrom (tm.initCfg w) t).state with
    | none =>
      have hfix : tm.runFrom (tm.initCfg w) (t + 1) = tm.runFrom (tm.initCfg w) t :=
        tm.runFrom_eq_of_halt (tm.initCfg w) (Nat.le_succ t) hst
      rw [hfix]
      exact ⟨fun r => (ih.1 r).trans (Nat.le_succ t), ih.2.trans (Nat.le_succ t)⟩
    | some q =>
      have hsucc : tm.runFrom (tm.initCfg w) (t + 1) = tm.step (tm.runFrom (tm.initCfg w) t) :=
        Function.iterate_succ_apply' tm.step t (tm.initCfg w)
      rw [hsucc, MultiTapeTM.step_of_state hst]
      constructor
      · intro r
        have hstep := workTapePos_apply_le (tm.tr q (tm.runFrom (tm.initCfg w) t).inputSymbol
          (tm.runFrom (tm.initCfg w) t).workTapeSymbols) (tm.runFrom (tm.initCfg w) t) r
        rw [abs_le] at hstep
        have := ih.1 r
        omega
      · simp only [Action.apply, List.length_append]
        have hlen : ((tm.tr q (tm.runFrom (tm.initCfg w) t).inputSymbol
            (tm.runFrom (tm.initCfg w) t).workTapeSymbols).output.toList).length ≤ 1 := by
          cases (tm.tr q _ _).output <;> simp
        omega

/-- **Main TM-to-BSS simulation theorem**: if a deterministic multi-tape TM `tm` halts on input `w`
within `T` steps with output `out`, then any rational BSS machine `M` starting with
`emitTMPhase e tm`
reaches `tmPhaseDonePC e` in `O((T + 1) * (w.length + T + 1))` BSS steps, with `out` written in
`outCell w.length k 0 .. outCell w.length k (out.length - 1)`, `simROutLen = out.length`, and
`wit` untouched. -/
theorem emitTMPhase_sim {k N : ℕ} {State : Type} (e : State ≃ Fin N)
    (tm : MultiTapeTM k Bool State) (M : RationalBSSMachine) (A : Set (List ℝ))
    (hBlk : CodeBlockAt M 0 (emitTMPhase e tm))
    (w : List Bool) (z : List ℝ) {T : ℕ}
    (hhalt : (tm.runFrom (tm.initCfg w) T).state = none) :
    let H := (w.length + 2) + (2 * k + 1) * (T + 1) + 2 * k + 2
    ∃ (steps : ℕ) (c : BSSConfig),
      steps ≤ (7 + k) + T * ((2 * k + 2) * (12 * H + 14) +
        5 * (k + 2) * (allTMKeys (k := k) e).length + 30) ∧
      c.pc = tmPhaseDonePC (k := k) e ∧
      c.halted = none ∧
      c.head ≤ H ∧
      c.regs simRZero = 0 ∧
      c.regs simROne = 1 ∧
      c.regs simRHead = (c.head : ℝ) ∧
      c.regs simRLen = (w.length : ℝ) ∧
      c.regs simROutLen = ((tm.runFrom (tm.initCfg w) T).output.length : ℝ) ∧
      (∀ j (hj : j < (tm.runFrom (tm.initCfg w) T).output.length),
        c.tape (outCell w.length k j) = if (tm.runFrom (tm.initCfg w) T).output[j] then 1 else 0) ∧
      c.wit = (BSSConfig.init (bitsToReals w) z).wit ∧
      BSSSteps M.toReal A steps (BSSConfig.init (bitsToReals w) z) c := by
  intro H
  let stepCost := (2 * k + 2) * (12 * H + 14) + 5 * (k + 2) * (allTMKeys (k := k) e).length + 30
  -- Find the exact first halting time `τ ≤ T`.
  have hEx : ∃ τ, τ ≤ T ∧ (tm.runFrom (tm.initCfg w) τ).state = none := ⟨T, le_rfl, hhalt⟩
  classical
  let τ := Nat.find hEx
  have hτ_le : τ ≤ T := (Nat.find_spec hEx).1
  have hτ_halt : (tm.runFrom (tm.initCfg w) τ).state = none := (Nat.find_spec hEx).2
  have hτ_eq : tm.runFrom (tm.initCfg w) T = tm.runFrom (tm.initCfg w) τ :=
    tm.runFrom_eq_of_halt (tm.initCfg w) hτ_le hτ_halt
  have hτ_min : ∀ t < τ, (tm.runFrom (tm.initCfg w) t).state.isSome = true := by
    intro t ht
    have hne : (tm.runFrom (tm.initCfg w) t).state ≠ none := by
      intro h0
      exact Nat.find_min hEx ht ⟨by omega, h0⟩
    cases hs : (tm.runFrom (tm.initCfg w) t).state with
    | none => exact absurd hs hne
    | some _ => rfl
  -- Initialize `emitTMInit`
  obtain ⟨c0, hpc0, hHd0, _, _, hW0, hInv0, hst0⟩ :=
    emitTMInit_sim e tm M A (((hBlk.append_left).append_left).append_left) w z
  -- Simulate `t = 0 .. τ` by induction on `t`.
  have hRun : ∀ t ≤ τ,
      ∃ (s : ℕ) (c : BSSConfig),
        s ≤ (7 + k) + t * stepCost ∧
        c.pc = (if (tm.runFrom (tm.initCfg w) t).state.isSome then 7 + k else tmPhaseDonePC (k :=
          k) e) ∧
        c.head ≤ H ∧
        c.wit = (BSSConfig.init (bitsToReals w) z).wit ∧
        TMSimInv e w (tm.runFrom (tm.initCfg w) t) c ∧
        BSSSteps M.toReal A s (BSSConfig.init (bitsToReals w) z) c := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨7 + k, c0, by omega, ?_, by omega, hW0, hInv0, hst0⟩
      change c0.pc = (if (tm.initCfg w).state.isSome then 7 + k else tmPhaseDonePC (k := k) e)
      simp [MultiTapeNTM.initCfg, hpc0]
    | succ t ih =>
      intro ht1
      obtain ⟨s, c, hs, hpc, hHd, hW, hInv, hst⟩ := ih (by omega)
      have hIsSome : (tm.runFrom (tm.initCfg w) t).state.isSome = true := hτ_min t (by omega)
      simp only [hIsSome, ↓reduceIte] at hpc
      cases hq : (tm.runFrom (tm.initCfg w) t).state with
      | none => exact absurd (hq ▸ hIsSome) (by simp)
      | some q =>
        have hBds := runFrom_workTapePos_and_output_le tm w t
        have hOutH : outCell w.length k (tm.runFrom (tm.initCfg w) t).output.length ≤ H := by
          have h0 := outCell_le_bound w.length k (tm.runFrom (tm.initCfg w) t).output.length
          have h1 := hBds.2
          have h2 : (2 * k + 1) * (tm.runFrom (tm.initCfg w) t).output.length ≤
              (2 * k + 1) * (T + 1) := Nat.mul_le_mul_left _ (by omega)
          dsimp only [H]
          omega
        have hWorkH : ∀ r : Fin k,
            workCell w.length k r ((tm.runFrom (tm.initCfg w) t).workTapePos r) ≤ H := by
          intro r
          have h0 := workCell_le_bound w.length k r ((tm.runFrom (tm.initCfg w) t).workTapePos r)
          have h1 := hBds.1 r
          have h2 : (2 * k + 1) * ((tm.runFrom (tm.initCfg w) t).workTapePos r).natAbs ≤
              (2 * k + 1) * (T + 1) := Nat.mul_le_mul_left _ (by omega)
          dsimp only [H]
          omega
        obtain ⟨s1, c', hs1, hpc', hHd', hW', _, _, hInv', hst1⟩ :=
          emitTMPhase_one_step e tm M A hBlk hq hInv hpc hHd (by dsimp [H]; omega) hOutH hWorkH
        have hsucc : tm.runFrom (tm.initCfg w) (t + 1) = tm.step (tm.runFrom (tm.initCfg w) t) :=
          Function.iterate_succ_apply' tm.step t (tm.initCfg w)
        refine ⟨s + s1, c', ?_, by rw [hsucc]; exact hpc', hHd', hW'.trans hW,
          by rw [hsucc]; exact hInv', hst.trans hst1⟩
        calc s + s1 ≤ ((7 + k) + t * stepCost) + stepCost := Nat.add_le_add hs hs1
          _ = (7 + k) + (t + 1) * stepCost := by ring
  obtain ⟨s, c, hs, hpc, hHd, hW, hInv, hst⟩ := hRun τ le_rfl
  rw [hτ_halt] at hpc
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hpc
  rw [← hτ_eq] at hInv
  obtain ⟨hhalted, hr0, hr1, hrH, hrL, _, hrOut, _, _, _, _, htpOut, _⟩ := hInv
  refine ⟨s, c, hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hτ_le) _),
    hpc, hhalted, hHd, hr0, hr1, hrH, hrL, hrOut, htpOut, hW, hst⟩

/-! ### Oracle-query continuation (`oracleQueryCont`) for Theorem 2(a) -/

/-- Register index for the output-copying loop counter in `oracleQueryCont`. -/
abbrev oqRIdx (k : ℕ) : ℕ := 11 + 2 * k

/-- Continuation block starting at `base` that clears the query buffer, pushes all bits
`outCell n k 0 .. outCell n k (simROutLen - 1)` into `qtape`, and executes `queryOracle`. -/
@[expose] def emitOracleQueryCont (base k : ℕ) : List (BSSInstr ℚ) :=
  let rIdx := oqRIdx k
  let loop := base + 2
  [ .queryClear (base + 1),
    .const rIdx 0 loop,
    -- `loop = base + 2`:
    .sub simRTmp rIdx simROutLen (base + 3),
    .branchGe simRTmp (base + 20) (base + 4) ] ++
  emitOutAddr (base + 4) k rIdx (base + 9) ++
  emitSeek (base + 9) simRHead simRTgt simROne simRTmp (base + 17) ++
  [ .load simRTmp2 (base + 18),
    .queryPush simRTmp2 (base + 19),
    .add rIdx rIdx simROne loop,
    -- `base + 20`:
    .queryOracle (base + 21) (base + 22),
    .accept,
    .reject ]

/-- Correctness of `emitOracleQueryCont`: accepts iff `bitsToReals out ∈ A` within
`O((out.length + 1) * (H + 1))` steps. -/
theorem emitOracleQueryCont_sim {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base k n : ℕ} (hBlk : CodeBlockAt M base (emitOracleQueryCont base k))
    (c : BSSConfig) (out : List Bool) (H : ℕ)
    (hhalted : c.halted = none) (hpc : c.pc = base)
    (hrOne : c.regs simROne = 1) (hrHead : c.regs simRHead = (c.head : ℝ))
    (hrLen : c.regs simRLen = (n : ℝ)) (hrOut : c.regs simROutLen = (out.length : ℝ))
    (hHd : c.head ≤ H) (hOutH : ∀ j < out.length, outCell n k j ≤ H)
    (htpOut : ∀ j (hj : j < out.length), c.tape (outCell n k j) = if out[j] then 1 else 0) :
    ∃ (steps : ℕ) (c' : BSSConfig),
      steps ≤ 6 + out.length * (12 * H + 15) ∧
      (bitsToReals out ∈ A → c'.halted = some true) ∧
      (bitsToReals out ∉ A → c'.halted = some false) ∧
      BSSSteps M.toReal A steps c c' := by
  let rIdx := oqRIdx k
  have hPre := hBlk.append_left.append_left.append_left
  have hAddrBlk : CodeBlockAt M (base + 4) (emitOutAddr (base + 4) k rIdx (base + 9)) := by
    simpa [List.length_cons, List.length_nil, rIdx] using hBlk.append_left.append_left.append_right
  have hSeekBlk : CodeBlockAt M (base + 9)
      (emitSeek (base + 9) simRHead simRTgt simROne simRTmp (base + 17)) := by
    simpa [List.length_append, List.length_cons, List.length_nil, emitOutAddr_length] using
      hBlk.append_left.append_right
  have hTail := hBlk.append_right
  have hlen17 :
      ([BSSInstr.queryClear (base + 1), .const rIdx 0 (base + 2),
        .sub simRTmp rIdx simROutLen (base + 3),
        .branchGe simRTmp (base + 20) (base + 4)] ++
      emitOutAddr (base + 4) k rIdx (base + 9) ++
      emitSeek (base + 9) simRHead simRTgt simROne simRTmp (base + 17)).length = 17 := by
    simp [emitOutAddr_length, emitSeek_length]
  have h0 : M.toReal.code[base]? = some (.queryClear (base + 1)) := by
    simpa using hPre.at_offset (j := 0) (by simp)
  have h1 : M.toReal.code[base + 1]? = some (.const rIdx 0 (base + 2)) := by
    simpa using hPre.at_offset (j := 1) (by simp)
  have h2 : M.toReal.code[base + 2]? = some (.sub simRTmp rIdx simROutLen (base + 3)) := by
    simpa using hPre.at_offset (j := 2) (by simp)
  have h3 : M.toReal.code[base + 3]? = some (.branchGe simRTmp (base + 20) (base + 4)) := by
    simpa using hPre.at_offset (j := 3) (by simp)
  have h17 : M.toReal.code[base + 17]? = some (.load simRTmp2 (base + 18)) := by
    simpa [hlen17] using hTail.at_offset (j := 0) (by simp)
  have h18 : M.toReal.code[base + 18]? = some (.queryPush simRTmp2 (base + 19)) := by
    simpa [hlen17] using hTail.at_offset (j := 1) (by simp)
  have h19 : M.toReal.code[base + 19]? = some (.add rIdx rIdx simROne (base + 2)) := by
    simpa [hlen17] using hTail.at_offset (j := 2) (by simp)
  have h20 : M.toReal.code[base + 20]? = some (.queryOracle (base + 21) (base + 22)) := by
    simpa [hlen17] using hTail.at_offset (j := 3) (by simp)
  have h21 : M.toReal.code[base + 21]? = some .accept := by
    simpa [hlen17] using hTail.at_offset (j := 4) (by simp)
  have h22 : M.toReal.code[base + 22]? = some .reject := by
    simpa [hlen17] using hTail.at_offset (j := 5) (by simp)
  have hIdxNe : rIdx ≠ simRHead ∧ rIdx ≠ simRLen ∧ rIdx ≠ simROutLen ∧ rIdx ≠ simROne ∧
      rIdx ≠ simRTgt ∧ rIdx ≠ simRTmp ∧ rIdx ≠ simRTmp2 :=
    ⟨by change 11 + 2 * k ≠ 2; omega, by change 11 + 2 * k ≠ 3; omega,
     by change 11 + 2 * k ≠ 5; omega, by change 11 + 2 * k ≠ 1; omega,
     by change 11 + 2 * k ≠ 8; omega, by change 11 + 2 * k ≠ 9; omega,
     by change 11 + 2 * k ≠ 10; omega⟩
  let c0 : BSSConfig :=
    { c with pc := base + 2, qlen := 0, regs := Function.update c.regs rIdx 0 }
  have hst0 : BSSSteps M.toReal A 2 c c0 := by
    have s0 : M.toReal.step A c = { c with pc := base + 1, qlen := 0 } :=
      BSSMachine.step_queryClear hhalted (by rw [hpc]; exact h0)
    have s1 : M.toReal.step A { c with pc := base + 1, qlen := 0 } = c0 :=
      BSSMachine.step_const (by exact hhalted) (by exact h1)
    exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
  -- Loop invariant for `j = 0 .. out.length`:
  have hLoop : ∀ j (hj : j ≤ out.length),
      ∃ (s : ℕ) (hd : ℕ) (rgs : ℕ → ℝ) (qt : ℕ → ℝ),
        s ≤ j * (12 * H + 15) ∧ hd ≤ H ∧
        rgs simROne = 1 ∧ rgs simRHead = (hd : ℝ) ∧ rgs simRLen = (n : ℝ) ∧
        rgs simROutLen = (out.length : ℝ) ∧ rgs rIdx = (j : ℝ) ∧
        (∀ i (hi : i < j), qt i = if out[i]'(by omega) then 1 else 0) ∧
        BSSSteps M.toReal A s c0
          { c with pc := base + 2, head := hd, regs := rgs, qlen := j, qtape := qt } := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, c.head, Function.update c.regs rIdx 0, c.qtape, by omega, hHd,
        by simp [Function.update_of_ne hIdxNe.2.2.2.1.symm, hrOne],
        by simp [Function.update_of_ne hIdxNe.1.symm, hrHead],
        by simp [Function.update_of_ne hIdxNe.2.1.symm, hrLen],
        by simp [Function.update_of_ne hIdxNe.2.2.1.symm, hrOut],
        by simp, fun _ hi => by omega, BSSSteps.refl ..⟩
    | succ j ih =>
      intro hj
      obtain ⟨sP, hdP, rgP, qtP, hsP, hHdP, hr1P, hrHP, hrLP, hrOutP, hrIP, hqtP, hstP⟩ :=
        ih (by omega)
      let cP : BSSConfig :=
        { c with pc := base + 2, head := hdP, regs := rgP, qlen := j, qtape := qtP }
      have hnotge : ¬ ((0 : ℝ) ≤ (j : ℝ) - (out.length : ℝ)) := by
        have : (j : ℝ) < (out.length : ℝ) := Nat.cast_lt.mpr hj; linarith
      let rgB := Function.update rgP simRTmp ((j : ℝ) - (out.length : ℝ))
      let cB : BSSConfig := { cP with pc := base + 4, regs := rgB }
      have hstB : BSSSteps M.toReal A 2 cP cB := by
        have s2 : M.toReal.step A cP = { cP with pc := base + 3, regs := rgB } := by
          rw [BSSMachine.step_sub (by exact hhalted) (by exact h2)]
          simp [cP, hrIP, hrOutP, rgB]
        have s3 : M.toReal.step A { cP with pc := base + 3, regs := rgB } = cB := by
          rw [BSSMachine.step_branchGe (by exact hhalted) (by exact h3)]
          simp [cP, rgB, hnotge, cB]
        exact BSSSteps.cons_step s2 (BSSSteps.one_of_step s3)
      obtain ⟨rgA, hrTgtA, hpresA, hstA⟩ :=
        emitOutAddr_spec hAddrBlk hIdxNe.2.2.2.2.2.1 cB n j hhalted rfl
          (by simp [cB, rgB, hrLP]) (by simp [cB, rgB, Function.update_of_ne hIdxNe.2.2.2.2.2.1,
            hrIP])
      let cA : BSSConfig := { cB with pc := base + 9, regs := rgA }
      obtain ⟨sSeek, rgS, hsSeek, hrHS, hpresS, hstS⟩ :=
        emitSeek_spec hSeekBlk (by decide) (by decide) (by decide) (by decide) (by decide)
          cA (outCell n k j) hhalted rfl
          (by
            dsimp only [cA]
            rw [hpresA simRHead (by decide) (by decide)]
            simp [cB, cP, rgB, hrHP])
          hrTgtA
          (by dsimp only [cA]; rw [hpresA simROne (by decide) (by decide)]; simp [cB, rgB, hr1P])
      let cS : BSSConfig := { cA with pc := base + 17, head := outCell n k j, regs := rgS }
      let bitVal : ℝ := if out[j]'hj then 1 else 0
      have hbit : c.tape (outCell n k j) = bitVal := htpOut j hj
      have hr1S : rgS simROne = 1 := by
        rw [hpresS simROne (by decide) (by decide)]; dsimp only [cA]
        rw [hpresA simROne (by decide) (by decide)]; simp [cB, rgB, hr1P]
      have hrIS : rgS rIdx = (j : ℝ) := by
        rw [hpresS rIdx hIdxNe.1 hIdxNe.2.2.2.2.2.1]; dsimp only [cA]
        rw [hpresA rIdx hIdxNe.2.2.2.2.1 hIdxNe.2.2.2.2.2.1]
        simp [cB, rgB, Function.update_of_ne hIdxNe.2.2.2.2.2.1, hrIP]
      let rgF := Function.update (Function.update rgS simRTmp2 bitVal) rIdx ((j : ℝ) + 1)
      let qtF := Function.update qtP j bitVal
      have hstT : BSSSteps M.toReal A 3 cS
          { c with pc := base + 2, head := outCell n k j, regs := rgF, qlen := j + 1, qtape :=
            qtF } := by
        have s17 : M.toReal.step A cS =
            { c with
              pc := base + 18
              head := outCell n k j
              regs := Function.update rgS simRTmp2 bitVal
              qlen := j
              qtape := qtP } := by
          rw [BSSMachine.step_load (by exact hhalted) (by exact h17)]
          simp [cS, cA, cB, cP, hbit]
        have s18 : M.toReal.step A
            { c with
              pc := base + 18
              head := outCell n k j
              regs := Function.update rgS simRTmp2 bitVal
              qlen := j
              qtape := qtP } =
            { c with
              pc := base + 19
              head := outCell n k j
              regs := Function.update rgS simRTmp2 bitVal
              qlen := j + 1
              qtape := qtF } := by
          rw [BSSMachine.step_queryPush (by exact hhalted) (by exact h18)]
          simp [qtF]
        have s19 : M.toReal.step A
            { c with
              pc := base + 19
              head := outCell n k j
              regs := Function.update rgS simRTmp2 bitVal
              qlen := j + 1
              qtape := qtF } =
            { c with
              pc := base + 2
              head := outCell n k j
              regs := rgF
              qlen := j + 1
              qtape := qtF } := by
          rw [BSSMachine.step_add (by exact hhalted) (by exact h19)]
          simp [Function.update_of_ne hIdxNe.2.2.2.2.2.2, hrIS, hr1S, rgF]
        exact BSSSteps.cons_step s17 (BSSSteps.cons_step s18 (BSSSteps.one_of_step s19))
      have hOCj := hOutH j hj
      refine ⟨sP + (2 + 5 + sSeek + 3), outCell n k j, rgF, qtF, ?_, hOCj, ?_, ?_, ?_, ?_, ?_, ?_,
        hstP.trans (((hstB.trans hstA).trans hstS).trans hstT)⟩
      · dsimp only [cA, cB, cP] at hsSeek
        have h1' : 2 + 5 + sSeek + 3 ≤ 12 * H + 15 := by omega
        calc sP + (2 + 5 + sSeek + 3) ≤ j * (12 * H + 15) + (12 * H + 15) := Nat.add_le_add hsP h1'
          _ = (j + 1) * (12 * H + 15) := by ring
      · simp [rgF, Function.update_of_ne hIdxNe.2.2.2.1.symm, hr1S]
      · simp [rgF, Function.update_of_ne hIdxNe.1.symm, hrHS]
      · simp only [rgF, Function.update_of_ne hIdxNe.2.1.symm,
          Function.update_of_ne (by decide : simRLen ≠ simRTmp2)]
        rw [hpresS simRLen (by decide) (by decide)]; dsimp only [cA]
        rw [hpresA simRLen (by decide) (by decide)]; simp [cB, rgB, hrLP]
      · simp only [rgF, Function.update_of_ne hIdxNe.2.2.1.symm,
          Function.update_of_ne (by decide : simROutLen ≠ simRTmp2)]
        rw [hpresS simROutLen (by decide) (by decide)]; dsimp only [cA]
        rw [hpresA simROutLen (by decide) (by decide)]; simp [cB, rgB, hrOutP]
      · simp [rgF]
      · intro i hi
        by_cases hieq : i = j
        · subst hieq; simp [qtF, bitVal]
        · simp [qtF, Function.update_of_ne hieq, hqtP i (by omega)]
  obtain ⟨sL, hdL, rgL, qtL, hsL, _, _, _, _, hrOutL, hrIL, hqtL, hstL⟩ := hLoop out.length le_rfl
  let cL : BSSConfig :=
    { c with pc := base + 2, head := hdL, regs := rgL, qlen := out.length, qtape := qtL }
  have hQEq : cL.currentQuery = bitsToReals out := by
    apply List.ext_getElem (by simp [cL, length_bitsToReals])
    intro i hi₁ hi₂
    rw [BSSConfig.currentQuery_getElem cL hi₁, bitsToReals_getElem out hi₂]
    exact hqtL i (by simpa [cL] using hi₁)
  -- Exit loop (`base + 2` → `base + 3` → `base + 20`), query oracle, and accept/reject (4 steps).
  let c20 : BSSConfig :=
    { cL with pc := base + 20, regs :=
      Function.update rgL simRTmp ((out.length : ℝ) - (out.length : ℝ)) }
  have hstExit : BSSSteps M.toReal A 2 cL c20 := by
    have s2 : M.toReal.step A cL =
        { cL with pc := base + 3, regs :=
          Function.update rgL simRTmp ((out.length : ℝ) - (out.length : ℝ)) } := by
      rw [BSSMachine.step_sub (by exact hhalted) (by exact h2)]
      simp [cL, hrIL, hrOutL]
    have s3 : M.toReal.step A
        { cL with pc := base + 3, regs :=
          Function.update rgL simRTmp ((out.length : ℝ) - (out.length : ℝ)) } = c20 := by
      rw [BSSMachine.step_branchGe (by exact hhalted) (by exact h3)]
      simp [c20]
    exact BSSSteps.cons_step s2 (BSSSteps.one_of_step s3)
  have hQ20 : c20.currentQuery = bitsToReals out := hQEq
  by_cases hmem : bitsToReals out ∈ A
  · refine ⟨2 + sL + 4, { c20 with pc := base + 21, qlen := 0, halted := some true },
      by omega, fun _ => rfl, fun hnot => absurd hmem hnot, ?_⟩
    have hstQ : BSSSteps M.toReal A 2 c20
        { c20 with pc := base + 21, qlen := 0, halted := some true } := by
      have s20 : M.toReal.step A c20 = { c20 with pc := base + 21, qlen := 0 } := by
        rw [BSSMachine.step_queryOracle (by exact hhalted) (by exact h20)]
        simp [hQ20, hmem]
      have s21 : M.toReal.step A { c20 with pc := base + 21, qlen := 0 } =
          { c20 with pc := base + 21, qlen := 0, halted := some true } :=
        BSSMachine.step_accept (by exact hhalted) (by exact h21)
      exact BSSSteps.cons_step s20 (BSSSteps.one_of_step s21)
    exact (hst0.trans hstL).trans (hstExit.trans hstQ)
  · refine ⟨2 + sL + 4, { c20 with pc := base + 22, qlen := 0, halted := some false },
      by omega, fun h => absurd h hmem, fun _ => rfl, ?_⟩
    have hstQ : BSSSteps M.toReal A 2 c20
        { c20 with pc := base + 22, qlen := 0, halted := some false } := by
      have s20 : M.toReal.step A c20 = { c20 with pc := base + 22, qlen := 0 } := by
        rw [BSSMachine.step_queryOracle (by exact hhalted) (by exact h20)]
        simp [hQ20, hmem]
      have s22 : M.toReal.step A { c20 with pc := base + 22, qlen := 0 } =
          { c20 with pc := base + 22, qlen := 0, halted := some false } :=
        BSSMachine.step_reject (by exact hhalted) (by exact h22)
      exact BSSSteps.cons_step s20 (BSSSteps.one_of_step s22)
    exact (hst0.trans hstL).trans (hstExit.trans hstQ)

/-- **Polynomial-time preprocessing before an oracle query lies in `∃ℝ^A`**: for any
polynomial-time computable `f : List Bool → List Bool` and any real oracle `A : Set (List ℝ)`,
`{w | bitsToReals (f w) ∈ A} ∈ ExistsRWithOracle A`. -/
theorem polyTime_oracleQuery_mem_ExistsRWithOracle {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) (A : Set (List ℝ)) :
    {w : List Bool | bitsToReals (f w) ∈ A} ∈ ExistsRWithOracle A := by
  classical
  obtain ⟨pTime, pSpace, hpT, _, k, State, hFin, tm, hComp⟩ := hf
  have : Fintype State := Fintype.ofFinite State
  let e : State ≃ Fin (Fintype.card State) := Fintype.equivFin State
  let base := tmPhaseDonePC (k := k) e
  let M : RationalBSSMachine := ⟨emitTMPhase e tm ++ emitOracleQueryCont base k⟩
  obtain ⟨cT, dT, hcT⟩ := Cslib.polynomiallyBounded_iff_le.mp hpT
  -- Bound `T(w) ≤ cT * (w.length + 1) ^ dT` by a `Polynomial ℕ`.
  let qT : Polynomial ℕ := Polynomial.C cT * (Polynomial.X + 1) ^ dT
  let HPoly : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 2) + Polynomial.C (2 * k + 1) * (qT + 1) + Polynomial.C (2 * k + 2)
  let stepCostPoly : Polynomial ℕ :=
    Polynomial.C (2 * k + 2) * (Polynomial.C 12 * HPoly + Polynomial.C 14) +
    Polynomial.C (5 * (k + 2) * (allTMKeys (k := k) e).length + 30)
  let totalPoly : Polynomial ℕ :=
    Polynomial.C (7 + k + 6) + qT * stepCostPoly + qT * (Polynomial.C 12 * HPoly + Polynomial.C 15)
  refine ⟨M, totalPoly, fun w => ?_⟩
  have hRun := hComp w
  obtain ⟨rp, hrpHead, hrpHalt, hrpOut, hrpLen, _⟩ :=
    (computesInTimeAndSpace_iff_exists_runPath (tm := tm) (input := w)
      (output := f w) (t := pTime w.length) (s := pSpace w.length)).mp hRun
  have hTle : pTime w.length ≤ qT.eval w.length := by
    simpa [qT] using hcT w.length
  have hHaltT : (tm.runFrom (tm.initCfg w) (qT.eval w.length)).state = none := by
    have h1 : tm.runFrom (tm.initCfg w) rp.length = rp.last := by
      rw [← hrpHead]; exact (tm.runPath_last_eq_runFrom rp).symm
    have h2 : (tm.runFrom (tm.initCfg w) rp.length).state = none := by
      rw [h1]; exact hrpHalt
    rw [tm.runFrom_eq_of_halt (tm.initCfg w) (hrpLen.trans hTle) h2, h2]
  have hOutEq : (tm.runFrom (tm.initCfg w) (qT.eval w.length)).output = f w := by
    have h1 : tm.runFrom (tm.initCfg w) rp.length = rp.last := by
      rw [← hrpHead]; exact (tm.runPath_last_eq_runFrom rp).symm
    have h2 : (tm.runFrom (tm.initCfg w) rp.length).state = none := by
      rw [h1]; exact hrpHalt
    rw [tm.runFrom_eq_of_halt (tm.initCfg w) (hrpLen.trans hTle) h2, h1, hrpOut]
  have hOutLenLe : (f w).length ≤ qT.eval w.length := by
    rw [← hOutEq]; exact (runFrom_workTapePos_and_output_le tm w (qT.eval w.length)).2
  have hHEval : HPoly.eval w.length =
      (w.length + 2) + (2 * k + 1) * (qT.eval w.length + 1) + 2 * k + 2 := by
    simp [HPoly]; ring
  have hTmBlk : CodeBlockAt M 0 (emitTMPhase e tm) := (codeBlockAt_self M.code).append_left
  have hOqBlk : CodeBlockAt M base (emitOracleQueryCont base k) := by
    have := (codeBlockAt_self M.code).append_right
    simpa [emitTMPhase_length, base] using this
  have hRunAny : ∀ z : List ℝ, ∃ (steps : ℕ) (c' : BSSConfig),
      steps ≤ totalPoly.eval w.length ∧
      (bitsToReals (f w) ∈ A → c'.halted = some true) ∧
      (bitsToReals (f w) ∉ A → c'.halted = some false) ∧
      BSSSteps M.toReal A steps (BSSConfig.init (bitsToReals w) z) c' := by
    intro z
    obtain ⟨s1, c1, hs1, hpc1, hhalted1, hHd1, _, hr1, hrH1, hrL1, hrOut1, htpOut1, _, hst1⟩ :=
      emitTMPhase_sim e tm M A hTmBlk w z hHaltT
    rw [hOutEq] at hrOut1 htpOut1
    obtain ⟨s2, c2, hs2, hT2, hF2, hst2⟩ :=
      emitOracleQueryCont_sim hOqBlk c1 (f w) (HPoly.eval w.length) hhalted1 hpc1 hr1 hrH1 hrL1
        hrOut1 (by rwa [hHEval])
        (fun j hj => by
          have h0 := outCell_le_bound w.length k j
          rw [hHEval]
          have : (2 * k + 1) * j ≤ (2 * k + 1) * (qT.eval w.length + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          omega)
        htpOut1
    refine ⟨s1 + s2, c2, ?_, hT2, hF2, hst1.trans hst2⟩
    have hStepEval : stepCostPoly.eval w.length =
        (2 * k + 2) * (12 * HPoly.eval w.length + 14) +
        5 * (k + 2) * (allTMKeys (k := k) e).length + 30 := by
      simp [stepCostPoly]; ring
    have hTotEval : totalPoly.eval w.length =
        (7 + k + 6) + qT.eval w.length * stepCostPoly.eval w.length +
        qT.eval w.length * (12 * HPoly.eval w.length + 15) := by
      simp [totalPoly]
    rw [hTotEval, hStepEval]
    rw [← hHEval] at hs1
    have hs2' : s2 ≤ 6 + qT.eval w.length * (12 * HPoly.eval w.length + 15) :=
      hs2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hOutLenLe) 6)
    omega
  constructor
  · intro hmem
    obtain ⟨steps, c', hle, hT, _, hst⟩ := hRunAny []
    exact ⟨[], hst.toAcceptsIn (hT hmem) hle⟩
  · rintro ⟨z, hacc⟩
    obtain ⟨steps, c', hle, _, hF, hst⟩ := hRunAny z
    by_contra hnot
    have h1 : (M.toReal.run A (bitsToReals w) z steps).halted = some false := by
      rw [hst.eq_run, hF hnot]
    have h2 := BSSMachine.run_eq_of_halted hle h1
    rw [BSSMachine.acceptsIn_iff] at hacc
    rw [h2, h1] at hacc
    simp at hacc

end Papers.arxiv_2502_00680
