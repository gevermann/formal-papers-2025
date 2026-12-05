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

public import Papers.arxiv_2502_00680.BSSTMSimCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Block Correctness Proofs for Multi-Tape TM Simulation on Rational BSS Machines

This module proves the individual block simulation specifications (`emitTMInit_sim`,
`emitReadInput_sim`, `emitReadAllWork_sim`, `emitMoveInPos_sim`, `emitActWorkOne_sim`, and
`emitActOutput_sim`) used to assemble `emitTMPhase_sim` in `BSSTMSim`.

## Main results

* `Papers.arxiv_2502_00680.emitTMInit_sim`
* `Papers.arxiv_2502_00680.emitReadInput_sim`
* `Papers.arxiv_2502_00680.emitReadAllWork_sim`
* `Papers.arxiv_2502_00680.emitMoveInPos_sim`
* `Papers.arxiv_2502_00680.emitActWorkOne_sim`
* `Papers.arxiv_2502_00680.emitActOutput_sim`
-/

public section

namespace Papers.arxiv_2502_00680

open Turing Turing.MultiTapeTM

private theorem simRWSym_ne_of_lt11 {k r a : ℕ} (ha : a < 11) : simRWSym k r ≠ a :=
  simRWSym_ne_of_lt (by omega)

/-- Initialization of `emitTMPhase`: after `7 + k` steps from `BSSConfig.init (bitsToReals w) z`,
we reach `pc = 7 + k`, `head = 0`, satisfying `TMSimInv e w (tm.initCfg w)`. -/
theorem emitTMInit_sim {k N : ℕ} {State : Type} (e : State ≃ Fin N)
    (tm : MultiTapeTM k Bool State) (M : RationalBSSMachine) (A : Set (List ℝ))
    (hBlk : CodeBlockAt M 0 (emitTMInit (k := k) e tm.q₀)) (w : List Bool) (z : List ℝ) :
    ∃ c₁ : BSSConfig,
      c₁.pc = 7 + k ∧ c₁.head = 0 ∧ c₁.qlen = 0 ∧ c₁.qtape = (fun _ => 0) ∧
      c₁.wit = (BSSConfig.init (bitsToReals w) z).wit ∧
      TMSimInv e w (tm.initCfg w) c₁ ∧
      BSSSteps M.toReal A (7 + k) (BSSConfig.init (bitsToReals w) z) c₁ := by
  have hPre := hBlk.append_left
  have hWork := hBlk.append_right
  have hPreAt : ∀ j (hj : j < 7),
      M.toReal.code[j]? = some
        (([BSSInstr.const simRZero 0 1, .const simROne 1 2, .const simRHead 0 3,
           .load simRLen 4, .const simRInPos 1 5, .const simROutLen 0 6,
           .const simRState ((e tm.q₀).val : ℚ) 7][j]).map (↑)) := by
    intro j hj
    simpa using hPre.at_offset hj
  let c0 := BSSConfig.init (bitsToReals w) z
  let r1 := Function.update c0.regs simRZero 0
  let r2 := Function.update r1 simROne 1
  let r3 := Function.update r2 simRHead 0
  let r4 := Function.update r3 simRLen (w.length : ℝ)
  let r5 := Function.update r4 simRInPos 1
  let r6 := Function.update r5 simROutLen 0
  let regs7 : ℕ → ℝ := Function.update r6 simRState ((e tm.q₀).val : ℝ)
  have h7 : BSSSteps M.toReal A 7 c0 { c0 with pc := 7, regs := regs7 } := by
    have h0 : M.toReal.code[0]? = some (.const simRZero 0 1) := by
      have h : M.toReal.code[0]? = some ((BSSInstr.const simRZero (0 : ℚ) 1).map (↑)) :=
        hPreAt 0 (by omega)
      simpa only [BSSInstr.map_const, Rat.cast_zero] using h
    have h1 : M.toReal.code[1]? = some (.const simROne 1 2) := by
      have h : M.toReal.code[1]? = some ((BSSInstr.const simROne (1 : ℚ) 2).map (↑)) :=
        hPreAt 1 (by omega)
      simpa only [BSSInstr.map_const, Rat.cast_one] using h
    have h2 : M.toReal.code[2]? = some (.const simRHead 0 3) := by
      have h : M.toReal.code[2]? = some ((BSSInstr.const simRHead (0 : ℚ) 3).map (↑)) :=
        hPreAt 2 (by omega)
      simpa only [BSSInstr.map_const, Rat.cast_zero] using h
    have h3 : M.toReal.code[3]? = some (.load simRLen 4) := by
      have h : M.toReal.code[3]? = some ((BSSInstr.load (K := ℚ) simRLen 4).map ((↑) : ℚ → ℝ)) :=
        hPreAt 3 (by omega)
      simpa only [BSSInstr.map_load] using h
    have h4 : M.toReal.code[4]? = some (.const simRInPos 1 5) := by
      have h : M.toReal.code[4]? = some ((BSSInstr.const simRInPos (1 : ℚ) 5).map (↑)) :=
        hPreAt 4 (by omega)
      simpa only [BSSInstr.map_const, Rat.cast_one] using h
    have h5 : M.toReal.code[5]? = some (.const simROutLen 0 6) := by
      have h : M.toReal.code[5]? = some ((BSSInstr.const simROutLen (0 : ℚ) 6).map (↑)) :=
        hPreAt 5 (by omega)
      simpa only [BSSInstr.map_const, Rat.cast_zero] using h
    have h6 : M.toReal.code[6]? = some (.const simRState ((e tm.q₀).val : ℝ) 7) := by
      have h : M.toReal.code[6]? =
          some ((BSSInstr.const simRState ((e tm.q₀).val : ℚ) 7).map (↑)) := hPreAt 6 (by omega)
      simpa only [BSSInstr.map_const, Rat.cast_natCast] using h
    have ht0 : c0.tape c0.head = (w.length : ℝ) := by
      simp [c0, BSSConfig.init_tape_apply, length_bitsToReals]
    have s0 : M.toReal.step A c0 = { c0 with pc := 1, regs := r1 } :=
      BSSMachine.step_const (by simp [c0]) (by simpa [c0] using h0)
    have s1 : M.toReal.step A { c0 with pc := 1, regs := r1 } = { c0 with pc := 2, regs := r2 } :=
      BSSMachine.step_const (by simp [c0]) (by exact h1)
    have s2 : M.toReal.step A { c0 with pc := 2, regs := r2 } = { c0 with pc := 3, regs := r3 } :=
      BSSMachine.step_const (by simp [c0]) (by exact h2)
    have s3 : M.toReal.step A { c0 with pc := 3, regs := r3 } =
        { c0 with pc := 4, regs := r4 } := by
      rw [BSSMachine.step_load (by simp [c0]) (by exact h3)]
      simp [r4, ht0]
    have s4 : M.toReal.step A { c0 with pc := 4, regs := r4 } = { c0 with pc := 5, regs := r5 } :=
      BSSMachine.step_const (by simp [c0]) (by exact h4)
    have s5 : M.toReal.step A { c0 with pc := 5, regs := r5 } = { c0 with pc := 6, regs := r6 } :=
      BSSMachine.step_const (by simp [c0]) (by exact h5)
    have s6 : M.toReal.step A { c0 with pc := 6, regs := r6 } =
        { c0 with pc := 7, regs := regs7 } :=
      BSSMachine.step_const (by simp [c0]) (by exact h6)
    exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
      (BSSSteps.cons_step s3 (BSSSteps.cons_step s4 (BSSSteps.cons_step s5
        (BSSSteps.one_of_step s6))))))
  -- Now run the `k` work-position zeroing instructions `7 .. 7 + k - 1`.
  have hLoop : ∀ j ≤ k, ∃ regs : ℕ → ℝ,
      (∀ r < 11, regs r = regs7 r) ∧
      (∀ r < j, regs (simRWPos r) = 0) ∧
      BSSSteps M.toReal A j { c0 with pc := 7, regs := regs7 } { c0 with pc := 7 + j, regs :=
        regs } := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨regs7, fun _ _ => rfl, fun _ h => by omega, BSSSteps.refl ..⟩
    | succ j ih =>
      intro hj
      obtain ⟨regs, hlt11, hzero, hst⟩ := ih (by omega)
      have hjlt : j < ((List.finRange k).map fun r =>
          BSSInstr.const (simRWPos r.val) (0 : ℚ) (8 + r.val)).length := by
        simp; omega
      have hcode := hWork.at_offset hjlt
      simp only [List.length_cons, List.length_nil, Nat.zero_add, List.getElem_map,
        List.getElem_finRange, BSSInstr.map_const, Rat.cast_zero] at hcode
      have h1 : BSSSteps M.toReal A 1 { c0 with pc := 7 + j, regs := regs }
          { c0 with pc := 7 + (j + 1), regs := Function.update regs (simRWPos j) 0 } := by
        apply BSSSteps.one_of_step
        rw [BSSMachine.step_const (by simp [c0]) (by exact hcode)]
        have hpc8 : 8 + j = 7 + (j + 1) := by omega
        simp [hpc8]
      refine ⟨Function.update regs (simRWPos j) 0, ?_, ?_, hst.trans h1⟩
      · intro r hr
        rw [Function.update_of_ne (simRWPos_ne_of_lt hr).symm]
        exact hlt11 r hr
      · intro r hr
        by_cases hreq : r = j
        · subst hreq; simp
        · rw [Function.update_of_ne (fun h => hreq (simRWPos_injective h))]
          exact hzero r (by omega)
  obtain ⟨regs, hlt11, hzero, hst⟩ := hLoop k le_rfl
  refine ⟨{ c0 with pc := 7 + k, regs := regs }, rfl, rfl, rfl, rfl, rfl, ?_, h7.trans hst⟩
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [hlt11 simRZero (by decide)]; simp [regs7, r6, r5, r4, r3, r2, r1]
  · dsimp only; rw [hlt11 simROne (by decide)]; simp [regs7, r6, r5, r4, r3, r2]
  · dsimp only; rw [hlt11 simRHead (by decide)]; simp [regs7, r6, r5, r4, r3, c0]
  · dsimp only; rw [hlt11 simRLen (by decide)]; simp [regs7, r6, r5, r4]
  · dsimp only; rw [hlt11 simRInPos (by decide)]; simp [regs7, r6, r5, MultiTapeNTM.initCfg]
  · dsimp only; rw [hlt11 simROutLen (by decide)]; simp [regs7, r6, MultiTapeNTM.initCfg]
  · intro q hq
    simp only [MultiTapeNTM.initCfg, Cfg.init, Option.some.injEq] at hq
    subst hq
    dsimp only; rw [hlt11 simRState (by decide)]; simp [regs7]
  · intro r
    simp [hzero r.val r.isLt, MultiTapeNTM.initCfg]
  · simp [c0, BSSConfig.init_tape_apply, length_bitsToReals]
  · intro i hi
    have hi' : i < (bitsToReals w).length := by rw [length_bitsToReals]; exact hi
    dsimp only [c0]
    rw [BSSConfig.init_tape_apply]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      hi', ↓reduceDIte, bitsToReals_getElem w hi']
  · intro j hj
    simp [MultiTapeNTM.initCfg] at hj
  · intro r z'
    have hgt := workCell_gt_n w.length k r z'
    simp [c0, BSSConfig.init_tape_apply, length_bitsToReals,
      show workCell w.length k r z' ≠ 0 by omega,
      show ¬ workCell w.length k r z' - 1 < w.length by omega, MultiTapeNTM.initCfg]

/-- Reading `inputSymbol` into `simRInSym` takes `≤ 6 * (c.head + w.length + 1) + 12` steps and
preserves `TMSimInv` while moving `head` to `≤ max c.head w.length`. -/
theorem emitReadInput_sim {k N : ℕ} {State : Type} (e : State ≃ Fin N)
    (M : RationalBSSMachine) (A : Set (List ℝ)) {base : ℕ}
    (hBlk : CodeBlockAt M base (emitReadInput base))
    {w : List Bool} {tmCfg : Cfg k Bool State w} {c : BSSConfig}
    (hInv : TMSimInv e w tmCfg c) (hpc : c.pc = base) :
    ∃ (steps : ℕ) (c' : BSSConfig),
      steps ≤ 6 * (c.head + w.length + 1) + 12 ∧
      c'.pc = base + 17 ∧
      c'.head ≤ max c.head w.length ∧
      c'.regs simRInSym = (symCode tmCfg.inputSymbol : ℝ) ∧
      c'.wit = c.wit ∧ c'.qlen = c.qlen ∧ c'.qtape = c.qtape ∧
      TMSimInv e w tmCfg c' ∧
      BSSSteps M.toReal A steps c c' := by
  obtain ⟨hhalted, hr0, hr1, hrH, hrL, hrIn, hrOut, hrSt, hrWP, htp0, htpIn, htpOut, htpW⟩ := hInv
  obtain ⟨h0, h1, h2, h3, h4, h5, hSeekBlk, h14, h15, h16⟩ := hBlk.emitReadInput_instrs
  have hstep0 : M.toReal.step A c =
      { c with pc := base + 1, regs :=
        Function.update c.regs simRTmp ((tmCfg.inputPos.val : ℝ) - 1) } := by
    rw [BSSMachine.step_sub hhalted (by rw [hpc]; exact h0)]
    simp [hrIn, hr1]
  by_cases hpos0 : tmCfg.inputPos.val = 0
  · have hnotge : ¬ ((0 : ℝ) ≤ (tmCfg.inputPos.val : ℝ) - 1) := by simp [hpos0]
    have hsym : tmCfg.inputSymbol = none := inputSymbol_eq_none_of_boundary (Or.inl hpos0)
    let regs' := Function.update (Function.update c.regs simRTmp ((tmCfg.inputPos.val : ℝ) - 1))
      simRInSym 0
    refine ⟨3, { c with pc := base + 17, regs := regs' }, by omega, rfl, le_max_left .., ?_,
      rfl, rfl, rfl, ?_, ?_⟩
    · simp [regs', hsym]
    · refine ⟨hhalted, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htp0, htpIn, htpOut, htpW⟩
      · simp [regs', hr0]
      · simp [regs', hr1]
      · simp [regs', hrH]
      · simp [regs', hrL]
      · simp [regs', hrIn]
      · simp [regs', hrOut]
      · intro q hq; simp [regs', hrSt q hq]
      · intro r
        have h1' : simRWPos r.val ≠ simRInSym := simRWPos_ne_of_lt (by decide)
        have h2' : simRWPos r.val ≠ simRTmp := simRWPos_ne_of_lt (by decide)
        simp [regs', Function.update_of_ne h1', Function.update_of_ne h2', hrWP r]
    · have hstep1 : M.toReal.step A
          { c with
            pc := base + 1
            regs := Function.update c.regs simRTmp ((tmCfg.inputPos.val : ℝ) - 1) } =
          { c with
            pc := base + 4
            regs := Function.update c.regs simRTmp ((tmCfg.inputPos.val : ℝ) - 1) } := by
        rw [BSSMachine.step_branchGe (by exact hhalted) (by exact h1)]
        simp [hnotge]
      have hstep2 : M.toReal.step A
          { c with
            pc := base + 4
            regs := Function.update c.regs simRTmp ((tmCfg.inputPos.val : ℝ) - 1) } =
          { c with pc := base + 17, regs := regs' } :=
        BSSMachine.step_const (by exact hhalted) (by exact h4)
      exact BSSSteps.cons_step hstep0 (BSSSteps.cons_step hstep1 (BSSSteps.one_of_step hstep2))
  · have hge1 : (0 : ℝ) ≤ (tmCfg.inputPos.val : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (tmCfg.inputPos.val : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hpos0)
      linarith
    have hstep1 : M.toReal.step A
        { c with pc := base + 1, regs :=
          Function.update c.regs simRTmp ((tmCfg.inputPos.val : ℝ) - 1) } =
        { c with pc := base + 2, regs :=
          Function.update c.regs simRTmp ((tmCfg.inputPos.val : ℝ) - 1) } := by
      rw [BSSMachine.step_branchGe (by exact hhalted) (by exact h1)]
      simp [hge1]
    have hstep2 : M.toReal.step A
        { c with pc := base + 2, regs :=
          Function.update c.regs simRTmp ((tmCfg.inputPos.val : ℝ) - 1) } =
        { c with
          pc := base + 3
          regs := Function.update
            (Function.update c.regs simRTmp ((tmCfg.inputPos.val : ℝ) - 1))
            simRTmp ((w.length : ℝ) - (tmCfg.inputPos.val : ℝ)) } := by
      rw [BSSMachine.step_sub (by exact hhalted) (by exact h2)]
      simp [hrL, hrIn]
    by_cases hle : tmCfg.inputPos.val ≤ w.length
    · have hge2 : (0 : ℝ) ≤ (w.length : ℝ) - (tmCfg.inputPos.val : ℝ) := by
        have : (tmCfg.inputPos.val : ℝ) ≤ (w.length : ℝ) := Nat.cast_le.mpr hle; linarith
      let regs5 := Function.update
        (Function.update (Function.update c.regs simRTmp ((tmCfg.inputPos.val : ℝ) - 1))
          simRTmp ((w.length : ℝ) - (tmCfg.inputPos.val : ℝ)))
        simRTgt (tmCfg.inputPos.val : ℝ)
      let c5 : BSSConfig := { c with pc := base + 6, regs := regs5 }
      have h5st : BSSSteps M.toReal A 5 c c5 := by
        have hstep3 : M.toReal.step A
            { c with
              pc := base + 3
              regs := Function.update
                (Function.update c.regs simRTmp ((tmCfg.inputPos.val : ℝ) - 1))
                simRTmp ((w.length : ℝ) - (tmCfg.inputPos.val : ℝ)) } =
            { c with
              pc := base + 5
              regs := Function.update
                (Function.update c.regs simRTmp ((tmCfg.inputPos.val : ℝ) - 1))
                simRTmp ((w.length : ℝ) - (tmCfg.inputPos.val : ℝ)) } := by
          rw [BSSMachine.step_branchGe (by exact hhalted) (by exact h3)]
          simp [hge2]
        have hstep4 : M.toReal.step A
            { c with
              pc := base + 5
              regs := Function.update
                (Function.update c.regs simRTmp ((tmCfg.inputPos.val : ℝ) - 1))
                simRTmp ((w.length : ℝ) - (tmCfg.inputPos.val : ℝ)) } = c5 := by
          rw [BSSMachine.step_copy (by exact hhalted) (by exact h5)]
          simp [hrIn, c5, regs5]
        exact BSSSteps.cons_step hstep0 (BSSSteps.cons_step hstep1 (BSSSteps.cons_step hstep2
          (BSSSteps.cons_step hstep3 (BSSSteps.one_of_step hstep4))))
      obtain ⟨sSeek, regsS, hsSeek, hrHS, hpresS, hSeekSteps⟩ :=
        emitSeek_spec hSeekBlk (by decide) (by decide) (by decide) (by decide) (by decide)
          c5 tmCfg.inputPos.val hhalted rfl
          (by simp [c5, regs5, hrH]) (by simp [c5, regs5]) (by simp [c5, regs5, hr1])
      let cS : BSSConfig := { c5 with pc := base + 14, head := tmCfg.inputPos.val, regs := regsS }
      have hbit : c.tape tmCfg.inputPos.val =
        if w[tmCfg.inputPos.val - 1]'(by omega) then 1 else 0 := by
        have h1' := htpIn (tmCfg.inputPos.val - 1) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at h1'
      have hrOneS : regsS simROne = 1 := by
        rw [hpresS simROne (by decide) (by decide)]; simp [c5, regs5, hr1]
      have hrZeroS : regsS simRZero = 0 := by
        rw [hpresS simRZero (by decide) (by decide)]; simp [c5, regs5, hr0]
      let regsF := Function.update
        (Function.update (Function.update regsS simRInSym (c.tape tmCfg.inputPos.val))
          simRInSym (c.tape tmCfg.inputPos.val + 1))
        simRTmp 0
      let cF : BSSConfig := { c5 with pc := base + 17, head := tmCfg.inputPos.val, regs := regsF }
      have hTail : BSSSteps M.toReal A 3 cS cF := by
        have s14 : M.toReal.step A cS =
            { c5 with
              pc := base + 15
              head := tmCfg.inputPos.val
              regs := Function.update regsS simRInSym (c.tape tmCfg.inputPos.val) } :=
          BSSMachine.step_load (by exact hhalted) (by exact h14)
        have s15 : M.toReal.step A
            { c5 with
              pc := base + 15
              head := tmCfg.inputPos.val
              regs := Function.update regsS simRInSym (c.tape tmCfg.inputPos.val) } =
            { c5 with
              pc := base + 16
              head := tmCfg.inputPos.val
              regs := Function.update (Function.update regsS simRInSym (c.tape tmCfg.inputPos.val))
                simRInSym (c.tape tmCfg.inputPos.val + 1) } := by
          rw [BSSMachine.step_add (by exact hhalted) (by exact h15)]
          simp [hrOneS]
        have s16 : M.toReal.step A
            { c5 with
              pc := base + 16
              head := tmCfg.inputPos.val
              regs := Function.update (Function.update regsS simRInSym (c.tape tmCfg.inputPos.val))
                simRInSym (c.tape tmCfg.inputPos.val + 1) } = cF := by
          rw [BSSMachine.step_copy (by exact hhalted) (by exact h16)]
          simp [hrZeroS, cF, regsF]
        exact BSSSteps.cons_step s14 (BSSSteps.cons_step s15 (BSSSteps.one_of_step s16))
      have hsym : tmCfg.inputSymbol = some (w[tmCfg.inputPos.val - 1]'(by omega)) :=
        inputSymbolInner (cfg := tmCfg) (tmCfg.inputPos.val - 1) (by omega) (by omega)
      dsimp only [c5] at hsSeek
      refine ⟨5 + sSeek + 3, cF, by omega, rfl, le_trans hle (le_max_right ..), ?_,
        rfl, rfl, rfl, ?_, (h5st.trans hSeekSteps).trans hTail⟩
      · simp only [cF, regsF, Function.update_of_ne (by decide : simRInSym ≠ simRTmp),
          Function.update_self, hbit, hsym]
        cases w[tmCfg.inputPos.val - 1]'(by omega) <;>
          norm_num [symCode_some_false, symCode_some_true]
      · refine ⟨hhalted, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htp0, htpIn, htpOut, htpW⟩
        · simp [cF, regsF, hrZeroS]
        · simp [cF, regsF, hrOneS]
        · simp [cF, regsF, hrHS]
        · simp [cF, regsF, hpresS simRLen (by decide) (by decide), c5, regs5, hrL]
        · simp [cF, regsF, hpresS simRInPos (by decide) (by decide), c5, regs5, hrIn]
        · simp [cF, regsF, hpresS simROutLen (by decide) (by decide), c5, regs5, hrOut]
        · intro q hq
          simp [cF, regsF, hpresS simRState (by decide) (by decide), c5, regs5, hrSt q hq]
        · intro r
          have h1' : simRWPos r.val ≠ simRTmp := simRWPos_ne_of_lt (by decide)
          have h2' : simRWPos r.val ≠ simRInSym := simRWPos_ne_of_lt (by decide)
          have h3' : simRWPos r.val ≠ simRHead := simRWPos_ne_of_lt (by decide)
          have h4' : simRWPos r.val ≠ simRTgt := simRWPos_ne_of_lt (by decide)
          simp [cF, regsF, Function.update_of_ne h1', Function.update_of_ne h2',
            hpresS (simRWPos r.val) h3' h1', c5, regs5, Function.update_of_ne h4', hrWP r]
    · have hbdry : tmCfg.inputPos.val = w.length + 1 := by have := tmCfg.inputPos.isLt; omega
      have hnotge : ¬ ((0 : ℝ) ≤ (w.length : ℝ) - (tmCfg.inputPos.val : ℝ)) := by
        have : (w.length : ℝ) < (tmCfg.inputPos.val : ℝ) := Nat.cast_lt.mpr (by omega); linarith
      have hsym : tmCfg.inputSymbol = none := inputSymbol_eq_none_of_boundary (Or.inr hbdry)
      let regs' := Function.update
        (Function.update (Function.update c.regs simRTmp ((tmCfg.inputPos.val : ℝ) - 1))
          simRTmp ((w.length : ℝ) - (tmCfg.inputPos.val : ℝ)))
        simRInSym 0
      refine ⟨5, { c with pc := base + 17, regs := regs' }, by omega, rfl, le_max_left .., ?_,
        rfl, rfl, rfl, ?_, ?_⟩
      · simp [regs', hsym]
      · refine ⟨hhalted, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htp0, htpIn, htpOut, htpW⟩
        · simp [regs', hr0]
        · simp [regs', hr1]
        · simp [regs', hrH]
        · simp [regs', hrL]
        · simp [regs', hrIn]
        · simp [regs', hrOut]
        · intro q hq; simp [regs', hrSt q hq]
        · intro r
          have h1' : simRWPos r.val ≠ simRInSym := simRWPos_ne_of_lt (by decide)
          have h2' : simRWPos r.val ≠ simRTmp := simRWPos_ne_of_lt (by decide)
          simp [regs', Function.update_of_ne h1', Function.update_of_ne h2', hrWP r]
      · have hstep3 : M.toReal.step A
            { c with
              pc := base + 3
              regs := Function.update
                (Function.update c.regs simRTmp ((tmCfg.inputPos.val : ℝ) - 1))
                simRTmp ((w.length : ℝ) - (tmCfg.inputPos.val : ℝ)) } =
            { c with
              pc := base + 4
              regs := Function.update
                (Function.update c.regs simRTmp ((tmCfg.inputPos.val : ℝ) - 1))
                simRTmp ((w.length : ℝ) - (tmCfg.inputPos.val : ℝ)) } := by
          rw [BSSMachine.step_branchGe (by exact hhalted) (by exact h3)]
          simp [hnotge]
        have hstep4 : M.toReal.step A
            { c with
              pc := base + 4
              regs := Function.update
                (Function.update c.regs simRTmp ((tmCfg.inputPos.val : ℝ) - 1))
                simRTmp ((w.length : ℝ) - (tmCfg.inputPos.val : ℝ)) } =
            { c with pc := base + 17, regs := regs' } :=
          BSSMachine.step_const (by exact hhalted) (by exact h4)
        exact BSSSteps.cons_step hstep0 (BSSSteps.cons_step hstep1 (BSSSteps.cons_step hstep2
          (BSSSteps.cons_step hstep3 (BSSSteps.one_of_step hstep4))))

/-- Reading all `k` work tape symbols into `simRWSym k 0 .. k-1` preserves `TMSimInv` and
`simRInSym`. -/
theorem emitReadAllWork_sim {k N : ℕ} {State : Type} (e : State ≃ Fin N)
    (M : RationalBSSMachine) (A : Set (List ℝ)) {base : ℕ}
    (hBlk : CodeBlockAt M base (emitReadAllWork base k))
    {w : List Bool} {tmCfg : Cfg k Bool State w} {c : BSSConfig} {H : ℕ}
    (hInv : TMSimInv e w tmCfg c) (hpc : c.pc = base)
    (hHd : c.head ≤ H)
    (hWCell : ∀ r : Fin k, workCell w.length k r (tmCfg.workTapePos r) ≤ H) :
    ∃ (steps : ℕ) (c' : BSSConfig),
      steps ≤ k * (12 * H + 11) ∧
      c'.pc = base + 18 * k ∧
      c'.head ≤ H ∧
      c'.regs simRInSym = c.regs simRInSym ∧
      (∀ r : Fin k, c'.regs (simRWSym k r.val) = (symCode (tmCfg.workTapeSymbols r) : ℝ)) ∧
      c'.wit = c.wit ∧ c'.qlen = c.qlen ∧ c'.qtape = c.qtape ∧
      TMSimInv e w tmCfg c' ∧
      BSSSteps M.toReal A steps c c' := by
  have hLoop : ∀ m (hm : m ≤ k),
      ∃ (steps : ℕ) (c' : BSSConfig),
        steps ≤ m * (12 * H + 11) ∧
        c'.pc = base + 18 * m ∧
        c'.head ≤ H ∧
        c'.regs simRInSym = c.regs simRInSym ∧
        (∀ r : Fin k, r.val < m →
          c'.regs (simRWSym k r.val) = (symCode (tmCfg.workTapeSymbols r) : ℝ)) ∧
        c'.wit = c.wit ∧ c'.qlen = c.qlen ∧ c'.qtape = c.qtape ∧
        TMSimInv e w tmCfg c' ∧
        BSSSteps M.toReal A steps c c' := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨0, c, by omega, by simpa using hpc, hHd, rfl, fun _ hr => by omega,
        rfl, rfl, rfl, hInv, BSSSteps.refl ..⟩
    | succ m ih =>
      intro hm
      obtain ⟨sPrev, c1, hsPrev, hpc1, hHd1, hIn1, hWS1, hW1, hQ1, hQt1, hInv1, hst1⟩ :=
        ih (by omega)
      let r : Fin k := ⟨m, hm⟩
      have hOneBlk : CodeBlockAt M (base + 18 * m) (emitReadWorkOne (base + 18 * m) k r) := by
        have := codeBlockAt_finRange_const (f :=
          fun r : Fin k => emitReadWorkOne (base + 18 * r.val) k r)
          (fun r => emitReadWorkOne_length ..) hBlk r
        simpa [r, Nat.mul_comm] using this
      obtain ⟨hhalted, hr0, hr1, hrH, hrL, hrIn, hrOut, hrSt, hrWP, htp0, htpIn, htpOut, htpW⟩ :=
        hInv1
      -- Step A: `emitWorkAddr` (6 steps)
      obtain ⟨regsA, hrTgtA, hpresA, hstA⟩ :=
        emitWorkAddr_spec (hOneBlk.append_left).append_left c1 w.length (tmCfg.workTapePos r)
          hhalted hpc1 hrL (hrWP r)
      let cA : BSSConfig := { c1 with pc := base + 18 * m + 9, regs := regsA }
      -- Step B: `emitSeek`
      have hSeekBlk : CodeBlockAt M (base + 18 * m + 9)
          (emitSeek (base + 18 * m + 9) simRHead simRTgt simROne simRTmp (base + 18 * m + 17)) := by
        have := (hOneBlk.append_left).append_right
        simpa [emitWorkAddr_length] using this
      obtain ⟨sSeek, regsS, hsSeek, hrHS, hpresS, hstS⟩ :=
        emitSeek_spec hSeekBlk (by decide) (by decide) (by decide) (by decide) (by decide)
          cA (workCell w.length k r (tmCfg.workTapePos r)) hhalted rfl
          (by dsimp only [cA]; rw [hpresA simRHead (by decide) (by decide) (by decide)]; exact hrH)
          hrTgtA
          (by dsimp only [cA]; rw [hpresA simROne (by decide) (by decide) (by decide)]; exact hr1)
      let cS : BSSConfig :=
        { cA with
          pc := base + 18 * m + 17
          head := workCell w.length k r (tmCfg.workTapePos r)
          regs := regsS }
      -- Step C: `load (simRWSym k m)` (1 step)
      have hLoadAt : M.toReal.code[base + 18 * m + 17]? =
          some (.load (simRWSym k m) (base + 18 * m + 18)) := by
        have hR := hOneBlk.append_right
        have hlen17 : (emitWorkAddr (base + 18 * m) k r (base + 18 * m + 9) ++
            emitSeek (base + 18 * m + 9) simRHead simRTgt simROne simRTmp (base + 18 * m +
              17)).length = 17 := by
          simp [emitWorkAddr_length, emitSeek_length]
        have := hR.at_offset (j := 0) (by simp)
        simpa [hlen17, r] using this
      let regsF := Function.update regsS (simRWSym k m)
        (c1.tape (workCell w.length k r (tmCfg.workTapePos r)))
      let cF : BSSConfig :=
        { cS with pc := base + 18 * (m + 1), regs := regsF }
      have hstL : BSSSteps M.toReal A 1 cS cF := by
        apply BSSSteps.one_of_step
        rw [BSSMachine.step_load (by exact hhalted) (by exact hLoadAt)]
        have hpc18 : base + 18 * m + 18 = base + 18 * (m + 1) := by omega
        simp [cS, cA, hpc18, cF, regsF]
      have hPresCore : ∀ reg, reg < 11 → reg ≠ simRHead → reg ≠ simRTgt →
          reg ≠ simRTmp → reg ≠ simRTmp2 → regsF reg = c1.regs reg := by
        intro reg hlt hH' hTgt' hTmp' hTmp2'
        have hne : reg ≠ simRWSym k m := (simRWSym_ne_of_lt11 hlt).symm
        rw [show regsF reg = regsS reg from Function.update_of_ne hne ..]
        rw [hpresS reg hH' hTmp']; dsimp only [cA]; exact hpresA reg hTgt' hTmp' hTmp2'
      have hWCm := hWCell r
      refine ⟨sPrev + (6 + sSeek + 1), cF, ?_, rfl, hWCm, ?_, ?_, hW1, hQ1, hQt1, ?_,
        hst1.trans ((hstA.trans hstS).trans hstL)⟩
      · dsimp only [cA] at hsSeek
        have h1' : 6 + sSeek + 1 ≤ 12 * H + 11 := by omega
        calc sPrev + (6 + sSeek + 1) ≤ m * (12 * H + 11) + (12 * H + 11) :=
          Nat.add_le_add hsPrev h1'
          _ = (m + 1) * (12 * H + 11) := by ring
      · dsimp only [cF]
        rw [hPresCore simRInSym (by decide) (by decide) (by decide) (by decide) (by decide), hIn1]
      · intro r' hr'
        by_cases hreq : r'.val = m
        · have hrEq : r' = r := Fin.ext hreq
          subst hrEq
          simp [cF, regsF, r, htpW r (tmCfg.workTapePos r), Cfg.workTapeSymbols]
        · have hne : simRWSym k r'.val ≠ simRWSym k m := fun h => hreq (simRWSym_injective k h)
          have h1' : simRWSym k r'.val ≠ simRHead := simRWSym_ne_of_lt11 (by decide)
          have h2' : simRWSym k r'.val ≠ simRTgt := simRWSym_ne_of_lt11 (by decide)
          have h3' : simRWSym k r'.val ≠ simRTmp := simRWSym_ne_of_lt11 (by decide)
          have h4' : simRWSym k r'.val ≠ simRTmp2 := simRWSym_ne_of_lt11 (by decide)
          simp only [cF, regsF, Function.update_of_ne hne]
          rw [hpresS _ h1' h3']; dsimp only [cA]; rw [hpresA _ h2' h3' h4']
          exact hWS1 r' (by omega)
      · refine ⟨hhalted, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htp0, htpIn, htpOut, htpW⟩
        · dsimp only [cF]
          rw [hPresCore simRZero (by decide) (by decide) (by decide) (by decide) (by decide), hr0]
        · dsimp only [cF]
          rw [hPresCore simROne (by decide) (by decide) (by decide) (by decide) (by decide), hr1]
        · have hne : simRHead ≠ simRWSym k m := (simRWSym_ne_of_lt11 (by decide)).symm
          simp [cF, cS, regsF, Function.update_of_ne hne, hrHS]
        · dsimp only [cF]
          rw [hPresCore simRLen (by decide) (by decide) (by decide) (by decide) (by decide), hrL]
        · dsimp only [cF]
          rw [hPresCore simRInPos (by decide) (by decide) (by decide) (by decide) (by decide), hrIn]
        · dsimp only [cF]
          rw [hPresCore simROutLen (by decide) (by decide) (by decide) (by decide) (by decide),
            hrOut]
        · intro q hq
          dsimp only [cF]
          rw [hPresCore simRState (by decide) (by decide) (by decide) (by decide) (by decide),
            hrSt q hq]
        · intro r'
          have h1' : simRWPos r'.val ≠ simRWSym k m :=
            Nat.ne_of_lt (simRWPos_lt_simRWSym r'.isLt)
          have h2' : simRWPos r'.val ≠ simRHead := simRWPos_ne_of_lt (by decide)
          have h3' : simRWPos r'.val ≠ simRTgt := simRWPos_ne_of_lt (by decide)
          have h4' : simRWPos r'.val ≠ simRTmp := simRWPos_ne_of_lt (by decide)
          have h5' : simRWPos r'.val ≠ simRTmp2 := simRWPos_ne_of_lt (by decide)
          simp only [cF, regsF, Function.update_of_ne h1']
          rw [hpresS _ h2' h4']; dsimp only [cA]; rw [hpresA _ h3' h4' h5', hrWP r']
  obtain ⟨steps, c', hs, hpc', hHd', hIn', hWS', hW', hQ', hQt', hInv', hst⟩ := hLoop k le_rfl
  exact ⟨steps, c', hs, hpc', hHd', hIn', fun r => hWS' r r.isLt, hW', hQ', hQt', hInv', hst⟩

/-- Executing `emitMoveInPos` updates `simRInPos` to `(moveInputPos tmCfg.inputPos m).val`. -/
theorem emitMoveInPos_sim {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base n : ℕ} {m : SignType}
    (hBlk : CodeBlockAt M base (emitMoveInPos base m))
    (c : BSSConfig) (pos : Fin (n + 2))
    (hhalted : c.halted = none) (hpc : c.pc = base)
    (hrZero : c.regs simRZero = 0) (hrOne : c.regs simROne = 1)
    (hrLen : c.regs simRLen = (n : ℝ)) (hrIn : c.regs simRInPos = (pos.val : ℝ)) :
    ∃ (steps : ℕ) (regs' : ℕ → ℝ),
      steps ≤ 3 ∧
      regs' simRInPos = ((moveInputPos pos m).val : ℝ) ∧
      (∀ r, r ≠ simRInPos → r ≠ simRTmp → regs' r = c.regs r) ∧
      BSSSteps M.toReal A steps c { c with pc := base + 3, regs := regs' } := by
  cases m with
  | zero =>
    have h0 := hBlk.emitMoveInPos_zero_at0
    refine ⟨1, Function.update c.regs simRTmp 0, by omega, ?_, ?_, ?_⟩
    · simp [hrIn, moveInputPos_zero]
    · intro r _ hrT; simp [Function.update_of_ne hrT]
    · apply BSSSteps.one_of_step
      rw [BSSMachine.step_copy hhalted (by rw [hpc]; exact h0), hrZero]
  | neg =>
    obtain ⟨h0, h1, h2⟩ := hBlk.emitMoveInPos_neg_instrs
    have s0 : M.toReal.step A c =
        { c with pc := base + 1, regs := Function.update c.regs simRTmp ((pos.val : ℝ) - 1) } := by
      rw [BSSMachine.step_sub hhalted (by rw [hpc]; exact h0), hrIn, hrOne]
    by_cases hp0 : pos = 0
    · subst hp0
      refine ⟨2, Function.update c.regs simRTmp (((0 : Fin (n +
        2)).val : ℝ) - 1), by omega, ?_, ?_, ?_⟩
      · simp [hrIn, moveInputPos_leftBoundary]
      · intro r _ hrT; simp [Function.update_of_ne hrT]
      · have s1 : M.toReal.step A
            { c with
              pc := base + 1
              regs := Function.update c.regs simRTmp (((0 : Fin (n + 2)).val : ℝ) - 1) } =
            { c with
              pc := base + 3
              regs := Function.update c.regs simRTmp (((0 : Fin (n + 2)).val : ℝ) - 1) } := by
          rw [BSSMachine.step_branchGe (by exact hhalted) (by exact h1)]
          simp
        exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
    · have hpos1 : 1 ≤ pos.val := Nat.pos_of_ne_zero fun h => hp0 (Fin.ext h)
      have hge : (0 : ℝ) ≤ (pos.val : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (pos.val : ℝ) := by exact_mod_cast hpos1
        linarith
      let regs' := Function.update (Function.update c.regs simRTmp ((pos.val : ℝ) - 1))
        simRInPos ((pos.val : ℝ) - 1)
      refine ⟨3, regs', le_rfl, ?_, ?_, ?_⟩
      · simp only [regs', Function.update_self, moveInputPos_neg_of_ne_left pos hp0]
        rw [Nat.cast_sub hpos1, Nat.cast_one]
      · intro r hrI hrT; simp [regs', Function.update_of_ne hrI, Function.update_of_ne hrT]
      · have s1 : M.toReal.step A
            { c with
              pc := base + 1
              regs := Function.update c.regs simRTmp ((pos.val : ℝ) - 1) } =
            { c with
              pc := base + 2
              regs := Function.update c.regs simRTmp ((pos.val : ℝ) - 1) } := by
          rw [BSSMachine.step_branchGe (by exact hhalted) (by exact h1)]
          simp [hge]
        have s2 : M.toReal.step A
            { c with
              pc := base + 2
              regs := Function.update c.regs simRTmp ((pos.val : ℝ) - 1) } =
            { c with pc := base + 3, regs := regs' } := by
          rw [BSSMachine.step_sub (by exact hhalted) (by exact h2)]
          simp [hrIn, hrOne, regs']
        exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))
  | pos =>
    obtain ⟨h0, h1, h2⟩ := hBlk.emitMoveInPos_pos_instrs
    have s0 : M.toReal.step A c =
        { c with pc := base + 1, regs :=
          Function.update c.regs simRTmp ((n : ℝ) - (pos.val : ℝ)) } := by
      rw [BSSMachine.step_sub hhalted (by rw [hpc]; exact h0), hrLen, hrIn]
    by_cases hpR : pos.val = n + 1
    · have hnotge : ¬ ((0 : ℝ) ≤ (n : ℝ) - (pos.val : ℝ)) := by
        rw [hpR]; push_cast; linarith
      have hposEq : pos = ⟨n + 1, by omega⟩ := Fin.ext hpR
      refine ⟨2, Function.update c.regs simRTmp ((n : ℝ) - (pos.val : ℝ)), by omega, ?_, ?_, ?_⟩
      · simp [hrIn, hposEq, moveInputPos_rightBoundary]
      · intro r _ hrT; simp [Function.update_of_ne hrT]
      · have s1 : M.toReal.step A
            { c with
              pc := base + 1
              regs := Function.update c.regs simRTmp ((n : ℝ) - (pos.val : ℝ)) } =
            { c with
              pc := base + 3
              regs := Function.update c.regs simRTmp ((n : ℝ) - (pos.val : ℝ)) } := by
          rw [BSSMachine.step_branchGe (by exact hhalted) (by exact h1)]
          simp [hnotge]
        exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
    · have hle : pos.val ≤ n := by have := pos.isLt; omega
      have hge : (0 : ℝ) ≤ (n : ℝ) - (pos.val : ℝ) := by
        have : (pos.val : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hle
        linarith
      let regs' := Function.update (Function.update c.regs simRTmp ((n : ℝ) - (pos.val : ℝ)))
        simRInPos ((pos.val : ℝ) + 1)
      refine ⟨3, regs', le_rfl, ?_, ?_, ?_⟩
      · simp only [regs', Function.update_self, moveInputPos_pos_of_ne_right pos hpR,
          Nat.cast_add, Nat.cast_one]
      · intro r hrI hrT; simp [regs', Function.update_of_ne hrI, Function.update_of_ne hrT]
      · have s1 : M.toReal.step A
            { c with
              pc := base + 1
              regs := Function.update c.regs simRTmp ((n : ℝ) - (pos.val : ℝ)) } =
            { c with
              pc := base + 2
              regs := Function.update c.regs simRTmp ((n : ℝ) - (pos.val : ℝ)) } := by
          rw [BSSMachine.step_branchGe (by exact hhalted) (by exact h1)]
          simp [hge]
        have s2 : M.toReal.step A
            { c with
              pc := base + 2
              regs := Function.update c.regs simRTmp ((n : ℝ) - (pos.val : ℝ)) } =
            { c with pc := base + 3, regs := regs' } := by
          rw [BSSMachine.step_add (by exact hhalted) (by exact h2)]
          simp [hrIn, hrOne, regs']
        exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))

/-- Executing one `emitActWorkOne` block updates work tape `r` and `simRWPos r.val` according to
`actW`, leaving all other tape cells and non-scratch registers unchanged. -/
theorem emitActWorkOne_sim {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base k n : ℕ} {r : Fin k} {actW : Option (Option Bool) × SignType}
    (hBlk : CodeBlockAt M base (emitActWorkOne base k r actW))
    (c : BSSConfig) (z : ℤ) (H : ℕ)
    (hhalted : c.halted = none) (hpc : c.pc = base)
    (hrZero : c.regs simRZero = 0) (hrOne : c.regs simROne = 1)
    (hrHead : c.regs simRHead = (c.head : ℝ)) (hrLen : c.regs simRLen = (n : ℝ))
    (hrPos : c.regs (simRWPos r.val) = (z : ℝ))
    (hHd : c.head ≤ H) (hWC : workCell n k r z ≤ H) :
    ∃ (steps : ℕ) (head' : ℕ) (regs' : ℕ → ℝ) (tape' : ℕ → ℝ),
      steps ≤ 12 * H + 13 ∧
      head' ≤ H ∧
      regs' simRHead = (head' : ℝ) ∧
      regs' (simRWPos r.val) = ((z + actW.2 : ℤ) : ℝ) ∧
      (∀ reg, reg ≠ simRHead → reg ≠ simRTgt → reg ≠ simRTmp → reg ≠ simRTmp2 →
        reg ≠ simRWPos r.val → regs' reg = c.regs reg) ∧
      (match actW.1 with
        | none => tape' = c.tape
        | some sym => tape' = Function.update c.tape (workCell n k r z) (symCode sym : ℝ)) ∧
      BSSSteps M.toReal A steps c { c with pc := base + 20, head := head', regs := regs', tape :=
        tape' } := by
  -- Phase 1: write block reaching `base + 19`
  have hWrite :
      ∃ (s₁ : ℕ) (head₁ : ℕ) (regs₁ : ℕ → ℝ) (tape₁ : ℕ → ℝ),
        s₁ ≤ 12 * H + 12 ∧ head₁ ≤ H ∧
        regs₁ simRHead = (head₁ : ℝ) ∧
        (∀ reg, reg ≠ simRHead → reg ≠ simRTgt → reg ≠ simRTmp → reg ≠ simRTmp2 →
          regs₁ reg = c.regs reg) ∧
        (match actW.1 with
          | none => tape₁ = c.tape
          | some sym => tape₁ = Function.update c.tape (workCell n k r z) (symCode sym : ℝ)) ∧
        BSSSteps M.toReal A s₁ c { c with pc := base + 19, head := head₁, regs := regs₁, tape :=
          tape₁ } := by
    rcases actW with ⟨optW, mv⟩
    cases optW with
    | none =>
      have h0 := (hBlk.append_left).at_offset (j := 0) (by simp); rw [Nat.add_zero] at h0
      simp only [List.getElem_replicate, BSSInstr.map_copy] at h0
      refine ⟨1, c.head, Function.update c.regs simRTmp 0, c.tape, by omega, hHd, ?_, ?_, rfl, ?_⟩
      · simp [hrHead]
      · intro reg _ _ hTmp _; simp [Function.update_of_ne hTmp]
      · apply BSSSteps.one_of_step
        rw [BSSMachine.step_copy hhalted (by rw [hpc]; exact h0), hrZero]
    | some sym =>
      have hWBlk := hBlk.append_left
      obtain ⟨regsA, hrTgtA, hpresA, hstA⟩ :=
        emitWorkAddr_spec (hWBlk.append_left).append_left c n z hhalted hpc hrLen hrPos
      let cA : BSSConfig := { c with pc := base + 9, regs := regsA }
      have hSeekBlk : CodeBlockAt M (base + 9)
          (emitSeek (base + 9) simRHead simRTgt simROne simRTmp (base + 17)) := by
        have := (hWBlk.append_left).append_right
        simpa [emitWorkAddr_length] using this
      obtain ⟨sSeek, regsS, hsSeek, hrHS, hpresS, hstS⟩ :=
        emitSeek_spec hSeekBlk (by decide) (by decide) (by decide) (by decide) (by decide)
          cA (workCell n k r z) hhalted rfl
          (by
            dsimp only [cA]
            rw [hpresA simRHead (by decide) (by decide) (by decide)]; exact hrHead)
          hrTgtA
          (by dsimp only [cA]; rw [hpresA simROne (by decide) (by decide) (by decide)]; exact hrOne)
      let cS : BSSConfig :=
        { cA with pc := base + 17, head := workCell n k r z, regs := regsS }
      have hTailBlk := hWBlk.append_right
      have hlen17 : (emitWorkAddr base k r (base + 9) ++
          emitSeek (base + 9) simRHead simRTgt simROne simRTmp (base + 17)).length = 17 := by
        simp [emitWorkAddr_length, emitSeek_length]
      have h17 := hTailBlk.at_offset (j := 0) (by simp)
      have h18 := hTailBlk.at_offset (j := 1) (by simp)
      simp only [hlen17, List.getElem_cons_zero, List.getElem_cons_succ,
        BSSInstr.map_const, BSSInstr.map_store] at h17 h18
      let regsF := Function.update regsS simRTmp2 (symCode sym : ℝ)
      let tapeF := Function.update c.tape (workCell n k r z) (symCode sym : ℝ)
      have hstT : BSSSteps M.toReal A 2 cS
          { c with pc := base + 19, head := workCell n k r z, regs := regsF, tape := tapeF } := by
        have s17 : M.toReal.step A cS =
            { c with pc := base + 18, head := workCell n k r z, regs := regsF } :=
          BSSMachine.step_const (by exact hhalted) (by exact h17)
        have s18 : M.toReal.step A
            { c with pc := base + 18, head := workCell n k r z, regs := regsF } =
            { c with pc := base + 19, head := workCell n k r z, regs := regsF, tape := tapeF } := by
          rw [BSSMachine.step_store (by exact hhalted) (by exact h18)]
          simp [regsF, tapeF]
        exact BSSSteps.cons_step s17 (BSSSteps.one_of_step s18)
      dsimp only [cA] at hsSeek
      refine ⟨6 + sSeek + 2, workCell n k r z, regsF, tapeF, by omega, hWC, ?_, ?_, rfl,
        (hstA.trans hstS).trans hstT⟩
      · simp [regsF, hrHS]
      · intro reg h1' h2' h3' h4'
        simp only [regsF, Function.update_of_ne h4']
        rw [hpresS reg h1' h3']; dsimp only [cA]; exact hpresA reg h2' h3' h4'
  obtain ⟨s₁, head₁, regs₁, tape₁, hs₁, hHd₁, hrH₁, hpres₁, htp₁, hst₁⟩ := hWrite
  -- Phase 2: single move instruction at `base + 19`
  have h19 : M.toReal.code[base + 19]? = some ((match actW.2 with
      | .zero => BSSInstr.copy simRTmp simRZero (base + 20)
      | .neg => BSSInstr.sub (simRWPos r.val) (simRWPos r.val) simROne (base + 20)
      | .pos => BSSInstr.add (simRWPos r.val) (simRWPos r.val) simROne (base + 20)
      : BSSInstr ℚ).map (↑)) := by
    have h19' := (hBlk.append_right).at_offset (j := 0) (by simp)
    cases hopt : actW.1 <;> cases hmv' : actW.2 <;>
      simpa [hopt, hmv', emitWorkAddr_length, emitSeek_length] using h19'
  have hPosNotScratch : simRWPos r.val ≠ simRHead ∧ simRWPos r.val ≠ simRTgt ∧
      simRWPos r.val ≠ simRTmp ∧ simRWPos r.val ≠ simRTmp2 :=
    ⟨simRWPos_ne_of_lt (by decide), simRWPos_ne_of_lt (by decide),
     simRWPos_ne_of_lt (by decide), simRWPos_ne_of_lt (by decide)⟩
  have hrPos₁ : regs₁ (simRWPos r.val) = (z : ℝ) := by
    rw [hpres₁ _ hPosNotScratch.1 hPosNotScratch.2.1 hPosNotScratch.2.2.1 hPosNotScratch.2.2.2,
      hrPos]
  have hrOne₁ : regs₁ simROne = 1 := by
    rw [hpres₁ simROne (by decide) (by decide) (by decide) (by decide), hrOne]
  have hrZero₁ : regs₁ simRZero = 0 := by
    rw [hpres₁ simRZero (by decide) (by decide) (by decide) (by decide), hrZero]
  cases hmv : actW.2 with
  | zero =>
    rw [hmv] at h19; simp only [BSSInstr.map_copy] at h19
    let regs₂ := Function.update regs₁ simRTmp 0
    have hst2 : BSSSteps M.toReal A 1
        { c with pc := base + 19, head := head₁, regs := regs₁, tape := tape₁ }
        { c with pc := base + 20, head := head₁, regs := regs₂, tape := tape₁ } := by
      apply BSSSteps.one_of_step
      rw [BSSMachine.step_copy (by exact hhalted) (by exact h19)]
      simp [hrZero₁, regs₂]
    refine ⟨s₁ + 1, head₁, regs₂, tape₁, by omega, hHd₁, ?_, ?_, ?_, htp₁, hst₁.trans hst2⟩
    · simp [regs₂, hrH₁]
    · simp [regs₂, Function.update_of_ne hPosNotScratch.2.2.1, hrPos₁]
    · intro reg h1' h2' h3' h4' _
      simp only [regs₂, Function.update_of_ne h3']
      exact hpres₁ reg h1' h2' h3' h4'
  | neg =>
    rw [hmv] at h19; simp only [BSSInstr.map_sub] at h19
    let regs₂ := Function.update regs₁ (simRWPos r.val) ((z : ℝ) - 1)
    have hst2 : BSSSteps M.toReal A 1
        { c with pc := base + 19, head := head₁, regs := regs₁, tape := tape₁ }
        { c with pc := base + 20, head := head₁, regs := regs₂, tape := tape₁ } := by
      apply BSSSteps.one_of_step
      rw [BSSMachine.step_sub (by exact hhalted) (by exact h19)]
      simp [hrPos₁, hrOne₁, regs₂]
    refine ⟨s₁ + 1, head₁, regs₂, tape₁, by omega, hHd₁, ?_, ?_, ?_, htp₁, hst₁.trans hst2⟩
    · simp [regs₂, Function.update_of_ne hPosNotScratch.1.symm, hrH₁]
    · simp only [regs₂, Function.update_self]; change (z : ℝ) - 1 = ((z + (-1 : ℤ) : ℤ) : ℝ)
      push_cast; ring
    · intro reg h1' h2' h3' h4' h5'
      simp only [regs₂, Function.update_of_ne h5']
      exact hpres₁ reg h1' h2' h3' h4'
  | pos =>
    rw [hmv] at h19; simp only [BSSInstr.map_add] at h19
    let regs₂ := Function.update regs₁ (simRWPos r.val) ((z : ℝ) + 1)
    have hst2 : BSSSteps M.toReal A 1
        { c with pc := base + 19, head := head₁, regs := regs₁, tape := tape₁ }
        { c with pc := base + 20, head := head₁, regs := regs₂, tape := tape₁ } := by
      apply BSSSteps.one_of_step
      rw [BSSMachine.step_add (by exact hhalted) (by exact h19)]
      simp [hrPos₁, hrOne₁, regs₂]
    refine ⟨s₁ + 1, head₁, regs₂, tape₁, by omega, hHd₁, ?_, ?_, ?_, htp₁, hst₁.trans hst2⟩
    · simp [regs₂, Function.update_of_ne hPosNotScratch.1.symm, hrH₁]
    · simp only [regs₂, Function.update_self]; change (z : ℝ) + 1 = ((z + (1 : ℤ) : ℤ) : ℝ)
      push_cast; ring
    · intro reg h1' h2' h3' h4' h5'
      simp only [regs₂, Function.update_of_ne h5']
      exact hpres₁ reg h1' h2' h3' h4'

/-- Executing `emitActOutput` appends `outOpt` to the simulated output region and increments
`simROutLen` when `outOpt = some b`. -/
theorem emitActOutput_sim {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base k n outLen : ℕ} {outOpt : Option Bool}
    (hBlk : CodeBlockAt M base (emitActOutput base k outOpt))
    (c : BSSConfig) (H : ℕ)
    (hhalted : c.halted = none) (hpc : c.pc = base)
    (hrZero : c.regs simRZero = 0) (hrOne : c.regs simROne = 1)
    (hrHead : c.regs simRHead = (c.head : ℝ)) (hrLen : c.regs simRLen = (n : ℝ))
    (hrOut : c.regs simROutLen = (outLen : ℝ))
    (hHd : c.head ≤ H) (hOC : outCell n k outLen ≤ H) :
    ∃ (steps : ℕ) (head' : ℕ) (regs' : ℕ → ℝ) (tape' : ℕ → ℝ),
      steps ≤ 12 * H + 12 ∧
      head' ≤ H ∧
      regs' simRHead = (head' : ℝ) ∧
      regs' simROutLen = ((outLen + outOpt.toList.length : ℕ) : ℝ) ∧
      (∀ reg, reg ≠ simRHead → reg ≠ simRTgt → reg ≠ simRTmp → reg ≠ simRTmp2 →
        reg ≠ simROutLen → regs' reg = c.regs reg) ∧
      (match outOpt with
        | none => tape' = c.tape
        | some b => tape' = Function.update c.tape (outCell n k outLen) (if b then 1 else 0)) ∧
      BSSSteps M.toReal A steps c { c with pc := base + 16, head := head', regs := regs', tape :=
        tape' } := by
  cases outOpt with
  | none =>
    have h0 := hBlk.emitActOutput_none_at0
    refine ⟨1, c.head, Function.update c.regs simRTmp 0, c.tape, by omega, hHd, ?_, ?_, ?_, rfl, ?_⟩
    · simp [hrHead]
    · simp [hrOut]
    · intro reg _ _ hTmp _ _; simp [Function.update_of_ne hTmp]
    · apply BSSSteps.one_of_step
      rw [BSSMachine.step_copy hhalted (by rw [hpc]; exact h0), hrZero]
  | some b =>
    obtain ⟨regsA, hrTgtA, hpresA, hstA⟩ :=
      emitOutAddr_spec (hBlk.append_left).append_left (by decide) c n outLen hhalted hpc hrLen hrOut
    let cA : BSSConfig := { c with pc := base + 5, regs := regsA }
    have hSeekBlk : CodeBlockAt M (base + 5)
        (emitSeek (base + 5) simRHead simRTgt simROne simRTmp (base + 13)) := by
      have := (hBlk.append_left).append_right
      simpa [emitOutAddr_length] using this
    obtain ⟨sSeek, regsS, hsSeek, hrHS, hpresS, hstS⟩ :=
      emitSeek_spec hSeekBlk (by decide) (by decide) (by decide) (by decide) (by decide)
        cA (outCell n k outLen) hhalted rfl
        (by dsimp only [cA]; rw [hpresA simRHead (by decide) (by decide)]; exact hrHead)
        hrTgtA
        (by dsimp only [cA]; rw [hpresA simROne (by decide) (by decide)]; exact hrOne)
    let cS : BSSConfig := { cA with pc := base + 13, head := outCell n k outLen, regs := regsS }
    have hTailBlk := hBlk.append_right
    have hlen13 : (emitOutAddr base k simROutLen (base + 5) ++
        emitSeek (base + 5) simRHead simRTgt simROne simRTmp (base + 13)).length = 13 := by
      simp [emitOutAddr_length, emitSeek_length]
    have h13 := hTailBlk.at_offset (j := 0) (by simp)
    have h14 := hTailBlk.at_offset (j := 1) (by simp)
    have h15 := hTailBlk.at_offset (j := 2) (by simp)
    simp only [hlen13, List.getElem_cons_zero, List.getElem_cons_succ,
      BSSInstr.map_const, BSSInstr.map_store, BSSInstr.map_add] at h13 h14 h15
    have hrOutS : regsS simROutLen = (outLen : ℝ) := by
      rw [hpresS simROutLen (by decide) (by decide)]; dsimp only [cA]
      rw [hpresA simROutLen (by decide) (by decide), hrOut]
    have hrOneS : regsS simROne = 1 := by
      rw [hpresS simROne (by decide) (by decide)]; dsimp only [cA]
      rw [hpresA simROne (by decide) (by decide), hrOne]
    let bVal : ℝ := if b then 1 else 0
    have hbCast : Rat.cast (K := ℝ) (if b then (1 : ℚ) else 0) = bVal := by cases b <;> simp [bVal]
    let regsF := Function.update (Function.update regsS simRTmp2 bVal)
      simROutLen ((outLen : ℝ) + 1)
    let tapeF := Function.update c.tape (outCell n k outLen) bVal
    have hstT : BSSSteps M.toReal A 3 cS
        { c with pc := base + 16, head := outCell n k outLen, regs := regsF, tape := tapeF } := by
      have s13 : M.toReal.step A cS =
          { c with
            pc := base + 14
            head := outCell n k outLen
            regs := Function.update regsS simRTmp2 bVal } := by
        rw [BSSMachine.step_const (by exact hhalted) (by exact h13)]
        simp [cS, cA, hbCast]
      have s14 : M.toReal.step A
          { c with
            pc := base + 14
            head := outCell n k outLen
            regs := Function.update regsS simRTmp2 bVal } =
          { c with
            pc := base + 15
            head := outCell n k outLen
            regs := Function.update regsS simRTmp2 bVal
            tape := tapeF } := by
        rw [BSSMachine.step_store (by exact hhalted) (by exact h14)]
        simp [tapeF]
      have s15 : M.toReal.step A
          { c with
            pc := base + 15
            head := outCell n k outLen
            regs := Function.update regsS simRTmp2 bVal
            tape := tapeF } =
          { c with pc := base + 16, head := outCell n k outLen, regs := regsF, tape := tapeF } := by
        rw [BSSMachine.step_add (by exact hhalted) (by exact h15)]
        simp [hrOutS, hrOneS, regsF]
      exact BSSSteps.cons_step s13 (BSSSteps.cons_step s14 (BSSSteps.one_of_step s15))
    dsimp only [cA] at hsSeek
    refine ⟨5 + sSeek + 3, outCell n k outLen, regsF, tapeF, by omega, hOC, ?_, ?_, ?_, rfl,
      (hstA.trans hstS).trans hstT⟩
    · simp [regsF, hrHS]
    · simp [regsF]
    · intro reg h1' h2' h3' h4' h5'
      simp only [regsF, Function.update_of_ne h5', Function.update_of_ne h4']
      rw [hpresS reg h1' h3']; dsimp only [cA]; exact hpresA reg h2' h3'


end Papers.arxiv_2502_00680
