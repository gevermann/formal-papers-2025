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

public import Papers.arxiv_2502_00680.OptBytecodeOps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arithmetic Body, Halt, and RAM Slot Simulations for Partial-Real (`Option ℝ`) Bytecode

This module completes the BSS bytecode evaluator simulation started in `OptBytecodeDefs` and
`OptBytecodeOps`, proving correctness of the five arithmetic/order bodies (`bodyOptMul_sim`,
`bodyOptDiv_sim`, `bodyOptSg_sim`, `bodyOptMax_sim`, `bodyOptCoalesce_sim`), halt and RAM slot
handlers (`optHalt_sim`, `optLoadSlot_sim`, `optStoreSlot_sim`), the full continuation loop
(`emitOptEvalCont_sim`), and the top-level polynomial-time compiler-to-BSS theorem
(`exists_bssMachine_for_optOps`) used in Theorem 4 (`satz:dkt-fuer-prn`) of Meer and Wurm
(`arXiv:2502.00680`).

## Main results

* `Papers.arxiv_2502_00680.emitOptEvalCont_sim`: exact simulation of `evalOptOps` on
  `emitOptEvalCont` in polynomial steps.
* `Papers.arxiv_2502_00680.exists_bssMachine_for_optOps`: any polynomial-time-compiled
  slot-well-formed `OptOp` program with polynomial maximum RAM address is evaluated in polynomial
  time by a fixed oracle-free deterministic `RationalBSSMachine` (in both partial-real output mode
  and Boolean decision mode).
-/

public section

namespace Papers.arxiv_2502_00680

open Turing Turing.MultiTapeTM

private theorem ne_bcRA_optRFA (k : ℕ) : bcRA k ≠ optRFA k := by
  change 15 + 2 * k ≠ 18 + 2 * k; omega
private theorem ne_bcRA_simRTmp (k : ℕ) : bcRA k ≠ simRTmp := by change 15 + 2 * k ≠ 9; omega
private theorem ne_bcRB_optRFA (k : ℕ) : bcRB k ≠ optRFA k := by
  change 16 + 2 * k ≠ 18 + 2 * k; omega
private theorem ne_bcRB_simRTmp (k : ℕ) : bcRB k ≠ simRTmp := by change 16 + 2 * k ≠ 9; omega
private theorem ne_bcRIdx_bcRSp (k : ℕ) : bcRIdx k ≠ bcRSp k := by
  change 11 + 2 * k ≠ 12 + 2 * k; omega
private theorem ne_bcRSp_simRTmp (k : ℕ) : bcRSp k ≠ simRTmp := by change 12 + 2 * k ≠ 9; omega
private theorem ne_optRAddr_bcRSp (k : ℕ) : optRAddr k ≠ bcRSp k := by
  change 20 + 2 * k ≠ 12 + 2 * k; omega
private theorem ne_optRFA_bcRA (k : ℕ) : optRFA k ≠ bcRA k := by
  change 18 + 2 * k ≠ 15 + 2 * k; omega
private theorem ne_optRFA_simRTmp (k : ℕ) : optRFA k ≠ simRTmp := by change 18 + 2 * k ≠ 9; omega
private theorem ne_optRFB_simRTmp (k : ℕ) : optRFB k ≠ simRTmp := by change 19 + 2 * k ≠ 9; omega
private theorem ne_simRHead_bcRA (k : ℕ) : simRHead ≠ bcRA k := by change 2 ≠ 15 + 2 * k; omega
private theorem ne_simRHead_bcRSp (k : ℕ) : simRHead ≠ bcRSp k := by change 2 ≠ 12 + 2 * k; omega
private theorem ne_simRHead_optRFA (k : ℕ) : simRHead ≠ optRFA k := by change 2 ≠ 18 + 2 * k; omega
private theorem ne_simRLen_bcRSp (k : ℕ) : simRLen ≠ bcRSp k := by change 3 ≠ 12 + 2 * k; omega
private theorem ne_simROne_bcRSp (k : ℕ) : simROne ≠ bcRSp k := by change 1 ≠ 12 + 2 * k; omega
private theorem ne_simROutLen_bcRSp (k : ℕ) : simROutLen ≠ bcRSp k := by
  change 5 ≠ 12 + 2 * k; omega
private theorem ne_simRZero_bcRA (k : ℕ) : simRZero ≠ bcRA k := by change 0 ≠ 15 + 2 * k; omega
private theorem ne_simRZero_bcRSp (k : ℕ) : simRZero ≠ bcRSp k := by change 0 ≠ 12 + 2 * k; omega
private theorem ne_simRZero_optRFA (k : ℕ) : simRZero ≠ optRFA k := by change 0 ≠ 18 + 2 * k; omega
private theorem ne_simRHead_simRTmp : simRHead ≠ simRTmp := by decide
private theorem ne_simRLen_simRTmp : simRLen ≠ simRTmp := by decide
private theorem ne_simROne_simRTmp : simROne ≠ simRTmp := by decide
private theorem ne_simROutLen_simRTmp : simROutLen ≠ simRTmp := by decide
private theorem ne_simRZero_simRTmp : simRZero ≠ simRTmp := by decide

private theorem optReg6_pres {k : ℕ} {f g : ℕ → ℝ}
    (h : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
      r ≠ optRFA k → r ≠ bcRA k → f r = g r) :
    f simRZero = g simRZero ∧ f simROne = g simROne ∧ f simRLen = g simRLen ∧
    f simROutLen = g simROutLen ∧ f (bcRIdx k) = g (bcRIdx k) ∧
    f (bcRSp k) = g (bcRSp k) ∧ f (optRAddr k) = g (optRAddr k) := by
  have h1 (a : ℕ) (ha : a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 11 + 2 * k ∨ a = 12 + 2 * k ∨
      a = 20 + 2 * k) : f a = g a := by
    have hd : a ≠ simRHead ∧ a ≠ simRTgt ∧ a ≠ simRTmp ∧ a ≠ bcRTmpIdx k ∧
        a ≠ optRFA k ∧ a ≠ bcRA k := by
      change a ≠ 2 ∧ a ≠ 8 ∧ a ≠ 9 ∧ a ≠ 17 + 2 * k ∧ a ≠ 18 + 2 * k ∧ a ≠ 15 + 2 * k; omega
    exact h a hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
  exact ⟨h1 simRZero (Or.inl rfl), h1 simROne (Or.inr (Or.inl rfl)),
    h1 simRLen (Or.inr (Or.inr (Or.inl rfl))),
    h1 simROutLen (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    h1 (bcRIdx k) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    h1 (bcRSp k) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
    h1 (optRAddr k) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))⟩

/-! ### Core arithmetic and order body simulations -/

/-- Simulation of `bodyOptMul`. -/
theorem bodyOptMul_sim {M : RationalBSSMachine} {p k : ℕ}
    (hBlk : CodeBlockAt M p (bodyOptMul p k))
    (cB : BSSConfig) (a b : Option ℝ) (hh : cB.halted = none) (hpc : cB.pc = p)
    (hr0 : cB.regs simRZero = 0) (hr1 : cB.regs simROne = 1)
    (hA : optRepr a (cB.regs (optRFA k)) (cB.regs (bcRA k)))
    (hB : optRepr b (cB.regs (optRFB k)) (cB.regs (bcRB k))) :
    ∃ sB rgB, sB ≤ 25 ∧
      optRepr (optMul a b) (rgB (optRFA k)) (rgB (bcRA k)) ∧
      (∀ r, r ≠ simRTmp → r ≠ optRFA k → r ≠ bcRA k → rgB r = cB.regs r) ∧
      BSSSteps M.toReal ∅ sB cB { cB with pc := p + 22, regs := rgB } := by
  have hP0 := (((hBlk.append_left).append_left).append_left).append_left
  have hEqA : CodeBlockAt M (p + 2)
      (emitEqTest (p + 2) (bcRA k) simRZero simRTmp 0 (p + 17) (p + 7)) := by
    simpa [List.length_cons, List.length_nil] using
      (((hBlk.append_left).append_left).append_left).append_right
  have hP1 : CodeBlockAt M (p + 7)
      [ .sub simRTmp (optRFB k) simROne (p + 8), .branchGe simRTmp (p + 9) (p + 14) ] := by
    simpa [List.length_append, List.length_cons, List.length_nil, emitEqTest_length, Nat.add_assoc]
      using ((hBlk.append_left).append_left).append_right
  have hEqB : CodeBlockAt M (p + 9)
      (emitEqTest (p + 9) (bcRB k) simRZero simRTmp 0 (p + 17) (p + 14)) := by
    simpa [List.length_append, List.length_cons, List.length_nil, emitEqTest_length, Nat.add_assoc]
      using (hBlk.append_left).append_right
  have hTail : CodeBlockAt M (p + 14)
      [ .mul (optRFA k) (optRFA k) (optRFB k) (p + 15),
        .mul (bcRA k) (bcRA k) (bcRB k) (p + 16),
        .copy simRTmp simRZero (p + 22),
        .const (optRFA k) 1 (p + 18),
        .const (bcRA k) 0 (p + 19),
        .copy simRTmp simRZero (p + 20),
        .copy simRTmp simRZero (p + 21),
        .copy simRTmp simRZero (p + 22) ] := by
    simpa [List.length_append, List.length_cons, List.length_nil, emitEqTest_length, Nat.add_assoc]
      using hBlk.append_right
  have hRetZero : ∀ rg : ℕ → ℝ, (∀ r, r ≠ simRTmp → rg r = cB.regs r) →
      ∃ rg', optRepr (some 0) (rg' (optRFA k)) (rg' (bcRA k)) ∧
        (∀ r, r ≠ simRTmp → r ≠ optRFA k → r ≠ bcRA k → rg' r = cB.regs r) ∧
        BSSSteps M.toReal ∅ 5 { cB with pc := p + 17, regs := rg }
          { cB with pc := p + 22, regs := rg' } := by
    intro rg hpr
    have i3 := hTail.at_offset (j := 3) (by simp)
    have i4 := hTail.at_offset (j := 4) (by simp)
    have i5 := hTail.at_offset (j := 5) (by simp)
    have i6 := hTail.at_offset (j := 6) (by simp)
    have i7 := hTail.at_offset (j := 7) (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const,
      BSSInstr.map_copy, Rat.cast_one, Rat.cast_zero, Nat.add_assoc] at i3 i4 i5 i6 i7
    let r1 := Function.update rg (optRFA k) 1
    let r2 := Function.update r1 (bcRA k) 0
    let r3 := Function.update r2 simRTmp 0
    have hr0' : r2 simRZero = 0 := by
      simp only [r2, r1, Function.update_of_ne (ne_simRZero_bcRA k),
        Function.update_of_ne (ne_simRZero_optRFA k)]
      exact (hpr _ (by decide)).trans hr0
    refine ⟨r3, ?_, fun r h1 h2 h3 => ?_, ?_⟩
    · simp [r3, r2, r1, Function.update_of_ne (ne_optRFA_simRTmp k),
        Function.update_of_ne (ne_bcRA_simRTmp k)]
    · simp only [r3, r2, r1, Function.update_of_ne h1, Function.update_of_ne h3,
        Function.update_of_ne h2]
      exact hpr r h1
    · have s0 : M.toReal.step ∅ { cB with pc := p + 17, regs := rg } =
          { cB with pc := p + 18, regs := r1 } := BSSMachine.step_const (by exact hh) i3
      have s1 : M.toReal.step ∅ { cB with pc := p + 18, regs := r1 } =
          { cB with pc := p + 19, regs := r2 } := BSSMachine.step_const (by exact hh) i4
      have s2 : M.toReal.step ∅ { cB with pc := p + 19, regs := r2 } =
          { cB with pc := p + 20, regs := r3 } := by
        rw [BSSMachine.step_copy (by exact hh) i5]; simp [hr0', r3]
      have hr03 : r3 simRZero = 0 := by
        rw [show r3 simRZero = r2 simRZero from Function.update_of_ne ne_simRZero_simRTmp _ _]
        exact hr0'
      have hr3_upd : Function.update r3 simRTmp 0 = r3 := by
        dsimp only [r3]; rw [Function.update_idem]
      have s3 : M.toReal.step ∅ { cB with pc := p + 20, regs := r3 } =
          { cB with pc := p + 21, regs := r3 } := by
        rw [BSSMachine.step_copy (by exact hh) i6]; simp [hr03, hr3_upd]
      have s4 : M.toReal.step ∅ { cB with pc := p + 21, regs := r3 } =
          { cB with pc := p + 22, regs := r3 } := by
        rw [BSSMachine.step_copy (by exact hh) i7]; simp [hr03, hr3_upd]
      exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
        (BSSSteps.cons_step s3 (BSSSteps.one_of_step s4))))
  have hDoMul : ∀ rg : ℕ → ℝ, (∀ r, r ≠ simRTmp → rg r = cB.regs r) →
      ∃ rg', rg' (optRFA k) = cB.regs (optRFA k) * cB.regs (optRFB k) ∧
        rg' (bcRA k) = cB.regs (bcRA k) * cB.regs (bcRB k) ∧
        (∀ r, r ≠ simRTmp → r ≠ optRFA k → r ≠ bcRA k → rg' r = cB.regs r) ∧
        BSSSteps M.toReal ∅ 3 { cB with pc := p + 14, regs := rg }
          { cB with pc := p + 22, regs := rg' } := by
    intro rg hpr
    have i0 := hTail.at_offset (j := 0) (by simp); rw [Nat.add_zero] at i0
    have i1 := hTail.at_offset (j := 1) (by simp)
    have i2 := hTail.at_offset (j := 2) (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_mul,
      BSSInstr.map_copy, Nat.add_assoc] at i0 i1 i2
    let r1 := Function.update rg (optRFA k) (cB.regs (optRFA k) * cB.regs (optRFB k))
    let r2 := Function.update r1 (bcRA k) (cB.regs (bcRA k) * cB.regs (bcRB k))
    let r3 := Function.update r2 simRTmp 0
    refine ⟨r3, ?_, ?_, fun r h1 h2 h3 => ?_, ?_⟩
    · simp [r3, r2, r1, Function.update_of_ne (ne_optRFA_simRTmp k)]
    · simp [r3, r2, Function.update_of_ne (ne_bcRA_simRTmp k)]
    · simp only [r3, r2, r1, Function.update_of_ne h1, Function.update_of_ne h3,
        Function.update_of_ne h2]
      exact hpr r h1
    · have hfa := hpr (optRFA k) (by change 18 + 2 * k ≠ 9; omega)
      have hfb := hpr (optRFB k) (by change 19 + 2 * k ≠ 9; omega)
      have hva := hpr (bcRA k) (by change 15 + 2 * k ≠ 9; omega)
      have hvb := hpr (bcRB k) (by change 16 + 2 * k ≠ 9; omega)
      have s0 : M.toReal.step ∅ { cB with pc := p + 14, regs := rg } =
          { cB with pc := p + 15, regs := r1 } := by
        rw [BSSMachine.step_mul (by exact hh) i0]; simp [hfa, hfb, r1]
      have s1 : M.toReal.step ∅ { cB with pc := p + 15, regs := r1 } =
          { cB with pc := p + 16, regs := r2 } := by
        rw [BSSMachine.step_mul (by exact hh) i1]; simp [r1, r2, hva, hvb]
      have hr0' : r2 simRZero = 0 := by
        simp only [r2, r1, Function.update_of_ne (ne_simRZero_bcRA k),
          Function.update_of_ne (ne_simRZero_optRFA k)]
        exact (hpr _ (by decide)).trans hr0
      have s2 : M.toReal.step ∅ { cB with pc := p + 16, regs := r2 } =
          { cB with pc := p + 22, regs := r3 } := by
        rw [BSSMachine.step_copy (by exact hh) i2]; simp [hr0', r3]
      exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))
  -- Helper: from `p + 7` (after checking `a`), check `b` and finish.
  have hFromFB : ∀ (rg : ℕ → ℝ), (∀ r, r ≠ simRTmp → rg r = cB.regs r) →
      (∀ va, a = some va → va ≠ 0) →
      ∃ s rg', s ≤ 15 ∧
        optRepr (optMul a b) (rg' (optRFA k)) (rg' (bcRA k)) ∧
        (∀ r, r ≠ simRTmp → r ≠ optRFA k → r ≠ bcRA k → rg' r = cB.regs r) ∧
        BSSSteps M.toReal ∅ s { cB with pc := p + 7, regs := rg }
          { cB with pc := p + 22, regs := rg' } := by
    intro rg hpr haNZ
    have j0 := hP1.at_offset (j := 0) (by simp); rw [Nat.add_zero] at j0
    have j1 := hP1.at_offset (j := 1) (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_sub,
      BSSInstr.map_branchGe, Nat.add_assoc] at j0 j1
    have hfb := hpr (optRFB k) (by change 19 + 2 * k ≠ 9; omega)
    have h1 := (hpr simROne (by decide)).trans hr1
    cases b with
    | none =>
      have hfb0 : cB.regs (optRFB k) = 0 := hB
      let rg1 := Function.update rg simRTmp (-1 : ℝ)
      have hst : BSSSteps M.toReal ∅ 2 { cB with pc := p + 7, regs := rg }
          { cB with pc := p + 14, regs := rg1 } := by
        have s0 : M.toReal.step ∅ { cB with pc := p + 7, regs := rg } =
            { cB with pc := p + 8, regs := rg1 } := by
          rw [BSSMachine.step_sub (by exact hh) j0]; simp [hfb, hfb0, h1, rg1]
        have s1 : M.toReal.step ∅ { cB with pc := p + 8, regs := rg1 } =
            { cB with pc := p + 14, regs := rg1 } := by
          rw [BSSMachine.step_branchGe (by exact hh) j1]; simp [rg1]
        exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
      obtain ⟨rg', hfa', _, hpr', hstM⟩ := hDoMul rg1 fun r hr => by
        dsimp only [rg1]; rw [Function.update_of_ne hr]; exact hpr r hr
      refine ⟨2 + 3, rg', by omega, ?_, hpr', hst.trans hstM⟩
      cases a with
      | none => simp [hfa', hfb0]
      | some va => simp [haNZ va rfl, hfa', hfb0]
    | some vb =>
      obtain ⟨hfb1, hvb⟩ := hB
      let rg1 := Function.update rg simRTmp (0 : ℝ)
      have hst : BSSSteps M.toReal ∅ 2 { cB with pc := p + 7, regs := rg }
          { cB with pc := p + 9, regs := rg1 } := by
        have s0 : M.toReal.step ∅ { cB with pc := p + 7, regs := rg } =
            { cB with pc := p + 8, regs := rg1 } := by
          rw [BSSMachine.step_sub (by exact hh) j0]; simp [hfb, hfb1, h1, rg1]
        have s1 : M.toReal.step ∅ { cB with pc := p + 8, regs := rg1 } =
            { cB with pc := p + 9, regs := rg1 } := by
          rw [BSSMachine.step_branchGe (by exact hh) j1]; simp [rg1]
        exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
      obtain ⟨sE, rgE, hsE, hprE, hstE⟩ :=
        emitEqTest_spec (A := ∅) hEqB (by change 16 + 2 * k ≠ 9; omega) (by decide)
          { cB with pc := p + 9, regs := rg1 } hh rfl
          (by dsimp only [rg1]; rw [Function.update_of_ne ne_simRZero_simRTmp]
              exact (hpr _ (by decide)).trans hr0)
      have hrb1 : rg1 (bcRB k) = vb := by
        dsimp only [rg1]; rw [Function.update_of_ne (ne_bcRB_simRTmp k),
          hpr _ (by change 16 + 2 * k ≠ 9; omega), hvb]
      by_cases hvb0 : vb = 0
      · subst hvb0
        simp only [hrb1, Rat.cast_zero, ↓reduceIte] at hstE
        obtain ⟨rg', hRepr', hpr', hstZ⟩ := hRetZero rgE fun r hr => by
          rw [hprE r hr]; dsimp only [rg1]; rw [Function.update_of_ne hr]; exact hpr r hr
        refine ⟨2 + sE + 5, rg', by omega, ?_, hpr', (hst.trans hstE).trans hstZ⟩
        cases a <;> simpa using hRepr'
      · simp only [hrb1, Rat.cast_zero, hvb0, ↓reduceIte] at hstE
        obtain ⟨rg', hfa', hva', hpr', hstM⟩ := hDoMul rgE fun r hr => by
          rw [hprE r hr]; dsimp only [rg1]; rw [Function.update_of_ne hr]; exact hpr r hr
        refine ⟨2 + sE + 3, rg', by omega, ?_, hpr', (hst.trans hstE).trans hstM⟩
        cases a with
        | none =>
          have hfa0 : cB.regs (optRFA k) = 0 := hA
          simp [hvb0, hfa', hfa0]
        | some va =>
          obtain ⟨hfa1, hva⟩ := hA
          simp [hfa', hva', hfa1, hfb1, hva, hvb]
  -- Initial check on `a`
  have i0 := hP0.at_offset (j := 0) (by simp); rw [Nat.add_zero] at i0
  have i1 := hP0.at_offset (j := 1) (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_sub,
    BSSInstr.map_branchGe] at i0 i1
  cases a with
  | none =>
    have hfa0 : cB.regs (optRFA k) = 0 := hA
    let rg1 := Function.update cB.regs simRTmp (-1 : ℝ)
    have hst : BSSSteps M.toReal ∅ 2 cB { cB with pc := p + 7, regs := rg1 } := by
      have s0 : M.toReal.step ∅ cB = { cB with pc := p + 1, regs := rg1 } := by
        rw [BSSMachine.step_sub (by exact hh) (by rw [hpc]; exact i0)]; simp [hfa0, hr1, rg1]
      have s1 : M.toReal.step ∅ { cB with pc := p + 1, regs := rg1 } =
          { cB with pc := p + 7, regs := rg1 } := by
        rw [BSSMachine.step_branchGe (by exact hh) i1]; simp [rg1]
      exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
    obtain ⟨sF, rg', hsF, hRepr', hpr', hstF⟩ := hFromFB rg1
      (fun r hr => Function.update_of_ne hr _ _) (fun _ h => by cases h)
    exact ⟨2 + sF, rg', by omega, hRepr', hpr', hst.trans hstF⟩
  | some va =>
    obtain ⟨hfa1, hva⟩ := hA
    let rg1 := Function.update cB.regs simRTmp (0 : ℝ)
    have hst : BSSSteps M.toReal ∅ 2 cB { cB with pc := p + 2, regs := rg1 } := by
      have s0 : M.toReal.step ∅ cB = { cB with pc := p + 1, regs := rg1 } := by
        rw [BSSMachine.step_sub (by exact hh) (by rw [hpc]; exact i0)]; simp [hfa1, hr1, rg1]
      have s1 : M.toReal.step ∅ { cB with pc := p + 1, regs := rg1 } =
          { cB with pc := p + 2, regs := rg1 } := by
        rw [BSSMachine.step_branchGe (by exact hh) i1]; simp [rg1]
      exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
    obtain ⟨sE, rgE, hsE, hprE, hstE⟩ :=
      emitEqTest_spec (A := ∅) hEqA (by change 15 + 2 * k ≠ 9; omega) (by decide)
        { cB with pc := p + 2, regs := rg1 } hh rfl
        (by dsimp only [rg1]; rw [Function.update_of_ne ne_simRZero_simRTmp]; exact hr0)
    have hra1 : rg1 (bcRA k) = va := by
      dsimp only [rg1]; rw [Function.update_of_ne (ne_bcRA_simRTmp k), hva]
    by_cases hva0 : va = 0
    · subst hva0
      simp only [hra1, Rat.cast_zero, ↓reduceIte] at hstE
      obtain ⟨rg', hRepr', hpr', hstZ⟩ := hRetZero rgE fun r hr => by
        rw [hprE r hr]; dsimp only [rg1]; rw [Function.update_of_ne hr]
      refine ⟨2 + sE + 5, rg', by omega, ?_, hpr', (hst.trans hstE).trans hstZ⟩
      cases b <;> simpa using hRepr'
    · simp only [hra1, Rat.cast_zero, hva0, ↓reduceIte] at hstE
      obtain ⟨sF, rg', hsF, hRepr', hpr', hstF⟩ := hFromFB rgE
        (fun r hr => by rw [hprE r hr]; dsimp only [rg1]; rw [Function.update_of_ne hr])
        (fun _ h => by cases h; exact hva0)
      exact ⟨2 + sE + sF, rg', by omega, hRepr', hpr', (hst.trans hstE).trans hstF⟩

/-- Simulation of `bodyOptDiv`. -/
theorem bodyOptDiv_sim {M : RationalBSSMachine} {p k : ℕ}
    (hBlk : CodeBlockAt M p (bodyOptDiv p k))
    (cB : BSSConfig) (a b : Option ℝ) (hh : cB.halted = none) (hpc : cB.pc = p)
    (hr0 : cB.regs simRZero = 0) (hr1 : cB.regs simROne = 1)
    (hA : optRepr a (cB.regs (optRFA k)) (cB.regs (bcRA k)))
    (hB : optRepr b (cB.regs (optRFB k)) (cB.regs (bcRB k))) :
    ∃ sB rgB, sB ≤ 30 ∧
      optRepr (optDiv a b) (rgB (optRFA k)) (rgB (bcRA k)) ∧
      (∀ r, r ≠ simRTmp → r ≠ optRFA k → r ≠ bcRA k → rgB r = cB.regs r) ∧
      BSSSteps M.toReal ∅ sB cB { cB with pc := p + 28, regs := rgB } := by
  have hP0 := (((hBlk.append_left).append_left).append_left).append_left
  have hEqB : CodeBlockAt M (p + 2)
      (emitEqTest (p + 2) (bcRB k) simRZero simRTmp 0 (p + 23) (p + 7)) := by
    simpa [List.length_cons, List.length_nil] using
      (((hBlk.append_left).append_left).append_left).append_right
  have hP1 : CodeBlockAt M (p + 7)
      [ .sub simRTmp (optRFA k) simROne (p + 8), .branchGe simRTmp (p + 9) (p + 23) ] := by
    simpa [List.length_append, List.length_cons, List.length_nil, emitEqTest_length, Nat.add_assoc]
      using ((hBlk.append_left).append_left).append_right
  have hEqA : CodeBlockAt M (p + 9)
      (emitEqTest (p + 9) (bcRA k) simRZero simRTmp 0 (p + 19) (p + 14)) := by
    simpa [List.length_append, List.length_cons, List.length_nil, emitEqTest_length, Nat.add_assoc]
      using (hBlk.append_left).append_right
  have hTail : CodeBlockAt M (p + 14)
      [ .sub simRTmp (optRFB k) simROne (p + 15),
        .branchGe simRTmp (p + 16) (p + 23),
        .const (optRFA k) 1 (p + 17),
        .div (bcRA k) (bcRA k) (bcRB k) (p + 18),
        .copy simRTmp simRZero (p + 28),
        .const (optRFA k) 1 (p + 20),
        .const (bcRA k) 0 (p + 21),
        .copy simRTmp simRZero (p + 22),
        .copy simRTmp simRZero (p + 28),
        .const (optRFA k) 0 (p + 24),
        .const (bcRA k) 0 (p + 25),
        .copy simRTmp simRZero (p + 26),
        .copy simRTmp simRZero (p + 27),
        .copy simRTmp simRZero (p + 28) ] := by
    simpa [List.length_append, List.length_cons, List.length_nil, emitEqTest_length, Nat.add_assoc]
      using hBlk.append_right
  have hRetZero : ∀ rg : ℕ → ℝ, (∀ r, r ≠ simRTmp → rg r = cB.regs r) →
      ∃ rg', optRepr (some 0) (rg' (optRFA k)) (rg' (bcRA k)) ∧
        (∀ r, r ≠ simRTmp → r ≠ optRFA k → r ≠ bcRA k → rg' r = cB.regs r) ∧
        BSSSteps M.toReal ∅ 4 { cB with pc := p + 19, regs := rg }
          { cB with pc := p + 28, regs := rg' } := by
    intro rg hpr
    have i5 := hTail.at_offset (j := 5) (by simp)
    have i6 := hTail.at_offset (j := 6) (by simp)
    have i7 := hTail.at_offset (j := 7) (by simp)
    have i8 := hTail.at_offset (j := 8) (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const,
      BSSInstr.map_copy, Rat.cast_one, Rat.cast_zero, Nat.add_assoc] at i5 i6 i7 i8
    let r1 := Function.update rg (optRFA k) 1
    let r2 := Function.update r1 (bcRA k) 0
    let r3 := Function.update r2 simRTmp 0
    have hr0' : r2 simRZero = 0 := by
      simp only [r2, r1, Function.update_of_ne (ne_simRZero_bcRA k),
        Function.update_of_ne (ne_simRZero_optRFA k)]
      exact (hpr _ (by decide)).trans hr0
    have hr03 : r3 simRZero = 0 := by
      rw [show r3 simRZero = r2 simRZero from Function.update_of_ne ne_simRZero_simRTmp _ _]
      exact hr0'
    refine ⟨r3, ?_, fun r h1 h2 h3 => ?_, ?_⟩
    · simp [r3, r2, r1, Function.update_of_ne (ne_optRFA_simRTmp k),
        Function.update_of_ne (ne_bcRA_simRTmp k)]
    · simp only [r3, r2, r1, Function.update_of_ne h1, Function.update_of_ne h3,
        Function.update_of_ne h2]
      exact hpr r h1
    · have s0 : M.toReal.step ∅ { cB with pc := p + 19, regs := rg } =
          { cB with pc := p + 20, regs := r1 } := BSSMachine.step_const (by exact hh) i5
      have s1 : M.toReal.step ∅ { cB with pc := p + 20, regs := r1 } =
          { cB with pc := p + 21, regs := r2 } := BSSMachine.step_const (by exact hh) i6
      have s2 : M.toReal.step ∅ { cB with pc := p + 21, regs := r2 } =
          { cB with pc := p + 22, regs := r3 } := by
        rw [BSSMachine.step_copy (by exact hh) i7]; simp [hr0', r3]
      have hr3_upd : Function.update r3 simRTmp 0 = r3 := by
        dsimp only [r3]; rw [Function.update_idem]
      have s3 : M.toReal.step ∅ { cB with pc := p + 22, regs := r3 } =
          { cB with pc := p + 28, regs := r3 } := by
        rw [BSSMachine.step_copy (by exact hh) i8]; simp [hr03, hr3_upd]
      exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
        (BSSSteps.one_of_step s3)))
  have hRetNone : ∀ rg : ℕ → ℝ, (∀ r, r ≠ simRTmp → rg r = cB.regs r) →
      ∃ rg', optRepr none (rg' (optRFA k)) (rg' (bcRA k)) ∧
        (∀ r, r ≠ simRTmp → r ≠ optRFA k → r ≠ bcRA k → rg' r = cB.regs r) ∧
        BSSSteps M.toReal ∅ 5 { cB with pc := p + 23, regs := rg }
          { cB with pc := p + 28, regs := rg' } := by
    intro rg hpr
    have i9 := hTail.at_offset (j := 9) (by simp)
    have i10 := hTail.at_offset (j := 10) (by simp)
    have i11 := hTail.at_offset (j := 11) (by simp)
    have i12 := hTail.at_offset (j := 12) (by simp)
    have i13 := hTail.at_offset (j := 13) (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const,
      BSSInstr.map_copy, Rat.cast_zero, Nat.add_assoc] at i9 i10 i11 i12 i13
    let r1 := Function.update rg (optRFA k) 0
    let r2 := Function.update r1 (bcRA k) 0
    let r3 := Function.update r2 simRTmp 0
    have hr0' : r2 simRZero = 0 := by
      simp only [r2, r1, Function.update_of_ne (ne_simRZero_bcRA k),
        Function.update_of_ne (ne_simRZero_optRFA k)]
      exact (hpr _ (by decide)).trans hr0
    have hr03 : r3 simRZero = 0 := by
      rw [show r3 simRZero = r2 simRZero from Function.update_of_ne ne_simRZero_simRTmp _ _]
      exact hr0'
    refine ⟨r3, ?_, fun r h1 h2 h3 => ?_, ?_⟩
    · simp [r3, r2, r1, Function.update_of_ne (ne_optRFA_simRTmp k)]
    · simp only [r3, r2, r1, Function.update_of_ne h1, Function.update_of_ne h3,
        Function.update_of_ne h2]
      exact hpr r h1
    · have s0 : M.toReal.step ∅ { cB with pc := p + 23, regs := rg } =
          { cB with pc := p + 24, regs := r1 } := BSSMachine.step_const (by exact hh) i9
      have s1 : M.toReal.step ∅ { cB with pc := p + 24, regs := r1 } =
          { cB with pc := p + 25, regs := r2 } := BSSMachine.step_const (by exact hh) i10
      have s2 : M.toReal.step ∅ { cB with pc := p + 25, regs := r2 } =
          { cB with pc := p + 26, regs := r3 } := by
        rw [BSSMachine.step_copy (by exact hh) i11]; simp [hr0', r3]
      have hr3_upd : Function.update r3 simRTmp 0 = r3 := by
        dsimp only [r3]; rw [Function.update_idem]
      have s3 : M.toReal.step ∅ { cB with pc := p + 26, regs := r3 } =
          { cB with pc := p + 27, regs := r3 } := by
        rw [BSSMachine.step_copy (by exact hh) i12]; simp [hr03, hr3_upd]
      have s4 : M.toReal.step ∅ { cB with pc := p + 27, regs := r3 } =
          { cB with pc := p + 28, regs := r3 } := by
        rw [BSSMachine.step_copy (by exact hh) i13]; simp [hr03, hr3_upd]
      exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
        (BSSSteps.cons_step s3 (BSSSteps.one_of_step s4))))
  -- Helper: from `p + 7` (knowing `b ≠ some 0`), check `a` and `fB` and finish.
  have hFromFA : ∀ rg : ℕ → ℝ, (∀ r, r ≠ simRTmp → rg r = cB.regs r) →
      (∀ vb, b = some vb → vb ≠ 0) →
      ∃ s rg', s ≤ 18 ∧
        optRepr (optDiv a b) (rg' (optRFA k)) (rg' (bcRA k)) ∧
        (∀ r, r ≠ simRTmp → r ≠ optRFA k → r ≠ bcRA k → rg' r = cB.regs r) ∧
        BSSSteps M.toReal ∅ s { cB with pc := p + 7, regs := rg }
          { cB with pc := p + 28, regs := rg' } := by
    intro rg hpr hbNZ
    have j0 := hP1.at_offset (j := 0) (by simp); rw [Nat.add_zero] at j0
    have j1 := hP1.at_offset (j := 1) (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_sub,
      BSSInstr.map_branchGe, Nat.add_assoc] at j0 j1
    have hfa := hpr (optRFA k) (by change 18 + 2 * k ≠ 9; omega)
    have h1 := (hpr simROne (by decide)).trans hr1
    cases a with
    | none =>
      have hfa0 : cB.regs (optRFA k) = 0 := hA
      let rg1 := Function.update rg simRTmp (-1 : ℝ)
      have hst : BSSSteps M.toReal ∅ 2 { cB with pc := p + 7, regs := rg }
          { cB with pc := p + 23, regs := rg1 } := by
        have s0 : M.toReal.step ∅ { cB with pc := p + 7, regs := rg } =
            { cB with pc := p + 8, regs := rg1 } := by
          rw [BSSMachine.step_sub (by exact hh) j0]; simp [hfa, hfa0, h1, rg1]
        have s1 : M.toReal.step ∅ { cB with pc := p + 8, regs := rg1 } =
            { cB with pc := p + 23, regs := rg1 } := by
          rw [BSSMachine.step_branchGe (by exact hh) j1]; simp [rg1]
        exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
      obtain ⟨rg', hRepr', hpr', hstN⟩ := hRetNone rg1 fun r hr => by
        dsimp only [rg1]; rw [Function.update_of_ne hr]; exact hpr r hr
      exact ⟨2 + 5, rg', by omega, by simpa using hRepr', hpr', hst.trans hstN⟩
    | some va =>
      obtain ⟨hfa1, hva⟩ := hA
      let rg1 := Function.update rg simRTmp (0 : ℝ)
      have hst : BSSSteps M.toReal ∅ 2 { cB with pc := p + 7, regs := rg }
          { cB with pc := p + 9, regs := rg1 } := by
        have s0 : M.toReal.step ∅ { cB with pc := p + 7, regs := rg } =
            { cB with pc := p + 8, regs := rg1 } := by
          rw [BSSMachine.step_sub (by exact hh) j0]; simp [hfa, hfa1, h1, rg1]
        have s1 : M.toReal.step ∅ { cB with pc := p + 8, regs := rg1 } =
            { cB with pc := p + 9, regs := rg1 } := by
          rw [BSSMachine.step_branchGe (by exact hh) j1]; simp [rg1]
        exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
      obtain ⟨sE, rgE, hsE, hprE, hstE⟩ :=
        emitEqTest_spec (A := ∅) hEqA (by change 15 + 2 * k ≠ 9; omega) (by decide)
          { cB with pc := p + 9, regs := rg1 } hh rfl
          (by dsimp only [rg1]; rw [Function.update_of_ne ne_simRZero_simRTmp]
              exact (hpr _ (by decide)).trans hr0)
      have hra1 : rg1 (bcRA k) = va := by
        dsimp only [rg1]; rw [Function.update_of_ne (ne_bcRA_simRTmp k),
          hpr _ (by change 15 + 2 * k ≠ 9; omega), hva]
      by_cases hva0 : va = 0
      · subst hva0
        simp only [hra1, Rat.cast_zero, ↓reduceIte] at hstE
        obtain ⟨rg', hRepr', hpr', hstZ⟩ := hRetZero rgE fun r hr => by
          rw [hprE r hr]; dsimp only [rg1]; rw [Function.update_of_ne hr]; exact hpr r hr
        refine ⟨2 + sE + 4, rg', by omega, ?_, hpr', (hst.trans hstE).trans hstZ⟩
        cases b with
        | none => simpa using hRepr'
        | some vb =>
          have hvb := hbNZ vb rfl
          simpa [hvb] using hRepr'
      · simp only [hra1, Rat.cast_zero, hva0, ↓reduceIte] at hstE
        have hprE' : ∀ r, r ≠ simRTmp → rgE r = cB.regs r := fun r hr => by
          rw [hprE r hr]; dsimp only [rg1]; rw [Function.update_of_ne hr]; exact hpr r hr
        have t0 := hTail.at_offset (j := 0) (by simp); rw [Nat.add_zero] at t0
        have t1 := hTail.at_offset (j := 1) (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_sub,
          BSSInstr.map_branchGe, Nat.add_assoc] at t0 t1
        have hfbE := hprE' (optRFB k) (by change 19 + 2 * k ≠ 9; omega)
        have h1E := (hprE' simROne (by decide)).trans hr1
        cases b with
        | none =>
          have hfb0 : cB.regs (optRFB k) = 0 := hB
          let rg2 := Function.update rgE simRTmp (-1 : ℝ)
          have hst2 : BSSSteps M.toReal ∅ 2 { cB with pc := p + 14, regs := rgE }
              { cB with pc := p + 23, regs := rg2 } := by
            have s0 : M.toReal.step ∅ { cB with pc := p + 14, regs := rgE } =
                { cB with pc := p + 15, regs := rg2 } := by
              rw [BSSMachine.step_sub (by exact hh) t0]; simp [hfbE, hfb0, h1E, rg2]
            have s1 : M.toReal.step ∅ { cB with pc := p + 15, regs := rg2 } =
                { cB with pc := p + 23, regs := rg2 } := by
              rw [BSSMachine.step_branchGe (by exact hh) t1]; simp [rg2]
            exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
          obtain ⟨rg', hRepr', hpr', hstN⟩ := hRetNone rg2 fun r hr => by
            dsimp only [rg2]; rw [Function.update_of_ne hr]; exact hprE' r hr
          exact ⟨2 + sE + 2 + 5, rg', by omega, by simpa [hva0] using hRepr', hpr',
            ((hst.trans hstE).trans hst2).trans hstN⟩
        | some vb =>
          obtain ⟨hfb1, hvb⟩ := hB
          have hvbNZ : vb ≠ 0 := hbNZ vb rfl
          have t2 := hTail.at_offset (j := 2) (by simp)
          have t3 := hTail.at_offset (j := 3) (by simp)
          have t4 := hTail.at_offset (j := 4) (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const,
            BSSInstr.map_div, BSSInstr.map_copy, Rat.cast_one, Nat.add_assoc] at t2 t3 t4
          let rg2 := Function.update rgE simRTmp (0 : ℝ)
          let r3 := Function.update rg2 (optRFA k) 1
          let r4 := Function.update r3 (bcRA k) (va / vb)
          let r5 := Function.update r4 simRTmp 0
          have hst2 : BSSSteps M.toReal ∅ 5 { cB with pc := p + 14, regs := rgE }
              { cB with pc := p + 28, regs := r5 } := by
            have s0 : M.toReal.step ∅ { cB with pc := p + 14, regs := rgE } =
                { cB with pc := p + 15, regs := rg2 } := by
              rw [BSSMachine.step_sub (by exact hh) t0]; simp [hfbE, hfb1, h1E, rg2]
            have s1 : M.toReal.step ∅ { cB with pc := p + 15, regs := rg2 } =
                { cB with pc := p + 16, regs := rg2 } := by
              rw [BSSMachine.step_branchGe (by exact hh) t1]; simp [rg2]
            have s2 : M.toReal.step ∅ { cB with pc := p + 16, regs := rg2 } =
                { cB with pc := p + 17, regs := r3 } := BSSMachine.step_const (by exact hh) t2
            have hra3 : r3 (bcRA k) = va := by
              simp only [r3, rg2, Function.update_of_ne (ne_bcRA_optRFA k),
                Function.update_of_ne (ne_bcRA_simRTmp k)]
              exact (hprE' _ (by change 15 + 2 * k ≠ 9; omega)).trans hva
            have hrb3 : r3 (bcRB k) = vb := by
              simp only [r3, rg2, Function.update_of_ne (ne_bcRB_optRFA k),
                Function.update_of_ne (ne_bcRB_simRTmp k)]
              exact (hprE' _ (by change 16 + 2 * k ≠ 9; omega)).trans hvb
            have s3 : M.toReal.step ∅ { cB with pc := p + 17, regs := r3 } =
                { cB with pc := p + 18, regs := r4 } := by
              rw [BSSMachine.step_div (by exact hh) t3]; simp [hra3, hrb3, hvbNZ, r4]
            have hr04 : r4 simRZero = 0 := by
              simp only [r4, r3, rg2, Function.update_of_ne (ne_simRZero_bcRA k),
                Function.update_of_ne (ne_simRZero_optRFA k),
                Function.update_of_ne ne_simRZero_simRTmp]
              exact (hprE' _ (by decide)).trans hr0
            have s4 : M.toReal.step ∅ { cB with pc := p + 18, regs := r4 } =
                { cB with pc := p + 28, regs := r5 } := by
              rw [BSSMachine.step_copy (by exact hh) t4]; simp [hr04, r5]
            exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
              (BSSSteps.cons_step s3 (BSSSteps.one_of_step s4))))
          refine ⟨2 + sE + 5, r5, by omega, ?_, fun r h1' h2' h3' => ?_,
            (hst.trans hstE).trans hst2⟩
          · simp [hvbNZ, r5, r4, r3, Function.update_of_ne (ne_optRFA_simRTmp k),
              Function.update_of_ne (ne_bcRA_simRTmp k)]
          · simp only [r5, r4, r3, rg2, Function.update_of_ne h1', Function.update_of_ne h3',
              Function.update_of_ne h2']
            exact hprE' r h1'
  -- Initial check on `b`
  have i0 := hP0.at_offset (j := 0) (by simp); rw [Nat.add_zero] at i0
  have i1 := hP0.at_offset (j := 1) (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_sub,
    BSSInstr.map_branchGe] at i0 i1
  cases b with
  | none =>
    have hfb0 : cB.regs (optRFB k) = 0 := hB
    let rg1 := Function.update cB.regs simRTmp (-1 : ℝ)
    have hst : BSSSteps M.toReal ∅ 2 cB { cB with pc := p + 7, regs := rg1 } := by
      have s0 : M.toReal.step ∅ cB = { cB with pc := p + 1, regs := rg1 } := by
        rw [BSSMachine.step_sub (by exact hh) (by rw [hpc]; exact i0)]; simp [hfb0, hr1, rg1]
      have s1 : M.toReal.step ∅ { cB with pc := p + 1, regs := rg1 } =
          { cB with pc := p + 7, regs := rg1 } := by
        rw [BSSMachine.step_branchGe (by exact hh) i1]; simp [rg1]
      exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
    obtain ⟨sF, rg', hsF, hRepr', hpr', hstF⟩ := hFromFA rg1
      (fun r hr => Function.update_of_ne hr _ _) (fun _ h => by cases h)
    exact ⟨2 + sF, rg', by omega, hRepr', hpr', hst.trans hstF⟩
  | some vb =>
    obtain ⟨hfb1, hvb⟩ := hB
    let rg1 := Function.update cB.regs simRTmp (0 : ℝ)
    have hst : BSSSteps M.toReal ∅ 2 cB { cB with pc := p + 2, regs := rg1 } := by
      have s0 : M.toReal.step ∅ cB = { cB with pc := p + 1, regs := rg1 } := by
        rw [BSSMachine.step_sub (by exact hh) (by rw [hpc]; exact i0)]; simp [hfb1, hr1, rg1]
      have s1 : M.toReal.step ∅ { cB with pc := p + 1, regs := rg1 } =
          { cB with pc := p + 2, regs := rg1 } := by
        rw [BSSMachine.step_branchGe (by exact hh) i1]; simp [rg1]
      exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
    obtain ⟨sE, rgE, hsE, hprE, hstE⟩ :=
      emitEqTest_spec (A := ∅) hEqB (by change 16 + 2 * k ≠ 9; omega) (by decide)
        { cB with pc := p + 2, regs := rg1 } hh rfl
        (by dsimp only [rg1]; rw [Function.update_of_ne ne_simRZero_simRTmp]; exact hr0)
    have hrb1 : rg1 (bcRB k) = vb := by
      dsimp only [rg1]; rw [Function.update_of_ne (ne_bcRB_simRTmp k), hvb]
    by_cases hvb0 : vb = 0
    · subst hvb0
      simp only [hrb1, Rat.cast_zero, ↓reduceIte] at hstE
      obtain ⟨rg', hRepr', hpr', hstN⟩ := hRetNone rgE fun r hr => by
        rw [hprE r hr]; dsimp only [rg1]; rw [Function.update_of_ne hr]
      refine ⟨2 + sE + 5, rg', by omega, ?_, hpr', (hst.trans hstE).trans hstN⟩
      cases a <;> simpa using hRepr'
    · simp only [hrb1, Rat.cast_zero, hvb0, ↓reduceIte] at hstE
      obtain ⟨sF, rg', hsF, hRepr', hpr', hstF⟩ := hFromFA rgE
        (fun r hr => by rw [hprE r hr]; dsimp only [rg1]; rw [Function.update_of_ne hr])
        (fun _ h => by cases h; exact hvb0)
      exact ⟨2 + sE + sF, rg', by omega, hRepr', hpr', (hst.trans hstE).trans hstF⟩

/-- Simulation of `bodyOptSg`. -/
theorem bodyOptSg_sim {M : RationalBSSMachine} {p k : ℕ}
    (hBlk : CodeBlockAt M p (bodyOptSg p k))
    (cB : BSSConfig) (x : Option ℝ) (hh : cB.halted = none) (hpc : cB.pc = p)
    (hr0 : cB.regs simRZero = 0)
    (hX : optRepr x (cB.regs (optRFA k)) (cB.regs (bcRA k))) :
    ∃ sB rgB, sB ≤ 5 ∧
      optRepr (optSg x) (rgB (optRFA k)) (rgB (bcRA k)) ∧
      (∀ r, r ≠ simRTmp → r ≠ optRFA k → r ≠ bcRA k → rgB r = cB.regs r) ∧
      BSSSteps M.toReal ∅ sB cB { cB with pc := p + 4, regs := rgB } := by
  obtain ⟨i0, i1, i2, i3⟩ := hBlk.bodyOptSg_instrs
  by_cases hge : 0 ≤ cB.regs (bcRA k)
  · let rgB := Function.update cB.regs (bcRA k) 1
    refine ⟨2, rgB, by omega, ?_, fun r _ _ h3 => Function.update_of_ne h3 _ _, ?_⟩
    · cases x with
      | none =>
        simp only [optSg_none, optRepr_none, rgB, Function.update_of_ne (ne_optRFA_bcRA k)]
        exact hX
      | some v =>
        obtain ⟨hf, hv⟩ := hX
        simp [realSg_of_nonneg (hv ▸ hge), rgB, hf]
    · have s0 : M.toReal.step ∅ cB = { cB with pc := p + 1 } := by
        rw [BSSMachine.step_branchGe (by exact hh) (by rw [hpc]; exact i0)]; simp [hge]
      have s1 : M.toReal.step ∅ { cB with pc := p + 1 } = { cB with pc := p + 4, regs := rgB } :=
        BSSMachine.step_const (by exact hh) i1
      exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
  · let r1 := Function.update cB.regs (bcRA k) 0
    let rgB := Function.update r1 simRTmp 0
    refine ⟨3, rgB, by omega, ?_, fun r h1 _ h3 => by
        simp [rgB, r1, Function.update_of_ne h1, Function.update_of_ne h3], ?_⟩
    · cases x with
      | none =>
        simp only [optSg_none, optRepr_none, rgB, r1,
          Function.update_of_ne (ne_optRFA_simRTmp k),
          Function.update_of_ne (ne_optRFA_bcRA k)]
        exact hX
      | some v =>
        obtain ⟨hf, hv⟩ := hX
        simp [realSg_of_not_nonneg (hv ▸ hge), rgB, r1,
          Function.update_of_ne (ne_optRFA_simRTmp k),
          Function.update_of_ne (ne_bcRA_simRTmp k), hf]
    · have s0 : M.toReal.step ∅ cB = { cB with pc := p + 2 } := by
        rw [BSSMachine.step_branchGe (by exact hh) (by rw [hpc]; exact i0)]; simp [hge]
      have s1 : M.toReal.step ∅ { cB with pc := p + 2 } = { cB with pc := p + 3, regs := r1 } :=
        BSSMachine.step_const (by exact hh) i2
      have hr0' : r1 simRZero = 0 := by
        rw [show r1 simRZero = cB.regs simRZero from
          Function.update_of_ne (ne_simRZero_bcRA k) _ _]; exact hr0
      have s2 : M.toReal.step ∅ { cB with pc := p + 3, regs := r1 } =
          { cB with pc := p + 4, regs := rgB } := by
        rw [BSSMachine.step_copy (by exact hh) i3]; simp [hr0', rgB]
      exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))

/-- Simulation of `bodyOptMax`. -/
theorem bodyOptMax_sim {M : RationalBSSMachine} {p k : ℕ}
    (hBlk : CodeBlockAt M p (bodyOptMax p k))
    (cB : BSSConfig) (a b : Option ℝ) (hh : cB.halted = none) (hpc : cB.pc = p)
    (hr0 : cB.regs simRZero = 0)
    (hA : optRepr a (cB.regs (optRFA k)) (cB.regs (bcRA k)))
    (hB : optRepr b (cB.regs (optRFB k)) (cB.regs (bcRB k))) :
    ∃ sB rgB, sB ≤ 5 ∧
      optRepr (optMax a b) (rgB (optRFA k)) (rgB (bcRA k)) ∧
      (∀ r, r ≠ simRTmp → r ≠ optRFA k → r ≠ bcRA k → rgB r = cB.regs r) ∧
      BSSSteps M.toReal ∅ sB cB { cB with pc := p + 5, regs := rgB } := by
  obtain ⟨i0, i1, i2, i3, i4⟩ := hBlk.bodyOptMax_instrs
  let r1 := Function.update cB.regs (optRFA k) (cB.regs (optRFA k) * cB.regs (optRFB k))
  let r2 := Function.update r1 simRTmp (cB.regs (bcRA k) - cB.regs (bcRB k))
  have hst02 : BSSSteps M.toReal ∅ 2 cB { cB with pc := p + 2, regs := r2 } := by
    have s0 : M.toReal.step ∅ cB = { cB with pc := p + 1, regs := r1 } :=
      BSSMachine.step_mul (by exact hh) (by rw [hpc]; exact i0)
    have s1 : M.toReal.step ∅ { cB with pc := p + 1, regs := r1 } =
        { cB with pc := p + 2, regs := r2 } := by
      rw [BSSMachine.step_sub (by exact hh) i1]; simp [r1, r2]
    exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
  by_cases hge : 0 ≤ cB.regs (bcRA k) - cB.regs (bcRB k)
  · have hst3 : BSSSteps M.toReal ∅ 1 { cB with pc := p + 2, regs := r2 }
        { cB with pc := p + 5, regs := r2 } := by
      refine BSSSteps.one_of_step ?_; rw [BSSMachine.step_branchGe (by exact hh) i2]; simp [r2, hge]
    refine ⟨3, r2, by omega, ?_, fun r h1 h2 _ => by
        simp [r2, r1, Function.update_of_ne h1, Function.update_of_ne h2], hst02.trans hst3⟩
    have hfa : r2 (optRFA k) = cB.regs (optRFA k) * cB.regs (optRFB k) := by
      simp [r2, r1, Function.update_of_ne (ne_optRFA_simRTmp k)]
    have hva : r2 (bcRA k) = cB.regs (bcRA k) := by
      simp [r2, r1, Function.update_of_ne (ne_bcRA_simRTmp k)]
    cases a with
    | none =>
      have hfa0 : cB.regs (optRFA k) = 0 := hA
      cases b <;> simp [hfa, hfa0]
    | some va =>
      cases b with
      | none =>
        have hfb0 : cB.regs (optRFB k) = 0 := hB
        simp [hfa, hfb0]
      | some vb =>
        obtain ⟨hfa1, hva1⟩ := hA; obtain ⟨hfb1, hvb1⟩ := hB
        have hle : vb ≤ va := by linarith
        simp [hfa, hva, hfa1, hfb1, hva1, max_eq_left hle]
  · let r3 := Function.update r2 (bcRA k) (cB.regs (bcRB k))
    let r4 := Function.update r3 simRTmp 0
    have hst3 : BSSSteps M.toReal ∅ 3 { cB with pc := p + 2, regs := r2 }
        { cB with pc := p + 5, regs := r4 } := by
      have s0 : M.toReal.step ∅ { cB with pc := p + 2, regs := r2 } =
          { cB with pc := p + 3, regs := r2 } := by
        rw [BSSMachine.step_branchGe (by exact hh) i2]; simp [r2, hge]
      have hrb2 : r2 (bcRB k) = cB.regs (bcRB k) := by
        simp [r2, r1, Function.update_of_ne (ne_bcRB_simRTmp k)]
      have s1 : M.toReal.step ∅ { cB with pc := p + 3, regs := r2 } =
          { cB with pc := p + 4, regs := r3 } := by
        rw [BSSMachine.step_copy (by exact hh) i3]; simp [hrb2, r3]
      have hr03 : r3 simRZero = 0 := by
        simp [r3, r2, r1, Function.update_of_ne (ne_simRZero_bcRA k),
          Function.update_of_ne (ne_simRZero_optRFA k), hr0]
      have s2 : M.toReal.step ∅ { cB with pc := p + 4, regs := r3 } =
          { cB with pc := p + 5, regs := r4 } := by
        rw [BSSMachine.step_copy (by exact hh) i4]; simp [hr03, r4]
      exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))
    refine ⟨5, r4, by omega, ?_, fun r h1 h2 h3 => by
        simp [r4, r3, r2, r1, Function.update_of_ne h1, Function.update_of_ne h3,
          Function.update_of_ne h2], hst02.trans hst3⟩
    have hfa : r4 (optRFA k) = cB.regs (optRFA k) * cB.regs (optRFB k) := by
      simp [r4, r3, r2, r1, Function.update_of_ne (ne_optRFA_simRTmp k)]
    have hva : r4 (bcRA k) = cB.regs (bcRB k) := by
      simp [r4, r3, Function.update_of_ne (ne_bcRA_simRTmp k)]
    cases a with
    | none =>
      have hfa0 : cB.regs (optRFA k) = 0 := hA
      cases b <;> simp [hfa, hfa0]
    | some va =>
      cases b with
      | none =>
        have hfb0 : cB.regs (optRFB k) = 0 := hB
        simp [hfa, hfb0]
      | some vb =>
        obtain ⟨hfa1, hva1⟩ := hA; obtain ⟨hfb1, hvb1⟩ := hB
        have hle : va ≤ vb := by linarith
        simp [hfa, hva, hfa1, hfb1, hvb1, max_eq_right hle]

/-- Simulation of `bodyOptCoalesce`. -/
theorem bodyOptCoalesce_sim {M : RationalBSSMachine} {p k : ℕ}
    (hBlk : CodeBlockAt M p (bodyOptCoalesce p k))
    (cB : BSSConfig) (a b : Option ℝ) (hh : cB.halted = none) (hpc : cB.pc = p)
    (hr0 : cB.regs simRZero = 0) (hr1 : cB.regs simROne = 1)
    (hA : optRepr a (cB.regs (optRFA k)) (cB.regs (bcRA k)))
    (hB : optRepr b (cB.regs (optRFB k)) (cB.regs (bcRB k))) :
    ∃ sB rgB, sB ≤ 5 ∧
      optRepr (optCoalesce a b) (rgB (optRFA k)) (rgB (bcRA k)) ∧
      (∀ r, r ≠ simRTmp → r ≠ optRFA k → r ≠ bcRA k → rgB r = cB.regs r) ∧
      BSSSteps M.toReal ∅ sB cB { cB with pc := p + 5, regs := rgB } := by
  obtain ⟨i0, i1, i2, i3, i4⟩ := hBlk.bodyOptCoalesce_instrs
  cases a with
  | some va =>
    obtain ⟨hfa1, hva1⟩ := hA
    let r1 := Function.update cB.regs simRTmp (0 : ℝ)
    refine ⟨2, r1, by omega, ?_, fun r h1 _ _ => Function.update_of_ne h1 _ _, ?_⟩
    · simp [r1, Function.update_of_ne (ne_optRFA_simRTmp k),
        Function.update_of_ne (ne_bcRA_simRTmp k), hfa1, hva1]
    · have s0 : M.toReal.step ∅ cB = { cB with pc := p + 1, regs := r1 } := by
        rw [BSSMachine.step_sub (by exact hh) (by rw [hpc]; exact i0)]; simp [hfa1, hr1, r1]
      have s1 : M.toReal.step ∅ { cB with pc := p + 1, regs := r1 } =
          { cB with pc := p + 5, regs := r1 } := by
        rw [BSSMachine.step_branchGe (by exact hh) i1]; simp [r1]
      exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
  | none =>
    have hfa0 : cB.regs (optRFA k) = 0 := hA
    let r1 := Function.update cB.regs simRTmp (-1 : ℝ)
    let r2 := Function.update r1 (optRFA k) (cB.regs (optRFB k))
    let r3 := Function.update r2 (bcRA k) (cB.regs (bcRB k))
    let r4 := Function.update r3 simRTmp 0
    refine ⟨5, r4, by omega, ?_, fun r h1 h2 h3 => by
        simp [r4, r3, r2, r1, Function.update_of_ne h1, Function.update_of_ne h3,
          Function.update_of_ne h2], ?_⟩
    · have hfa : r4 (optRFA k) = cB.regs (optRFB k) := by
        simp [r4, r3, r2, Function.update_of_ne (ne_optRFA_simRTmp k)]
      have hva : r4 (bcRA k) = cB.regs (bcRB k) := by
        simp [r4, r3, Function.update_of_ne (ne_bcRA_simRTmp k)]
      simpa [hfa, hva] using hB
    · have s0 : M.toReal.step ∅ cB = { cB with pc := p + 1, regs := r1 } := by
        rw [BSSMachine.step_sub (by exact hh) (by rw [hpc]; exact i0)]; simp [hfa0, hr1, r1]
      have s1 : M.toReal.step ∅ { cB with pc := p + 1, regs := r1 } =
          { cB with pc := p + 2, regs := r1 } := by
        rw [BSSMachine.step_branchGe (by exact hh) i1]; simp [r1]
      have hfb1 : r1 (optRFB k) = cB.regs (optRFB k) :=
        Function.update_of_ne (ne_optRFB_simRTmp k) _ _
      have s2 : M.toReal.step ∅ { cB with pc := p + 2, regs := r1 } =
          { cB with pc := p + 3, regs := r2 } := by
        rw [BSSMachine.step_copy (by exact hh) i2]; simp [hfb1, r2]
      have hvb2 : r2 (bcRB k) = cB.regs (bcRB k) := by
        simp [r2, r1, Function.update_of_ne (ne_bcRB_simRTmp k)]
      have s3 : M.toReal.step ∅ { cB with pc := p + 3, regs := r2 } =
          { cB with pc := p + 4, regs := r3 } := by
        rw [BSSMachine.step_copy (by exact hh) i3]; simp [hvb2, r3]
      have hr03 : r3 simRZero = 0 := by
        simp [r3, r2, r1, Function.update_of_ne (ne_simRZero_bcRA k),
          Function.update_of_ne (ne_simRZero_optRFA k), hr0]
      have s4 : M.toReal.step ∅ { cB with pc := p + 4, regs := r3 } =
          { cB with pc := p + 5, regs := r4 } := by
        rw [BSSMachine.step_copy (by exact hh) i4]; simp [hr03, r4]
      exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
        (BSSSteps.cons_step s3 (BSSSteps.one_of_step s4))))

/-! ### Halt and RAM slot handler simulations -/

/-- Exact halting predicate matching `evalOptOps` result `res` in real-output (`boolMode = false`)
or Boolean-decision (`boolMode = true`) mode. -/
@[expose] def OptHaltMatches (boolMode : Bool) (res : Option ℝ) (c : BSSConfig) : Prop :=
  if boolMode then
    c.halted = some (decide (res = some 1))
  else
    match res with
    | some v => c.halted = some true ∧ c.regs 0 = v
    | none => c.halted = some false

/-- `OptHaltMatches` in Boolean-decision mode. -/
theorem OptHaltMatches_true_iff (res : Option ℝ) (c : BSSConfig) :
    OptHaltMatches true res c ↔ c.halted = some (decide (res = some 1)) := Iff.rfl

/-- `OptHaltMatches` in real-output mode when `res = some v`. -/
theorem OptHaltMatches_false_some_iff (v : ℝ) (c : BSSConfig) :
    OptHaltMatches false (some v) c ↔ c.halted = some true ∧ c.regs 0 = v := Iff.rfl

/-- `OptHaltMatches` in real-output mode when `res = none`. -/
theorem OptHaltMatches_false_none_iff (c : BSSConfig) :
    OptHaltMatches false none c ↔ c.halted = some false := Iff.rfl

/-- Simulation of `emitOptHaltBlock`. -/
theorem optHalt_sim {M : RationalBSSMachine}
    {base k n outLen idx addr H : ℕ} {boolMode : Bool}
    {out : List Bool} {dom : ℕ → Prop} {slots : ℕ → Option ℝ} {stk : List (Option ℝ)}
    (hBlk : CodeBlockAt M (base + 168) (emitOptHaltBlock base k boolMode))
    (hRejectAt : M.toReal.code[base + 167]? = some .reject)
    {c : BSSConfig} (hpc : c.pc = base + 168) (hHd : c.head ≤ H)
    (hInv : OptInv k n outLen out idx addr dom slots stk c)
    (hCell : ∀ x s, stk = x :: s →
      quadCell n k outLen s.length 0 ≤ H ∧ quadCell n k outLen s.length 1 ≤ H) :
    ∃ (steps : ℕ) (c' : BSSConfig),
      steps ≤ 24 * H + 46 ∧
      OptHaltMatches boolMode (match stk with | x :: _ => x | [] => none) c' ∧
      BSSSteps M.toReal ∅ steps c c' := by
  classical
  obtain ⟨hh, hr0, hr1, hrH, hrL, hrOut, _, hrSp, _, _, htpStk, _⟩ := hInv
  have hPre := ((((hBlk.append_left).append_left).append_left).append_left).append_left
  have h0 := hPre.at_offset (j := 0) (by simp); rw [Nat.add_zero] at h0
  have h1 := hPre.at_offset (j := 1) (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_sub,
    BSSInstr.map_branchGe, Nat.add_assoc] at h0 h1
  cases stk with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero] at hrSp
    let r1 := Function.update c.regs simRTmp (-1 : ℝ)
    let cR : BSSConfig := { c with pc := base + 167, regs := r1 }
    refine ⟨3, { cR with halted := some false }, by omega, ?_, ?_⟩
    · cases boolMode <;> simp [OptHaltMatches]
    · have s0 : M.toReal.step ∅ c = { c with pc := base + 169, regs := r1 } := by
        rw [BSSMachine.step_sub (by exact hh) (by rw [hpc]; exact h0)]; simp [hrSp, hr1, r1]
      have s1 : M.toReal.step ∅ { c with pc := base + 169, regs := r1 } = cR := by
        rw [BSSMachine.step_branchGe (by exact hh) h1]; simp [r1, cR]
      have s2 : M.toReal.step ∅ cR = { cR with halted := some false } :=
        BSSMachine.step_reject (by exact hh) hRejectAt
      exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))
  | cons x s =>
    obtain ⟨hC0, hC1⟩ := hCell x s rfl
    have hge1 : (0 : ℝ) ≤ ((s.length + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    let r1 := Function.update c.regs simRTmp (((s.length + 1 : ℕ) : ℝ) - 1)
    let c2 : BSSConfig := { c with pc := base + 170, regs := r1 }
    have hstPre : BSSSteps M.toReal ∅ 2 c c2 := by
      have s0 : M.toReal.step ∅ c = { c with pc := base + 169, regs := r1 } := by
        rw [BSSMachine.step_sub (by exact hh) (by rw [hpc]; exact h0)]; simp [hrSp, hr1, r1]
      have s1 : M.toReal.step ∅ { c with pc := base + 169, regs := r1 } = c2 := by
        rw [BSSMachine.step_branchGe (by exact hh) h1]; simp [r1, c2]
      exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
    have hSk0 : CodeBlockAt M (base + 170) (emitSeekQuad (base + 170) k (bcRSp k) 1 0) := by
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using
        ((((hBlk.append_left).append_left).append_left).append_left).append_right
    have hLd0 : M.toReal.code[base + 190]? = some (.load (optRFA k) (base + 191)) := by
      have := (((hBlk.append_left).append_left).append_left).append_right.at_offset (j := 0)
        (by simp)
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using this
    have hSk1 : CodeBlockAt M (base + 191) (emitSeekQuad (base + 191) k (bcRSp k) 1 1) := by
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using
        ((hBlk.append_left).append_left).append_right
    have hLd1 : M.toReal.code[base + 211]? = some (.load (bcRA k) (base + 212)) := by
      have := (hBlk.append_left).append_right.at_offset (j := 0) (by simp)
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using this
    have hTailBlk := hBlk.append_right
    obtain ⟨sSk0, rg0, hsSk0, hrH0, hPres0, hstSk0⟩ :=
      emitSeekQuad_sim hSk0 (by change 12 + 2 * k ≠ 9; omega)
        (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
        (by simp : 1 ≤ (x :: s).length) c2 hh rfl
        (by simp [c2, r1, hr1])
        (by simp [c2, r1, hrH])
        (by simpa [c2, r1, Function.update_of_ne ne_simRLen_simRTmp] using hrL)
        (by simpa [c2, r1, Function.update_of_ne ne_simROutLen_simRTmp] using hrOut)
        (by simp [c2, r1,
          Function.update_of_ne (ne_bcRSp_simRTmp k), hrSp])
        hHd (by simpa using hC0)
    let f0 := c.tape (quadCell n k outLen s.length 0)
    let v0 := c.tape (quadCell n k outLen s.length 1)
    have hRepr0 : optRepr x f0 v0 := by
      have h := htpStk s.length (by simp); simpa [f0, v0] using h
    let rg0L := Function.update rg0 (optRFA k) f0
    let c3 : BSSConfig :=
      { c with pc := base + 191, head := quadCell n k outLen s.length 0, regs := rg0L }
    have hstLd0 : BSSSteps M.toReal ∅ 1
        { c with pc := base + 190, head := quadCell n k outLen s.length 0, regs := rg0 } c3 :=
      BSSSteps.one_of_step (BSSMachine.step_load (by exact hh) hLd0)
    have hPres0L : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
        r ≠ optRFA k → rg0L r = c.regs r := by
      intro r h1 h2 h3 h4 h5
      dsimp only [rg0L]; rw [Function.update_of_ne h5, hPres0 r h1 h2 h3 h4]
      simp [c2, r1, Function.update_of_ne h3]
    obtain ⟨sSk1, rg1, hsSk1, _, hPres1, hstSk1⟩ :=
      emitSeekQuad_sim hSk1 (by change 12 + 2 * k ≠ 9; omega)
        (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
        (by simp : 1 ≤ (x :: s).length) c3 hh rfl
        ((hPres0L _ (by decide) (by decide) (by decide) (by change 1 ≠ 17 + 2 * k; omega)
          (by change 1 ≠ 18 + 2 * k; omega)).trans hr1)
        (by simp [c3, rg0L, Function.update_of_ne (ne_simRHead_optRFA k), hrH0])
        ((hPres0L _ (by decide) (by decide) (by decide) (by change 3 ≠ 17 + 2 * k; omega)
          (by change 3 ≠ 18 + 2 * k; omega)).trans hrL)
        ((hPres0L _ (by decide) (by decide) (by decide) (by change 5 ≠ 17 + 2 * k; omega)
          (by change 5 ≠ 18 + 2 * k; omega)).trans hrOut)
        ((hPres0L _ (by change 12 + 2 * k ≠ 2; omega) (by change 12 + 2 * k ≠ 8; omega)
          (by change 12 + 2 * k ≠ 9; omega) (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
          (by change 12 + 2 * k ≠ 18 + 2 * k; omega)).trans hrSp)
        hC0 (by simpa using hC1)
    let rg1L := Function.update rg1 (bcRA k) v0
    let cT : BSSConfig :=
      { c with pc := base + 212, head := quadCell n k outLen s.length 1, regs := rg1L }
    have hstLd1 : BSSSteps M.toReal ∅ 1
        { c with pc := base + 211, head := quadCell n k outLen s.length 1, regs := rg1 } cT :=
      BSSSteps.one_of_step (BSSMachine.step_load (by exact hh) hLd1)
    have hChainPre : BSSSteps M.toReal ∅ (2 + sSk0 + 1 + sSk1 + 1) c cT := by
      have ha : BSSSteps M.toReal ∅ (2 + sSk0) c
          { c with pc := base + 190, head := quadCell n k outLen s.length 0, regs := rg0 } := by
        simpa [c2] using hstPre.trans hstSk0
      have hb : BSSSteps M.toReal ∅ (2 + sSk0 + 1 + sSk1) c
          { c with pc := base + 211, head := quadCell n k outLen s.length 1, regs := rg1 } := by
        simpa [c3] using (ha.trans hstLd0).trans hstSk1
      exact hb.trans hstLd1
    have hPres1L : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
        r ≠ optRFA k → r ≠ bcRA k → rg1L r = c.regs r := by
      intro r h1 h2 h3 h4 h5 h6
      dsimp only [rg1L]; rw [Function.update_of_ne h6, hPres1 r h1 h2 h3 h4]
      exact hPres0L r h1 h2 h3 h4 h5
    have hfaT : rg1L (optRFA k) = f0 := by
      dsimp only [rg1L]
      rw [Function.update_of_ne (ne_optRFA_bcRA k),
        hPres1 _ (by change 18 + 2 * k ≠ 2; omega) (by change 18 + 2 * k ≠ 8; omega)
          (by change 18 + 2 * k ≠ 9; omega) (by change 18 + 2 * k ≠ 17 + 2 * k; omega)]
      simp [c3, rg0L]
    have hvaT : rg1L (bcRA k) = v0 := Function.update_self _ _ _
    have hr0T : rg1L simRZero = 0 :=
      (hPres1L _ (by decide) (by decide) (by decide) (by change 0 ≠ 17 + 2 * k; omega)
        (by change 0 ≠ 18 + 2 * k; omega) (by change 0 ≠ 15 + 2 * k; omega)).trans hr0
    have hr1T : rg1L simROne = 1 :=
      (hPres1L _ (by decide) (by decide) (by decide) (by change 1 ≠ 17 + 2 * k; omega)
        (by change 1 ≠ 18 + 2 * k; omega) (by change 1 ≠ 15 + 2 * k; omega)).trans hr1
    cases boolMode with
    | false =>
      have t0 := hTailBlk.at_offset (j := 0) (by simp)
      have t1 := hTailBlk.at_offset (j := 1) (by simp)
      have t2 := hTailBlk.at_offset (j := 2) (by simp)
      have t3 := hTailBlk.at_offset (j := 3) (by simp)
      simp only [List.length_append, List.length_cons, List.length_nil, emitSeekQuad_length,
        Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ,
        BSSInstr.map_sub, BSSInstr.map_branchGe, BSSInstr.map_copy, BSSInstr.map_accept,
        Nat.add_zero, Nat.add_assoc] at t0 t1 t2 t3
      cases x with
      | none =>
        have hf0 : f0 = 0 := hRepr0
        let rg2 := Function.update rg1L simRTmp (-1 : ℝ)
        let cR : BSSConfig := { cT with pc := base + 167, regs := rg2 }
        have hstT : BSSSteps M.toReal ∅ 3 cT { cR with halted := some false } := by
          have s0 : M.toReal.step ∅ cT = { cT with pc := base + 213, regs := rg2 } := by
            rw [BSSMachine.step_sub (by exact hh) t0]; simp [cT, hfaT, hf0, hr1T, rg2]
          have s1 : M.toReal.step ∅ { cT with pc := base + 213, regs := rg2 } = cR := by
            rw [BSSMachine.step_branchGe (by exact hh) t1]; simp [cT, rg2, cR]
          have s2 : M.toReal.step ∅ cR = { cR with halted := some false } :=
            BSSMachine.step_reject (by exact hh) hRejectAt
          exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))
        exact ⟨2 + sSk0 + 1 + sSk1 + 1 + 3, { cR with halted := some false }, by omega,
          by simp [OptHaltMatches], hChainPre.trans hstT⟩
      | some v =>
        obtain ⟨hf1, hv1⟩ := hRepr0
        let rg2 := Function.update rg1L simRTmp (0 : ℝ)
        let rg3 := Function.update rg2 0 v
        let cA : BSSConfig := { cT with pc := base + 215, regs := rg3, halted := some true }
        have hstT : BSSSteps M.toReal ∅ 4 cT cA := by
          have s0 : M.toReal.step ∅ cT = { cT with pc := base + 213, regs := rg2 } := by
            rw [BSSMachine.step_sub (by exact hh) t0]; simp [cT, hfaT, hf1, hr1T, rg2]
          have s1 : M.toReal.step ∅ { cT with pc := base + 213, regs := rg2 } =
              { cT with pc := base + 214, regs := rg2 } := by
            rw [BSSMachine.step_branchGe (by exact hh) t1]; simp [cT, rg2]
          have hva2 : rg2 (bcRA k) = v := by
            dsimp only [rg2]
            rw [Function.update_of_ne (ne_bcRA_simRTmp k), hvaT, hv1]
          have s2 : M.toReal.step ∅ { cT with pc := base + 214, regs := rg2 } =
              { cT with pc := base + 215, regs := rg3 } := by
            rw [BSSMachine.step_copy (by exact hh) t2]; simp [cT, hva2, rg3]
          have s3 : M.toReal.step ∅ { cT with pc := base + 215, regs := rg3 } = cA :=
            BSSMachine.step_accept (by exact hh) t3
          exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
            (BSSSteps.one_of_step s3)))
        exact ⟨2 + sSk0 + 1 + sSk1 + 1 + 4, cA, by omega,
          by simp [OptHaltMatches, cA, rg3], hChainPre.trans hstT⟩
    | true =>
      have hTPre : CodeBlockAt M (base + 212)
          [ .sub simRTmp (optRFA k) simROne (base + 213),
            .branchGe simRTmp (base + 214) (base + 167) ] := by
        have := hTailBlk
        simp only [List.length_append, List.length_cons, List.length_nil, emitSeekQuad_length,
          ↓reduceIte, Nat.add_assoc] at this
        exact (this.append_left).append_left
      have hTEq : CodeBlockAt M (base + 214)
          (emitEqTest (base + 214) (bcRA k) simRZero simRTmp 1 (base + 219) (base + 167)) := by
        have := hTailBlk
        simp only [List.length_append, List.length_cons, List.length_nil, emitSeekQuad_length,
          ↓reduceIte, Nat.add_assoc] at this
        simpa [List.length_cons, List.length_nil, Nat.add_assoc] using
          (this.append_left).append_right
      have hAccAt : M.toReal.code[base + 219]? = some .accept := by
        have := hTailBlk
        simp only [List.length_append, List.length_cons, List.length_nil, emitSeekQuad_length,
          ↓reduceIte, Nat.add_assoc] at this
        have h0' := this.append_right.at_offset (j := 0) (by simp)
        simpa [List.length_append, List.length_cons, List.length_nil, emitEqTest_length,
          Nat.add_assoc] using h0'
      have t0 := hTPre.at_offset (j := 0) (by simp); rw [Nat.add_zero] at t0
      have t1 := hTPre.at_offset (j := 1) (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_sub,
        BSSInstr.map_branchGe, Nat.add_assoc] at t0 t1
      cases x with
      | none =>
        have hf0 : f0 = 0 := hRepr0
        let rg2 := Function.update rg1L simRTmp (-1 : ℝ)
        let cR : BSSConfig := { cT with pc := base + 167, regs := rg2 }
        have hstT : BSSSteps M.toReal ∅ 3 cT { cR with halted := some false } := by
          have s0 : M.toReal.step ∅ cT = { cT with pc := base + 213, regs := rg2 } := by
            rw [BSSMachine.step_sub (by exact hh) t0]; simp [cT, hfaT, hf0, hr1T, rg2]
          have s1 : M.toReal.step ∅ { cT with pc := base + 213, regs := rg2 } = cR := by
            rw [BSSMachine.step_branchGe (by exact hh) t1]; simp [cT, rg2, cR]
          have s2 : M.toReal.step ∅ cR = { cR with halted := some false } :=
            BSSMachine.step_reject (by exact hh) hRejectAt
          exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))
        exact ⟨2 + sSk0 + 1 + sSk1 + 1 + 3, { cR with halted := some false }, by omega,
          by simp [OptHaltMatches], hChainPre.trans hstT⟩
      | some v =>
        obtain ⟨hf1, hv1⟩ := hRepr0
        let rg2 := Function.update rg1L simRTmp (0 : ℝ)
        have hst2 : BSSSteps M.toReal ∅ 2 cT { cT with pc := base + 214, regs := rg2 } := by
          have s0 : M.toReal.step ∅ cT = { cT with pc := base + 213, regs := rg2 } := by
            rw [BSSMachine.step_sub (by exact hh) t0]; simp [cT, hfaT, hf1, hr1T, rg2]
          have s1 : M.toReal.step ∅ { cT with pc := base + 213, regs := rg2 } =
              { cT with pc := base + 214, regs := rg2 } := by
            rw [BSSMachine.step_branchGe (by exact hh) t1]; simp [cT, rg2]
          exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
        obtain ⟨sE, rgE, hsE, _, hstE⟩ :=
          emitEqTest_spec (A := ∅) hTEq (by change 15 + 2 * k ≠ 9; omega) (by decide)
            { cT with pc := base + 214, regs := rg2 } hh rfl
            (by dsimp only [rg2]; rw [Function.update_of_ne ne_simRZero_simRTmp]; exact hr0T)
        have hva2 : rg2 (bcRA k) = v := by
          dsimp only [rg2]; rw [Function.update_of_ne (ne_bcRA_simRTmp k), hvaT, hv1]
        by_cases hv : v = 1
        · subst hv
          simp only [hva2, Rat.cast_one, ↓reduceIte] at hstE
          have hstA : BSSSteps M.toReal ∅ 1 { cT with pc := base + 219, regs := rgE }
              { cT with pc := base + 219, regs := rgE, halted := some true } :=
            BSSSteps.one_of_step (BSSMachine.step_accept (by exact hh) hAccAt)
          exact ⟨2 + sSk0 + 1 + sSk1 + 1 + 2 + sE + 1,
            { cT with pc := base + 219, regs := rgE, halted := some true }, by omega,
            by simp [OptHaltMatches], ((hChainPre.trans hst2).trans hstE).trans hstA⟩
        · simp only [hva2, Rat.cast_one, hv, ↓reduceIte] at hstE
          have hstR : BSSSteps M.toReal ∅ 1 { cT with pc := base + 167, regs := rgE }
              { cT with pc := base + 167, regs := rgE, halted := some false } :=
            BSSSteps.one_of_step (BSSMachine.step_reject (by exact hh) hRejectAt)
          exact ⟨2 + sSk0 + 1 + sSk1 + 1 + 2 + sE + 1,
            { cT with pc := base + 167, regs := rgE, halted := some false }, by omega,
            by simp [OptHaltMatches, hv], ((hChainPre.trans hst2).trans hstE).trans hstR⟩

/-- Simulation of `emitOptLoadSlot`. -/
theorem optLoadSlot_sim {M : RationalBSSMachine}
    {base k n outLen idx addr H : ℕ}
    {out : List Bool} {dom : ℕ → Prop} {slots : ℕ → Option ℝ} {stk : List (Option ℝ)}
    (hBlk : CodeBlockAt M (base + 1335) (emitOptLoadSlot base k))
    {c : BSSConfig} (hpc : c.pc = base + 1335) (hHd : c.head ≤ H)
    (hInv : OptInv k n outLen out idx addr dom slots stk c) (hDom : dom addr)
    (hCellSlot2 : quadCell n k outLen addr 2 ≤ H)
    (hCellSlot3 : quadCell n k outLen addr 3 ≤ H)
    (hCellStk0 : quadCell n k outLen stk.length 0 ≤ H)
    (hCellStk1 : quadCell n k outLen stk.length 1 ≤ H) :
    ∃ (steps : ℕ) (c' : BSSConfig),
      steps ≤ 48 * H + 72 ∧ c'.pc = base + 3 ∧ c'.head ≤ H ∧
      OptInv k n outLen out idx addr dom slots (slots addr :: stk) c' ∧
      BSSSteps M.toReal ∅ steps c c' := by
  obtain ⟨hh, hr0, hr1, hrH, hrL, hrOut, hrIdx, hrSp, hrAddr, htpOut, htpStk, htpSl⟩ := hInv
  have hSk0 := (((hBlk.append_left).append_left).append_left).append_left
  have hLd0 : M.toReal.code[base + 1355]? = some (.load (optRFA k) (base + 1356)) := by
    have := (((hBlk.append_left).append_left).append_left).append_right.at_offset (j := 0)
      (by simp)
    simpa [emitSeekQuad_length, Nat.add_assoc] using this
  have hSk1 : CodeBlockAt M (base + 1356) (emitSeekQuad (base + 1356) k (optRAddr k) 0 3) := by
    simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using
      ((hBlk.append_left).append_left).append_right
  have hLd1 : M.toReal.code[base + 1376]? = some (.load (bcRA k) (base + 1377)) := by
    have := (hBlk.append_left).append_right.at_offset (j := 0) (by simp)
    simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using this
  have hPushBlk : CodeBlockAt M (base + 1377)
      (emitOptPush (base + 1377) k (optRFA k) (bcRA k) (base + 3)) := by
    simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using hBlk.append_right
  obtain ⟨s0, rg0, hs0, hrH0, hPres0, hst0⟩ :=
    emitSeekQuad_sim hSk0 (by change 20 + 2 * k ≠ 9; omega)
      (by change 20 + 2 * k ≠ 17 + 2 * k; omega)
      (Nat.zero_le _) c hh hpc hr1 hrH hrL hrOut hrAddr hHd (by simpa using hCellSlot2)
  let f0 := c.tape (quadCell n k outLen addr 2)
  let v0 := c.tape (quadCell n k outLen addr 3)
  let rg0L := Function.update rg0 (optRFA k) f0
  let c1 : BSSConfig :=
    { c with pc := base + 1356, head := quadCell n k outLen addr 2, regs := rg0L }
  have hstLd0 : BSSSteps M.toReal ∅ 1
      { c with pc := base + 1355, head := quadCell n k outLen addr 2, regs := rg0 } c1 :=
    BSSSteps.one_of_step (BSSMachine.step_load (by exact hh) hLd0)
  have hPres0L : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
      r ≠ optRFA k → rg0L r = c.regs r := by
    intro r h1 h2 h3 h4 h5; dsimp only [rg0L]; rw [Function.update_of_ne h5, hPres0 r h1 h2 h3 h4]
  obtain ⟨s1, rg1, hs1, hrH1, hPres1, hst1⟩ :=
    emitSeekQuad_sim hSk1 (by change 20 + 2 * k ≠ 9; omega)
      (by change 20 + 2 * k ≠ 17 + 2 * k; omega)
      (Nat.zero_le _) c1 hh rfl
      (by dsimp only [c1]
          rw [hPres0L _ (by decide) (by decide) (by decide) (by change 1 ≠ 17 + 2 * k; omega)
        (by change 1 ≠ 18 + 2 * k; omega)]; exact hr1)
      (by simp [c1, rg0L, Function.update_of_ne (ne_simRHead_optRFA k), hrH0])
      (by dsimp only [c1]
          rw [hPres0L _ (by decide) (by decide) (by decide) (by change 3 ≠ 17 + 2 * k; omega)
        (by change 3 ≠ 18 + 2 * k; omega)]; exact hrL)
      (by dsimp only [c1]
          rw [hPres0L _ (by decide) (by decide) (by decide) (by change 5 ≠ 17 + 2 * k; omega)
        (by change 5 ≠ 18 + 2 * k; omega)]; exact hrOut)
      (by dsimp only [c1]
          rw [hPres0L _ (by change 20 + 2 * k ≠ 2; omega) (by change 20 + 2 * k ≠ 8; omega)
        (by change 20 + 2 * k ≠ 9; omega) (by change 20 + 2 * k ≠ 17 + 2 * k; omega)
        (by change 20 + 2 * k ≠ 18 + 2 * k; omega)]; exact hrAddr)
      hCellSlot2 (by simpa using hCellSlot3)
  let rg1L := Function.update rg1 (bcRA k) v0
  let c2 : BSSConfig :=
    { c with pc := base + 1377, head := quadCell n k outLen addr 3, regs := rg1L }
  have hstLd1 : BSSSteps M.toReal ∅ 1
      { c with pc := base + 1376, head := quadCell n k outLen addr 3, regs := rg1 } c2 :=
    BSSSteps.one_of_step (BSSMachine.step_load (by exact hh) hLd1)
  have hPres1L : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
      r ≠ optRFA k → r ≠ bcRA k → rg1L r = c.regs r := by
    intro r h1 h2 h3 h4 h5 h6
    dsimp only [rg1L]; rw [Function.update_of_ne h6, hPres1 r h1 h2 h3 h4]
    exact hPres0L r h1 h2 h3 h4 h5
  have hRepr2 : optRepr (slots addr) (c2.regs (optRFA k)) (c2.regs (bcRA k)) := by
    have hfa : rg1L (optRFA k) = f0 := by
      dsimp only [rg1L]
      rw [Function.update_of_ne (ne_optRFA_bcRA k),
        hPres1 _ (by change 18 + 2 * k ≠ 2; omega) (by change 18 + 2 * k ≠ 8; omega)
          (by change 18 + 2 * k ≠ 9; omega) (by change 18 + 2 * k ≠ 17 + 2 * k; omega)]
      simp [c1, rg0L]
    have hva : rg1L (bcRA k) = v0 := Function.update_self _ _ _
    simpa [c2, hfa, hva, f0, v0] using htpSl addr hDom
  obtain ⟨h20, h21, h2L, h2O, h2I, h2S, h2A⟩ := optReg6_pres hPres1L
  have hInv2 : OptInv k n outLen out idx addr dom slots stk c2 :=
    optInv_update ⟨hh, hr0, hr1, hrH, hrL, hrOut, hrIdx, hrSp, hrAddr, htpOut, htpStk, htpSl⟩
      h20 h21 (by simp [rg1L, Function.update_of_ne (ne_simRHead_bcRA k), hrH1])
      h2L h2O (h2I.trans hrIdx) (h2S.trans hrSp) (h2A.trans hrAddr) htpOut htpStk htpSl
  obtain ⟨sP, cF, hsP, hpcF, hHdF, hInvF, hstP⟩ :=
    optPush_sim hPushBlk
      ⟨by change 18 + 2 * k ≠ 2; omega, by change 18 + 2 * k ≠ 8; omega,
       by change 18 + 2 * k ≠ 9; omega, by change 18 + 2 * k ≠ 17 + 2 * k; omega⟩
      ⟨by change 15 + 2 * k ≠ 2; omega, by change 15 + 2 * k ≠ 8; omega,
       by change 15 + 2 * k ≠ 9; omega, by change 15 + 2 * k ≠ 17 + 2 * k; omega⟩
      rfl hCellSlot3 hCellStk0 hCellStk1 hRepr2 hInv2
  refine ⟨s0 + 1 + s1 + 1 + sP, cF, by omega, hpcF, hHdF, hInvF, ?_⟩
  have hCh : BSSSteps M.toReal ∅ (s0 + 1 + s1 + 1) c c2 := by
    have h0s : BSSSteps M.toReal ∅ s0 c
        { c with pc := base + 1355, head := quadCell n k outLen addr 2, regs := rg0 } := by
      simpa using hst0
    have ha : BSSSteps M.toReal ∅ (s0 + 1) c c1 := h0s.trans hstLd0
    have hb : BSSSteps M.toReal ∅ (s0 + 1 + s1) c
        { c with pc := base + 1376, head := quadCell n k outLen addr 3, regs := rg1 } := by
      simpa [c1] using ha.trans hst1
    exact hb.trans hstLd1
  exact hCh.trans hstP

/-- Simulation of `emitOptStoreSlot`. -/
theorem optStoreSlot_sim {M : RationalBSSMachine}
    {base k n outLen idx addr H : ℕ}
    {out : List Bool} {dom : ℕ → Prop} {slots : ℕ → Option ℝ} {stk : List (Option ℝ)}
    (hBlk : CodeBlockAt M (base + 1420) (emitOptStoreSlot base k))
    (hRejectAt : M.toReal.code[base + 167]? = some .reject)
    {c : BSSConfig} (hpc : c.pc = base + 1420) (hHd : c.head ≤ H)
    (hInv : OptInv k n outLen out idx addr dom slots stk c)
    (hCellSlot2 : quadCell n k outLen addr 2 ≤ H)
    (hCellSlot3 : quadCell n k outLen addr 3 ≤ H)
    (hCellStk : ∀ x s, stk = x :: s →
      quadCell n k outLen s.length 0 ≤ H ∧ quadCell n k outLen s.length 1 ≤ H) :
    match stk with
    | [] => ∃ c', c'.halted = some false ∧ BSSSteps M.toReal ∅ 3 c c'
    | x :: s =>
      ∃ (steps : ℕ) (c' : BSSConfig),
        steps ≤ 48 * H + 74 ∧ c'.pc = base + 3 ∧ c'.head ≤ H ∧
        OptInv k n outLen out idx addr (fun a => a = addr ∨ dom a)
          (Function.update slots addr x) s c' ∧
        BSSSteps M.toReal ∅ steps c c' := by
  obtain ⟨hh, hr0, hr1, hrH, hrL, hrOut, hrIdx, hrSp, hrAddr, htpOut, htpStk, htpSl⟩ := hInv
  have hPre := (((((((hBlk.append_left).append_left).append_left).append_left).append_left
    ).append_left).append_left).append_left
  have h0 := hPre.at_offset (j := 0) (by simp); rw [Nat.add_zero] at h0
  have h1 := hPre.at_offset (j := 1) (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_sub,
    BSSInstr.map_branchGe, Nat.add_assoc] at h0 h1
  cases stk with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero] at hrSp
    let r1 := Function.update c.regs simRTmp (-1 : ℝ)
    let cR : BSSConfig := { c with pc := base + 167, regs := r1 }
    refine ⟨{ cR with halted := some false }, rfl, ?_⟩
    have s0 : M.toReal.step ∅ c = { c with pc := base + 1421, regs := r1 } := by
      rw [BSSMachine.step_sub (by exact hh) (by rw [hpc]; exact h0)]; simp [hrSp, hr1, r1]
    have s1 : M.toReal.step ∅ { c with pc := base + 1421, regs := r1 } = cR := by
      rw [BSSMachine.step_branchGe (by exact hh) h1]; simp [r1, cR]
    have s2 : M.toReal.step ∅ cR = { cR with halted := some false } :=
      BSSMachine.step_reject (by exact hh) hRejectAt
    exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))
  | cons x s =>
    obtain ⟨hC0, hC1⟩ := hCellStk x s rfl
    have hge1 : (0 : ℝ) ≤ ((s.length + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    let r1 := Function.update c.regs simRTmp (((s.length + 1 : ℕ) : ℝ) - 1)
    let c2 : BSSConfig := { c with pc := base + 1422, regs := r1 }
    have hstPre : BSSSteps M.toReal ∅ 2 c c2 := by
      have s0 : M.toReal.step ∅ c = { c with pc := base + 1421, regs := r1 } := by
        rw [BSSMachine.step_sub (by exact hh) (by rw [hpc]; exact h0)]; simp [hrSp, hr1, r1]
      have s1 : M.toReal.step ∅ { c with pc := base + 1421, regs := r1 } = c2 := by
        rw [BSSMachine.step_branchGe (by exact hh) h1]; simp [r1, c2]
      exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
    have hSk0 : CodeBlockAt M (base + 1422) (emitSeekQuad (base + 1422) k (bcRSp k) 1 0) := by
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using
        (((((((hBlk.append_left).append_left).append_left).append_left).append_left
          ).append_left).append_left).append_right
    have hLd0 : M.toReal.code[base + 1442]? = some (.load (optRFA k) (base + 1443)) := by
      have := ((((((hBlk.append_left).append_left).append_left).append_left).append_left
        ).append_left).append_right.at_offset (j := 0) (by simp)
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using this
    have hSk1 : CodeBlockAt M (base + 1443) (emitSeekQuad (base + 1443) k (bcRSp k) 1 1) := by
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using
        (((((hBlk.append_left).append_left).append_left).append_left).append_left).append_right
    have hLd1 : M.toReal.code[base + 1463]? = some (.load (bcRA k) (base + 1464)) := by
      have := ((((hBlk.append_left).append_left).append_left).append_left).append_right.at_offset
        (j := 0) (by simp)
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using this
    have hSk2 : CodeBlockAt M (base + 1464) (emitSeekQuad (base + 1464) k (optRAddr k) 0 2) := by
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using
        (((hBlk.append_left).append_left).append_left).append_right
    have hSt0 : M.toReal.code[base + 1484]? = some (.store (optRFA k) (base + 1485)) := by
      have := ((hBlk.append_left).append_left).append_right.at_offset (j := 0) (by simp)
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using this
    have hSk3 : CodeBlockAt M (base + 1485) (emitSeekQuad (base + 1485) k (optRAddr k) 0 3) := by
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using
        (hBlk.append_left).append_right
    have hSt1 : M.toReal.code[base + 1505]? = some (.store (bcRA k) (base + 1506)) := by
      have := hBlk.append_right.at_offset (j := 0) (by simp)
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using this
    have hDec : M.toReal.code[base + 1506]? =
        some (.sub (bcRSp k) (bcRSp k) simROne (base + 3)) := by
      have := hBlk.append_right.at_offset (j := 1) (by simp)
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using this
    let f0 := c.tape (quadCell n k outLen s.length 0)
    let v0 := c.tape (quadCell n k outLen s.length 1)
    have hRepr0 : optRepr x f0 v0 := by
      have h := htpStk s.length (by simp); simpa [f0, v0] using h
    obtain ⟨s0, rg0, hs0, hrH0, hPres0, hst0⟩ :=
      emitSeekQuad_sim hSk0 (by change 12 + 2 * k ≠ 9; omega)
        (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
        (by simp : 1 ≤ (x :: s).length) c2 hh rfl
        (by simp [c2, r1, hr1])
        (by simp [c2, r1, hrH])
        (by simpa [c2, r1, Function.update_of_ne ne_simRLen_simRTmp] using hrL)
        (by simpa [c2, r1, Function.update_of_ne ne_simROutLen_simRTmp] using hrOut)
        (by simp [c2, r1,
          Function.update_of_ne (ne_bcRSp_simRTmp k), hrSp])
        hHd (by simpa using hC0)
    let rg0L := Function.update rg0 (optRFA k) f0
    let c3 : BSSConfig :=
      { c with pc := base + 1443, head := quadCell n k outLen s.length 0, regs := rg0L }
    have hstLd0 : BSSSteps M.toReal ∅ 1
        { c with pc := base + 1442, head := quadCell n k outLen s.length 0, regs := rg0 } c3 :=
      BSSSteps.one_of_step (BSSMachine.step_load (by exact hh) hLd0)
    have hPr0 : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
        r ≠ optRFA k → rg0L r = c.regs r := by
      intro r h1 h2 h3 h4 h5
      dsimp only [rg0L]; rw [Function.update_of_ne h5, hPres0 r h1 h2 h3 h4]
      simp [c2, r1, Function.update_of_ne h3]
    obtain ⟨s1, rg1, hs1, hrH1, hPres1, hst1⟩ :=
      emitSeekQuad_sim hSk1 (by change 12 + 2 * k ≠ 9; omega)
        (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
        (by simp : 1 ≤ (x :: s).length) c3 hh rfl
        ((hPr0 _ (by decide) (by decide) (by decide) (by change 1 ≠ 17 + 2 * k; omega)
          (by change 1 ≠ 18 + 2 * k; omega)).trans hr1)
        (by simp [c3, rg0L, Function.update_of_ne (ne_simRHead_optRFA k), hrH0])
        ((hPr0 _ (by decide) (by decide) (by decide) (by change 3 ≠ 17 + 2 * k; omega)
          (by change 3 ≠ 18 + 2 * k; omega)).trans hrL)
        ((hPr0 _ (by decide) (by decide) (by decide) (by change 5 ≠ 17 + 2 * k; omega)
          (by change 5 ≠ 18 + 2 * k; omega)).trans hrOut)
        ((hPr0 _ (by change 12 + 2 * k ≠ 2; omega) (by change 12 + 2 * k ≠ 8; omega)
          (by change 12 + 2 * k ≠ 9; omega) (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
          (by change 12 + 2 * k ≠ 18 + 2 * k; omega)).trans hrSp)
        hC0 (by simpa using hC1)
    let rg1L := Function.update rg1 (bcRA k) v0
    let c4 : BSSConfig :=
      { c with pc := base + 1464, head := quadCell n k outLen s.length 1, regs := rg1L }
    have hstLd1 : BSSSteps M.toReal ∅ 1
        { c with pc := base + 1463, head := quadCell n k outLen s.length 1, regs := rg1 } c4 :=
      BSSSteps.one_of_step (BSSMachine.step_load (by exact hh) hLd1)
    have hPr1 : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
        r ≠ optRFA k → r ≠ bcRA k → rg1L r = c.regs r := by
      intro r h1 h2 h3 h4 h5 h6
      dsimp only [rg1L]; rw [Function.update_of_ne h6, hPres1 r h1 h2 h3 h4]
      exact hPr0 r h1 h2 h3 h4 h5
    have hfa1 : rg1L (optRFA k) = f0 := by
      dsimp only [rg1L]
      rw [Function.update_of_ne (ne_optRFA_bcRA k),
        hPres1 _ (by change 18 + 2 * k ≠ 2; omega) (by change 18 + 2 * k ≠ 8; omega)
          (by change 18 + 2 * k ≠ 9; omega) (by change 18 + 2 * k ≠ 17 + 2 * k; omega)]
      simp [c3, rg0L]
    obtain ⟨_, hP11, hP1L, hP1O, _, _, hP1A⟩ := optReg6_pres hPr1
    obtain ⟨s2, rg2, hs2, hrH2, hPres2, hst2⟩ :=
      emitSeekQuad_sim hSk2 (by change 20 + 2 * k ≠ 9; omega)
        (by change 20 + 2 * k ≠ 17 + 2 * k; omega) (Nat.zero_le _) c4 hh rfl
        (hP11.trans hr1)
        (by simp [c4, rg1L, Function.update_of_ne (ne_simRHead_bcRA k), hrH1])
        (hP1L.trans hrL) (hP1O.trans hrOut) (hP1A.trans hrAddr)
        hC1 (by simpa using hCellSlot2)
    let tp1 := Function.update c.tape (quadCell n k outLen addr 2) f0
    let c5 : BSSConfig :=
      { c with pc := base + 1485, head := quadCell n k outLen addr 2, regs := rg2, tape := tp1 }
    have hstSt0 : BSSSteps M.toReal ∅ 1
        { c with pc := base + 1484, head := quadCell n k outLen addr 2, regs := rg2 } c5 := by
      have hfa2 : rg2 (optRFA k) = f0 :=
        (hPres2 _ (by change 18 + 2 * k ≠ 2; omega) (by change 18 + 2 * k ≠ 8; omega)
          (by change 18 + 2 * k ≠ 9; omega) (by change 18 + 2 * k ≠ 17 + 2 * k; omega)).trans hfa1
      refine BSSSteps.one_of_step ?_
      rw [BSSMachine.step_store (by exact hh) hSt0]; simp [hfa2, c5, tp1]
    obtain ⟨s3, rg3, hs3, hrH3, hPres3, hst3⟩ :=
      emitSeekQuad_sim hSk3 (by change 20 + 2 * k ≠ 9; omega)
        (by change 20 + 2 * k ≠ 17 + 2 * k; omega) (Nat.zero_le _) c5 hh rfl
        ((hPres2 _ (by decide) (by decide) (by decide)
          (by change 1 ≠ 17 + 2 * k; omega)).trans (hP11.trans hr1))
        (by simpa [c5] using hrH2)
        ((hPres2 _ (by decide) (by decide) (by decide)
          (by change 3 ≠ 17 + 2 * k; omega)).trans (hP1L.trans hrL))
        ((hPres2 _ (by decide) (by decide) (by decide)
          (by change 5 ≠ 17 + 2 * k; omega)).trans (hP1O.trans hrOut))
        ((hPres2 _ (by change 20 + 2 * k ≠ 2; omega) (by change 20 + 2 * k ≠ 8; omega)
          (by change 20 + 2 * k ≠ 9; omega) (by change 20 + 2 * k ≠ 17 + 2 * k; omega)).trans
          (hP1A.trans hrAddr))
        hCellSlot2 (by simpa using hCellSlot3)
    have hPr3 : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
        r ≠ optRFA k → r ≠ bcRA k → rg3 r = c.regs r := by
      intro r h1 h2 h3 h4 h5 h6
      exact (hPres3 r h1 h2 h3 h4).trans ((hPres2 r h1 h2 h3 h4).trans (hPr1 r h1 h2 h3 h4 h5 h6))
    obtain ⟨h30, h31, h3L, h3O, h3I, h3S, h3A⟩ := optReg6_pres hPr3
    let tp2 := Function.update tp1 (quadCell n k outLen addr 3) v0
    let rgF := Function.update rg3 (bcRSp k) (s.length : ℝ)
    let cF : BSSConfig :=
      { c with pc := base + 3, head := quadCell n k outLen addr 3, regs := rgF, tape := tp2 }
    have hstPost : BSSSteps M.toReal ∅ 2
        { c5 with pc := base + 1505, head := quadCell n k outLen addr 3, regs := rg3 } cF := by
      have hva3 : rg3 (bcRA k) = v0 :=
        (hPres3 _ (by change 15 + 2 * k ≠ 2; omega) (by change 15 + 2 * k ≠ 8; omega)
          (by change 15 + 2 * k ≠ 9; omega) (by change 15 + 2 * k ≠ 17 + 2 * k; omega)).trans
          ((hPres2 _ (by change 15 + 2 * k ≠ 2; omega) (by change 15 + 2 * k ≠ 8; omega)
            (by change 15 + 2 * k ≠ 9; omega) (by change 15 + 2 * k ≠ 17 + 2 * k; omega)).trans
            (Function.update_self _ _ _))
      have st0 : M.toReal.step ∅
          { c5 with pc := base + 1505, head := quadCell n k outLen addr 3, regs := rg3 } =
          { c5 with
              pc := base + 1506, head := quadCell n k outLen addr 3,
              regs := rg3, tape := tp2 } := by
        rw [BSSMachine.step_store (by exact hh) hSt1]; simp [c5, hva3, tp2]
      have st1 : M.toReal.step ∅
          { c5 with
              pc := base + 1506, head := quadCell n k outLen addr 3,
              regs := rg3, tape := tp2 } = cF := by
        have hsp3 : rg3 (bcRSp k) = ((s.length + 1 : ℕ) : ℝ) := h3S.trans (by simpa using hrSp)
        rw [BSSMachine.step_sub (by exact hh) hDec]; simp [c5, hsp3, h31.trans hr1, cF, rgF]
      exact BSSSteps.cons_step st0 (BSSSteps.one_of_step st1)
    have htpS : ∀ j (hj : j < s.length),
        optRepr (s[s.length - 1 - j]'(by omega))
          (c.tape (quadCell n k outLen j 0)) (c.tape (quadCell n k outLen j 1)) := by
      intro j hj
      have h := htpStk j (by simp; omega)
      have hidx : (x :: s).length - 1 - j = (s.length - 1 - j) + 1 := by simp; omega
      simpa only [hidx, List.getElem_cons_succ] using h
    have hInvF : OptInv k n outLen out idx addr (fun a => a = addr ∨ dom a)
        (Function.update slots addr x) s cF :=
      optInv_update ⟨hh, hr0, hr1, hrH, hrL, hrOut, hrIdx, hrSp, hrAddr, htpOut, htpStk, htpSl⟩
        ((Function.update_of_ne (ne_simRZero_bcRSp k) _ _).trans h30)
        ((Function.update_of_ne (ne_simROne_bcRSp k) _ _).trans h31)
        ((Function.update_of_ne (ne_simRHead_bcRSp k) _ _).trans (by simpa using hrH3))
        ((Function.update_of_ne (ne_simRLen_bcRSp k) _ _).trans h3L)
        ((Function.update_of_ne (ne_simROutLen_bcRSp k) _ _).trans h3O)
        ((Function.update_of_ne (ne_bcRIdx_bcRSp k) _ _).trans (h3I.trans hrIdx))
        (by simp [rgF])
        ((Function.update_of_ne (ne_optRAddr_bcRSp k) _ _).trans (h3A.trans hrAddr))
        (tpOut_update_quadCell (tpOut_update_quadCell htpOut))
        (tpStk_update_slot (Or.inr rfl) (tpStk_update_slot (Or.inl rfl) htpS))
        (tpSlots_optStore hRepr0 htpSl)
    refine ⟨2 + s0 + 1 + s1 + 1 + s2 + 1 + s3 + 2, cF, by omega, rfl, hCellSlot3, hInvF, ?_⟩
    have hCh1 : BSSSteps M.toReal ∅ (2 + s0 + 1 + s1 + 1) c c4 := by
      have ha : BSSSteps M.toReal ∅ (2 + s0) c
          { c with pc := base + 1442, head := quadCell n k outLen s.length 0, regs := rg0 } := by
        simpa [c2] using hstPre.trans hst0
      have hb : BSSSteps M.toReal ∅ (2 + s0 + 1 + s1) c
          { c with pc := base + 1463, head := quadCell n k outLen s.length 1, regs := rg1 } := by
        simpa [c3] using (ha.trans hstLd0).trans hst1
      exact hb.trans hstLd1
    have hCh2 : BSSSteps M.toReal ∅ (s2 + 1 + s3 + 2) c4 cF := by
      have h2s : BSSSteps M.toReal ∅ s2 c4
          { c with pc := base + 1484, head := quadCell n k outLen addr 2, regs := rg2 } := by
        simpa [c4] using hst2
      have ha : BSSSteps M.toReal ∅ (s2 + 1) c4 c5 := h2s.trans hstSt0
      have hb : BSSSteps M.toReal ∅ (s2 + 1 + s3) c4
          { c5 with pc := base + 1505, head := quadCell n k outLen addr 3, regs := rg3 } := by
        simpa [c5] using ha.trans hst3
      exact hb.trans hstPost
    simpa [Nat.add_assoc] using hCh1.trans hCh2

end Papers.arxiv_2502_00680
