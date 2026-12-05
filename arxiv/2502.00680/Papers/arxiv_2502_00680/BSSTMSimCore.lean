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

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2502_00680.BSS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Simulation of Multi-Tape Turing Machines on Rational BSS Machines

This module constructs an oracle-free, witness-free compiler `compileTMToBSS` that simulates any
deterministic `k`-tape Turing machine `tm : MultiTapeTM k Bool State` (`[Fintype State]`) on a
rational-constant BSS machine (`RationalBSSMachine`) with quadratic step overhead, placing the
TM's output bitstring in a clean strided region `outCell n k 0, outCell n k 1, ...` of the BSS
tape while preserving the input cells `tape 0 .. tape n` and read-only witness tape `wit`.

It also provides the oracle-query continuation `oracleQueryCont`, which feeds the simulated TM's
output bits directly into the BSS oracle query buffer (`queryOracle`). Together, `compileTMToBSS`
and `oracleQueryCont` yield:
* `BSSTMSim.polyTime_oracleQuery_mem_ExistsRWithOracle`: if `f : List Bool → List Bool` is
  polynomial-time computable, then `{w | bitsToReals (f w) ∈ A} ∈ ExistsRWithOracle A` (used for
  `PSPACE ⊆ ∃ℝ^{QBF}` in Theorem 2(a));
* reusable TM-simulation infrastructure for the RPN bytecode evaluator in `BSSBytecode.lean` (used
  for `∃ℝ ⊆ BP(NP_R^0)` in Theorem 1 and `Hilbert10 ∈ ∃ℝ^ℤ` in Theorem 2(b)).

## Main definitions

* `Papers.arxiv_2502_00680.BSSSteps`, `Papers.arxiv_2502_00680.CodeBlockAt`
* `Papers.arxiv_2502_00680.emitSeek`, `Papers.arxiv_2502_00680.emitEqTest`
* `Papers.arxiv_2502_00680.outCell`, `Papers.arxiv_2502_00680.workCell`
* `Papers.arxiv_2502_00680.compileTMToBSS`, `Papers.arxiv_2502_00680.oracleQueryCont`

## Main results

* `Papers.arxiv_2502_00680.compileTMToBSS_sim`
* `Papers.arxiv_2502_00680.polyTime_oracleQuery_mem_ExistsRWithOracle`
-/

public section

namespace Papers.arxiv_2502_00680

open Turing Turing.MultiTapeTM

/-! ### Compositional BSS stepping and code-block infrastructure -/

/-- Exact `t`-step transition relation for a real BSS machine with oracle `A`. -/
@[expose] def BSSSteps (M : RealBSSMachine) (A : Set (List ℝ)) (t : ℕ)
    (c₁ c₂ : BSSConfig) : Prop :=
  (M.step A)^[t] c₁ = c₂

theorem BSSSteps.refl (M : RealBSSMachine) (A : Set (List ℝ)) (c : BSSConfig) :
    BSSSteps M A 0 c c := rfl

theorem BSSSteps.trans {M : RealBSSMachine} {A : Set (List ℝ)} {t₁ t₂ : ℕ}
    {c₁ c₂ c₃ : BSSConfig} (h₁ : BSSSteps M A t₁ c₁ c₂) (h₂ : BSSSteps M A t₂ c₂ c₃) :
    BSSSteps M A (t₁ + t₂) c₁ c₃ := by
  unfold BSSSteps at h₁ h₂ ⊢
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

theorem BSSSteps.step_one {M : RealBSSMachine} {A : Set (List ℝ)} {c : BSSConfig} :
    BSSSteps M A 1 c (M.step A c) := rfl

theorem BSSSteps.zero_iff {M : RealBSSMachine} {A : Set (List ℝ)} {c₁ c₂ : BSSConfig} :
    BSSSteps M A 0 c₁ c₂ ↔ c₁ = c₂ := Iff.rfl

theorem BSSSteps.one_of_step {M : RealBSSMachine} {A : Set (List ℝ)} {c₁ c₂ : BSSConfig}
    (h : M.step A c₁ = c₂) : BSSSteps M A 1 c₁ c₂ := h

theorem BSSSteps.cons_step {M : RealBSSMachine} {A : Set (List ℝ)} {t : ℕ}
    {c₁ c₂ c₃ : BSSConfig} (h₁ : M.step A c₁ = c₂) (h₂ : BSSSteps M A t c₂ c₃) :
    BSSSteps M A (t + 1) c₁ c₃ := by
  unfold BSSSteps at h₂ ⊢
  rw [Function.iterate_succ_apply, h₁, h₂]

theorem BSSSteps.succ_iff {M : RealBSSMachine} {A : Set (List ℝ)} {t : ℕ}
    {c₁ c₃ : BSSConfig} :
    BSSSteps M A (t + 1) c₁ c₃ ↔ BSSSteps M A t (M.step A c₁) c₃ := by
  unfold BSSSteps; rw [Function.iterate_succ_apply]

theorem BSSSteps.eq_run {M : RealBSSMachine} {A : Set (List ℝ)} {y z : List ℝ}
    {t : ℕ} {c : BSSConfig} (h : BSSSteps M A t (BSSConfig.init y z) c) :
    M.run A y z t = c := by
  have hiter : ∀ k, M.run A y z k = (M.step A)^[k] (BSSConfig.init y z) := by
    intro k
    induction k with
    | zero => exact BSSMachine.run_zero M A y z
    | succ k ih => rw [BSSMachine.run_succ, ih, Function.iterate_succ_apply']
  rw [hiter t]; exact h

theorem BSSSteps.toAcceptsIn {M : RealBSSMachine} {A : Set (List ℝ)} {y z : List ℝ}
    {t T : ℕ} {c : BSSConfig} (h : BSSSteps M A t (BSSConfig.init y z) c)
    (hacc : c.halted = some true) (hle : t ≤ T) :
    M.AcceptsIn A y z T := by
  have ht : M.AcceptsIn A y z t := BSSMachine.acceptsIn_iff.mpr (by rw [h.eq_run, hacc])
  exact ht.mono hle

theorem BSSSteps.toDecidesIn {M : RealBSSMachine} {A : Set (List ℝ)} {y : List ℝ}
    {t T : ℕ} {b : Bool} {c : BSSConfig} (h : BSSSteps M A t (BSSConfig.init y []) c)
    (hhalt : c.halted = some b) (hle : t ≤ T) :
    M.DecidesIn A y T b := by
  have ht : M.DecidesIn A y t b := BSSMachine.decidesIn_iff.mpr (by rw [h.eq_run, hhalt])
  exact ht.mono hle

/-- A rational BSS machine `M` contains instruction block `blk` starting at offset `base`. -/
@[expose] def CodeBlockAt (M : RationalBSSMachine) (base : ℕ) (blk : List (BSSInstr ℚ)) : Prop :=
  ∀ j (hj : j < blk.length), M.code[base + j]? = some blk[j]

theorem codeBlockAt_self (code : List (BSSInstr ℚ)) :
    CodeBlockAt ⟨code⟩ 0 code := by
  intro j hj
  simp [List.getElem?_eq_getElem hj]

theorem CodeBlockAt.append_left {M : RationalBSSMachine} {base : ℕ}
    {b₁ b₂ : List (BSSInstr ℚ)} (h : CodeBlockAt M base (b₁ ++ b₂)) :
    CodeBlockAt M base b₁ := by
  intro j hj
  have hlt : j < (b₁ ++ b₂).length := by simp; omega
  have h1 := h j hlt
  rw [List.getElem_append_left hj] at h1
  exact h1

theorem CodeBlockAt.append_right {M : RationalBSSMachine} {base : ℕ}
    {b₁ b₂ : List (BSSInstr ℚ)} (h : CodeBlockAt M base (b₁ ++ b₂)) :
    CodeBlockAt M (base + b₁.length) b₂ := by
  intro j hj
  have hlt : b₁.length + j < (b₁ ++ b₂).length := by simp; omega
  have h1 := h (b₁.length + j) hlt
  rw [← Nat.add_assoc] at h1
  rw [List.getElem_append_right (by omega)] at h1
  simpa [Nat.add_sub_cancel_left] using h1

theorem CodeBlockAt.at_offset {M : RationalBSSMachine} {base : ℕ}
    {blk : List (BSSInstr ℚ)} (h : CodeBlockAt M base blk) {j : ℕ} (hj : j < blk.length) :
    M.toReal.code[base + j]? = some (blk[j].map ((↑) : ℚ → ℝ)) := by
  simp only [BSSMachine.toReal_code_getElem?, h j hj, Option.map_some]

private theorem codeBlockAt_five {M : RationalBSSMachine} {base : ℕ}
    {blk : List (BSSInstr ℚ)} (hBlk : CodeBlockAt M base blk) (hlen : 5 ≤ blk.length) :
    M.toReal.code[base]? = some (blk[0].map ((↑) : ℚ → ℝ)) ∧
    M.toReal.code[base + 1]? = some (blk[1].map ((↑) : ℚ → ℝ)) ∧
    M.toReal.code[base + 2]? = some (blk[2].map ((↑) : ℚ → ℝ)) ∧
    M.toReal.code[base + 3]? = some (blk[3].map ((↑) : ℚ → ℝ)) ∧
    M.toReal.code[base + 4]? = some (blk[4].map ((↑) : ℚ → ℝ)) :=
  ⟨by simpa using hBlk.at_offset (j := 0) (by omega), hBlk.at_offset (by omega),
   hBlk.at_offset (by omega), hBlk.at_offset (by omega), hBlk.at_offset (by omega)⟩

/-- Every instruction in `blk` is oracle-free. -/
@[expose] def BlockOracleFree (blk : List (BSSInstr ℚ)) : Prop :=
  ∀ i ∈ blk, i.IsOracleFree

theorem blockOracleFree_append {b₁ b₂ : List (BSSInstr ℚ)}
    (h₁ : BlockOracleFree b₁) (h₂ : BlockOracleFree b₂) :
    BlockOracleFree (b₁ ++ b₂) := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact h₁ i h
  · exact h₂ i h

theorem blockOracleFree_flatMap {α : Type*} {l : List α} {f : α → List (BSSInstr ℚ)}
    (hf : ∀ a ∈ l, BlockOracleFree (f a)) :
    BlockOracleFree (l.flatMap f) := by
  intro i hi
  obtain ⟨a, ha, hia⟩ := List.mem_flatMap.mp hi
  exact hf a ha i hia

/-! ### Reusable subroutines: `emitSeek` and `emitEqTest` -/

/-- 8-instruction BSS head-seeking loop: moves `head` from its current value (tracked in `rHead`)
to the natural number stored in `rTgt`, using `rOne` (`= 1`) and scratch `rTmp`, then jumps to
`retPC`. -/
@[expose] def emitSeek (base rHead rTgt rOne rTmp retPC : ℕ) : List (BSSInstr ℚ) :=
  [ .sub rTmp rTgt rHead (base + 1),
    .branchGe rTmp (base + 2) (base + 6),
    .sub rTmp rHead rTgt (base + 3),
    .branchGe rTmp retPC (base + 4),
    .moveRight (base + 5),
    .add rHead rHead rOne base,
    .moveLeft (base + 7),
    .sub rHead rHead rOne base ]

@[simp] theorem emitSeek_length (base rHead rTgt rOne rTmp retPC : ℕ) :
    (emitSeek base rHead rTgt rOne rTmp retPC).length = 8 := rfl

theorem emitSeek_oracleFree (base rHead rTgt rOne rTmp retPC : ℕ) :
    BlockOracleFree (emitSeek base rHead rTgt rOne rTmp retPC) := by
  intro i hi
  simp only [emitSeek, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

/-- Exact specification of `emitSeek`: seeks `head` to `tgt` in at most `6 * (c.head + tgt) + 4`
steps while preserving `tape`, `wit`, `qlen`, `qtape`, `halted`, and all registers other than
`rHead` and `rTmp`. -/
theorem emitSeek_spec {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base rHead rTgt rOne rTmp retPC : ℕ}
    (hBlk : CodeBlockAt M base (emitSeek base rHead rTgt rOne rTmp retPC))
    (hHT : rHead ≠ rTgt) (hHO : rHead ≠ rOne) (hHtmp : rHead ≠ rTmp)
    (hTtmp : rTmp ≠ rTgt) (hOtmp : rTmp ≠ rOne)
    (c : BSSConfig) (tgt : ℕ)
    (hhalted : c.halted = none) (hpc : c.pc = base)
    (hrHead : c.regs rHead = (c.head : ℝ))
    (hrTgt : c.regs rTgt = (tgt : ℝ))
    (hrOne : c.regs rOne = 1) :
    ∃ (steps : ℕ) (regs' : ℕ → ℝ),
      steps ≤ 6 * (c.head + tgt) + 4 ∧
      regs' rHead = (tgt : ℝ) ∧
      (∀ r, r ≠ rHead → r ≠ rTmp → regs' r = c.regs r) ∧
      BSSSteps M.toReal A steps c { c with pc := retPC, head := tgt, regs := regs' } := by
  have hAt : ∀ j (hj : j < 8),
      M.toReal.code[base + j]? = some ((emitSeek base rHead rTgt rOne rTmp retPC)[j].map (↑)) :=
    fun j hj => hBlk.at_offset hj
  -- Helper: strong induction on distance `d = |tgt - head|`.
  have hMain : ∀ d (c : BSSConfig),
      Int.natAbs ((tgt : ℤ) - (c.head : ℤ)) = d →
      c.halted = none → c.pc = base →
      c.regs rHead = (c.head : ℝ) → c.regs rTgt = (tgt : ℝ) → c.regs rOne = 1 →
      ∃ (steps : ℕ) (regs' : ℕ → ℝ),
        steps ≤ 6 * d + 4 ∧
        regs' rHead = (tgt : ℝ) ∧
        (∀ r, r ≠ rHead → r ≠ rTmp → regs' r = c.regs r) ∧
        BSSSteps M.toReal A steps c { c with pc := retPC, head := tgt, regs := regs' } := by
    intro d
    induction d with
    | zero =>
      intro c hd hh hp hH hT hO
      have hEq : c.head = tgt := by omega
      have h0 := hAt 0 (by omega); rw [Nat.add_zero] at h0
      have h1 := hAt 1 (by omega)
      have h2 := hAt 2 (by omega)
      have h3 := hAt 3 (by omega)
      simp only [emitSeek, List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_sub,
        BSSInstr.map_branchGe] at h0 h1 h2 h3
      let r1 := Function.update c.regs rTmp ((tgt : ℝ) - (c.head : ℝ))
      let regsF := Function.update r1 rTmp ((c.head : ℝ) - (tgt : ℝ))
      have hs : BSSSteps M.toReal A 4 c { c with pc := retPC, regs := regsF } := by
        have s0 : M.toReal.step A c = { c with pc := base + 1, regs := r1 } := by
          rw [BSSMachine.step_sub (by exact hh) (by rw [hp]; exact h0)]; simp [hT, hH, r1]
        have hge1 : (0 : ℝ) ≤ (tgt : ℝ) - (c.head : ℝ) := by rw [hEq]; linarith
        have s1 : M.toReal.step A { c with pc := base + 1, regs := r1 } =
            { c with pc := base + 2, regs := r1 } := by
          rw [BSSMachine.step_branchGe (by exact hh) (by exact h1)]; simp [r1, hge1]
        have s2 : M.toReal.step A { c with pc := base + 2, regs := r1 } =
            { c with pc := base + 3, regs := regsF } := by
          rw [BSSMachine.step_sub (by exact hh) (by exact h2)]
          simp [r1, regsF, Function.update_of_ne hHtmp, Function.update_of_ne hTtmp.symm, hH, hT]
        have hge2 : (0 : ℝ) ≤ (c.head : ℝ) - (tgt : ℝ) := by rw [hEq]; linarith
        have s3 : M.toReal.step A { c with pc := base + 3, regs := regsF } =
            { c with pc := retPC, regs := regsF } := by
          rw [BSSMachine.step_branchGe (by exact hh) (by exact h3)]; simp [regsF, hge2]
        exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
          (BSSSteps.one_of_step s3)))
      refine ⟨4, regsF, by omega, ?_, ?_, ?_⟩
      · simp [regsF, r1, Function.update_of_ne hHtmp, hH, hEq]
      · intro r hrH hrT
        simp [regsF, r1, Function.update_of_ne hrT]
      · rw [← hEq]; exact hs
    | succ d ih =>
      intro c hd hh hp hH hT hO
      have h0 := hAt 0 (by omega); rw [Nat.add_zero] at h0
      have h1 := hAt 1 (by omega)
      simp only [emitSeek, List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_sub,
        BSSInstr.map_branchGe] at h0 h1
      by_cases hlt : c.head < tgt
      · -- Move right one step (6 BSS steps) and apply IH.
        have h2 := hAt 2 (by omega)
        have h3 := hAt 3 (by omega)
        have h4 := hAt 4 (by omega)
        have h5 := hAt 5 (by omega)
        simp only [emitSeek, List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_sub,
          BSSInstr.map_branchGe, BSSInstr.map_moveRight, BSSInstr.map_add] at h2 h3 h4 h5
        let r1 := Function.update c.regs rTmp ((tgt : ℝ) - (c.head : ℝ))
        let r2 := Function.update r1 rTmp ((c.head : ℝ) - (tgt : ℝ))
        let regs₁ := Function.update r2 rHead ((c.head : ℝ) + 1)
        let c₁ : BSSConfig := { c with pc := base, head := c.head + 1, regs := regs₁ }
        have h6 : BSSSteps M.toReal A 6 c c₁ := by
          have s0 : M.toReal.step A c = { c with pc := base + 1, regs := r1 } := by
            rw [BSSMachine.step_sub (by exact hh) (by rw [hp]; exact h0)]; simp [hT, hH, r1]
          have hge1 : (0 : ℝ) ≤ (tgt : ℝ) - (c.head : ℝ) := by
            have : (c.head : ℝ) < (tgt : ℝ) := Nat.cast_lt.mpr hlt; linarith
          have s1 : M.toReal.step A { c with pc := base + 1, regs := r1 } =
              { c with pc := base + 2, regs := r1 } := by
            rw [BSSMachine.step_branchGe (by exact hh) (by exact h1)]; simp [r1, hge1]
          have s2 : M.toReal.step A { c with pc := base + 2, regs := r1 } =
              { c with pc := base + 3, regs := r2 } := by
            rw [BSSMachine.step_sub (by exact hh) (by exact h2)]
            simp [r1, r2, Function.update_of_ne hHtmp, Function.update_of_ne hTtmp.symm, hH, hT]
          have hnotge : ¬ ((0 : ℝ) ≤ (c.head : ℝ) - (tgt : ℝ)) := by
            have : (c.head : ℝ) < (tgt : ℝ) := Nat.cast_lt.mpr hlt; linarith
          have s3 : M.toReal.step A { c with pc := base + 3, regs := r2 } =
              { c with pc := base + 4, regs := r2 } := by
            rw [BSSMachine.step_branchGe (by exact hh) (by exact h3)]; simp [r2, hnotge]
          have s4 : M.toReal.step A { c with pc := base + 4, regs := r2 } =
              { c with pc := base + 5, head := c.head + 1, regs := r2 } :=
            BSSMachine.step_moveRight (by exact hh) (by exact h4)
          have s5 : M.toReal.step A { c with pc := base + 5, head := c.head + 1, regs := r2 } =
              c₁ := by
            rw [BSSMachine.step_add (by exact hh) (by exact h5)]
            simp [c₁, regs₁, r2, r1, Function.update_of_ne hHtmp,
              Function.update_of_ne hOtmp.symm, hH, hO]
          exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
            (BSSSteps.cons_step s3 (BSSSteps.cons_step s4 (BSSSteps.one_of_step s5)))))
        have hd1 : Int.natAbs ((tgt : ℤ) - ((c₁.head : ℕ) : ℤ)) = d := by
          dsimp only [c₁]; omega
        have hrH1 : c₁.regs rHead = (c₁.head : ℝ) := by
          simp [c₁, regs₁]
        have hrT1 : c₁.regs rTgt = (tgt : ℝ) := by
          simp [c₁, regs₁, r2, r1, Function.update_of_ne hHT.symm, Function.update_of_ne hTtmp.symm,
            hT]
        have hrO1 : c₁.regs rOne = 1 := by
          simp [c₁, regs₁, r2, r1, Function.update_of_ne hHO.symm, Function.update_of_ne hOtmp.symm,
            hO]
        obtain ⟨s', regs', hs', hrH', hpres', hsteps'⟩ := ih c₁ hd1 hh rfl hrH1 hrT1 hrO1
        refine ⟨6 + s', regs', by omega, hrH', ?_, h6.trans hsteps'⟩
        intro r hrH hrT
        rw [hpres' r hrH hrT]
        simp [c₁, regs₁, r2, r1, Function.update_of_ne hrH, Function.update_of_ne hrT]
      · -- `tgt < c.head`: move left one step (4 BSS steps) and apply IH.
        have hgt : tgt < c.head := by omega
        have h6 := hAt 6 (by omega)
        have h7 := hAt 7 (by omega)
        simp only [emitSeek, List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_moveLeft,
          BSSInstr.map_sub] at h6 h7
        let r1 := Function.update c.regs rTmp ((tgt : ℝ) - (c.head : ℝ))
        let regs₁ := Function.update r1 rHead ((c.head : ℝ) - 1)
        let c₁ : BSSConfig := { c with pc := base, head := c.head - 1, regs := regs₁ }
        have h4 : BSSSteps M.toReal A 4 c c₁ := by
          have s0 : M.toReal.step A c = { c with pc := base + 1, regs := r1 } := by
            rw [BSSMachine.step_sub (by exact hh) (by rw [hp]; exact h0)]; simp [hT, hH, r1]
          have hnotge : ¬ ((0 : ℝ) ≤ (tgt : ℝ) - (c.head : ℝ)) := by
            have : (tgt : ℝ) < (c.head : ℝ) := Nat.cast_lt.mpr hgt; linarith
          have s1 : M.toReal.step A { c with pc := base + 1, regs := r1 } =
              { c with pc := base + 6, regs := r1 } := by
            rw [BSSMachine.step_branchGe (by exact hh) (by exact h1)]; simp [r1, hnotge]
          have s6 : M.toReal.step A { c with pc := base + 6, regs := r1 } =
              { c with pc := base + 7, head := c.head - 1, regs := r1 } :=
            BSSMachine.step_moveLeft (by exact hh) (by exact h6)
          have s7 : M.toReal.step A { c with pc := base + 7, head := c.head - 1, regs := r1 } =
              c₁ := by
            rw [BSSMachine.step_sub (by exact hh) (by exact h7)]
            simp [c₁, regs₁, r1, Function.update_of_ne hHtmp,
              Function.update_of_ne hOtmp.symm, hH, hO]
          exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s6
            (BSSSteps.one_of_step s7)))
        have hd1 : Int.natAbs ((tgt : ℤ) - ((c₁.head : ℕ) : ℤ)) = d := by
          dsimp only [c₁]; omega
        have hrH1 : c₁.regs rHead = (c₁.head : ℝ) := by
          simp only [c₁, regs₁, Function.update_self]
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hrT1 : c₁.regs rTgt = (tgt : ℝ) := by
          simp [c₁, regs₁, r1, Function.update_of_ne hHT.symm, Function.update_of_ne hTtmp.symm, hT]
        have hrO1 : c₁.regs rOne = 1 := by
          simp [c₁, regs₁, r1, Function.update_of_ne hHO.symm, Function.update_of_ne hOtmp.symm, hO]
        obtain ⟨s', regs', hs', hrH', hpres', hsteps'⟩ := ih c₁ hd1 hh rfl hrH1 hrT1 hrO1
        refine ⟨4 + s', regs', by omega, hrH', ?_, h4.trans hsteps'⟩
        intro r hrH hrT
        rw [hpres' r hrH hrT]
        simp [c₁, regs₁, r1, Function.update_of_ne hrH, Function.update_of_ne hrT]
  obtain ⟨steps, regs', hs, hrH', hpres, hsteps⟩ :=
    hMain (Int.natAbs ((tgt : ℤ) - (c.head : ℤ))) c rfl hhalted hpc hrHead hrTgt hrOne
  have hle : Int.natAbs ((tgt : ℤ) - (c.head : ℤ)) ≤ c.head + tgt := by omega
  exact ⟨steps, regs', by omega, hrH', hpres, hsteps⟩

/-- 5-instruction equality test: jumps to `eqPC` iff `regs rVal = (cVal : ℝ)`, else `nePC`.
Modifies only `pc` and scratch register `rTmp` (assuming `regs rZero = 0`). -/
@[expose] def emitEqTest (base rVal rZero rTmp : ℕ) (cVal : ℚ) (eqPC nePC : ℕ) :
    List (BSSInstr ℚ) :=
  [ .const rTmp cVal (base + 1),
    .sub rTmp rVal rTmp (base + 2),
    .branchGe rTmp (base + 3) nePC,
    .sub rTmp rZero rTmp (base + 4),
    .branchGe rTmp eqPC nePC ]

@[simp] theorem emitEqTest_length (base rVal rZero rTmp : ℕ) (cVal : ℚ) (eqPC nePC : ℕ) :
    (emitEqTest base rVal rZero rTmp cVal eqPC nePC).length = 5 := rfl

theorem emitEqTest_oracleFree (base rVal rZero rTmp : ℕ) (cVal : ℚ) (eqPC nePC : ℕ) :
    BlockOracleFree (emitEqTest base rVal rZero rTmp cVal eqPC nePC) := by
  intro i hi
  simp only [emitEqTest, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> trivial

theorem emitEqTest_spec {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base rVal rZero rTmp : ℕ} {cVal : ℚ} {eqPC nePC : ℕ}
    (hBlk : CodeBlockAt M base (emitEqTest base rVal rZero rTmp cVal eqPC nePC))
    (hVT : rVal ≠ rTmp) (hZT : rZero ≠ rTmp)
    (c : BSSConfig) (hhalted : c.halted = none) (hpc : c.pc = base)
    (hrZero : c.regs rZero = 0) :
    ∃ (steps : ℕ) (regs' : ℕ → ℝ),
      steps ≤ 5 ∧
      (∀ r, r ≠ rTmp → regs' r = c.regs r) ∧
      BSSSteps M.toReal A steps c
        { c with pc := if c.regs rVal = (cVal : ℝ) then eqPC else nePC, regs := regs' } := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := codeBlockAt_five hBlk (by simp)
  simp only [emitEqTest, List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const,
    BSSInstr.map_sub, BSSInstr.map_branchGe] at h0 h1 h2 h3 h4
  let r0 := Function.update c.regs rTmp (cVal : ℝ)
  let r1 := Function.update r0 rTmp (c.regs rVal - (cVal : ℝ))
  let regsF := Function.update r1 rTmp (0 - (c.regs rVal - (cVal : ℝ)))
  have hstep0 : M.toReal.step A c = { c with pc := base + 1, regs := r0 } :=
    BSSMachine.step_const (by exact hhalted) (by rw [hpc]; exact h0)
  have hstep1 : M.toReal.step A { c with pc := base + 1, regs := r0 } =
      { c with pc := base + 2, regs := r1 } := by
    rw [BSSMachine.step_sub (by exact hhalted) (by exact h1)]
    simp [r0, r1, Function.update_of_ne hVT]
  by_cases hge : 0 ≤ c.regs rVal - (cVal : ℝ)
  · have hstep2 : M.toReal.step A { c with pc := base + 2, regs := r1 } =
        { c with pc := base + 3, regs := r1 } := by
      rw [BSSMachine.step_branchGe (by exact hhalted) (by exact h2)]
      simp only [r1, Function.update_self, hge, ↓reduceIte]
    have hstep3 : M.toReal.step A { c with pc := base + 3, regs := r1 } =
        { c with pc := base + 4, regs := regsF } := by
      rw [BSSMachine.step_sub (by exact hhalted) (by exact h3)]
      simp [r1, r0, regsF, Function.update_of_ne hZT, hrZero]
    by_cases hle : 0 ≤ 0 - (c.regs rVal - (cVal : ℝ))
    · have heq : c.regs rVal = (cVal : ℝ) := by linarith
      refine ⟨5, regsF, le_rfl, fun r hr => by simp [regsF, r1, r0, Function.update_of_ne hr], ?_⟩
      simp only [heq, ↓reduceIte]
      have hstep4 : M.toReal.step A { c with pc := base + 4, regs := regsF } =
          { c with pc := eqPC, regs := regsF } := by
        rw [BSSMachine.step_branchGe (by exact hhalted) (by exact h4)]
        simp only [regsF, Function.update_self, hle, ↓reduceIte]
      exact BSSSteps.cons_step hstep0 (BSSSteps.cons_step hstep1 (BSSSteps.cons_step hstep2
        (BSSSteps.cons_step hstep3 (BSSSteps.one_of_step hstep4))))
    · have hne : c.regs rVal ≠ (cVal : ℝ) := by intro h; rw [h] at hle; linarith
      refine ⟨5, regsF, le_rfl, fun r hr => by simp [regsF, r1, r0, Function.update_of_ne hr], ?_⟩
      simp only [hne, ↓reduceIte]
      have hstep4 : M.toReal.step A { c with pc := base + 4, regs := regsF } =
          { c with pc := nePC, regs := regsF } := by
        rw [BSSMachine.step_branchGe (by exact hhalted) (by exact h4)]
        simp only [regsF, Function.update_self, hle, ↓reduceIte]
      exact BSSSteps.cons_step hstep0 (BSSSteps.cons_step hstep1 (BSSSteps.cons_step hstep2
        (BSSSteps.cons_step hstep3 (BSSSteps.one_of_step hstep4))))
  · have hne : c.regs rVal ≠ (cVal : ℝ) := by intro h; rw [h] at hge; linarith
    refine ⟨3, r1, by omega, fun r hr => by simp [r1, r0, Function.update_of_ne hr], ?_⟩
    simp only [hne, ↓reduceIte]
    have hstep2 : M.toReal.step A { c with pc := base + 2, regs := r1 } =
        { c with pc := nePC, regs := r1 } := by
      rw [BSSMachine.step_branchGe (by exact hhalted) (by exact h2)]
      simp only [r1, Function.update_self, hge, ↓reduceIte]
    exact BSSSteps.cons_step hstep0 (BSSSteps.cons_step hstep1 (BSSSteps.one_of_step hstep2))

/-! ### Tape layout and register map for multi-tape TM simulation -/

/-- Multi-tape TM simulator register holding the constant `0`. -/
abbrev simRZero : ℕ := 0
/-- Multi-tape TM simulator register holding the constant `1`. -/
abbrev simROne : ℕ := 1
/-- Multi-tape TM simulator register tracking the BSS head position. -/
abbrev simRHead : ℕ := 2
/-- Multi-tape TM simulator register storing the input bitstring length `n`. -/
abbrev simRLen : ℕ := 3
/-- Multi-tape TM simulator register storing the simulated input-tape head position. -/
abbrev simRInPos : ℕ := 4
/-- Multi-tape TM simulator register storing the simulated output-tape length. -/
abbrev simROutLen : ℕ := 5
/-- Multi-tape TM simulator register storing the encoded TM control state. -/
abbrev simRState : ℕ := 6
/-- Multi-tape TM simulator register storing the current input-tape symbol. -/
abbrev simRInSym : ℕ := 7
/-- Multi-tape TM simulator register storing the target BSS tape cell index. -/
abbrev simRTgt : ℕ := 8
/-- Multi-tape TM simulator primary scratch register. -/
abbrev simRTmp : ℕ := 9
/-- Multi-tape TM simulator secondary scratch register. -/
abbrev simRTmp2 : ℕ := 10
/-- Multi-tape TM simulator register storing the head position of work tape `r`. -/
@[expose] def simRWPos (r : ℕ) : ℕ := 11 + r
/-- Multi-tape TM simulator register storing the scanned symbol of work tape `r`. -/
@[expose] def simRWSym (k r : ℕ) : ℕ := 11 + k + r

theorem simRWPos_ge (r : ℕ) : 11 ≤ simRWPos r := Nat.le_add_right 11 r
theorem simRWPos_ne_of_lt {r a : ℕ} (ha : a < 11) : simRWPos r ≠ a := by
  have := simRWPos_ge r; omega
theorem simRWPos_lt {r k : ℕ} (h : r < k) : simRWPos r < 11 + k := by unfold simRWPos; omega
theorem simRWPos_injective : Function.Injective simRWPos := fun _ _ h => by
  unfold simRWPos at h; omega
theorem simRWSym_ge (k r : ℕ) : 11 + k ≤ simRWSym k r := Nat.le_add_right (11 + k) r
theorem simRWSym_ne_of_lt {k r a : ℕ} (ha : a < 11 + k) : simRWSym k r ≠ a := by
  have := simRWSym_ge k r; omega
theorem simRWSym_lt {k r : ℕ} (h : r < k) : simRWSym k r < 11 + 2 * k := by unfold simRWSym; omega
theorem simRWSym_injective (k : ℕ) : Function.Injective (simRWSym k) := fun _ _ h => by
  unfold simRWSym at h; omega
theorem simRWPos_lt_simRWSym {k r₁ r₂ : ℕ} (h : r₁ < k) : simRWPos r₁ < simRWSym k r₂ := by
  unfold simRWPos simRWSym; omega

/-- BSS tape cell storing the `j`-th output bit of a `k`-tape TM on input length `n`. -/
@[expose] def outCell (n k j : ℕ) : ℕ :=
  (n + 2) + (2 * k + 1) * j

theorem outCell_mono {n k j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : outCell n k j₁ ≤ outCell n k j₂ := by
  unfold outCell; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem outCell_le_bound (n k j : ℕ) : outCell n k j ≤ (n + 2) + (2 * k + 1) * j := le_rfl

theorem le_outCell (n k j : ℕ) : j ≤ outCell n k j := by
  unfold outCell
  have := Nat.le_mul_of_pos_left j (show 0 < 2 * k + 1 by omega)
  omega

/-- BSS tape cell storing cell `z : ℤ` of work tape `r : Fin k` on input length `n`. -/
@[expose] def workCell (n k : ℕ) (r : Fin k) (z : ℤ) : ℕ :=
  if 0 ≤ z then (n + 2) + (2 * k + 1) * z.natAbs + 1 + 2 * r.val
  else (n + 2) + (2 * k + 1) * z.natAbs + 2 + 2 * r.val

theorem workCell_le_bound (n k : ℕ) (r : Fin k) (z : ℤ) :
    workCell n k r z ≤ (n + 2) + (2 * k + 1) * z.natAbs + 2 * k := by
  unfold workCell; split_ifs <;> omega

/-- Numeric encoding of `Option Bool` symbols: `none ↦ 0`, `some false ↦ 1`, `some true ↦ 2`. -/
@[expose] def symCode : Option Bool → ℚ
  | none => 0
  | some false => 1
  | some true => 2

@[simp] theorem symCode_none : symCode none = 0 := rfl
@[simp] theorem symCode_some_false : symCode (some false) = 1 := rfl
@[simp] theorem symCode_some_true : symCode (some true) = 2 := rfl

theorem symCode_injective : Function.Injective symCode := by
  intro a b h
  cases a with
  | none => cases b with | none => rfl | some x => cases x <;> norm_num [symCode] at h
  | some x => cases x <;> cases b with
    | none => norm_num [symCode] at h
    | some y => cases y <;> first | rfl | (norm_num [symCode] at h)

theorem symCode_cast_eq_iff {a b : Option Bool} :
    ((symCode a : ℚ) : ℝ) = ((symCode b : ℚ) : ℝ) ↔ a = b := by
  constructor
  · intro h; exact symCode_injective (Rat.cast_injective h)
  · rintro rfl; rfl

theorem outCell_gt_n (n k j : ℕ) : n < outCell n k j := by
  unfold outCell; omega

theorem workCell_gt_n (n k : ℕ) (r : Fin k) (z : ℤ) : n < workCell n k r z := by
  unfold workCell; split_ifs <;> omega

theorem outCell_ne_workCell (n k j : ℕ) (r : Fin k) (z : ℤ) :
    outCell n k j ≠ workCell n k r z := by
  intro h
  have hm := congrArg (fun x => (x - (n + 2)) % (2 * k + 1)) h
  unfold outCell workCell at hm
  split_ifs at hm
  · rw [Nat.add_sub_cancel_left, Nat.mul_mod_right] at hm
    have h1 : ((n + 2) + (2 * k + 1) * z.natAbs + 1 + 2 * r.val) - (n + 2) =
        (2 * k + 1) * z.natAbs + (1 + 2 * r.val) := by omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hm
    omega
  · rw [Nat.add_sub_cancel_left, Nat.mul_mod_right] at hm
    have h1 : ((n + 2) + (2 * k + 1) * z.natAbs + 2 + 2 * r.val) - (n + 2) =
        (2 * k + 1) * z.natAbs + (2 + 2 * r.val) := by omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hm
    omega

theorem outCell_injective (n k : ℕ) : Function.Injective (outCell n k) := by
  intro j₁ j₂ h
  unfold outCell at h
  have h1 : (2 * k + 1) * j₁ = (2 * k + 1) * j₂ := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) h1

theorem workCell_injective (n k : ℕ) {r₁ r₂ : Fin k} {z₁ z₂ : ℤ}
    (h : workCell n k r₁ z₁ = workCell n k r₂ z₂) : r₁ = r₂ ∧ z₁ = z₂ := by
  have hm := congrArg (fun x => (x - (n + 2)) % (2 * k + 1)) h
  have hd := congrArg (fun x => (x - (n + 2)) / (2 * k + 1)) h
  have hk : 0 < 2 * k + 1 := by omega
  unfold workCell at h hm hd
  split_ifs at h hm hd with h1 h2 h2
  · have ha : ((n + 2) + (2 * k + 1) * z₁.natAbs + 1 + 2 * r₁.val) - (n + 2) =
        (2 * k + 1) * z₁.natAbs + (1 + 2 * r₁.val) := by omega
    have hb : ((n + 2) + (2 * k + 1) * z₂.natAbs + 1 + 2 * r₂.val) - (n + 2) =
        (2 * k + 1) * z₂.natAbs + (1 + 2 * r₂.val) := by omega
    rw [ha, hb, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
    rw [ha, hb, Nat.mul_add_div hk, Nat.mul_add_div hk,
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at hd
    exact ⟨Fin.ext (by omega), by omega⟩
  · have ha : ((n + 2) + (2 * k + 1) * z₁.natAbs + 1 + 2 * r₁.val) - (n + 2) =
        (2 * k + 1) * z₁.natAbs + (1 + 2 * r₁.val) := by omega
    have hb : ((n + 2) + (2 * k + 1) * z₂.natAbs + 2 + 2 * r₂.val) - (n + 2) =
        (2 * k + 1) * z₂.natAbs + (2 + 2 * r₂.val) := by omega
    rw [ha, hb, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
    omega
  · have ha : ((n + 2) + (2 * k + 1) * z₁.natAbs + 2 + 2 * r₁.val) - (n + 2) =
        (2 * k + 1) * z₁.natAbs + (2 + 2 * r₁.val) := by omega
    have hb : ((n + 2) + (2 * k + 1) * z₂.natAbs + 1 + 2 * r₂.val) - (n + 2) =
        (2 * k + 1) * z₂.natAbs + (1 + 2 * r₂.val) := by omega
    rw [ha, hb, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
    omega
  · have ha : ((n + 2) + (2 * k + 1) * z₁.natAbs + 2 + 2 * r₁.val) - (n + 2) =
        (2 * k + 1) * z₁.natAbs + (2 + 2 * r₁.val) := by omega
    have hb : ((n + 2) + (2 * k + 1) * z₂.natAbs + 2 + 2 * r₂.val) - (n + 2) =
        (2 * k + 1) * z₂.natAbs + (2 + 2 * r₂.val) := by omega
    rw [ha, hb, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
    rw [ha, hb, Nat.mul_add_div hk, Nat.mul_add_div hk,
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at hd
    exact ⟨Fin.ext (by omega), by omega⟩

/-! ### Address calculation helpers (`emitOutAddr`, `emitWorkAddr`) -/

/-- 5-instruction block computing `simRTgt := outCell n k idx` from `simRLen` and `rIdx`. -/
@[expose] def emitOutAddr (base k rIdx retPC : ℕ) : List (BSSInstr ℚ) :=
  [ .const simRTmp ((2 * k + 1 : ℕ) : ℚ) (base + 1),
    .mul simRTmp simRTmp rIdx (base + 2),
    .add simRTgt simRLen simRTmp (base + 3),
    .const simRTmp 2 (base + 4),
    .add simRTgt simRTgt simRTmp retPC ]

@[simp] theorem emitOutAddr_length (base k rIdx retPC : ℕ) :
    (emitOutAddr base k rIdx retPC).length = 5 := rfl

theorem emitOutAddr_oracleFree (base k rIdx retPC : ℕ) :
    BlockOracleFree (emitOutAddr base k rIdx retPC) := by
  intro i hi
  simp only [emitOutAddr, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> trivial

theorem emitOutAddr_spec {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base k rIdx retPC : ℕ}
    (hBlk : CodeBlockAt M base (emitOutAddr base k rIdx retPC))
    (hIdxTmp : rIdx ≠ simRTmp)
    (c : BSSConfig) (n j : ℕ)
    (hhalted : c.halted = none) (hpc : c.pc = base)
    (hrLen : c.regs simRLen = (n : ℝ)) (hrIdx : c.regs rIdx = (j : ℝ)) :
    ∃ regs' : ℕ → ℝ,
      regs' simRTgt = (outCell n k j : ℝ) ∧
      (∀ r, r ≠ simRTgt → r ≠ simRTmp → regs' r = c.regs r) ∧
      BSSSteps M.toReal A 5 c { c with pc := retPC, regs := regs' } := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := codeBlockAt_five hBlk (by simp)
  simp only [emitOutAddr, List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const,
    BSSInstr.map_mul, BSSInstr.map_add] at h0 h1 h2 h3 h4
  let r0 := Function.update c.regs simRTmp (((2 * k + 1 : ℕ) : ℚ) : ℝ)
  let r1 := Function.update r0 simRTmp ((((2 * k + 1 : ℕ) : ℚ) : ℝ) * (j : ℝ))
  let r2 := Function.update r1 simRTgt ((n : ℝ) + (((2 * k + 1 : ℕ) : ℚ) : ℝ) * (j : ℝ))
  let r3 := Function.update r2 simRTmp (2 : ℝ)
  let r4 := Function.update r3 simRTgt (((n : ℝ) + (((2 * k + 1 : ℕ) : ℚ) : ℝ) * (j : ℝ)) + 2)
  refine ⟨r4, ?_, ?_, ?_⟩
  · simp only [r4, Function.update_self, outCell]
    push_cast; ring
  · intro r hrTgt hrTmp
    simp [r4, r3, r2, r1, r0, Function.update_of_ne hrTgt, Function.update_of_ne hrTmp]
  · have s0 : M.toReal.step A c = { c with pc := base + 1, regs := r0 } :=
      BSSMachine.step_const (by exact hhalted) (by rw [hpc]; exact h0)
    have s1 : M.toReal.step A { c with pc := base + 1, regs := r0 } =
        { c with pc := base + 2, regs := r1 } := by
      rw [BSSMachine.step_mul (by exact hhalted) (by exact h1)]
      simp [r0, r1, Function.update_of_ne hIdxTmp, hrIdx]
    have s2 : M.toReal.step A { c with pc := base + 2, regs := r1 } =
        { c with pc := base + 3, regs := r2 } := by
      rw [BSSMachine.step_add (by exact hhalted) (by exact h2)]; simp [r1, r0, r2, hrLen]
    have s3 : M.toReal.step A { c with pc := base + 3, regs := r2 } =
        { c with pc := base + 4, regs := r3 } := by
      rw [BSSMachine.step_const (by exact hhalted) (by exact h3)]; simp [r3]
    have s4 : M.toReal.step A { c with pc := base + 4, regs := r3 } =
        { c with pc := retPC, regs := r4 } := by
      rw [BSSMachine.step_add (by exact hhalted) (by exact h4)]; simp [r3, r2, r4]
    exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
      (BSSSteps.cons_step s3 (BSSSteps.one_of_step s4))))

/-- 9-instruction block computing `simRTgt := workCell n k r z` from `simRLen = n` and
`simRWPos r.val = z`. -/
@[expose] def emitWorkAddr (base k : ℕ) (r : Fin k) (retPC : ℕ) : List (BSSInstr ℚ) :=
  [ .const simRTmp ((2 * k + 1 : ℕ) : ℚ) (base + 1),
    .mul simRTmp simRTmp (simRWPos r.val) (base + 2),
    .branchGe (simRWPos r.val) (base + 3) (base + 6),
    .add simRTgt simRLen simRTmp (base + 4),
    .const simRTmp2 ((3 + 2 * r.val : ℕ) : ℚ) (base + 5),
    .add simRTgt simRTgt simRTmp2 retPC,
    .sub simRTgt simRLen simRTmp (base + 7),
    .const simRTmp2 ((4 + 2 * r.val : ℕ) : ℚ) (base + 8),
    .add simRTgt simRTgt simRTmp2 retPC ]

@[simp] theorem emitWorkAddr_length (base k : ℕ) (r : Fin k) (retPC : ℕ) :
    (emitWorkAddr base k r retPC).length = 9 := rfl

theorem emitWorkAddr_oracleFree (base k : ℕ) (r : Fin k) (retPC : ℕ) :
    BlockOracleFree (emitWorkAddr base k r retPC) := by
  intro i hi
  simp only [emitWorkAddr, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem emitWorkAddr_spec {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base k : ℕ} {r : Fin k} {retPC : ℕ}
    (hBlk : CodeBlockAt M base (emitWorkAddr base k r retPC))
    (c : BSSConfig) (n : ℕ) (z : ℤ)
    (hhalted : c.halted = none) (hpc : c.pc = base)
    (hrLen : c.regs simRLen = (n : ℝ)) (hrPos : c.regs (simRWPos r.val) = (z : ℝ)) :
    ∃ regs' : ℕ → ℝ,
      regs' simRTgt = (workCell n k r z : ℝ) ∧
      (∀ reg, reg ≠ simRTgt → reg ≠ simRTmp → reg ≠ simRTmp2 → regs' reg = c.regs reg) ∧
      BSSSteps M.toReal A 6 c { c with pc := retPC, regs := regs' } := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := codeBlockAt_five hBlk (by simp)
  have h5 := hBlk.at_offset (j := 5) (by simp)
  have h6 := hBlk.at_offset (j := 6) (by simp)
  have h7 := hBlk.at_offset (j := 7) (by simp)
  have h8 := hBlk.at_offset (j := 8) (by simp)
  simp only [emitWorkAddr, List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const,
    BSSInstr.map_mul, BSSInstr.map_branchGe, BSSInstr.map_add, BSSInstr.map_sub]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hPosTmp : simRWPos r.val ≠ simRTmp := simRWPos_ne_of_lt (by decide)
  let r0 := Function.update c.regs simRTmp (((2 * k + 1 : ℕ) : ℚ) : ℝ)
  let r1 := Function.update r0 simRTmp ((((2 * k + 1 : ℕ) : ℚ) : ℝ) * (z : ℝ))
  have s0 : M.toReal.step A c = { c with pc := base + 1, regs := r0 } :=
    BSSMachine.step_const (by exact hhalted) (by rw [hpc]; exact h0)
  have s1 : M.toReal.step A { c with pc := base + 1, regs := r0 } =
      { c with pc := base + 2, regs := r1 } := by
    rw [BSSMachine.step_mul (by exact hhalted) (by exact h1)]
    simp [r0, r1, Function.update_of_ne hPosTmp, hrPos]
  by_cases hz : 0 ≤ z
  · have hzR : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hnat : (z.natAbs : ℝ) = (z : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hz]
    let r3 := Function.update r1 simRTgt ((n : ℝ) + (((2 * k + 1 : ℕ) : ℚ) : ℝ) * (z : ℝ))
    let r4 := Function.update r3 simRTmp2 (((3 + 2 * r.val : ℕ) : ℚ) : ℝ)
    let r5 := Function.update r4 simRTgt
      (((n : ℝ) + (((2 * k + 1 : ℕ) : ℚ) : ℝ) * (z : ℝ)) + (((3 + 2 * r.val : ℕ) : ℚ) : ℝ))
    refine ⟨r5, ?_, ?_, ?_⟩
    · simp only [r5, Function.update_self, workCell, hz, ↓reduceIte]
      push_cast; rw [hnat]; ring
    · intro reg h1' h2' h3'
      simp [r5, r4, r3, r1, r0, Function.update_of_ne h1', Function.update_of_ne h2',
        Function.update_of_ne h3']
    · have s2 : M.toReal.step A { c with pc := base + 2, regs := r1 } =
          { c with pc := base + 3, regs := r1 } := by
        rw [BSSMachine.step_branchGe (by exact hhalted) (by exact h2)]
        simp [r1, r0, Function.update_of_ne hPosTmp, hrPos, hzR]
      have s3 : M.toReal.step A { c with pc := base + 3, regs := r1 } =
          { c with pc := base + 4, regs := r3 } := by
        rw [BSSMachine.step_add (by exact hhalted) (by exact h3)]; simp [r1, r0, r3, hrLen]
      have s4 : M.toReal.step A { c with pc := base + 4, regs := r3 } =
          { c with pc := base + 5, regs := r4 } :=
        BSSMachine.step_const (by exact hhalted) (by exact h4)
      have s5 : M.toReal.step A { c with pc := base + 5, regs := r4 } =
          { c with pc := retPC, regs := r5 } := by
        rw [BSSMachine.step_add (by exact hhalted) (by exact h5)]; simp [r4, r3, r5]
      exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
        (BSSSteps.cons_step s3 (BSSSteps.cons_step s4 (BSSSteps.one_of_step s5)))))
  · have hzR : ¬ ((0 : ℝ) ≤ (z : ℝ)) := by
      have : z < 0 := Int.lt_of_not_ge hz
      have : (z : ℝ) < 0 := Int.cast_lt_zero.mpr this
      linarith
    have hnat : (z.natAbs : ℝ) = -(z : ℝ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (by omega), Int.cast_neg]
    let r6 := Function.update r1 simRTgt ((n : ℝ) - (((2 * k + 1 : ℕ) : ℚ) : ℝ) * (z : ℝ))
    let r7 := Function.update r6 simRTmp2 (((4 + 2 * r.val : ℕ) : ℚ) : ℝ)
    let r8 := Function.update r7 simRTgt
      (((n : ℝ) - (((2 * k + 1 : ℕ) : ℚ) : ℝ) * (z : ℝ)) + (((4 + 2 * r.val : ℕ) : ℚ) : ℝ))
    refine ⟨r8, ?_, ?_, ?_⟩
    · simp only [r8, Function.update_self, workCell, hz, ↓reduceIte]
      push_cast; rw [hnat]; ring
    · intro reg h1' h2' h3'
      simp [r8, r7, r6, r1, r0, Function.update_of_ne h1', Function.update_of_ne h2',
        Function.update_of_ne h3']
    · have s2 : M.toReal.step A { c with pc := base + 2, regs := r1 } =
          { c with pc := base + 6, regs := r1 } := by
        rw [BSSMachine.step_branchGe (by exact hhalted) (by exact h2)]
        simp [r1, r0, Function.update_of_ne hPosTmp, hrPos, hzR]
      have s6 : M.toReal.step A { c with pc := base + 6, regs := r1 } =
          { c with pc := base + 7, regs := r6 } := by
        rw [BSSMachine.step_sub (by exact hhalted) (by exact h6)]; simp [r1, r0, r6, hrLen]
      have s7 : M.toReal.step A { c with pc := base + 7, regs := r6 } =
          { c with pc := base + 8, regs := r7 } :=
        BSSMachine.step_const (by exact hhalted) (by exact h7)
      have s8 : M.toReal.step A { c with pc := base + 8, regs := r7 } =
          { c with pc := retPC, regs := r8 } := by
        rw [BSSMachine.step_add (by exact hhalted) (by exact h8)]; simp [r7, r6, r8]
      exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
        (BSSSteps.cons_step s6 (BSSSteps.cons_step s7 (BSSSteps.one_of_step s8)))))

/-! ### Complete Multi-Tape TM Compiler (`compileTMToBSS`) -/

/-- Simulation invariant relating a BSS configuration `c` to a running multi-tape TM configuration
`tmCfg` on input word `w`. -/
@[expose] def TMSimInv {k N : ℕ} {State : Type} (e : State ≃ Fin N)
    (w : List Bool) (tmCfg : Cfg k Bool State w) (c : BSSConfig) : Prop :=
  c.halted = none ∧
  c.regs simRZero = 0 ∧
  c.regs simROne = 1 ∧
  c.regs simRHead = (c.head : ℝ) ∧
  c.regs simRLen = (w.length : ℝ) ∧
  c.regs simRInPos = (tmCfg.inputPos.val : ℝ) ∧
  c.regs simROutLen = (tmCfg.output.length : ℝ) ∧
  (∀ q, tmCfg.state = some q → c.regs simRState = ((e q).val : ℝ)) ∧
  (∀ r : Fin k, c.regs (simRWPos r.val) = (tmCfg.workTapePos r : ℝ)) ∧
  c.tape 0 = (w.length : ℝ) ∧
  (∀ i (hi : i < w.length), c.tape (i + 1) = if w[i] then 1 else 0) ∧
  (∀ j (hj : j < tmCfg.output.length), c.tape (outCell w.length k j) =
    if tmCfg.output[j] then 1 else 0) ∧
  (∀ r : Fin k, ∀ z : ℤ, c.tape (workCell w.length k r z) = (symCode (tmCfg.workTapes r z) : ℝ))

/-- Emit the initialization block (starting at PC `0`, ending at `loopPC = 7 + k`): loads `simRLen`
from `tape 0`, sets `simRZero = 0`, `simROne = 1`, `simRHead = 0`, `simRInPos = 1`,
`simROutLen = 0`, `simRState = (e tm.q₀).val`, and `simRWPos r = 0` for `r < k`. -/
@[expose] def emitTMInit {k N : ℕ} {State : Type} (e : State ≃ Fin N) (q₀ : State) :
    List (BSSInstr ℚ) :=
  [ .const simRZero 0 1,
    .const simROne 1 2,
    .const simRHead 0 3,
    .load simRLen 4,
    .const simRInPos 1 5,
    .const simROutLen 0 6,
    .const simRState ((e q₀).val : ℚ) 7 ] ++
  (List.finRange k).map fun r => .const (simRWPos r.val) 0 (8 + r.val)

@[simp] theorem emitTMInit_length {k N : ℕ} {State : Type} (e : State ≃ Fin N) (q₀ : State) :
    (emitTMInit (k := k) e q₀).length = 7 + k := by
  simp [emitTMInit]; omega

theorem emitTMInit_oracleFree {k N : ℕ} {State : Type} (e : State ≃ Fin N) (q₀ : State) :
    BlockOracleFree (emitTMInit (k := k) e q₀) := by
  refine blockOracleFree_append ?_ ?_
  · intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · intro i hi
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
    trivial

/-- Emit the 17-instruction block reading `tmCfg.inputSymbol` into `simRInSym` and jumping to
`base + 17`. -/
@[expose] def emitReadInput (base : ℕ) : List (BSSInstr ℚ) :=
  [ .sub simRTmp simRInPos simROne (base + 1),
    .branchGe simRTmp (base + 2) (base + 4),
    .sub simRTmp simRLen simRInPos (base + 3),
    .branchGe simRTmp (base + 5) (base + 4),
    .const simRInSym 0 (base + 17),
    .copy simRTgt simRInPos (base + 6) ] ++
  emitSeek (base + 6) simRHead simRTgt simROne simRTmp (base + 14) ++
  [ .load simRInSym (base + 15),
    .add simRInSym simRInSym simROne (base + 16),
    .copy simRTmp simRZero (base + 17) ]

@[simp] theorem emitReadInput_length (base : ℕ) : (emitReadInput base).length = 17 := by
  simp [emitReadInput]

theorem CodeBlockAt.emitReadInput_instrs {M : RationalBSSMachine} {base : ℕ}
    (hBlk : CodeBlockAt M base (emitReadInput base)) :
    M.toReal.code[base]? = some (.sub simRTmp simRInPos simROne (base + 1)) ∧
    M.toReal.code[base + 1]? = some (.branchGe simRTmp (base + 2) (base + 4)) ∧
    M.toReal.code[base + 2]? = some (.sub simRTmp simRLen simRInPos (base + 3)) ∧
    M.toReal.code[base + 3]? = some (.branchGe simRTmp (base + 5) (base + 4)) ∧
    M.toReal.code[base + 4]? = some (.const simRInSym 0 (base + 17)) ∧
    M.toReal.code[base + 5]? = some (.copy simRTgt simRInPos (base + 6)) ∧
    CodeBlockAt M (base + 6) (emitSeek (base + 6) simRHead simRTgt simROne simRTmp (base + 14)) ∧
    M.toReal.code[base + 14]? = some (.load simRInSym (base + 15)) ∧
    M.toReal.code[base + 15]? = some (.add simRInSym simRInSym simROne (base + 16)) ∧
    M.toReal.code[base + 16]? = some (.copy simRTmp simRZero (base + 17)) := by
  have hPre := hBlk.append_left.append_left
  have hSk : CodeBlockAt M (base + 6)
      (emitSeek (base + 6) simRHead simRTgt simROne simRTmp (base + 14)) := by
    simpa [List.length_cons, List.length_nil] using hBlk.append_left.append_right
  have hPost : CodeBlockAt M (base + 14)
      [ .load simRInSym (base + 15), .add simRInSym simRInSym simROne (base + 16),
        .copy simRTmp simRZero (base + 17) ] := by
    simpa [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc] using
      hBlk.append_right
  obtain ⟨h0, h1, h2, h3, h4⟩ := codeBlockAt_five hPre (by simp)
  have h5 := hPre.at_offset (j := 5) (by simp)
  have h14 := hPost.at_offset (j := 0) (by simp)
  have h15 := hPost.at_offset (j := 1) (by simp)
  have h16 := hPost.at_offset (j := 2) (by simp)
  refine ⟨by simpa using h0, by simpa using h1, by simpa using h2, by simpa using h3,
    by simpa using h4, by simpa using h5, hSk, by simpa using h14, by simpa using h15,
    by simpa using h16⟩

theorem emitReadInput_oracleFree (base : ℕ) : BlockOracleFree (emitReadInput base) := by
  refine blockOracleFree_append (blockOracleFree_append ?_ (emitSeek_oracleFree _ _ _ _ _ _)) ?_
  · intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> trivial

/-- Emit an 18-instruction block reading work tape `r`'s current symbol into `simRWSym k r.val`
and jumping to `base + 18`. -/
@[expose] def emitReadWorkOne (base k : ℕ) (r : Fin k) : List (BSSInstr ℚ) :=
  emitWorkAddr base k r (base + 9) ++
  emitSeek (base + 9) simRHead simRTgt simROne simRTmp (base + 17) ++
  [ .load (simRWSym k r.val) (base + 18) ]

@[simp] theorem emitReadWorkOne_length (base k : ℕ) (r : Fin k) :
    (emitReadWorkOne base k r).length = 18 := by
  simp [emitReadWorkOne]

theorem emitReadWorkOne_oracleFree (base k : ℕ) (r : Fin k) :
    BlockOracleFree (emitReadWorkOne base k r) := by
  refine blockOracleFree_append
    (blockOracleFree_append (emitWorkAddr_oracleFree _ _ _ _) (emitSeek_oracleFree _ _ _ _ _ _)) ?_
  intro i hi; simp only [List.mem_singleton] at hi; subst hi; trivial

/-- Emit `18 * k` instructions reading all `k` work tape symbols into `simRWSym k 0 .. k-1`. -/
@[expose] def emitReadAllWork (base k : ℕ) : List (BSSInstr ℚ) :=
  (List.finRange k).flatMap fun r => emitReadWorkOne (base + 18 * r.val) k r

@[simp] theorem emitReadAllWork_length (base k : ℕ) :
    (emitReadAllWork base k).length = 18 * k := by
  unfold emitReadAllWork
  rw [List.length_flatMap]
  have hmap : ((List.finRange k).map fun r => (emitReadWorkOne (base + 18 * r.val) k r).length) =
      List.replicate k 18 := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

theorem emitReadAllWork_oracleFree (base k : ℕ) : BlockOracleFree (emitReadAllWork base k) :=
  blockOracleFree_flatMap fun _ _ => emitReadWorkOne_oracleFree _ _ _

/-- Emit a 3-instruction input-head move according to `m : SignType`, ending at `base + 3`. -/
@[expose] def emitMoveInPos (base : ℕ) : SignType → List (BSSInstr ℚ)
  | .zero =>
      [ .copy simRTmp simRZero (base + 3),
        .copy simRTmp simRZero (base + 3),
        .copy simRTmp simRZero (base + 3) ]
  | .neg =>
      [ .sub simRTmp simRInPos simROne (base + 1),
        .branchGe simRTmp (base + 2) (base + 3),
        .sub simRInPos simRInPos simROne (base + 3) ]
  | .pos =>
      [ .sub simRTmp simRLen simRInPos (base + 1),
        .branchGe simRTmp (base + 2) (base + 3),
        .add simRInPos simRInPos simROne (base + 3) ]

@[simp] theorem emitMoveInPos_length (base : ℕ) (m : SignType) :
    (emitMoveInPos base m).length = 3 := by
  cases m <;> rfl

theorem CodeBlockAt.emitMoveInPos_zero_at0 {M : RationalBSSMachine} {base : ℕ}
    (hBlk : CodeBlockAt M base (emitMoveInPos base .zero)) :
    M.toReal.code[base]? = some (.copy simRTmp simRZero (base + 3)) := by
  simpa [emitMoveInPos] using hBlk.at_offset (j := 0) (by simp)

theorem CodeBlockAt.emitMoveInPos_neg_instrs {M : RationalBSSMachine} {base : ℕ}
    (hBlk : CodeBlockAt M base (emitMoveInPos base .neg)) :
    M.toReal.code[base]? = some (.sub simRTmp simRInPos simROne (base + 1)) ∧
    M.toReal.code[base + 1]? = some (.branchGe simRTmp (base + 2) (base + 3)) ∧
    M.toReal.code[base + 2]? = some (.sub simRInPos simRInPos simROne (base + 3)) :=
  ⟨by simpa [emitMoveInPos] using hBlk.at_offset (j := 0) (by simp),
   by simpa [emitMoveInPos] using hBlk.at_offset (j := 1) (by simp),
   by simpa [emitMoveInPos] using hBlk.at_offset (j := 2) (by simp)⟩

theorem CodeBlockAt.emitMoveInPos_pos_instrs {M : RationalBSSMachine} {base : ℕ}
    (hBlk : CodeBlockAt M base (emitMoveInPos base .pos)) :
    M.toReal.code[base]? = some (.sub simRTmp simRLen simRInPos (base + 1)) ∧
    M.toReal.code[base + 1]? = some (.branchGe simRTmp (base + 2) (base + 3)) ∧
    M.toReal.code[base + 2]? = some (.add simRInPos simRInPos simROne (base + 3)) :=
  ⟨by simpa [emitMoveInPos] using hBlk.at_offset (j := 0) (by simp),
   by simpa [emitMoveInPos] using hBlk.at_offset (j := 1) (by simp),
   by simpa [emitMoveInPos] using hBlk.at_offset (j := 2) (by simp)⟩

theorem emitMoveInPos_oracleFree (base : ℕ) (m : SignType) :
    BlockOracleFree (emitMoveInPos base m) := by
  cases m <;> intro i hi <;>
    (simp only [emitMoveInPos, List.mem_cons, List.mem_nil_iff, or_false] at hi;
     rcases hi with rfl | rfl | rfl <;> trivial)

/-- Emit a 20-instruction work-tape write+move block for tape `r` under action component
`actW : Option (Option Bool) × SignType`, ending at `base + 20`. -/
@[expose] def emitActWorkOne (base k : ℕ) (r : Fin k) (actW : Option (Option Bool) × SignType) :
    List (BSSInstr ℚ) :=
  let writeBlk : List (BSSInstr ℚ) :=
    match actW.1 with
    | none => List.replicate 19 (.copy simRTmp simRZero (base + 19))
    | some sym =>
        emitWorkAddr base k r (base + 9) ++
        emitSeek (base + 9) simRHead simRTgt simROne simRTmp (base + 17) ++
        [ .const simRTmp2 (symCode sym) (base + 18),
          .store simRTmp2 (base + 19) ]
  let moveInst : BSSInstr ℚ :=
    match actW.2 with
    | .zero => .copy simRTmp simRZero (base + 20)
    | .neg => .sub (simRWPos r.val) (simRWPos r.val) simROne (base + 20)
    | .pos => .add (simRWPos r.val) (simRWPos r.val) simROne (base + 20)
  writeBlk ++ [moveInst]

@[simp] theorem emitActWorkOne_length (base k : ℕ) (r : Fin k)
    (actW : Option (Option Bool) × SignType) :
    (emitActWorkOne base k r actW).length = 20 := by
  unfold emitActWorkOne
  cases actW.1 <;> simp

theorem emitActWorkOne_oracleFree (base k : ℕ) (r : Fin k)
    (actW : Option (Option Bool) × SignType) :
    BlockOracleFree (emitActWorkOne base k r actW) := by
  unfold emitActWorkOne
  refine blockOracleFree_append ?_ ?_
  · cases actW.1 with
    | none =>
      intro i hi; rw [List.mem_replicate] at hi; rw [hi.2]; trivial
    | some sym =>
      refine blockOracleFree_append
        (blockOracleFree_append (emitWorkAddr_oracleFree _ _ _ _)
          (emitSeek_oracleFree _ _ _ _ _ _)) ?_
      intro i hi; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl <;> trivial
  · intro i hi; simp only [List.mem_singleton] at hi; subst hi
    cases actW.2 <;> trivial

/-- Emit a 16-instruction output-append block for `outOpt : Option Bool`, ending at `base + 16`. -/
@[expose] def emitActOutput (base k : ℕ) (outOpt : Option Bool) : List (BSSInstr ℚ) :=
  match outOpt with
  | none => List.replicate 16 (.copy simRTmp simRZero (base + 16))
  | some b =>
      emitOutAddr base k simROutLen (base + 5) ++
      emitSeek (base + 5) simRHead simRTgt simROne simRTmp (base + 13) ++
      [ .const simRTmp2 (if b then 1 else 0) (base + 14),
        .store simRTmp2 (base + 15),
        .add simROutLen simROutLen simROne (base + 16) ]

@[simp] theorem emitActOutput_length (base k : ℕ) (outOpt : Option Bool) :
    (emitActOutput base k outOpt).length = 16 := by
  cases outOpt <;> simp [emitActOutput]

theorem CodeBlockAt.emitActOutput_none_at0 {M : RationalBSSMachine} {base k : ℕ}
    (hBlk : CodeBlockAt M base (emitActOutput base k none)) :
    M.toReal.code[base]? = some (.copy simRTmp simRZero (base + 16)) := by
  simpa [emitActOutput] using hBlk.at_offset (j := 0) (by simp)

theorem emitActOutput_oracleFree (base k : ℕ) (outOpt : Option Bool) :
    BlockOracleFree (emitActOutput base k outOpt) := by
  cases outOpt with
  | none =>
    intro i hi; simp only [emitActOutput, List.mem_replicate] at hi; rw [hi.2]; trivial
  | some b =>
    refine blockOracleFree_append
      (blockOracleFree_append (emitOutAddr_oracleFree _ _ _ _) (emitSeek_oracleFree _ _ _ _ _ _)) ?_
    intro i hi; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> trivial

/-- Fixed block size of one transition-key handler in the TM dispatch table. -/
@[expose] def keyBlockSize (k : ℕ) : ℕ :=
  5 * (k + 2) + 3 + 20 * k + 16 + 1

/-- Emit one key-check + action block of fixed size `keyBlockSize k` starting at `base`,
branching to `base + keyBlockSize k` on mismatch, to `loopPC` on non-halting transition, or to
`donePC` on halting transition. -/
@[expose] noncomputable def emitKeyBlock {k N : ℕ} {State : Type} (e : State ≃ Fin N)
    (tm : MultiTapeTM k Bool State) (base loopPC donePC : ℕ)
    (key : State × Option Bool × (Fin k → Option Bool)) : List (BSSInstr ℚ) :=
  let nextKey := base + keyBlockSize k
  let checkState :=
    emitEqTest base simRState simRZero simRTmp ((e key.1).val : ℚ) (base + 5) nextKey
  let checkIn := emitEqTest (base + 5) simRInSym simRZero simRTmp (symCode key.2.1) (base +
    10) nextKey
  let checkWork := (List.finRange k).flatMap fun r =>
    emitEqTest (base + 10 + 5 * r.val) (simRWSym k r.val) simRZero simRTmp
      (symCode (key.2.2 r)) (base + 10 + 5 * (r.val + 1)) nextKey
  let actBase := base + 5 * (k + 2)
  let act := tm.tr key.1 key.2.1 key.2.2
  let doIn := emitMoveInPos actBase act.inputTape
  let doWork := (List.finRange k).flatMap fun r =>
    emitActWorkOne (actBase + 3 + 20 * r.val) k r (act.workTapes r)
  let doOut := emitActOutput (actBase + 3 + 20 * k) k act.output
  let doNext : List (BSSInstr ℚ) :=
    match act.state with
    | some q' => [.const simRState ((e q').val : ℚ) loopPC]
    | none => [.copy simRTmp simRZero donePC]
  checkState ++ checkIn ++ checkWork ++ doIn ++ doWork ++ doOut ++ doNext

@[simp] theorem emitKeyBlock_length {k N : ℕ} {State : Type} (e : State ≃ Fin N)
    (tm : MultiTapeTM k Bool State) (base loopPC donePC : ℕ)
    (key : State × Option Bool × (Fin k → Option Bool)) :
    (emitKeyBlock e tm base loopPC donePC key).length = keyBlockSize k := by
  unfold emitKeyBlock keyBlockSize
  have hCW : ((List.finRange k).flatMap fun r =>
      emitEqTest (base + 10 + 5 * r.val) (simRWSym k r.val) simRZero simRTmp
        (symCode (key.2.2 r)) (base + 10 + 5 * (r.val + 1)) (base + (5 * (k + 2) + 3 + 20 * k + 16 +
          1))).length =
      5 * k := by
    rw [List.length_flatMap]
    have hm : ((List.finRange k).map fun r =>
        (emitEqTest (base + 10 + 5 * r.val) (simRWSym k r.val) simRZero simRTmp
          (symCode (key.2.2 r)) (base + 10 + 5 * (r.val + 1))
          (base + (5 * (k + 2) + 3 + 20 * k + 16 + 1))).length) = List.replicate k 5 := by
      apply List.ext_getElem (by simp)
      intro i _ _; simp [emitEqTest_length]
    rw [hm, List.sum_replicate, smul_eq_mul, mul_comm]
  have hDW : ((List.finRange k).flatMap fun r =>
      emitActWorkOne (base + 5 * (k + 2) + 3 + 20 * r.val) k r
        ((tm.tr key.1 key.2.1 key.2.2).workTapes r)).length = 20 * k := by
    rw [List.length_flatMap]
    have hm : ((List.finRange k).map fun r =>
        (emitActWorkOne (base + 5 * (k + 2) + 3 + 20 * r.val) k r
          ((tm.tr key.1 key.2.1 key.2.2).workTapes r)).length) = List.replicate k 20 := by
      apply List.ext_getElem (by simp)
      intro i _ _; simp [emitActWorkOne_length]
    rw [hm, List.sum_replicate, smul_eq_mul, mul_comm]
  have hNext : (match (tm.tr key.1 key.2.1 key.2.2).state with
      | some q' => [BSSInstr.const simRState ((e q').val : ℚ) loopPC]
      | none => [BSSInstr.copy simRTmp simRZero donePC]).length = 1 := by
    cases (tm.tr key.1 key.2.1 key.2.2).state <;> rfl
  simp only [List.length_append, emitEqTest_length, emitMoveInPos_length, emitActOutput_length,
    hCW, hDW, hNext]
  omega

theorem emitKeyBlock_oracleFree {k N : ℕ} {State : Type} (e : State ≃ Fin N)
    (tm : MultiTapeTM k Bool State) (base loopPC donePC : ℕ)
    (key : State × Option Bool × (Fin k → Option Bool)) :
    BlockOracleFree (emitKeyBlock e tm base loopPC donePC key) := by
  unfold emitKeyBlock
  refine blockOracleFree_append
    (blockOracleFree_append
      (blockOracleFree_append
        (blockOracleFree_append
          (blockOracleFree_append
            (blockOracleFree_append (emitEqTest_oracleFree _ _ _ _ _ _ _)
              (emitEqTest_oracleFree _ _ _ _ _ _ _))
            (blockOracleFree_flatMap fun _ _ => emitEqTest_oracleFree _ _ _ _ _ _ _))
          (emitMoveInPos_oracleFree _ _))
        (blockOracleFree_flatMap fun _ _ => emitActWorkOne_oracleFree _ _ _ _))
      (emitActOutput_oracleFree _ _ _)) ?_
  intro i hi
  cases hst : (tm.tr key.1 key.2.1 key.2.2).state with
  | some q' => simp only [hst, List.mem_singleton] at hi; subst hi; trivial
  | none => simp only [hst, List.mem_singleton] at hi; subst hi; trivial

/-- Explicit exhaustive list of all `Option Bool` symbols. -/
@[expose] def allOptBool : List (Option Bool) := [none, some false, some true]

/-- Explicit exhaustive list of all vectors `Fin k → Option Bool`. -/
@[expose] def allWorkSyms : (k : ℕ) → List (Fin k → Option Bool)
  | 0 => [Fin.elim0]
  | k + 1 =>
      allOptBool.flatMap fun s =>
        (allWorkSyms k).map fun f => Fin.cons s f

theorem mem_allWorkSyms {k : ℕ} (f : Fin k → Option Bool) : f ∈ allWorkSyms k := by
  induction k with
  | zero =>
    simp only [allWorkSyms, List.mem_singleton]
    ext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [allWorkSyms, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, ?_, Fin.tail f, ih (Fin.tail f), ?_⟩
    · cases f 0 with | none => simp [allOptBool] | some b => cases b <;> simp [allOptBool]
    · ext i; cases i using Fin.cases <;> simp [Fin.tail]

/-- Exhaustive list of all transition keys `State × Option Bool × (Fin k → Option Bool)`. -/
@[expose] def allTMKeys {k N : ℕ} {State : Type} (e : State ≃ Fin N) :
    List (State × Option Bool × (Fin k → Option Bool)) :=
  (List.finRange N).flatMap fun q =>
    allOptBool.flatMap fun inS =>
      (allWorkSyms k).map fun wS => (e.symm q, inS, wS)

theorem mem_allTMKeys {k N : ℕ} {State : Type} (e : State ≃ Fin N)
    (q : State) (inS : Option Bool) (wS : Fin k → Option Bool) :
    (q, inS, wS) ∈ allTMKeys e := by
  simp only [allTMKeys, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  refine ⟨e q, inS, ?_, wS, mem_allWorkSyms wS, ?_⟩
  · cases inS with | none => simp [allOptBool] | some b => cases b <;> simp [allOptBool]
  · simp

/-- Complete TM simulation prefix block (PC `0` up to `tmPhaseDonePC e k`), oracle-free.
Upon halting of `tm` on input `w`, jumps to `tmPhaseDonePC e k` with `TMSimInv` preserved on the
halted configuration. -/
@[expose] noncomputable def emitTMPhase {k N : ℕ} {State : Type} (e : State ≃ Fin N)
    (tm : MultiTapeTM k Bool State) : List (BSSInstr ℚ) :=
  let loopPC := 7 + k
  let dispBase := loopPC + 17 + 18 * k
  let keys := allTMKeys (k := k) e
  let donePC := dispBase + keys.length * keyBlockSize k
  emitTMInit (k := k) e tm.q₀ ++
  emitReadInput loopPC ++
  emitReadAllWork (loopPC + 17) k ++
  (keys.zipIdx.flatMap fun p =>
    emitKeyBlock e tm (dispBase + p.2 * keyBlockSize k) loopPC donePC p.1)

/-- Exit PC of `emitTMPhase e tm` (equal to `(emitTMPhase e tm).length`). -/
@[expose] def tmPhaseDonePC {k N : ℕ} {State : Type} (e : State ≃ Fin N) : ℕ :=
  (7 + k) + 17 + 18 * k + (allTMKeys (k := k) e).length * keyBlockSize k

/-- Extract the dispatch sub-block from `CodeBlockAt M 0 (emitTMPhase e tm)`. -/
theorem CodeBlockAt.emitTMPhase_disp {k N : ℕ} {State : Type} (e : State ≃ Fin N)
    (tm : MultiTapeTM k Bool State) {M : RationalBSSMachine}
    (hBlk : CodeBlockAt M 0 (emitTMPhase e tm)) :
    let loopPC := 7 + k
    let dispBase := loopPC + 17 + 18 * k
    CodeBlockAt M dispBase
      ((allTMKeys (k := k) e).zipIdx.flatMap fun p =>
        emitKeyBlock e tm (dispBase + p.2 * keyBlockSize k) loopPC
          (tmPhaseDonePC (k := k) e) p.1) := by
  simpa [emitTMPhase, tmPhaseDonePC, Nat.add_assoc] using hBlk.append_right

private theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hc : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hc a List.mem_cons_self, ih fun x hx => hc x (List.mem_cons_of_mem _ hx)]
    ring

theorem emitTMPhase_length {k N : ℕ} {State : Type} (e : State ≃ Fin N)
    (tm : MultiTapeTM k Bool State) :
    (emitTMPhase e tm).length = tmPhaseDonePC (k := k) e := by
  unfold emitTMPhase tmPhaseDonePC
  simp only [List.length_append, emitTMInit_length, emitReadInput_length, emitReadAllWork_length]
  have hlen := length_flatMap_const ((allTMKeys (k := k) e).zipIdx)
    (fun p => emitKeyBlock e tm
      ((7 + k) + 17 + 18 * k + p.2 * keyBlockSize k) (7 + k)
      ((7 + k) + 17 + 18 * k + (allTMKeys (k := k) e).length * keyBlockSize k) p.1)
    (keyBlockSize k) (fun p _ => emitKeyBlock_length ..)
  rw [hlen, List.length_zipIdx]

theorem emitTMPhase_oracleFree {k N : ℕ} {State : Type} (e : State ≃ Fin N)
    (tm : MultiTapeTM k Bool State) :
    BlockOracleFree (emitTMPhase e tm) := by
  unfold emitTMPhase
  refine blockOracleFree_append
    (blockOracleFree_append
      (blockOracleFree_append (emitTMInit_oracleFree _ _) (emitReadInput_oracleFree _))
      (emitReadAllWork_oracleFree _ _))
    (blockOracleFree_flatMap fun _ _ => emitKeyBlock_oracleFree _ _ _ _ _ _)

/-! ### Correctness and polynomial step bound of `emitTMPhase` -/

private theorem le_of_mem_zipIdx {α : Type*} {xs : List α} {off : ℕ} {p : α × ℕ}
    (hp : p ∈ xs.zipIdx off) : off ≤ p.2 := by
  induction xs generalizing off with
  | nil => simp at hp
  | cons a t ih =>
    rw [List.zipIdx_cons, List.mem_cons] at hp
    rcases hp with rfl | ht
    · exact le_rfl
    · exact Nat.le_trans (Nat.le_succ off) (ih ht)

private theorem flatMap_zipIdx_fst {α β : Type*} (xs : List α) (f : α → List β) (off : ℕ) :
    (xs.zipIdx off).flatMap (fun p => f p.1) = xs.flatMap f := by
  induction xs generalizing off with
  | nil => simp
  | cons a t ih => simp [List.zipIdx_cons, ih]

/-- Extract the `i`-th fixed-size block from a `zipIdx.flatMap` code block. -/
theorem codeBlockAt_flatMap_const {M : RationalBSSMachine} {α : Type*}
    {base c : ℕ} {l : List α} {f : α → ℕ → List (BSSInstr ℚ)}
    (hlen : ∀ a idx, (f a idx).length = c)
    (hBlk : CodeBlockAt M base (l.zipIdx.flatMap fun p => f p.1 (base + p.2 * c)))
    {i : ℕ} (hi : i < l.length) :
    CodeBlockAt M (base + i * c) (f l[i] (base + i * c)) := by
  have hGen : ∀ (xs : List α) (off b : ℕ),
      (∀ a idx, (f a idx).length = c) →
      CodeBlockAt M b ((xs.zipIdx off).flatMap fun p => f p.1 (b + (p.2 - off) * c)) →
      ∀ j (hj : j < xs.length), CodeBlockAt M (b + j * c) (f xs[j] (b + j * c)) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ j hj; simp at hj
    | cons a t ih =>
      intro off b hl hb j hj
      rw [List.zipIdx_cons, List.flatMap_cons] at hb
      cases j with
      | zero =>
        simpa [Nat.sub_self] using hb.append_left
      | succ j' =>
        have hR := hb.append_right
        rw [hl] at hR
        have hEq :
            (t.zipIdx (off + 1)).flatMap (fun p => f p.1 (b + (p.2 - off) * c)) =
            (t.zipIdx (off + 1)).flatMap (fun p => f p.1 ((b + c) + (p.2 - (off + 1)) * c)) := by
          refine List.flatMap_congr fun p hp => ?_
          have hge : off + 1 ≤ p.2 := le_of_mem_zipIdx hp
          have heq : b + (p.2 - off) * c = (b + c) + (p.2 - (off + 1)) * c := by
            have : p.2 - off = (p.2 - (off + 1)) + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul]; omega
          rw [heq]
        rw [hEq] at hR
        have hsub := ih (off + 1) (b + c) hl hR j' (by simpa using hj)
        have haddr : b + c + j' * c = b + (j' + 1) * c := by ring
        rw [haddr] at hsub
        exact hsub
  exact hGen l 0 base hlen (by simpa using hBlk) i hi

/-- Extract the `r`-th fixed-size block from a `(List.finRange k).flatMap` code block. -/
theorem codeBlockAt_finRange_const {M : RationalBSSMachine} {k base c : ℕ}
    {f : Fin k → List (BSSInstr ℚ)}
    (hlen : ∀ r : Fin k, (f r).length = c)
    (hBlk : CodeBlockAt M base ((List.finRange k).flatMap f)) (r : Fin k) :
    CodeBlockAt M (base + r.val * c) (f r) := by
  have hEq : (List.finRange k).flatMap f =
      ((List.finRange k).zipIdx).flatMap fun p => f p.1 :=
    (flatMap_zipIdx_fst (List.finRange k) f 0).symm
  have h1 := codeBlockAt_flatMap_const (l := List.finRange k) (f := fun a _ => f a)
    (fun a _ => hlen a) (by simpa [hEq] using hBlk) (i := r.val) (by simp [r.isLt])
  simpa [List.getElem_finRange] using h1


end Papers.arxiv_2502_00680
