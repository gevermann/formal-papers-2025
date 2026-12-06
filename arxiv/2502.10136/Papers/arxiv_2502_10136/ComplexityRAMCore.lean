module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Dravec, Vesna Iršič Chenoweth, Andrej
   Taranenko, "The radius capture number", arXiv:2502.10136, https://arxiv.org/abs/2502.10136.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.RegisterMachine
public import Papers.arxiv_2502_10136.Complexity

import Mathlib.Tactic.Ring

/-!
# Core RAM Encodings, Block Combinators, and Table Invariants

Provides the input/output encodings, structured `RAMProgram` composition combinators (`ExitsWithin`,
`ifRegEqProg`, `ifRegLtProg`, `forLtProg`, `forRangeProg`, `whileLtProg`, `IsLinearInstr`),
register allocations, and `MemTable` Boolean-table invariants used by
`Papers.arxiv_2502_10136.ComplexityRAMBFS` and `Papers.arxiv_2502_10136.ComplexityRAM`.

## Main declarations

* `Papers.arxiv_2502_10136.encodeFinGraphRAM`,
  `Papers.arxiv_2502_10136.encodeFinGraphWithKRAM`,
  `Papers.arxiv_2502_10136.encodeENatNat`.
* Structured block combinators (`ExitsWithin`, `ifRegEqProg`, `ifRegLtProg`, `forRangeProg`,
  `whileLtProg`) and `MemTable` table-lookup equivalence lemmas.

## Source correspondence

* Supports Section 3 (`main.tex:143–152`) unit-cost RAM formalization in
  `Papers/arxiv_2502_10136/ComplexityRAM.lean`.

## Formalization Notes

None.
-/

public section

open SimpleGraph PaperLib.Computability

namespace Papers.arxiv_2502_10136

/-! ### 1. RAM Encodings -/

section RAMEncodings

/-- Natural-number list encoding of a finite graph `I : FinGraph` for unit-cost RAM execution:
row-major `0`/`1` adjacency matrix of length `I.1 * I.1` matching `SimpleGraph.encodeFinGraph`. -/
noncomputable def encodeFinGraphRAM (I : FinGraph) : List ℕ :=
  (encodeFinGraph I).map (fun b ↦ if b then 1 else 0)

lemma encodeFinGraphRAM_def (I : FinGraph) :
    encodeFinGraphRAM I = (encodeFinGraph I).map (fun b ↦ if b then 1 else 0) := by rfl

@[simp, grind =]
lemma length_encodeFinGraphRAM (I : FinGraph) :
    (encodeFinGraphRAM I).length = I.1 * I.1 := by
  simp [encodeFinGraphRAM, length_encodeFinGraph]

/-- `encodeFinGraphRAM` is injective on `FinGraph`. -/
theorem encodeFinGraphRAM_injective : Function.Injective encodeFinGraphRAM := by
  intro I J h
  apply encodeFinGraph_injective
  apply List.map_injective_iff.mpr _ h
  intro a b hab
  cases a <;> cases b <;> simp at hab ⊢

/-- Natural-number list encoding of `(I, k) : FinGraph × ℕ` for `DecidesInTime`:
`encodeFinGraphRAM I` followed by the capture radius `k`. -/
noncomputable def encodeFinGraphWithKRAM (p : FinGraph × ℕ) : List ℕ :=
  encodeFinGraphRAM p.1 ++ [p.2]

lemma encodeFinGraphWithKRAM_def (p : FinGraph × ℕ) :
    encodeFinGraphWithKRAM p = encodeFinGraphRAM p.1 ++ [p.2] := by rfl

@[simp, grind =]
lemma length_encodeFinGraphWithKRAM (p : FinGraph × ℕ) :
    (encodeFinGraphWithKRAM p).length = p.1.1 * p.1.1 + 1 := by
  simp [encodeFinGraphWithKRAM]

/-- `encodeFinGraphWithKRAM` is injective on `FinGraph × ℕ`. -/
theorem encodeFinGraphWithKRAM_injective : Function.Injective encodeFinGraphWithKRAM := by
  intro ⟨I, k₁⟩ ⟨J, k₂⟩ h
  have hlen : I.1 * I.1 + 1 = J.1 * J.1 + 1 := by
    simpa [length_encodeFinGraphWithKRAM] using congrArg List.length h
  have h1 : encodeFinGraphRAM I = encodeFinGraphRAM J := by
    have := congrArg List.dropLast h
    simpa [encodeFinGraphWithKRAM] using this
  have h2 : k₁ = k₂ := by
    have := congrArg (fun l : List ℕ ↦ l[I.1 * I.1]?) h
    have heqLen : I.1 * I.1 = J.1 * J.1 := by omega
    simpa [encodeFinGraphWithKRAM, length_encodeFinGraphRAM, heqLen] using this
  exact Prod.ext (encodeFinGraphRAM_injective h1) h2

/-- Canonical injective encoding `ℕ∞ → ℕ` for the unit-cost RAM output register:
`⊤ ↦ 0` and `(k : ℕ) ↦ k + 1`. -/
def encodeENatNat : ℕ∞ → ℕ :=
  WithTop.recTopCoe 0 (· + 1)

lemma encodeENatNat_def (x : ℕ∞) :
    encodeENatNat x = WithTop.recTopCoe 0 (· + 1) x := by rfl

@[simp, grind =]
lemma encodeENatNat_top : encodeENatNat ⊤ = 0 := by rfl

@[simp, grind =]
lemma encodeENatNat_natCast (k : ℕ) : encodeENatNat (k : ℕ∞) = k + 1 := by rfl

/-- `encodeENatNat` is injective on `ℕ∞`. -/
theorem encodeENatNat_injective : Function.Injective encodeENatNat := by
  intro x y h
  cases x with
  | top =>
    cases y with
    | top => rfl
    | coe b => simp at h
  | coe a =>
    cases y with
    | top => simp at h
    | coe b =>
      simp only [encodeENatNat_natCast] at h
      congr 1
      omega

lemma ofList_encodeFinGraphRAM_mem (I : FinGraph) (idx : ℕ) :
    (RAMState.ofList (encodeFinGraphRAM I)).mem idx =
      if (encodeFinGraph I).getD idx false then 1 else 0 := by
  rw [RAMState.ofList_mem]
  by_cases hidx : idx < I.1 * I.1
  · have hl : idx < (encodeFinGraph I).length := by rw [length_encodeFinGraph]; exact hidx
    have hl2 : idx < (encodeFinGraphRAM I).length := by rw [length_encodeFinGraphRAM]; exact hidx
    rw [List.getElem?_eq_getElem hl2, Option.getD_some]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
    simp [encodeFinGraphRAM]
  · have hl : (encodeFinGraph I).length ≤ idx := by rw [length_encodeFinGraph]; omega
    have hl2 : (encodeFinGraphRAM I).length ≤ idx := by rw [length_encodeFinGraphRAM]; omega
    rw [List.getElem?_eq_none hl2, Option.getD_none]
    rw [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none hl, Option.getD_none]
    rfl

lemma ofList_encodeFinGraphWithKRAM_mem (p : FinGraph × ℕ) (idx : ℕ)
    (hidx : idx < p.1.1 * p.1.1) :
    (RAMState.ofList (encodeFinGraphWithKRAM p)).mem idx =
      if (encodeFinGraph p.1).getD idx false then 1 else 0 := by
  rw [RAMState.ofList_mem]
  have hl : idx < (encodeFinGraphRAM p.1).length := by rw [length_encodeFinGraphRAM]; exact hidx
  have hl2 : idx < (encodeFinGraphWithKRAM p).length := by
    rw [length_encodeFinGraphWithKRAM]; omega
  rw [List.getElem?_eq_getElem hl2, Option.getD_some]
  simp only [encodeFinGraphWithKRAM, List.getElem_append_left hl]
  have := ofList_encodeFinGraphRAM_mem p.1 idx
  rw [RAMState.ofList_mem] at this
  rwa [List.getElem?_eq_getElem hl, Option.getD_some] at this

end RAMEncodings

/-! ### 2. Structured Block Composition Combinators -/

section BlockCombinators

/-- Block exit specification: starting from `st`, `prog` runs without halting or leaving
`[0, prog.length)` for some `t ≤ T` steps, reaching `st'` with `st'.pc = prog.length` and
`st'.halted = false`. -/
@[expose] def ExitsWithin (prog : RAMProgram) (st st' : RAMState) (T : ℕ) : Prop :=
  ∃ t ≤ T,
    (∀ s < t, (prog.run s st).halted = false ∧ (prog.run s st).pc < prog.length) ∧
    prog.run t st = st' ∧ st'.pc = prog.length ∧ st'.halted = false

lemma ExitsWithin_def (prog : RAMProgram) (st st' : RAMState) (T : ℕ) :
    ExitsWithin prog st st' T ↔
      ∃ t ≤ T,
        (∀ s < t, (prog.run s st).halted = false ∧ (prog.run s st).pc < prog.length) ∧
        prog.run t st = st' ∧ st'.pc = prog.length ∧ st'.halted = false := by
  rfl

lemma exitsWithin_mono {prog : RAMProgram} {st st' : RAMState} {T₁ T₂ : ℕ}
    (hT : T₁ ≤ T₂) (h : ExitsWithin prog st st' T₁) : ExitsWithin prog st st' T₂ := by
  rcases h with ⟨t, ht, hin, hrun, hpc, hh⟩
  exact ⟨t, ht.trans hT, hin, hrun, hpc, hh⟩

lemma exitsWithin_nil (st : RAMState) (hpc : st.pc = 0) (hh : st.halted = false) :
    ExitsWithin [] st st 0 :=
  ⟨0, le_rfl, fun _ hs ↦ by simp at hs, RAMProgram.run_zero [] st, hpc, hh⟩

lemma exitsWithin_instr (instr : RAMInstr) (st : RAMState)
    (hpc : st.pc = 0) (hh : st.halted = false)
    (hstep : (instr.exec st).pc = 1 ∧ (instr.exec st).halted = false) :
    ExitsWithin [instr] st (instr.exec st) 1 := by
  refine ⟨1, le_rfl, fun s hs ↦ ?_, ?_, hstep.1, hstep.2⟩
  · obtain rfl : s = 0 := by omega
    rw [RAMProgram.run_zero]
    exact ⟨hh, by simp [hpc]⟩
  · rw [RAMProgram.run_succ, RAMProgram.run_zero,
      RAMProgram.step_of_getElem? hh (by rw [hpc]; rfl)]

lemma exitsWithin_seq {b₁ b₂ : RAMProgram} {st₀ st₁ st₂ : RAMState} {T₁ T₂ : ℕ}
    (h₁ : ExitsWithin b₁ st₀ st₁ T₁)
    (h₂ : ExitsWithin b₂ { st₁ with pc := 0 } st₂ T₂) :
    ExitsWithin (b₁.seq b₂) st₀ (st₂.shiftPC b₁.length) (T₁ + T₂) := by
  rcases h₁ with ⟨t₁, ht₁, hin₁, hrun₁, hpc₁, hh₁⟩
  rcases h₂ with ⟨t₂, ht₂, hin₂, hrun₂, hpc₂, hh₂⟩
  refine ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, fun s hs ↦ ?_,
    RAMProgram.seq_run_exit hin₁ hrun₁ hpc₁ hin₂ hrun₂,
    by simp [RAMState.shiftPC_pc, RAMProgram.seq_length, hpc₂],
    by simp [RAMState.shiftPC_halted, hh₂]⟩
  by_cases hs1 : s < t₁
  · have hemb := RAMProgram.embeddedAt_seq_left b₁ b₂
    have hin1' : ∀ k < s, (b₁.run k st₀).halted = false ∧ (b₁.run k st₀).pc < b₁.length :=
      fun k hk ↦ hin₁ k (hk.trans hs1)
    have hrun := RAMProgram.run_of_embeddedAt hemb (t := s) (st := st₀) hin1'
    have hst0 : st₀.shiftPC 0 = st₀ := RAMState.shiftPC_zero st₀
    rw [hst0] at hrun
    rw [hrun]
    have hlt_pc := (hin₁ s hs1).2
    refine ⟨by simp [(hin₁ s hs1).1], ?_⟩
    simp only [RAMState.shiftPC_pc, Nat.zero_add, RAMProgram.seq_length]
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hs1)
    have hk : k < t₂ := by omega
    have hrun := RAMProgram.seq_run_exit hin₁ hrun₁ hpc₁
      (fun j hj ↦ hin₂ j (hj.trans hk)) rfl
    rw [hrun]
    have hlt_pc := (hin₂ k hk).2
    refine ⟨by simp [RAMState.shiftPC_halted, (hin₂ k hk).1], ?_⟩
    simp only [RAMState.shiftPC_pc, RAMProgram.seq_length]
    omega

lemma shiftPC_with_pc_zero (st : RAMState) (base : ℕ) :
    { st.shiftPC base with pc := 0 } = { st with pc := 0 } := by
  ext <;> simp [RAMState.shiftPC_reg, RAMState.shiftPC_mem]

private lemma run_of_embeddedAt_shiftPC_zero {prog : RAMProgram} {base : ℕ} {block : RAMProgram}
    (hemb : prog.EmbeddedAt base block) {t : ℕ} {st : RAMState}
    (hpc : st.pc = 0)
    (hin : ∀ k < t, (block.run k st).halted = false ∧ (block.run k st).pc < block.length) :
    prog.run t { st with pc := base } = (block.run t st).shiftPC base := by
  have hst : { st with pc := base } = st.shiftPC base := by
    ext <;> simp [RAMState.shiftPC_pc, RAMState.shiftPC_reg, RAMState.shiftPC_mem,
      RAMState.shiftPC_halted, hpc]
  rw [hst]
  exact RAMProgram.run_of_embeddedAt hemb hin

/-- Conditional `if reg[a] = reg[b] then bTrue else bFalse`. -/
@[expose] def ifRegEqProg (a b : ℕ) (bTrue bFalse : RAMProgram) : RAMProgram :=
  [.jeq a b (bFalse.length + 2)] ++ bFalse.relocate 1 ++
    [.jmp (bFalse.length + 2 + bTrue.length)] ++ bTrue.relocate (bFalse.length + 2)

lemma ifRegEqProg_def (a b : ℕ) (bTrue bFalse : RAMProgram) :
    ifRegEqProg a b bTrue bFalse =
      [.jeq a b (bFalse.length + 2)] ++ bFalse.relocate 1 ++
        [.jmp (bFalse.length + 2 + bTrue.length)] ++ bTrue.relocate (bFalse.length + 2) := by
  rfl

@[simp]
lemma length_ifRegEqProg (a b : ℕ) (bTrue bFalse : RAMProgram) :
    (ifRegEqProg a b bTrue bFalse).length = bFalse.length + bTrue.length + 2 := by
  simp [ifRegEqProg]; omega

lemma ifRegEq_exitsWithin {a b : ℕ} {bTrue bFalse : RAMProgram} {st : RAMState} {T : ℕ}
    {P : RAMState → Prop}
    (hpc : st.pc = 0) (hh : st.halted = false)
    (ht : st.reg a = st.reg b → ∃ st', ExitsWithin bTrue st st' T ∧ P { st' with pc := 0 })
    (hf : st.reg a ≠ st.reg b → ∃ st', ExitsWithin bFalse st st' T ∧ P { st' with pc := 0 }) :
    ∃ st_out, ExitsWithin (ifRegEqProg a b bTrue bFalse) st st_out (T + 2) ∧
      P { st_out with pc := 0 } := by
  let prog := ifRegEqProg a b bTrue bFalse
  have hget0 : prog[0]? = some (RAMInstr.jeq a b (bFalse.length + 2)) := by simp [prog, ifRegEqProg]
  by_cases heq : st.reg a = st.reg b
  · rcases ht heq with ⟨st', ⟨t, htT, hin, hrun, hpc', hh'⟩, hp⟩
    have hemb : prog.EmbeddedAt (bFalse.length + 2) bTrue := by
      have h := RAMProgram.embeddedAt_append_relocate
        (([RAMInstr.jeq a b (bFalse.length + 2)] : RAMProgram) ++ bFalse.relocate 1 ++
          [.jmp (bFalse.length + 2 + bTrue.length)]) bTrue []
      simpa [prog, ifRegEqProg, List.length_append, List.append_assoc] using h
    have hs0 : prog.step st = { st with pc := bFalse.length + 2 } := by
      rw [RAMProgram.step_of_getElem? hh (by simpa [hpc] using hget0), RAMInstr.exec_jeq]
      simp [heq]
    have hrun_full : ∀ k ≤ t,
        prog.run (k + 1) st = (bTrue.run k st).shiftPC (bFalse.length + 2) := by
      intro k hk
      rw [RAMProgram.run_succ', hs0]
      exact run_of_embeddedAt_shiftPC_zero hemb hpc
        (fun j hj ↦ hin j (lt_of_lt_of_le hj hk))
    refine ⟨st'.shiftPC (bFalse.length + 2), ⟨t + 1, by omega, fun s hs ↦ ?_, ?_, ?_, ?_⟩, ?_⟩
    · cases s with
      | zero =>
        rw [RAMProgram.run_zero]
        exact ⟨hh, by simp [hpc, length_ifRegEqProg]⟩
      | succ k =>
        rw [hrun_full k (by omega)]
        have hink := hin k (by omega)
        refine ⟨by simp [RAMState.shiftPC_halted, hink.1], ?_⟩
        simp only [RAMState.shiftPC_pc, length_ifRegEqProg]
        omega
    · rw [hrun_full t le_rfl, hrun]
    · simp [RAMState.shiftPC_pc, length_ifRegEqProg, hpc']; omega
    · simp [RAMState.shiftPC_halted, hh']
    · simpa [shiftPC_with_pc_zero] using hp
  · rcases hf heq with ⟨st', ⟨t, htT, hin, hrun, hpc', hh'⟩, hp⟩
    have hemb : prog.EmbeddedAt 1 bFalse := by
      have h := RAMProgram.embeddedAt_append_relocate
        ([RAMInstr.jeq a b (bFalse.length + 2)]) bFalse
        ([.jmp (bFalse.length + 2 + bTrue.length)] ++ bTrue.relocate (bFalse.length + 2))
      simpa [prog, ifRegEqProg, List.append_assoc] using h
    have hs0 : prog.step st = { st with pc := 1 } := by
      rw [RAMProgram.step_of_getElem? hh (by simpa [hpc] using hget0), RAMInstr.exec_jeq]
      simp [heq, hpc]
    have hrun_mid : ∀ k ≤ t, prog.run (k + 1) st = (bFalse.run k st).shiftPC 1 := by
      intro k hk
      rw [RAMProgram.run_succ', hs0]
      exact run_of_embeddedAt_shiftPC_zero hemb hpc
        (fun j hj ↦ hin j (lt_of_lt_of_le hj hk))
    have hAtJmp : prog.run (t + 1) st = st'.shiftPC 1 := by
      rw [hrun_mid t le_rfl, hrun]
    have hlookup : prog[1 + bFalse.length]? =
        some (.jmp (bFalse.length + 2 + bTrue.length)) := by
      have hlen : (([RAMInstr.jeq a b (bFalse.length + 2)] : RAMProgram) ++
          bFalse.relocate 1).length = 1 + bFalse.length := by simp; omega
      simp only [prog, ifRegEqProg, List.append_assoc]
      rw [← List.append_assoc ([RAMInstr.jeq a b (bFalse.length + 2)]), ← hlen]
      simp
    have hlast : prog.run (t + 2) st = { st' with pc := bFalse.length + 2 + bTrue.length } := by
      rw [RAMProgram.run_succ, hAtJmp, RAMProgram.step_of_getElem?
        (by simp [RAMState.shiftPC_halted, hh'])
        (by simpa [RAMState.shiftPC_pc, hpc', Nat.add_comm] using hlookup),
        RAMInstr.exec_jmp]
      ext <;> simp [RAMState.shiftPC_reg, RAMState.shiftPC_mem, RAMState.shiftPC_halted]
      omega
    refine ⟨{ st' with pc := bFalse.length + 2 + bTrue.length },
      ⟨t + 2, by omega, fun s hs ↦ ?_, hlast, ?_, ?_⟩, ?_⟩
    · cases s with
      | zero =>
        rw [RAMProgram.run_zero]
        exact ⟨hh, by simp [hpc, length_ifRegEqProg]⟩
      | succ k =>
        by_cases hk : k ≤ t
        · rw [hrun_mid k hk]
          by_cases hlt : k < t
          · have hink := hin k hlt
            refine ⟨by simp [RAMState.shiftPC_halted, hink.1], ?_⟩
            simp only [RAMState.shiftPC_pc, length_ifRegEqProg]
            omega
          · obtain rfl : k = t := by omega
            rw [hrun]
            refine ⟨by simp [RAMState.shiftPC_halted, hh'], ?_⟩
            simp only [RAMState.shiftPC_pc, length_ifRegEqProg, hpc']
            omega
        · omega
    · simp [length_ifRegEqProg]; omega
    · simp [hh']
    · simpa using hp

/-- Conditional `if reg[a] < reg[b] then bTrue else bFalse`. -/
@[expose] def ifRegLtProg (a b : ℕ) (bTrue bFalse : RAMProgram) : RAMProgram :=
  [.jlt a b (bFalse.length + 2)] ++ bFalse.relocate 1 ++
    [.jmp (bFalse.length + 2 + bTrue.length)] ++ bTrue.relocate (bFalse.length + 2)

lemma ifRegLtProg_def (a b : ℕ) (bTrue bFalse : RAMProgram) :
    ifRegLtProg a b bTrue bFalse =
      [.jlt a b (bFalse.length + 2)] ++ bFalse.relocate 1 ++
        [.jmp (bFalse.length + 2 + bTrue.length)] ++ bTrue.relocate (bFalse.length + 2) := by
  rfl

@[simp]
lemma length_ifRegLtProg (a b : ℕ) (bTrue bFalse : RAMProgram) :
    (ifRegLtProg a b bTrue bFalse).length = bFalse.length + bTrue.length + 2 := by
  simp [ifRegLtProg]; omega

lemma ifRegLt_exitsWithin {a b : ℕ} {bTrue bFalse : RAMProgram} {st : RAMState} {T : ℕ}
    {P : RAMState → Prop}
    (hpc : st.pc = 0) (hh : st.halted = false)
    (ht : st.reg a < st.reg b → ∃ st', ExitsWithin bTrue st st' T ∧ P { st' with pc := 0 })
    (hf : ¬ st.reg a < st.reg b → ∃ st', ExitsWithin bFalse st st' T ∧ P { st' with pc := 0 }) :
    ∃ st_out, ExitsWithin (ifRegLtProg a b bTrue bFalse) st st_out (T + 2) ∧
      P { st_out with pc := 0 } := by
  let prog := ifRegLtProg a b bTrue bFalse
  have hget0 : prog[0]? = some (RAMInstr.jlt a b (bFalse.length + 2)) := by simp [prog, ifRegLtProg]
  by_cases hlt : st.reg a < st.reg b
  · rcases ht hlt with ⟨st', ⟨t, htT, hin, hrun, hpc', hh'⟩, hp⟩
    have hemb : prog.EmbeddedAt (bFalse.length + 2) bTrue := by
      have h := RAMProgram.embeddedAt_append_relocate
        (([RAMInstr.jlt a b (bFalse.length + 2)] : RAMProgram) ++ bFalse.relocate 1 ++
          [.jmp (bFalse.length + 2 + bTrue.length)]) bTrue []
      simpa [prog, ifRegLtProg, List.length_append, List.append_assoc] using h
    have hs0 : prog.step st = { st with pc := bFalse.length + 2 } := by
      rw [RAMProgram.step_of_getElem? hh (by simpa [hpc] using hget0), RAMInstr.exec_jlt]
      simp [hlt]
    have hrun_full : ∀ k ≤ t,
        prog.run (k + 1) st = (bTrue.run k st).shiftPC (bFalse.length + 2) := by
      intro k hk
      rw [RAMProgram.run_succ', hs0]
      exact run_of_embeddedAt_shiftPC_zero hemb hpc
        (fun j hj ↦ hin j (lt_of_lt_of_le hj hk))
    refine ⟨st'.shiftPC (bFalse.length + 2), ⟨t + 1, by omega, fun s hs ↦ ?_, ?_, ?_, ?_⟩, ?_⟩
    · cases s with
      | zero =>
        rw [RAMProgram.run_zero]
        exact ⟨hh, by simp [hpc, length_ifRegLtProg]⟩
      | succ k =>
        rw [hrun_full k (by omega)]
        have hink := hin k (by omega)
        refine ⟨by simp [RAMState.shiftPC_halted, hink.1], ?_⟩
        simp only [RAMState.shiftPC_pc, length_ifRegLtProg]
        omega
    · rw [hrun_full t le_rfl, hrun]
    · simp [RAMState.shiftPC_pc, length_ifRegLtProg, hpc']; omega
    · simp [RAMState.shiftPC_halted, hh']
    · simpa [shiftPC_with_pc_zero] using hp
  · rcases hf hlt with ⟨st', ⟨t, htT, hin, hrun, hpc', hh'⟩, hp⟩
    have hemb : prog.EmbeddedAt 1 bFalse := by
      have h := RAMProgram.embeddedAt_append_relocate
        ([RAMInstr.jlt a b (bFalse.length + 2)]) bFalse
        ([.jmp (bFalse.length + 2 + bTrue.length)] ++ bTrue.relocate (bFalse.length + 2))
      simpa [prog, ifRegLtProg, List.append_assoc] using h
    have hs0 : prog.step st = { st with pc := 1 } := by
      rw [RAMProgram.step_of_getElem? hh (by simpa [hpc] using hget0), RAMInstr.exec_jlt]
      simp [hlt, hpc]
    have hrun_mid : ∀ k ≤ t, prog.run (k + 1) st = (bFalse.run k st).shiftPC 1 := by
      intro k hk
      rw [RAMProgram.run_succ', hs0]
      exact run_of_embeddedAt_shiftPC_zero hemb hpc
        (fun j hj ↦ hin j (lt_of_lt_of_le hj hk))
    have hAtJmp : prog.run (t + 1) st = st'.shiftPC 1 := by
      rw [hrun_mid t le_rfl, hrun]
    have hlookup : prog[1 + bFalse.length]? =
        some (.jmp (bFalse.length + 2 + bTrue.length)) := by
      have hlen : (([RAMInstr.jlt a b (bFalse.length + 2)] : RAMProgram) ++
          bFalse.relocate 1).length = 1 + bFalse.length := by simp; omega
      simp only [prog, ifRegLtProg, List.append_assoc]
      rw [← List.append_assoc ([RAMInstr.jlt a b (bFalse.length + 2)]), ← hlen]
      simp
    have hlast : prog.run (t + 2) st = { st' with pc := bFalse.length + 2 + bTrue.length } := by
      rw [RAMProgram.run_succ, hAtJmp, RAMProgram.step_of_getElem?
        (by simp [RAMState.shiftPC_halted, hh'])
        (by simpa [RAMState.shiftPC_pc, hpc', Nat.add_comm] using hlookup),
        RAMInstr.exec_jmp]
      ext <;> simp [RAMState.shiftPC_reg, RAMState.shiftPC_mem, RAMState.shiftPC_halted]
      omega
    refine ⟨{ st' with pc := bFalse.length + 2 + bTrue.length },
      ⟨t + 2, by omega, fun s hs ↦ ?_, hlast, ?_, ?_⟩, ?_⟩
    · cases s with
      | zero =>
        rw [RAMProgram.run_zero]
        exact ⟨hh, by simp [hpc, length_ifRegLtProg]⟩
      | succ k =>
        by_cases hk : k ≤ t
        · rw [hrun_mid k hk]
          by_cases hlt' : k < t
          · have hink := hin k hlt'
            refine ⟨by simp [RAMState.shiftPC_halted, hink.1], ?_⟩
            simp only [RAMState.shiftPC_pc, length_ifRegLtProg]
            omega
          · obtain rfl : k = t := by omega
            rw [hrun]
            refine ⟨by simp [RAMState.shiftPC_halted, hh'], ?_⟩
            simp only [RAMState.shiftPC_pc, length_ifRegLtProg, hpc']
            omega
        · omega
    · simp [length_ifRegLtProg]; omega
    · simp [hh']
    · simpa using hp

/-- Loop `while reg[rIdx] ≠ reg[rBound] do body`. -/
@[expose] def forLtProg (rIdx rBound : ℕ) (body : RAMProgram) : RAMProgram :=
  [.jeq rIdx rBound (body.length + 2)] ++ body.relocate 1 ++ [.jmp 0]

lemma forLtProg_def (rIdx rBound : ℕ) (body : RAMProgram) :
    forLtProg rIdx rBound body =
      [.jeq rIdx rBound (body.length + 2)] ++ body.relocate 1 ++ [.jmp 0] := by
  rfl

@[simp]
lemma length_forLtProg (rIdx rBound : ℕ) (body : RAMProgram) :
    (forLtProg rIdx rBound body).length = body.length + 2 := by
  simp [forLtProg]

private lemma jumpBack_zero {prog : RAMProgram} {st st' : RAMState} {t base : ℕ}
    (hmid : prog.run (t + 1) st = st'.shiftPC base)
    (hh' : st'.halted = false)
    (hlookup : prog[st'.pc + base]? = some (.jmp 0)) :
    prog.run (t + 2) st = { st' with pc := 0 } := by
  rw [RAMProgram.run_succ, hmid, RAMProgram.step_of_getElem?
    (by simp [RAMState.shiftPC_halted, hh'])
    (by simpa [RAMState.shiftPC_pc, Nat.add_comm] using hlookup),
    RAMInstr.exec_jmp]
  ext <;> simp [RAMState.shiftPC_reg, RAMState.shiftPC_mem, RAMState.shiftPC_halted]

lemma forLt_exitsWithin {rIdx rBound : ℕ} {body : RAMProgram} {B T_body : ℕ}
    (Inv : ℕ → RAMState → Prop)
    (hstep : ∀ i < B, ∀ st, st.pc = 0 → st.halted = false →
      st.reg rIdx = i → st.reg rBound = B → Inv i st →
      ∃ st', ExitsWithin body st st' T_body ∧
        st'.reg rIdx = i + 1 ∧ st'.reg rBound = B ∧ Inv (i + 1) { st' with pc := 0 }) :
    ∀ m i st, i + m = B → st.pc = 0 → st.halted = false →
      st.reg rIdx = i → st.reg rBound = B → Inv i st →
      ∃ st_end, ExitsWithin (forLtProg rIdx rBound body) st st_end (m * (T_body + 2) + 1) ∧
        st_end.reg rIdx = B ∧ st_end.reg rBound = B ∧ Inv B { st_end with pc := 0 } := by
  let prog := forLtProg rIdx rBound body
  have hget0 : prog[0]? = some (RAMInstr.jeq rIdx rBound (body.length + 2)) := by
    simp [prog, forLtProg]
  intro m
  induction m with
  | zero =>
    intro i st hm hpc hh hi hB hinv
    obtain rfl : i = B := by omega
    have hs0 : prog.step st = { st with pc := body.length + 2 } := by
      rw [RAMProgram.step_of_getElem? hh (by simpa [hpc] using hget0), RAMInstr.exec_jeq]
      simp [hi, hB]
    have hst0 : { st with pc := 0 } = st := by ext <;> simp [hpc]
    refine ⟨{ st with pc := body.length + 2 }, ⟨1, by omega, fun s hs ↦ ?_, ?_, ?_, ?_⟩,
      by simpa using hi, by simpa using hB, by rwa [hst0]⟩
    · obtain rfl : s = 0 := by omega
      rw [RAMProgram.run_zero]
      exact ⟨hh, by simp [hpc, length_forLtProg]⟩
    · rw [RAMProgram.run_succ, RAMProgram.run_zero, hs0]
    · simp [length_forLtProg]
    · simp [hh]
  | succ m ih =>
    intro i st hm hpc hh hi hB hinv
    have hiB : i < B := by omega
    rcases hstep i hiB st hpc hh hi hB hinv with
      ⟨st', ⟨t, htT, hin, hrun, hpc', hh'⟩, hi', hB', hinv'⟩
    have hemb : prog.EmbeddedAt 1 body := by
      have h := RAMProgram.embeddedAt_append_relocate
        ([RAMInstr.jeq rIdx rBound (body.length + 2)]) body [.jmp 0]
      simpa [prog, forLtProg, List.append_assoc] using h
    have hs0 : prog.step st = { st with pc := 1 } := by
      rw [RAMProgram.step_of_getElem? hh (by simpa [hpc] using hget0), RAMInstr.exec_jeq]
      simp [hi, hB, show i ≠ B by omega, hpc]
    have hrun_mid : ∀ k ≤ t, prog.run (k + 1) st = (body.run k st).shiftPC 1 := by
      intro k hk
      rw [RAMProgram.run_succ', hs0]
      exact run_of_embeddedAt_shiftPC_zero hemb hpc
        (fun j hj ↦ hin j (lt_of_lt_of_le hj hk))
    have hlookup : prog[1 + body.length]? = some (.jmp 0) := by
      have hlen : (([RAMInstr.jeq rIdx rBound (body.length + 2)] : RAMProgram) ++
          body.relocate 1).length = 1 + body.length := by simp; omega
      simp only [prog, forLtProg]
      rw [← hlen]
      simp
    have hBack : prog.run (t + 2) st = { st' with pc := 0 } :=
      jumpBack_zero (by rw [hrun_mid t le_rfl, hrun]) hh'
        (by simpa [hpc', Nat.add_comm] using hlookup)
    rcases ih (i + 1) { st' with pc := 0 } (by omega) rfl hh' hi' hB' hinv' with
      ⟨st_end, ⟨t_rest, ht_rest, hin_rest, hrun_rest, hpc_end, hh_end⟩, he_i, he_B, he_inv⟩
    refine ⟨st_end, ⟨(t + 2) + t_rest, by rw [Nat.succ_mul]; omega, fun s hs ↦ ?_, ?_,
      hpc_end, hh_end⟩, he_i, he_B, he_inv⟩
    · by_cases hs1 : s < t + 2
      · cases s with
        | zero =>
          rw [RAMProgram.run_zero]
          exact ⟨hh, by simp [hpc, length_forLtProg]⟩
        | succ k =>
          rw [hrun_mid k (by omega)]
          by_cases hlt : k < t
          · have hink := hin k hlt
            refine ⟨by simp [RAMState.shiftPC_halted, hink.1], ?_⟩
            simp only [RAMState.shiftPC_pc, length_forLtProg]
            omega
          · obtain rfl : k = t := by omega
            rw [hrun]
            refine ⟨by simp [RAMState.shiftPC_halted, hh'], ?_⟩
            simp only [RAMState.shiftPC_pc, length_forLtProg, hpc']
            omega
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hs1)
        rw [RAMProgram.run_add, hBack]
        exact hin_rest k (by omega)
    · rw [RAMProgram.run_add, hBack, hrun_rest]

/-- Bounded loop `for rIdx := 0 to rBound - 1 do body`. -/
@[expose] def forRangeProg (rIdx rBound : ℕ) (body : RAMProgram) : RAMProgram :=
  RAMProgram.seq [RAMInstr.loadConst rIdx 0]
    (forLtProg rIdx rBound (RAMProgram.seq body [.addConst rIdx rIdx 1]))

lemma forRangeProg_def (rIdx rBound : ℕ) (body : RAMProgram) :
    forRangeProg rIdx rBound body =
      RAMProgram.seq [RAMInstr.loadConst rIdx 0]
        (forLtProg rIdx rBound (RAMProgram.seq body [.addConst rIdx rIdx 1])) := by
  rfl

lemma forRange_exitsWithin {rIdx rBound : ℕ} (hne : rIdx ≠ rBound)
    {body : RAMProgram} {B T_body : ℕ}
    (Inv : ℕ → RAMState → Prop)
    (st : RAMState) (hpc : st.pc = 0) (hh : st.halted = false)
    (hB : st.reg rBound = B) (hinv0 : Inv 0 { st with reg := Function.update st.reg rIdx 0 })
    (hstep : ∀ i < B, ∀ s, s.pc = 0 → s.halted = false →
      s.reg rIdx = i → s.reg rBound = B → Inv i s →
      ∃ s', ExitsWithin body s s' T_body ∧
        s'.reg rIdx = i ∧ s'.reg rBound = B ∧ Inv (i + 1) { s' with pc := 0 })
    (hidx_irrel : ∀ k s v, Inv k s → Inv k { s with reg := Function.update s.reg rIdx v }) :
    ∃ st_end, ExitsWithin (forRangeProg rIdx rBound body) st st_end (B * (T_body + 3) + 2) ∧
      st_end.reg rIdx = B ∧ st_end.reg rBound = B ∧ Inv B { st_end with pc := 0 } := by
  let st1 := (RAMInstr.loadConst rIdx 0).exec st
  have h1 : ExitsWithin [RAMInstr.loadConst rIdx 0] st st1 1 :=
    exitsWithin_instr (.loadConst rIdx 0) st hpc hh
      ⟨by simp [RAMInstr.exec_loadConst, hpc], by simp [RAMInstr.exec_loadConst, hh]⟩
  have hst1_pc : ({ st1 with pc := 0 } : RAMState).pc = 0 := rfl
  have hst1_hh : ({ st1 with pc := 0 } : RAMState).halted = false := by
    simp [st1, RAMInstr.exec_loadConst, hh]
  have hst1_idx : ({ st1 with pc := 0 } : RAMState).reg rIdx = 0 := by
    simp [st1, RAMInstr.exec_loadConst]
  have hst1_B : ({ st1 with pc := 0 } : RAMState).reg rBound = B := by
    simp [st1, RAMInstr.exec_loadConst, Function.update_of_ne hne.symm, hB]
  have hst1_inv : Inv 0 { st1 with pc := 0 } := by
    simpa [st1, RAMInstr.exec_loadConst, hpc] using hinv0
  have hloopStep : ∀ i < B, ∀ s, s.pc = 0 → s.halted = false →
      s.reg rIdx = i → s.reg rBound = B → Inv i s →
      ∃ s', ExitsWithin (body.seq [.addConst rIdx rIdx 1]) s s' (T_body + 1) ∧
        s'.reg rIdx = i + 1 ∧ s'.reg rBound = B ∧ Inv (i + 1) { s' with pc := 0 } := by
    intro i hi s hspc shh sidx sB sinv
    rcases hstep i hi s hspc shh sidx sB sinv with ⟨s', hex, hs'idx, hs'B, hs'inv⟩
    have hs'_hh : s'.halted = false := by rcases hex with ⟨_, _, _, _, _, h⟩; exact h
    let s'' := (RAMInstr.addConst rIdx rIdx 1).exec { s' with pc := 0 }
    have hex2 : ExitsWithin [.addConst rIdx rIdx 1] { s' with pc := 0 } s'' 1 :=
      exitsWithin_instr (.addConst rIdx rIdx 1) { s' with pc := 0 } rfl hs'_hh
        ⟨by simp [RAMInstr.exec_addConst], by simp [RAMInstr.exec_addConst, hs'_hh]⟩
    refine ⟨s''.shiftPC body.length, exitsWithin_seq hex hex2, ?_, ?_, ?_⟩
    · simp [RAMState.shiftPC_reg, s'', RAMInstr.exec_addConst, hs'idx]
    · simp [RAMState.shiftPC_reg, s'', RAMInstr.exec_addConst,
        Function.update_of_ne hne.symm, hs'B]
    · have hupd := hidx_irrel (i + 1) { s' with pc := 0 } (i + 1) hs'inv
      simpa [shiftPC_with_pc_zero, s'', RAMInstr.exec_addConst, hs'idx] using hupd
  rcases forLt_exitsWithin Inv hloopStep B 0 { st1 with pc := 0 } (by omega)
    hst1_pc hst1_hh hst1_idx hst1_B hst1_inv with ⟨st2, hex2, he2_idx, he2_B, he2_inv⟩
  refine ⟨st2.shiftPC ([RAMInstr.loadConst rIdx 0] : RAMProgram).length, ?_, ?_, ?_, ?_⟩
  · have hbound : 1 + (B * (T_body + 1 + 2) + 1) ≤ B * (T_body + 3) + 2 := by
      rw [show T_body + 1 + 2 = T_body + 3 from by omega]
      omega
    rw [forRangeProg_def]
    exact exitsWithin_mono hbound (exitsWithin_seq h1 hex2)
  · simpa [RAMState.shiftPC_reg] using he2_idx
  · simpa [RAMState.shiftPC_reg] using he2_B
  · simpa [shiftPC_with_pc_zero] using he2_inv

/-- Total step budget for `m` iterations of a `forLtProg` starting at index `start` with
per-iteration body budget `T i`. -/
@[expose] def sumCost (T : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => T start + 2 + sumCost T (start + 1) m

lemma sumCost_zero (T : ℕ → ℕ) (start : ℕ) : sumCost T start 0 = 0 := by simp [sumCost]

lemma sumCost_succ (T : ℕ → ℕ) (start m : ℕ) :
    sumCost T start (m + 1) = T start + 2 + sumCost T (start + 1) m := by simp [sumCost]

lemma sumCost_le_const (T : ℕ → ℕ) (C start m : ℕ) (hT : ∀ i, T i ≤ C) :
    sumCost T start m ≤ m * (C + 2) := by
  induction m generalizing start with
  | zero => simp [sumCost]
  | succ m ih =>
    have h1 := hT start
    have h2 := ih (start + 1)
    simp only [sumCost, Nat.succ_mul]
    omega

lemma forLt_exitsWithin_cost {rIdx rBound : ℕ} {body : RAMProgram} {B : ℕ}
    {T : ℕ → ℕ} (Inv : ℕ → RAMState → Prop)
    (hstep : ∀ i < B, ∀ st, st.pc = 0 → st.halted = false →
      st.reg rIdx = i → st.reg rBound = B → Inv i st →
      ∃ st', ExitsWithin body st st' (T i) ∧
        st'.reg rIdx = i + 1 ∧ st'.reg rBound = B ∧ Inv (i + 1) { st' with pc := 0 }) :
    ∀ m i st, i + m = B → st.pc = 0 → st.halted = false →
      st.reg rIdx = i → st.reg rBound = B → Inv i st →
      ∃ st_end, ExitsWithin (forLtProg rIdx rBound body) st st_end (sumCost T i m + 1) ∧
        st_end.reg rIdx = B ∧ st_end.reg rBound = B ∧ Inv B { st_end with pc := 0 } := by
  let prog := forLtProg rIdx rBound body
  have hget0 : prog[0]? = some (RAMInstr.jeq rIdx rBound (body.length + 2)) := by
    simp [prog, forLtProg]
  intro m
  induction m with
  | zero =>
    intro i st hm hpc hh hi hB hinv
    obtain rfl : i = B := by omega
    have hs0 : prog.step st = { st with pc := body.length + 2 } := by
      rw [RAMProgram.step_of_getElem? hh (by simpa [hpc] using hget0), RAMInstr.exec_jeq]
      simp [hi, hB]
    have hst0 : { st with pc := 0 } = st := by ext <;> simp [hpc]
    refine ⟨{ st with pc := body.length + 2 }, ⟨1, by simp [sumCost], fun s hs ↦ ?_, ?_, ?_, ?_⟩,
      by simpa using hi, by simpa using hB, by rwa [hst0]⟩
    · obtain rfl : s = 0 := by omega
      rw [RAMProgram.run_zero]
      exact ⟨hh, by simp [hpc, length_forLtProg]⟩
    · rw [RAMProgram.run_succ, RAMProgram.run_zero, hs0]
    · simp [length_forLtProg]
    · simp [hh]
  | succ m ih =>
    intro i st hm hpc hh hi hB hinv
    have hiB : i < B := by omega
    rcases hstep i hiB st hpc hh hi hB hinv with
      ⟨st', ⟨t, htT, hin, hrun, hpc', hh'⟩, hi', hB', hinv'⟩
    have hemb : prog.EmbeddedAt 1 body := by
      have h := RAMProgram.embeddedAt_append_relocate
        ([RAMInstr.jeq rIdx rBound (body.length + 2)]) body [.jmp 0]
      simpa [prog, forLtProg, List.append_assoc] using h
    have hs0 : prog.step st = { st with pc := 1 } := by
      rw [RAMProgram.step_of_getElem? hh (by simpa [hpc] using hget0), RAMInstr.exec_jeq]
      simp [hi, hB, show i ≠ B by omega, hpc]
    have hrun_mid : ∀ k ≤ t, prog.run (k + 1) st = (body.run k st).shiftPC 1 := by
      intro k hk
      rw [RAMProgram.run_succ', hs0]
      exact run_of_embeddedAt_shiftPC_zero hemb hpc
        (fun j hj ↦ hin j (lt_of_lt_of_le hj hk))
    have hlookup : prog[1 + body.length]? = some (.jmp 0) := by
      have hlen : (([RAMInstr.jeq rIdx rBound (body.length + 2)] : RAMProgram) ++
          body.relocate 1).length = 1 + body.length := by simp; omega
      simp only [prog, forLtProg]
      rw [← hlen]
      simp
    have hBack : prog.run (t + 2) st = { st' with pc := 0 } :=
      jumpBack_zero (by rw [hrun_mid t le_rfl, hrun]) hh'
        (by simpa [hpc', Nat.add_comm] using hlookup)
    rcases ih (i + 1) { st' with pc := 0 } (by omega) rfl hh' hi' hB' hinv' with
      ⟨st_end, ⟨t_rest, ht_rest, hin_rest, hrun_rest, hpc_end, hh_end⟩, he_i, he_B, he_inv⟩
    refine ⟨st_end, ⟨(t + 2) + t_rest, by simp only [sumCost]; omega, fun s hs ↦ ?_, ?_,
      hpc_end, hh_end⟩, he_i, he_B, he_inv⟩
    · by_cases hs1 : s < t + 2
      · cases s with
        | zero =>
          rw [RAMProgram.run_zero]
          exact ⟨hh, by simp [hpc, length_forLtProg]⟩
        | succ k =>
          rw [hrun_mid k (by omega)]
          by_cases hlt : k < t
          · have hink := hin k hlt
            refine ⟨by simp [RAMState.shiftPC_halted, hink.1], ?_⟩
            simp only [RAMState.shiftPC_pc, length_forLtProg]
            omega
          · obtain rfl : k = t := by omega
            rw [hrun]
            refine ⟨by simp [RAMState.shiftPC_halted, hh'], ?_⟩
            simp only [RAMState.shiftPC_pc, length_forLtProg, hpc']
            omega
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hs1)
        rw [RAMProgram.run_add, hBack]
        exact hin_rest k (by omega)
    · rw [RAMProgram.run_add, hBack, hrun_rest]

lemma forRange_exitsWithin_cost {rIdx rBound : ℕ} (hne : rIdx ≠ rBound)
    {body : RAMProgram} {B : ℕ} {T : ℕ → ℕ} (Inv : ℕ → RAMState → Prop)
    (st : RAMState) (hpc : st.pc = 0) (hh : st.halted = false)
    (hB : st.reg rBound = B) (hinv0 : Inv 0 { st with reg := Function.update st.reg rIdx 0 })
    (hstep : ∀ i < B, ∀ s, s.pc = 0 → s.halted = false →
      s.reg rIdx = i → s.reg rBound = B → Inv i s →
      ∃ s', ExitsWithin body s s' (T i) ∧
        s'.reg rIdx = i ∧ s'.reg rBound = B ∧ Inv (i + 1) { s' with pc := 0 })
    (hidx_irrel : ∀ k s v, Inv k s → Inv k { s with reg := Function.update s.reg rIdx v }) :
    ∃ st_end, ExitsWithin (forRangeProg rIdx rBound body) st st_end
        (sumCost (fun i ↦ T i + 1) 0 B + 2) ∧
      st_end.reg rIdx = B ∧ st_end.reg rBound = B ∧ Inv B { st_end with pc := 0 } := by
  let st1 := (RAMInstr.loadConst rIdx 0).exec st
  have h1 : ExitsWithin [RAMInstr.loadConst rIdx 0] st st1 1 :=
    exitsWithin_instr (.loadConst rIdx 0) st hpc hh
      ⟨by simp [RAMInstr.exec_loadConst, hpc], by simp [RAMInstr.exec_loadConst, hh]⟩
  have hst1_pc : ({ st1 with pc := 0 } : RAMState).pc = 0 := rfl
  have hst1_hh : ({ st1 with pc := 0 } : RAMState).halted = false := by
    simp [st1, RAMInstr.exec_loadConst, hh]
  have hst1_idx : ({ st1 with pc := 0 } : RAMState).reg rIdx = 0 := by
    simp [st1, RAMInstr.exec_loadConst]
  have hst1_B : ({ st1 with pc := 0 } : RAMState).reg rBound = B := by
    simp [st1, RAMInstr.exec_loadConst, Function.update_of_ne hne.symm, hB]
  have hst1_inv : Inv 0 { st1 with pc := 0 } := by
    simpa [st1, RAMInstr.exec_loadConst, hpc] using hinv0
  have hloopStep : ∀ i < B, ∀ s, s.pc = 0 → s.halted = false →
      s.reg rIdx = i → s.reg rBound = B → Inv i s →
      ∃ s', ExitsWithin (body.seq [.addConst rIdx rIdx 1]) s s' (T i + 1) ∧
        s'.reg rIdx = i + 1 ∧ s'.reg rBound = B ∧ Inv (i + 1) { s' with pc := 0 } := by
    intro i hi s hspc shh sidx sB sinv
    rcases hstep i hi s hspc shh sidx sB sinv with ⟨s', hex, hs'idx, hs'B, hs'inv⟩
    have hs'_hh : s'.halted = false := by rcases hex with ⟨_, _, _, _, _, h⟩; exact h
    let s'' := (RAMInstr.addConst rIdx rIdx 1).exec { s' with pc := 0 }
    have hex2 : ExitsWithin [.addConst rIdx rIdx 1] { s' with pc := 0 } s'' 1 :=
      exitsWithin_instr (.addConst rIdx rIdx 1) { s' with pc := 0 } rfl hs'_hh
        ⟨by simp [RAMInstr.exec_addConst], by simp [RAMInstr.exec_addConst, hs'_hh]⟩
    refine ⟨s''.shiftPC body.length, exitsWithin_seq hex hex2, ?_, ?_, ?_⟩
    · simp [RAMState.shiftPC_reg, s'', RAMInstr.exec_addConst, hs'idx]
    · simp [RAMState.shiftPC_reg, s'', RAMInstr.exec_addConst,
        Function.update_of_ne hne.symm, hs'B]
    · have hupd := hidx_irrel (i + 1) { s' with pc := 0 } (i + 1) hs'inv
      simpa [shiftPC_with_pc_zero, s'', RAMInstr.exec_addConst, hs'idx] using hupd
  rcases forLt_exitsWithin_cost Inv hloopStep B 0 { st1 with pc := 0 } (by omega)
    hst1_pc hst1_hh hst1_idx hst1_B hst1_inv with ⟨st2, hex2, he2_idx, he2_B, he2_inv⟩
  refine ⟨st2.shiftPC ([RAMInstr.loadConst rIdx 0] : RAMProgram).length, ?_, ?_, ?_, ?_⟩
  · rw [forRangeProg_def]
    exact exitsWithin_mono (by omega) (exitsWithin_seq h1 hex2)
  · simpa [RAMState.shiftPC_reg] using he2_idx
  · simpa [RAMState.shiftPC_reg] using he2_B
  · simpa [shiftPC_with_pc_zero] using he2_inv

/-- Loop `while reg[rA] < reg[rB] do body`. -/
@[expose] def whileLtProg (rA rB : ℕ) (body : RAMProgram) : RAMProgram :=
  [.jlt rA rB 2, .jmp (body.length + 3)] ++ body.relocate 2 ++ [.jmp 0]

lemma whileLtProg_def (rA rB : ℕ) (body : RAMProgram) :
    whileLtProg rA rB body =
      [.jlt rA rB 2, .jmp (body.length + 3)] ++ body.relocate 2 ++ [.jmp 0] := by
  rfl

@[simp]
lemma length_whileLtProg (rA rB : ℕ) (body : RAMProgram) :
    (whileLtProg rA rB body).length = body.length + 3 := by
  simp [whileLtProg]

lemma whileLt_exitsWithin {rA rB : ℕ} {body : RAMProgram} {T_body : ℕ}
    (Inv : ℕ → RAMState → Prop)
    (hstep : ∀ m st, st.pc = 0 → st.halted = false →
      st.reg rA < st.reg rB → Inv (m + 1) st →
      ∃ st', ExitsWithin body st st' T_body ∧ Inv m { st' with pc := 0 })
    (hlt_succ : ∀ m st, Inv (m + 1) st → st.reg rA < st.reg rB)
    (hd : ∀ st, Inv 0 st → ¬ st.reg rA < st.reg rB) :
    ∀ m st, st.pc = 0 → st.halted = false → Inv m st →
      ∃ st_end, ExitsWithin (whileLtProg rA rB body) st st_end (m * (T_body + 3) + 2) ∧
        Inv 0 { st_end with pc := 0 } := by
  let prog := whileLtProg rA rB body
  have hget0 : prog[0]? = some (RAMInstr.jlt rA rB 2) := by simp [prog, whileLtProg]
  have hget1 : prog[1]? = some (RAMInstr.jmp (body.length + 3)) := by simp [prog, whileLtProg]
  intro m
  induction m with
  | zero =>
    intro st hpc hh hinv
    have hnot := hd st hinv
    have hs0 : prog.step st = { st with pc := 1 } := by
      rw [RAMProgram.step_of_getElem? hh (by simpa [hpc] using hget0), RAMInstr.exec_jlt]
      simp [hnot, hpc]
    have hs1 : prog.step (prog.step st) = { st with pc := body.length + 3 } := by
      rw [hs0, RAMProgram.step_of_getElem? (st := { st with pc := 1 }) hh (by simpa using hget1),
        RAMInstr.exec_jmp]
    have hst0 : { st with pc := 0 } = st := by ext <;> simp [hpc]
    refine ⟨{ st with pc := body.length + 3 }, ⟨2, by omega, fun s hs ↦ ?_, ?_, ?_, ?_⟩,
      by rwa [hst0]⟩
    · match s with
      | 0 =>
        rw [RAMProgram.run_zero]
        exact ⟨hh, by simp [hpc, length_whileLtProg]⟩
      | 1 =>
        rw [RAMProgram.run_succ, RAMProgram.run_zero, hs0]
        exact ⟨hh, by simp [length_whileLtProg]⟩
      | _ + 2 => omega
    · rw [RAMProgram.run_succ, RAMProgram.run_succ, RAMProgram.run_zero, hs1]
    · simp [length_whileLtProg]
    · simp [hh]
  | succ m ih =>
    intro st hpc hh hinv
    have hlt : st.reg rA < st.reg rB := hlt_succ m st hinv
    rcases hstep m st hpc hh hlt hinv with ⟨st', ⟨t, htT, hin, hrun, hpc', hh'⟩, hinv'⟩
    have hemb : prog.EmbeddedAt 2 body := by
      have h := RAMProgram.embeddedAt_append_relocate
        ([RAMInstr.jlt rA rB 2, RAMInstr.jmp (body.length + 3)]) body [.jmp 0]
      simpa [prog, whileLtProg, List.append_assoc] using h
    have hs0 : prog.step st = { st with pc := 2 } := by
      rw [RAMProgram.step_of_getElem? hh (by simpa [hpc] using hget0), RAMInstr.exec_jlt]
      simp [hlt]
    have hrun_mid : ∀ k ≤ t, prog.run (k + 1) st = (body.run k st).shiftPC 2 := by
      intro k hk
      rw [RAMProgram.run_succ', hs0]
      exact run_of_embeddedAt_shiftPC_zero hemb hpc
        (fun j hj ↦ hin j (lt_of_lt_of_le hj hk))
    have hlookup : prog[2 + body.length]? = some (.jmp 0) := by
      have hlen : (([RAMInstr.jlt rA rB 2, RAMInstr.jmp (body.length + 3)] : RAMProgram) ++
          body.relocate 2).length = 2 + body.length := by simp; omega
      simp only [prog, whileLtProg]
      rw [← hlen]
      simp
    have hBack : prog.run (t + 2) st = { st' with pc := 0 } :=
      jumpBack_zero (by rw [hrun_mid t le_rfl, hrun]) hh'
        (by simpa [hpc', Nat.add_comm] using hlookup)
    rcases ih { st' with pc := 0 } rfl hh' hinv' with
      ⟨st_end, ⟨t_rest, ht_rest, hin_rest, hrun_rest, hpc_end, hh_end⟩, he_inv⟩
    refine ⟨st_end, ⟨(t + 2) + t_rest, by rw [Nat.succ_mul]; omega, fun s hs ↦ ?_, ?_,
      hpc_end, hh_end⟩, he_inv⟩
    · by_cases hs1 : s < t + 2
      · cases s with
        | zero =>
          rw [RAMProgram.run_zero]
          exact ⟨hh, by simp [hpc, length_whileLtProg]⟩
        | succ k =>
          rw [hrun_mid k (by omega)]
          by_cases hlt' : k < t
          · have hink := hin k hlt'
            refine ⟨by simp [RAMState.shiftPC_halted, hink.1], ?_⟩
            simp only [RAMState.shiftPC_pc, length_whileLtProg]
            omega
          · obtain rfl : k = t := by omega
            rw [hrun]
            refine ⟨by simp [RAMState.shiftPC_halted, hh'], ?_⟩
            simp only [RAMState.shiftPC_pc, length_whileLtProg, hpc']
            omega
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hs1)
        rw [RAMProgram.run_add, hBack]
        exact hin_rest k (by omega)
    · rw [RAMProgram.run_add, hBack, hrun_rest]

lemma halt_of_exitsWithin {body : RAMProgram} {st₀ st' : RAMState} {T : ℕ}
    (h : ExitsWithin body st₀ st' T) :
    (body.seq [.halt]).HaltsIn st₀ (T + 1) ∧
      (body.seq [.halt]).evalOutput st₀ = st'.reg 0 := by
  rcases h with ⟨t, ht, hin, hrun, hpc, hh⟩
  have h1halt : RAMProgram.run ([RAMInstr.halt] : RAMProgram) 1 { st' with pc := 0 } =
      { st' with pc := 0, halted := true } := by
    rw [RAMProgram.run_succ, RAMProgram.run_zero,
      RAMProgram.step_of_getElem? (st := { st' with pc := 0 }) hh (by rfl), RAMInstr.exec_halt]
  have hhalt : (body.seq [.halt]).HaltsIn st₀ (t + 1) := by
    rw [RAMProgram.haltsIn_iff]
    have hex : (body.seq [.halt]).run (t + 1) st₀ =
        (RAMProgram.run ([RAMInstr.halt] : RAMProgram) 1 { st' with pc := 0 }).shiftPC
          body.length :=
      RAMProgram.seq_run_exit hin hrun hpc
        (fun j hj ↦ by
          obtain rfl : j = 0 := by simp at hj; omega
          rw [RAMProgram.run_zero]
          exact ⟨hh, by simp⟩) rfl
    rw [hex, h1halt]
    simp [RAMState.shiftPC_halted]
  refine ⟨hhalt.mono (by omega), ?_⟩
  rw [RAMProgram.evalOutput_eq_of_haltsIn hhalt]
  have hex : (body.seq [.halt]).run (t + 1) st₀ =
      (RAMProgram.run ([RAMInstr.halt] : RAMProgram) 1 { st' with pc := 0 }).shiftPC
        body.length :=
    RAMProgram.seq_run_exit hin hrun hpc
      (fun j hj ↦ by
        obtain rfl : j = 0 := by simp at hj; omega
        rw [RAMProgram.run_zero]
        exact ⟨hh, by simp⟩) rfl
  rw [hex, h1halt]
  simp [RAMState.shiftPC_reg]

/-- Predicate that `instr` is a sequential non-jump, non-halt instruction. -/
@[expose] def IsLinearInstr : RAMInstr → Bool
  | .loadConst _ _ | .mov _ _ | .add _ _ _ | .addConst _ _ _ | .sub _ _ _ | .subConst _ _ _
  | .loadMem _ _ | .storeMem _ _ => true
  | _ => false

lemma IsLinearInstr_def (instr : RAMInstr) :
    IsLinearInstr instr =
      match instr with
      | .loadConst _ _ | .mov _ _ | .add _ _ _ | .addConst _ _ _ | .sub _ _ _
      | .subConst _ _ _ | .loadMem _ _ | .storeMem _ _ => true
      | _ => false := by
  cases instr; rfl

private lemma isLinearInstr_exec_pc {instr : RAMInstr} (hl : IsLinearInstr instr = true)
    (st : RAMState) : (instr.exec st).pc = st.pc + 1 := by
  cases instr using RAMInstr.cases <;>
    simp_all [IsLinearInstr, RAMInstr.exec_loadConst, RAMInstr.exec_mov, RAMInstr.exec_add,
      RAMInstr.exec_addConst, RAMInstr.exec_sub, RAMInstr.exec_subConst,
      RAMInstr.exec_loadMem, RAMInstr.exec_storeMem]

private lemma isLinearInstr_exec_halted {instr : RAMInstr} (hl : IsLinearInstr instr = true)
    (st : RAMState) : (instr.exec st).halted = st.halted := by
  cases instr using RAMInstr.cases <;>
    simp_all [IsLinearInstr, RAMInstr.exec_loadConst, RAMInstr.exec_mov, RAMInstr.exec_add,
      RAMInstr.exec_addConst, RAMInstr.exec_sub, RAMInstr.exec_subConst,
      RAMInstr.exec_loadMem, RAMInstr.exec_storeMem]

private lemma run_linear_append (pre post : RAMProgram)
    (hl : ∀ instr ∈ post, IsLinearInstr instr = true) :
    ∀ (st : RAMState), st.pc = pre.length → st.halted = false →
      (∀ s < post.length, ((pre ++ post).run s st).halted = false ∧
        ((pre ++ post).run s st).pc < (pre ++ post).length) ∧
      (pre ++ post).run post.length st = post.foldl (fun s i ↦ i.exec s) st ∧
      (post.foldl (fun s i ↦ i.exec s) st).pc = pre.length + post.length ∧
      (post.foldl (fun s i ↦ i.exec s) st).halted = false := by
  induction post generalizing pre with
  | nil =>
    intro st hpc hh
    exact ⟨fun _ hs ↦ by simp at hs, by simp [RAMProgram.run_zero], by simp [hpc], hh⟩
  | cons instr rest ih =>
    intro st hpc hh
    have hli : IsLinearInstr instr = true := hl instr (by simp)
    have hlrest : ∀ x ∈ rest, IsLinearInstr x = true := fun x hx ↦ hl x (by simp [hx])
    have hstep0 : (pre ++ instr :: rest).step st = instr.exec st := by
      have hget : (pre ++ instr :: rest)[st.pc]? = some instr := by simp [hpc]
      exact RAMProgram.step_of_getElem? hh hget
    let st1 := instr.exec st
    have hpc1 : st1.pc = (pre ++ [instr]).length := by
      simp [st1, isLinearInstr_exec_pc hli, hpc]
    have hh1 : st1.halted = false := by simp [st1, isLinearInstr_exec_halted hli, hh]
    have heqProg : pre ++ instr :: rest = (pre ++ [instr]) ++ rest := by simp
    rcases ih (pre ++ [instr]) hlrest st1 hpc1 hh1 with ⟨hin, hrun, hpc', hh'⟩
    rw [← heqProg] at hin hrun
    refine ⟨fun s hs ↦ ?_, ?_, ?_, hh'⟩
    · cases s with
      | zero =>
        rw [RAMProgram.run_zero]
        exact ⟨hh, by simp [hpc]⟩
      | succ k =>
        rw [RAMProgram.run_succ', hstep0]
        exact hin k (by simp at hs; omega)
    · rw [List.length_cons, RAMProgram.run_succ', hstep0, hrun]
      rfl
    · dsimp only [st1] at hpc'
      simp only [List.foldl_cons, List.length_cons, List.length_append, List.length_nil] at hpc' ⊢
      omega

lemma exitsWithin_linear_list (prog : RAMProgram)
    (hl : ∀ instr ∈ prog, IsLinearInstr instr = true)
    (st : RAMState) (hpc : st.pc = 0) (hh : st.halted = false) :
    ExitsWithin prog st (prog.foldl (fun s i ↦ i.exec s) st) prog.length := by
  have h := run_linear_append [] prog hl st (by simp [hpc]) hh
  exact ⟨prog.length, le_rfl, h.1, by simpa using h.2.1, by simpa using h.2.2.1, h.2.2.2⟩

end BlockCombinators

/-! ### 3. Registers and Table Representation Invariants -/

section TableInvariants

/-- Register holding `n ^ 2` (adjacency table size). -/
abbrev rN2 : ℕ := 1
/-- Register holding vertex count `n`. -/
abbrev rN : ℕ := 2
/-- Register holding base address of the distance/reachability table. -/
abbrev rDistBase : ℕ := 3
/-- Register holding base address of the winning-state table. -/
abbrev rWinBase : ℕ := 4
/-- Register holding base address of the robber-safe table. -/
abbrev rRobBase : ℕ := 5
/-- Register holding base address of the scratch/next-iteration table. -/
abbrev rNextBase : ℕ := 6
/-- Register holding the candidate capture radius `k`. -/
abbrev rK : ℕ := 7
/-- Register holding the win-check result flag (`0` or `1`). -/
abbrev rWinFlag : ℕ := 8
/-- Register holding outer loop index `i`. -/
abbrev rI : ℕ := 9
/-- Register holding inner loop index `j`. -/
abbrev rJ : ℕ := 10
/-- Register holding third loop index `w`. -/
abbrev rW : ℕ := 11
/-- Register holding row offset `i * n`. -/
abbrev rRowI : ℕ := 12
/-- Register holding row offset `j * n`. -/
abbrev rRowJ : ℕ := 13
/-- Register holding flat table index `idx`. -/
abbrev rIdx : ℕ := 14
/-- First scratch register. -/
abbrev rTmp1 : ℕ := 15
/-- Second scratch register. -/
abbrev rTmp2 : ℕ := 16
/-- Third scratch register. -/
abbrev rTmp3 : ℕ := 17
/-- General Boolean flag register. -/
abbrev rFlag : ℕ := 18
/-- Register holding retro-analysis round counter. -/
abbrev rRound : ℕ := 19
/-- Register holding distance threshold `min k n`. -/
abbrev rLimit : ℕ := 20
/-- Register holding the computed output answer. -/
abbrev rAns : ℕ := 21
/-- Register indicating whether the minimum winning `k` has been found. -/
abbrev rFound : ℕ := 22
/-- Register holding `n ^ 2` scratch value during setup. -/
abbrev rSq : ℕ := 23
/-- Register holding BFS step counter. -/
abbrev rStep : ℕ := 24
/-- Register holding graph connectivity flag (`0` or `1`). -/
abbrev rConnected : ℕ := 25
/-- Constant-zero register. -/
abbrev rZero : ℕ := 26

/-- Memory agreement with an `n × n` Boolean table `tbl` starting at address `base`. -/
@[expose] def MemTable (mem : ℕ → ℕ) (base n : ℕ) (tbl : List Bool) : Prop :=
  ∀ idx < n * n, mem (base + idx) = if tbl.getD idx false then 1 else 0

lemma MemTable_def (mem : ℕ → ℕ) (base n : ℕ) (tbl : List Bool) :
    MemTable mem base n tbl ↔
      ∀ idx < n * n, mem (base + idx) = if tbl.getD idx false then 1 else 0 := by
  rfl

lemma memTable_congr {mem₁ mem₂ : ℕ → ℕ} {base n : ℕ} {tbl : List Bool}
    (h : MemTable mem₁ base n tbl)
    (heq : ∀ idx < n * n, mem₂ (base + idx) = mem₁ (base + idx)) :
    MemTable mem₂ base n tbl :=
  fun idx hidx ↦ (heq idx hidx).trans (h idx hidx)

lemma memTable_congr_outside {mem₁ mem₂ : ℕ → ℕ} {base n lo hi : ℕ} {tbl : List Bool}
    (h : MemTable mem₁ base n tbl) (hdisj : base + n * n ≤ lo ∨ hi ≤ base)
    (heq : ∀ a, a < lo ∨ hi ≤ a → mem₂ a = mem₁ a) :
    MemTable mem₂ base n tbl := by
  intro idx hidx
  rw [heq (base + idx) (by rcases hdisj with h1 | h2 <;> [left; right] <;> omega)]
  exact h idx hidx

lemma idx_lt_sq {n i j : ℕ} (hi : i < n) (hj : j < n) : i * n + j < n * n := by
  have h1 : i * n + j < i * n + n := by omega
  have h2 : i * n + n = (i + 1) * n := by ring
  have h3 : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
  omega

lemma idx_div_mod {n i j : ℕ} (hj : j < n) :
    (i * n + j) / n = i ∧ (i * n + j) % n = j :=
  ⟨by rw [Nat.mul_comm i n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero],
   by rw [Nat.mul_comm i n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩

lemma getD_distZeroTable_iff {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (distZeroTable n).getD (i * n + j) false = true ↔ i = j := by
  rw [distZeroTable_def, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (idx_lt_sq hi hj)]
  simp [(idx_div_mod hj).1, (idx_div_mod hj).2]

lemma getD_bfsStepTable_iff {n i j : ℕ} (adj prev : List Bool) (hi : i < n) (hj : j < n) :
    (bfsStepTable n adj prev).getD (i * n + j) false = true ↔
      ∃ w < n, prev.getD (i * n + w) false = true ∧
        (w = j ∨ adj.getD (w * n + j) false = true) := by
  rw [bfsStepTable_def, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (idx_lt_sq hi hj)]
  simp only [Option.map_some, Option.getD_some, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    stepOrStayAt_def, adjAt_def, Bool.or_eq_true, decide_eq_true_eq]
  rw [(idx_div_mod hj).1, (idx_div_mod hj).2]

lemma getD_robSafeTable_iff {n c' r : ℕ} (adj distTbl curWin : List Bool)
    (hc' : c' < n) (hr : r < n) :
    (robSafeTable n adj distTbl curWin).getD (c' * n + r) false = true ↔
      distTbl.getD (c' * n + r) false = true ∨
        ∀ r' < n, (r = r' ∨ adj.getD (r * n + r') false = true) →
          curWin.getD (c' * n + r') false = true := by
  rw [robSafeTable_def, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (idx_lt_sq hc' hr)]
  simp only [Option.map_some, Option.getD_some, Bool.or_eq_true, List.all_eq_true,
    List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true, stepOrStayAt_def, adjAt_def]
  rw [(idx_div_mod hr).1, (idx_div_mod hr).2]
  constructor
  · rintro (hd | hall)
    · exact Or.inl hd
    · right
      intro r' hr' hstep
      rcases hall r' hr' with hnot | hwin
      · exfalso
        rcases hstep with rfl | hadj <;> simp_all
      · exact hwin
  · rintro (hd | hall)
    · exact Or.inl hd
    · right
      intro r' hr'
      by_cases hstep : (decide (r = r') || adj.getD (r * n + r') false) = true
      · exact Or.inr (hall r' hr' (by simpa [Bool.or_eq_true, decide_eq_true_eq] using hstep))
      · exact Or.inl (Bool.eq_false_iff.mpr hstep)

lemma getD_copWinNextTable_iff {n c r : ℕ} (adj curWin robSafe : List Bool)
    (hc : c < n) (hr : r < n) :
    (copWinNextTable n adj curWin robSafe).getD (c * n + r) false = true ↔
      curWin.getD (c * n + r) false = true ∨
        ∃ c' < n, (c = c' ∨ adj.getD (c * n + c') false = true) ∧
          robSafe.getD (c' * n + r) false = true := by
  rw [copWinNextTable_def, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (idx_lt_sq hc hr)]
  simp only [Option.map_some, Option.getD_some, Bool.or_eq_true, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, stepOrStayAt_def, adjAt_def, decide_eq_true_eq]
  rw [(idx_div_mod hr).1, (idx_div_mod hr).2]

lemma isConnectedAdj_eq_true_iff (n : ℕ) (adj : List Bool) :
    isConnectedAdj n adj = true ↔
      0 < n ∧ ∀ idx < n * n, (reachTable n adj (n - 1)).getD idx false = true := by
  rw [isConnectedAdj_def]
  simp [Bool.and_eq_true, List.all_eq_true, List.mem_range]

lemma isRadiusCaptureWinAdj_eq_true_iff (n : ℕ) (adj : List Bool) (k : ℕ) :
    isRadiusCaptureWinAdj n adj k = true ↔
      ∃ c₁ < n, ∀ r₁ < n, (winTable n adj k).getD (c₁ * n + r₁) false = true := by
  rw [isRadiusCaptureWinAdj_def]
  simp [List.any_eq_true, List.all_eq_true, List.mem_range]

end TableInvariants

end Papers.arxiv_2502_10136
