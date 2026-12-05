module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_54.PartialCompressionNP
public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
import CslibFrontier.Logics.Propositional.CNF.Compact.Relabel
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# `(3, 4)-SAT`, `coNP`-Hardness of `4-BP` Compression, and Corollary 5 (Prop 29, Cor 30 & Cor 5)

This module formalizes the remaining hardness results in Section 1.2.3 and Section 6 of
`lipics-itcs-2025-54`:

* **Proposition 29** (`ThreeSATFour`, `ThreeSATFour_npComplete`): `(3, 4)`-`SAT` is `NP`-complete.
* **Corollary 30** (`BPCompression`, `Read4BPConstantCompression`,
  `read4BPConstantCompression_coNPHard`, `bpCompression_coNPHard`): checking whether a total
  `4`-BP can be compressed to constant size (`nonSinkSize ≤ 0`) is `coNP`-hard.
* **Corollary 5** (`partialBPCompression_coNPHard`,
  `corollary5_partialBPCompression_np_and_coNP_hard`): partial BP compression `(arity, B, s)` over
  `{0, 1, *}` is both `NP`-hard and `coNP`-hard.
-/

namespace Papers.lipics_itcs_2025_54

open Cslib (BitString)
open Cslib.BranchingPrograms Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL
open Cslib.PartialMCSP Turing.MultiTapeTM ComputableInPolyTime

public section

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  change l[i]?.getD d = l[i]
  rw [List.getElem?_eq_getElem hi]
  rfl

private theorem list_getD_mem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d ∈ l := by
  rw [list_getD_eq_getElem l d hi]
  exact List.getElem_mem hi

/-! ### Proposition 29: `(3, 4)-SAT` is `NP`-Complete -/

/-- `(3, 4)-SAT`: satisfiable 3-CNF formulas in which every variable occurs at most 4 times. -/
@[expose] def ThreeSATFour : Set (CNF ℕ) :=
  {φ | (∀ c ∈ φ, c.length ≤ 3) ∧ (∀ v, φ.vars.count v ≤ 4) ∧ φ.Satisfiable}

namespace ThreeSATFour

/-- Polynomial-time verifier checking `(3, 4)`-CNF syntax and witness satisfaction. -/
@[expose] def verifier (x : CNF ℕ × List Bool) : Bool :=
  (x.1.all fun c => decide (c.length ≤ 3)) &&
    (x.1.vars.all fun v => decide (x.1.vars.count v ≤ 4)) && SAT.verifier x

theorem isVerifier : IsVerifier encCNF Polynomial.X verifier ThreeSATFour := by
  have he : ThreeSATFour = {φ | ((φ.all fun c => decide (c.length ≤ 3)) &&
      (φ.vars.all fun v => decide (φ.vars.count v ≤ 4))) = true ∧ φ ∈ SAT} := by
    ext φ
    simp only [ThreeSATFour, Set.mem_ofPred_eq, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, mem_SAT]
    refine ⟨fun ⟨hw, ho, hs⟩ => ⟨⟨hw, fun v _ => ho v⟩, hs⟩,
      fun ⟨⟨hw, ho⟩, hs⟩ => ⟨hw, fun v => ?_, hs⟩⟩
    by_cases hv : v ∈ φ.vars
    · exact ho v hv
    · simp [List.count_eq_zero.2 hv]
  rw [he]
  exact SAT.isVerifier.guard

@[fun_prop]
theorem computableInPolyTime_verifier :
    ComputableInPolyTime verifier (encPair encCNF encBits) encBool := by
  fun_prop [verifier]

theorem mem_NP : ThreeSATFour ∈ NP encCNF :=
  ⟨Polynomial.X, verifier, computableInPolyTime_verifier, isVerifier⟩

end ThreeSATFour

theorem mem_ThreeSATFour_toThreeSATThree_iff (φ : CNF ℕ) :
    toThreeSATThree φ ∈ ThreeSATFour ↔ φ ∈ ThreeSAT := by
  constructor
  · intro h
    have h' : toThreeSATThree φ ∈ ThreeSATThree := by
      have hw : toThreeSATThree φ =
          if φ.all (fun c => decide (c.length ≤ 3)) then
            φ.toThreeOccurrence.relabel ThreeSATThree.numberCopy
          else [[]] := rfl
      split_ifs at hw with hif
      · rw [hw] at h
        rw [hw]
        refine ⟨h.1, ?_, h.2.2⟩
        exact CNF.count_vars_relabel_le_of_injOn _ _ ThreeSATThree.numberCopy_injective.injOn
          (CNF.count_vars_toThreeOccurrence_le φ)
      · rw [hw] at h
        obtain ⟨_, _, σ, hσ⟩ := h
        simp [CNF.eval, Clause.eval] at hσ
    exact (mem_ThreeSATThree_toThreeSATThree_iff φ).mp h'
  · intro h
    have h' := (mem_ThreeSATThree_toThreeSATThree_iff φ).mpr h
    exact ⟨h'.1, fun v => (h'.2.1 v).trans (by omega), h'.2.2⟩

theorem ThreeSATFour_npHard : NPHard encCNF ThreeSATFour :=
  ThreeSAT_npHard.trans ⟨toThreeSATThree, computableInPolyTime_toThreeSATThree,
    fun φ => (mem_ThreeSATFour_toThreeSATThree_iff φ).symm⟩

/-- **Proposition 29**: `(3, 4)-SAT` is `NP`-complete. -/
theorem ThreeSATFour_npComplete : NPComplete encCNF ThreeSATFour :=
  ⟨ThreeSATFour.mem_NP, ThreeSATFour_npHard⟩

theorem ThreeSATFour_compl_coNPHard : coNPHard encCNF ThreeSATFourᶜ :=
  ThreeSATFour_npHard.compl

/-! ### Corollary 30 & Corollary 5: `coNP`-Hardness of Compressing `4-BP`s to Constant Size -/

/-- Total branching program compression (`(arity, B, s)`): whether `B.eval` can be computed by a BP
of non-sink size at most `s`. -/
@[expose] def BPCompression : Set BPCompressionInstance :=
  {x | ∃ B : BranchingProgram (Fin x.arity) Bool,
    nonSinkSize B ≤ x.threshold ∧ B.eval = x.program.eval}

/-- Constant-size (`threshold = 0`) compression of read-`4` total branching programs. -/
@[expose] def Read4BPConstantCompression : Set BPCompressionInstance :=
  {x | IsReadK 4 x.program ∧ x.threshold = 0 ∧ x ∈ BPCompression}

/-- Node `k < 2 + 3 * ψ.length` in the `(3,4)-SAT` complement `4-BP`. -/
@[expose] def cnfFalseNodeStep (m : ℕ) (ψ : CNF ℕ) (k : ℕ) : Bool × Bool × ℕ × ℕ × ℕ :=
  if k == 0 then (true, false, 0, 0, 0)
  else if k == 1 then (true, true, 0, 0, 0)
  else
    let i := (k - 2) / 3
    let j := (k - 2) % 3
    let c := ψ.getD i []
    let nextC := if i == 0 then 0 else 2 + 3 * (i - 1) + ((ψ.getD (i - 1) []).length - 1)
    if j < c.length && c.length ≤ 3 then
      let lit := c.getD j (0, false)
      if lit.1 < m then
        let failT := if j == 0 then 1 else k - 1
        (false, false, lit.1, (if !lit.2 then nextC else failT), (if lit.2 then nextC else failT))
      else (true, true, 0, 0, 0)
    else (true, true, 0, 0, 0)

theorem cnfFalseNodeStep_lt {m : ℕ} {ψ : CNF ℕ}
    (hw : ∀ c ∈ ψ, c.length ≤ 3) {k : ℕ} (hk : 2 ≤ k) :
    let step := cnfFalseNodeStep m ψ k
    step.1 = false → step.2.2.2.1 < k ∧ step.2.2.2.2 < k := by
  dsimp only [cnfFalseNodeStep]
  have h0 : (k == 0) = false := beq_false_of_ne (by omega)
  have h1 : (k == 1) = false := beq_false_of_ne (by omega)
  simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
  set i := (k - 2) / 3
  set j := (k - 2) % 3
  set c := ψ.getD i []
  set nextC := if i == 0 then 0 else 2 + 3 * (i - 1) + ((ψ.getD (i - 1) []).length - 1)
  set failT := if j == 0 then 1 else k - 1
  by_cases hjc : (j < c.length && c.length ≤ 3) = true
  · simp only [hjc, ↓reduceIte]
    by_cases hlit : (c.getD j (0, false)).1 < m
    · simp only [hlit, ↓reduceIte]
      intro _
      have hi_le : 2 + 3 * i ≤ k := by omega
      have hnext_lt : nextC < k := by
        dsimp only [nextC]
        split_ifs with hi0
        · omega
        · have hi_pos : 1 ≤ i := by
            by_contra hlt
            have hi_z : i = 0 := by omega
            simp [hi_z] at hi0
          have hc_prev_len : (ψ.getD (i - 1) []).length ≤ 3 := by
            by_cases hmem : i - 1 < ψ.length
            · exact hw _ (list_getD_mem ψ [] hmem)
            · have hnil : ψ.getD (i - 1) [] = [] := by
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (by omega : ψ.length ≤ i - 1)]
                rfl
              rw [hnil]; decide
          omega
      have hfail_lt : failT < k := by
        dsimp only [failT]; split_ifs <;> omega
      cases (c.getD j (0, false)).2 <;> exact ⟨‹_›, ‹_›⟩
    · intro h
      rw [ite_eq_right hlit] at h
      cases h
  · intro h; simp [hjc] at h

/-- Step function for `cnfFalseBP` verifying unsatisfiability of `ψ` on `k < 2 + 3 * ψ.length`. -/
@[expose] def cnfFalseStepFn (m : ℕ) (ψ : CNF ℕ) (hw : ∀ c ∈ ψ, c.length ≤ 3)
    (k : ℕ) (_hk : k < 2 + 3 * ψ.length) : BranchingProgram.Step (Fin m) Bool (Fin k) :=
  if _hk2 : k < 2 then
    if k == 0 then .sink false else .sink true
  else
    let i := (k - 2) / 3
    let j := (k - 2) % 3
    let c := ψ.getD i []
    if hjc : j < c.length ∧ c.length ≤ 3 then
      let lit := c.getD j (0, false)
      if hlit : lit.1 < m then
        let step := cnfFalseNodeStep m ψ k
        have hlt := cnfFalseNodeStep_lt hw (by omega : 2 ≤ k) (by
          have h0 : (k == 0) = false := beq_false_of_ne (by omega)
          have h1 : (k == 1) = false := beq_false_of_ne (by omega)
          have hjcb : (decide ((k - 2) % 3 < (ψ.getD ((k - 2) / 3) []).length) &&
              decide ((ψ.getD ((k - 2) / 3) []).length ≤ 3)) = true :=
            (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hjc.1, decide_eq_true hjc.2⟩
          change (cnfFalseNodeStep m ψ k).1 = false
          dsimp only [cnfFalseNodeStep]
          rw [ite_eq_right (by simp [h0]), ite_eq_right (by simp [h1]),
            ite_eq_left hjcb, ite_eq_left hlit])
        .branch ⟨lit.1, hlit⟩ fun b =>
          if b then ⟨step.2.2.2.2, hlt.2⟩ else ⟨step.2.2.2.1, hlt.1⟩
      else .sink true
    else .sink true

private theorem bpStepToRaw_cnfFalseStepFn (m : ℕ) (ψ : CNF ℕ) (hw : ∀ c ∈ ψ, c.length ≤ 3)
    (k : ℕ) (hk : k < 2 + 3 * ψ.length) :
    bpStepToRaw (cnfFalseStepFn m ψ hw k hk) = cnfFalseNodeStep m ψ k := by
  by_cases hk0 : k = 0
  · subst hk0; simp [cnfFalseStepFn, cnfFalseNodeStep]
  · by_cases hk1 : k = 1
    · subst hk1; simp [cnfFalseStepFn, cnfFalseNodeStep]
    · have hk2 : ¬ k < 2 := by omega
      dsimp only [cnfFalseStepFn]
      rw [dite_eq_right hk2]
      by_cases hjc : (k - 2) % 3 < (ψ.getD ((k - 2) / 3) []).length ∧
          (ψ.getD ((k - 2) / 3) []).length ≤ 3
      · have hjcb : (decide ((k - 2) % 3 < (ψ.getD ((k - 2) / 3) []).length) &&
            decide ((ψ.getD ((k - 2) / 3) []).length ≤ 3)) = true :=
          (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hjc.1, decide_eq_true hjc.2⟩
        rw [dite_eq_left hjc]
        by_cases hlit : ((ψ.getD ((k - 2) / 3) []).getD ((k - 2) % 3) (0, false)).1 < m
        · rw [dite_eq_left hlit]
          have hnode : cnfFalseNodeStep m ψ k =
              (false, false, ((ψ.getD ((k - 2) / 3) []).getD ((k - 2) % 3) (0, false)).1,
                (if !((ψ.getD ((k - 2) / 3) []).getD ((k - 2) % 3) (0, false)).2 then
                    if (k - 2) / 3 == 0 then 0
                    else 2 + 3 * ((k - 2) / 3 - 1) + ((ψ.getD ((k - 2) / 3 - 1) []).length - 1)
                  else if (k - 2) % 3 == 0 then 1 else k - 1),
                (if ((ψ.getD ((k - 2) / 3) []).getD ((k - 2) % 3) (0, false)).2 then
                    if (k - 2) / 3 == 0 then 0
                    else 2 + 3 * ((k - 2) / 3 - 1) + ((ψ.getD ((k - 2) / 3 - 1) []).length - 1)
                  else if (k - 2) % 3 == 0 then 1 else k - 1)) := by
            dsimp only [cnfFalseNodeStep]
            rw [ite_eq_right (by simp [hk0]), ite_eq_right (by simp [hk1]),
              ite_eq_left hjcb, ite_eq_left hlit]
          change (false, false, ((ψ.getD ((k - 2) / 3) []).getD ((k - 2) % 3) (0, false)).1,
            (cnfFalseNodeStep m ψ k).2.2.2.1, (cnfFalseNodeStep m ψ k).2.2.2.2) =
            cnfFalseNodeStep m ψ k
          rw [hnode]
        · rw [dite_eq_right hlit]
          change (true, true, 0, 0, 0) = cnfFalseNodeStep m ψ k
          dsimp only [cnfFalseNodeStep]
          rw [ite_eq_right (by simp [hk0]), ite_eq_right (by simp [hk1]),
            ite_eq_left hjcb, ite_eq_right hlit]
      · have hjcb : ¬ (decide ((k - 2) % 3 < (ψ.getD ((k - 2) / 3) []).length) &&
            decide ((ψ.getD ((k - 2) / 3) []).length ≤ 3)) = true := by
          intro h; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h; exact hjc h
        rw [dite_eq_right hjc]
        change (true, true, 0, 0, 0) = cnfFalseNodeStep m ψ k
        dsimp only [cnfFalseNodeStep]
        rw [ite_eq_right (by simp [hk0]), ite_eq_right (by simp [hk1]), ite_eq_right hjcb]

private theorem cnfFalseStepFn_sink_empty {m : ℕ} {ψ : CNF ℕ} {hw : ∀ c ∈ ψ, c.length ≤ 3}
    {i : ℕ} (hk : 2 + 3 * i < 2 + 3 * ψ.length) (hnil : ψ.getD i [] = []) :
    cnfFalseStepFn m ψ hw (2 + 3 * i) hk = .sink true := by
  have hk2 : ¬ 2 + 3 * i < 2 := by omega
  have hd : (2 + 3 * i - 2) / 3 = i := by omega
  have hm : (2 + 3 * i - 2) % 3 = 0 := by omega
  dsimp only [cnfFalseStepFn]
  rw [dite_eq_right hk2, dite_eq_right (by rw [hd, hm, hnil]; simp)]

/-- Start node index for `cnfFalseBP`. -/
@[expose] def cnfFalseStart (ψ : CNF ℕ) : ℕ :=
  if ψ.length == 0 then 0 else 2 + 3 * (ψ.length - 1) + ((ψ.getD (ψ.length - 1) []).length - 1)

theorem cnfFalseStart_lt (ψ : CNF ℕ) (hw : ∀ c ∈ ψ, c.length ≤ 3) :
    cnfFalseStart ψ < 2 + 3 * ψ.length := by
  dsimp only [cnfFalseStart]
  split_ifs with h0
  · omega
  · have hpos : 0 < ψ.length := Nat.pos_of_ne_zero fun h => by simp [h] at h0
    have hlast : (ψ.getD (ψ.length - 1) []).length ≤ 3 :=
      hw _ (list_getD_mem ψ [] (by omega))
    omega

/-- Branching program computing `¬ ψ.eval x` when every clause of `ψ` has length `≤ 3`. -/
@[expose] def cnfFalseBP (m : ℕ) (ψ : CNF ℕ) (hw : ∀ c ∈ ψ, c.length ≤ 3) :
    BranchingProgram (Fin m) Bool where
  nodes := BranchingProgram.Nodes.ofFn (cnfFalseStepFn m ψ hw)
  start := ⟨cnfFalseStart ψ, cnfFalseStart_lt ψ hw⟩

private theorem eval_cnfFalse_clause (m : ℕ) (ψ : CNF ℕ) (hw : ∀ c ∈ ψ, c.length ≤ 3)
    (hv : ∀ v ∈ ψ.vars, v < m) (x : Fin m → Bool) :
    ∀ (i : ℕ) (hi : i < ψ.length) (j : ℕ) (hj : j < (ψ.getD i []).length),
      (BranchingProgram.Nodes.ofFn (cnfFalseStepFn m ψ hw)).eval x
          ⟨2 + 3 * i + j, by have := hw _ (list_getD_mem ψ [] hi); omega⟩ =
        if (List.range (j + 1)).any (fun j' =>
            Literal.eval (fun v => if h : v < m then x ⟨v, h⟩ else false)
              ((ψ.getD i []).getD j' (0, false))) then
          (BranchingProgram.Nodes.ofFn (cnfFalseStepFn m ψ hw)).eval x
            ⟨if i == 0 then 0 else 2 + 3 * (i - 1) + ((ψ.getD (i - 1) []).length - 1), by
              split_ifs with hi0
              · omega
              · have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero fun h => by simp [h] at hi0
                have hlen : (ψ.getD (i - 1) []).length ≤ 3 :=
                  hw _ (list_getD_mem ψ [] (by omega : i - 1 < ψ.length))
                omega⟩
        else true
  | i, hi, j, hj => by
    set c := ψ.getD i []
    have hc_len : c.length ≤ 3 := hw _ (list_getD_mem ψ [] hi)
    have hj3 : j < 3 := by omega
    have hk_lt : 2 + 3 * i + j < 2 + 3 * ψ.length := by omega
    have hk_div : (2 + 3 * i + j - 2) / 3 = i := by omega
    have hk_mod : (2 + 3 * i + j - 2) % 3 = j := by omega
    have hk2 : ¬ (2 + 3 * i + j < 2) := by omega
    set lit := c.getD j (0, false)
    have hlit_mem : lit ∈ c := list_getD_mem c (0, false) hj
    have hlit_var_lt : lit.1 < m := by
      apply hv
      rw [CNF.mem_vars]
      exact ⟨c, list_getD_mem ψ [] hi, lit.2, hlit_mem⟩
    have h0 : (2 + 3 * i + j == 0) = false := beq_false_of_ne (by omega)
    have h1 : (2 + 3 * i + j == 1) = false := beq_false_of_ne (by omega)
    have hjcb : (decide ((2 + 3 * i + j - 2) % 3 < (ψ.getD ((2 + 3 * i + j - 2) / 3) []).length) &&
        decide ((ψ.getD ((2 + 3 * i + j - 2) / 3) []).length ≤ 3)) = true := by
      rw [hk_div, hk_mod]
      exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hj, decide_eq_true hc_len⟩
    have hlit_b : ((ψ.getD ((2 + 3 * i + j - 2) / 3) []).getD
        ((2 + 3 * i + j - 2) % 3) (0, false)).1 < m := by
      rw [hk_div, hk_mod]; exact hlit_var_lt
    have hcfalse : (cnfFalseNodeStep m ψ (2 + 3 * i + j)).1 = false := by
      dsimp only [cnfFalseNodeStep]
      rw [ite_eq_right (by simp [h0]), ite_eq_right (by simp [h1]),
        ite_eq_left hjcb, ite_eq_left hlit_b]
    have hjc' : (2 + 3 * i + j - 2) % 3 < (ψ.getD ((2 + 3 * i + j - 2) / 3) []).length ∧
        (ψ.getD ((2 + 3 * i + j - 2) / 3) []).length ≤ 3 := by
      rw [hk_div, hk_mod]; exact ⟨hj, hc_len⟩
    have hstep : cnfFalseStepFn m ψ hw (2 + 3 * i + j) hk_lt =
        .branch ⟨lit.1, hlit_var_lt⟩ (fun b =>
          if b then ⟨(cnfFalseNodeStep m ψ (2 + 3 * i + j)).2.2.2.2,
            (cnfFalseNodeStep_lt hw (by omega : 2 ≤ 2 + 3 * i + j) hcfalse).2⟩
          else ⟨(cnfFalseNodeStep m ψ (2 + 3 * i + j)).2.2.2.1,
            (cnfFalseNodeStep_lt hw (by omega : 2 ≤ 2 + 3 * i + j) hcfalse).1⟩) := by
      dsimp only [cnfFalseStepFn]
      rw [dite_eq_right hk2, dite_eq_left hjc', dite_eq_left hlit_b]
      simp only [hk_div, hk_mod]
      rfl
    rw [BranchingProgram.Nodes.eval_ofFn_branch x (cnfFalseStepFn m ψ hw) (2 + 3 * i + j)
      hk_lt hstep]
    have hnxt_eq : (cnfFalseNodeStep m ψ (2 + 3 * i + j)).2.2.2 =
        ((if !lit.2 then
            (if i == 0 then 0 else 2 + 3 * (i - 1) + ((ψ.getD (i - 1) []).length - 1))
          else (if j == 0 then 1 else 2 + 3 * i + j - 1)),
         (if lit.2 then
            (if i == 0 then 0 else 2 + 3 * (i - 1) + ((ψ.getD (i - 1) []).length - 1))
          else (if j == 0 then 1 else 2 + 3 * i + j - 1))) := by
      dsimp only [cnfFalseNodeStep]
      rw [ite_eq_right (by simp [h0]), ite_eq_right (by simp [h1]),
        ite_eq_left hjcb, ite_eq_left hlit_b]
      simp only [hk_div, hk_mod]
      rfl
    set σ : ℕ → Bool := fun v => if h : v < m then x ⟨v, h⟩ else false
    have hlit_eval : Literal.eval σ lit = (x ⟨lit.1, hlit_var_lt⟩ == lit.2) := by
      cases hp : lit.2 <;> simp [Literal.eval, σ, hlit_var_lt, hp]
    have hchoose : (if x ⟨lit.1, hlit_var_lt⟩ then
          (cnfFalseNodeStep m ψ (2 + 3 * i + j)).2.2.2.2
        else (cnfFalseNodeStep m ψ (2 + 3 * i + j)).2.2.2.1) =
        if Literal.eval σ lit then
          if i == 0 then 0 else 2 + 3 * (i - 1) + ((ψ.getD (i - 1) []).length - 1)
        else if j == 0 then 1 else 2 + 3 * i + j - 1 := by
      rw [congrArg Prod.fst hnxt_eq, congrArg Prod.snd hnxt_eq, hlit_eval]
      cases x ⟨lit.1, hlit_var_lt⟩ <;> cases lit.2 <;> simp
    have hlt_tgt : (if Literal.eval σ lit then
          if i == 0 then 0 else 2 + 3 * (i - 1) + ((ψ.getD (i - 1) []).length - 1)
        else if j == 0 then 1 else 2 + 3 * i + j - 1) < 2 + 3 * ψ.length := by
      split_ifs with hl hi0 hj0
      · omega
      · have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero fun h => by simp [h] at hi0
        have hlen : (ψ.getD (i - 1) []).length ≤ 3 :=
          hw _ (list_getD_mem ψ [] (by omega : i - 1 < ψ.length))
        omega
      · omega
      · omega
    have hcast : ((if x ⟨lit.1, hlit_var_lt⟩ then
          (⟨(cnfFalseNodeStep m ψ (2 + 3 * i + j)).2.2.2.2,
            (cnfFalseNodeStep_lt hw (by omega : 2 ≤ 2 + 3 * i + j) hcfalse).2⟩ :
            Fin (2 + 3 * i + j))
        else ⟨(cnfFalseNodeStep m ψ (2 + 3 * i + j)).2.2.2.1,
            (cnfFalseNodeStep_lt hw (by omega : 2 ≤ 2 + 3 * i + j) hcfalse).1⟩).castLE
          (by omega : 2 + 3 * i + j ≤ 2 + 3 * ψ.length)) =
        ⟨if Literal.eval σ lit then
          if i == 0 then 0 else 2 + 3 * (i - 1) + ((ψ.getD (i - 1) []).length - 1)
        else if j == 0 then 1 else 2 + 3 * i + j - 1, hlt_tgt⟩ := by
      cases hxval : x ⟨lit.1, hlit_var_lt⟩ <;> exact Fin.ext (by
        simp only [Fin.val_castLE, ← hchoose, hxval]; rfl)
    rw [hcast, List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    by_cases hlitv : Literal.eval σ ((ψ.getD i []).getD j (0, false)) = true
    · have h1 : Literal.eval σ lit = true := hlitv
      have hfin : (⟨if Literal.eval σ lit then
            if i == 0 then 0 else 2 + 3 * (i - 1) + ((ψ.getD (i - 1) []).length - 1)
          else if j == 0 then 1 else 2 + 3 * i + j - 1, hlt_tgt⟩ :
          Fin (2 + 3 * ψ.length)) =
          ⟨if i == 0 then 0 else 2 + 3 * (i - 1) + ((ψ.getD (i - 1) []).length - 1), by
            split_ifs with hi0
            · omega
            · have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero fun h => by simp [h] at hi0
              have hlen : (ψ.getD (i - 1) []).length ≤ 3 :=
                hw _ (list_getD_mem ψ [] (by omega : i - 1 < ψ.length))
              omega⟩ := Fin.ext (ite_eq_left h1)
      rw [hfin, hlitv, Bool.or_true]
      rfl
    · have h1 : ¬ Literal.eval σ lit = true := hlitv
      have hlitf : Literal.eval σ ((ψ.getD i []).getD j (0, false)) = false :=
        Bool.eq_false_iff.mpr hlitv
      have hfin : (⟨if Literal.eval σ lit then
            if i == 0 then 0 else 2 + 3 * (i - 1) + ((ψ.getD (i - 1) []).length - 1)
          else if j == 0 then 1 else 2 + 3 * i + j - 1, hlt_tgt⟩ :
          Fin (2 + 3 * ψ.length)) =
          ⟨if j == 0 then 1 else 2 + 3 * i + j - 1, by split_ifs <;> omega⟩ :=
        Fin.ext (ite_eq_right h1)
      rw [hfin, hlitf, Bool.or_false]
      cases j with
      | zero =>
        simp only [beq_self_eq_true, ↓reduceIte, List.range_zero, List.any_nil]
        exact BranchingProgram.Nodes.eval_ofFn_sink x (cnfFalseStepFn m ψ hw) 1 (by omega) (by
          simp [cnfFalseStepFn])
      | succ j' =>
        have hne0 : (j' + 1 == 0) = false := rfl
        have heq_idx : (⟨2 + 3 * i + (j' + 1) - 1, by omega⟩ : Fin (2 + 3 * ψ.length)) =
            ⟨2 + 3 * i + j', by omega⟩ := Fin.ext (by dsimp only; omega)
        simp only [hne0, Bool.false_eq_true, ↓reduceIte, heq_idx]
        exact eval_cnfFalse_clause m ψ hw hv x i hi j' (by omega)

theorem eval_cnfFalseBP (m : ℕ) (ψ : CNF ℕ) (hw : ∀ c ∈ ψ, c.length ≤ 3)
    (hv : ∀ v ∈ ψ.vars, v < m) (x : Fin m → Bool) :
    (cnfFalseBP m ψ hw).eval x =
      !ψ.eval (fun v => if h : v < m then x ⟨v, h⟩ else false) := by
  set σ : ℕ → Bool := fun v => if h : v < m then x ⟨v, h⟩ else false
  have hclause : ∀ (i : ℕ) (hi : i < ψ.length),
      (BranchingProgram.Nodes.ofFn (cnfFalseStepFn m ψ hw)).eval x
          ⟨2 + 3 * i + ((ψ.getD i []).length - 1), by
            have := hw _ (list_getD_mem ψ [] hi); omega⟩ =
        !(CNF.eval σ (ψ.take (i + 1))) := by
    intro i hi
    induction i with
    | zero =>
      have htake : ψ.take 1 = [ψ.getD 0 []] := by
        cases ψ with
        | nil => simp at hi
        | cons c t => simp [List.getD]
      rw [htake, CNF.eval_cons, CNF.eval_nil, Bool.and_true]
      rcases Nat.eq_zero_or_pos (ψ.getD 0 []).length with hlen0 | hlen_pos
      · have hnil : ψ.getD 0 [] = [] := List.length_eq_zero_iff.mp hlen0
        have hfin : (⟨2 + 3 * 0 + ((ψ.getD 0 []).length - 1), by
            have := hw _ (list_getD_mem ψ [] hi); omega⟩ : Fin (2 + 3 * ψ.length)) =
            ⟨2, by omega⟩ := by
          apply Fin.ext; change 2 + 3 * 0 + ((ψ.getD 0 []).length - 1) = 2; rw [hlen0]
        rw [hfin]; simp only [hnil, Clause.eval_nil, Bool.not_false]
        exact BranchingProgram.Nodes.eval_ofFn_sink x (cnfFalseStepFn m ψ hw) 2 (by omega)
          (cnfFalseStepFn_sink_empty (i := 0) (by omega) hnil)
      · set l := (ψ.getD 0 []).length - 1
        have hl : l + 1 = (ψ.getD 0 []).length := by omega
        have hc := eval_cnfFalse_clause m ψ hw hv x 0 hi l (by omega)
        simp only [beq_self_eq_true, ↓reduceIte] at hc
        rw [hc]
        have hsink0 : (BranchingProgram.Nodes.ofFn (cnfFalseStepFn m ψ hw)).eval x
            ⟨0, by omega⟩ = false :=
          BranchingProgram.Nodes.eval_ofFn_sink x (cnfFalseStepFn m ψ hw) 0 (by omega) (by
            simp [cnfFalseStepFn])
        rw [hsink0]
        have hany : (List.range (l + 1)).any (fun j' =>
            Literal.eval σ ((ψ.getD 0 []).getD j' (0, false))) = Clause.eval σ (ψ.getD 0 []) := by
          rw [Bool.eq_iff_iff, List.any_eq_true, Clause.eval_eq_true_iff]
          constructor
          · rintro ⟨j', hj', hlit⟩
            rw [List.mem_range] at hj'
            exact ⟨(ψ.getD 0 []).getD j' (0, false),
              list_getD_mem (ψ.getD 0 []) (0, false) (by omega), by simpa [Literal.eval] using hlit⟩
          · rintro ⟨lit, hmem, hlit⟩
            obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hmem
            refine ⟨j', List.mem_range.mpr (by omega), ?_⟩
            rw [list_getD_eq_getElem (ψ.getD 0 []) (0, false) hj']
            simpa [Literal.eval] using hlit
        rw [hany]
        cases Clause.eval σ (ψ.getD 0 []) <;> simp
    | succ i' ih =>
      have htake : ψ.take (i' + 1 + 1) = ψ.take (i' + 1) ++ [ψ.getD (i' + 1) []] := by
        rw [List.take_succ_eq_append_getElem hi, list_getD_eq_getElem ψ [] hi]
      rw [htake, CNF.eval_append, CNF.eval_cons, CNF.eval_nil, Bool.and_true]
      rcases Nat.eq_zero_or_pos (ψ.getD (i' + 1) []).length with hlen0 | hlen_pos
      · have hnil : ψ.getD (i' + 1) [] = [] := List.length_eq_zero_iff.mp hlen0
        have hfin : (⟨2 + 3 * (i' + 1) + ((ψ.getD (i' + 1) []).length - 1), by
            have := hw _ (list_getD_mem ψ [] hi); omega⟩ : Fin (2 + 3 * ψ.length)) =
            ⟨2 + 3 * (i' + 1), by omega⟩ := by
          apply Fin.ext
          change 2 + 3 * (i' + 1) + ((ψ.getD (i' + 1) []).length - 1) = 2 + 3 * (i' + 1)
          rw [hlen0]; rfl
        rw [hfin]; simp only [hnil, Clause.eval_nil, Bool.and_false, Bool.not_false]
        exact BranchingProgram.Nodes.eval_ofFn_sink x (cnfFalseStepFn m ψ hw) (2 + 3 * (i' + 1))
          (by omega) (cnfFalseStepFn_sink_empty (i := i' + 1) (by omega) hnil)
      · set l := (ψ.getD (i' + 1) []).length - 1
        have hl : l + 1 = (ψ.getD (i' + 1) []).length := by omega
        have hc := eval_cnfFalse_clause m ψ hw hv x (i' + 1) hi l (by omega)
        simp only [show (i' + 1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte] at hc
        have hpred : (⟨2 + 3 * (i' + 1 - 1) + ((ψ.getD (i' + 1 - 1) []).length - 1), by
            have := hw _ (list_getD_mem ψ [] (by omega : i' + 1 - 1 < ψ.length)); omega⟩ :
            Fin (2 + 3 * ψ.length)) =
            ⟨2 + 3 * i' + ((ψ.getD i' []).length - 1), by
              have := hw _ (list_getD_mem ψ [] (by omega : i' < ψ.length)); omega⟩ :=
          Fin.ext rfl
        rw [hc, hpred, ih (by omega)]
        have hany : (List.range (l + 1)).any (fun j' =>
            Literal.eval σ ((ψ.getD (i' + 1) []).getD j' (0, false))) =
            Clause.eval σ (ψ.getD (i' + 1) []) := by
          rw [Bool.eq_iff_iff, List.any_eq_true, Clause.eval_eq_true_iff]
          constructor
          · rintro ⟨j', hj', hlit⟩
            rw [List.mem_range] at hj'
            exact ⟨(ψ.getD (i' + 1) []).getD j' (0, false),
              list_getD_mem (ψ.getD (i' + 1) []) (0, false) (by omega),
              by simpa [Literal.eval] using hlit⟩
          · rintro ⟨lit, hmem, hlit⟩
            obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hmem
            refine ⟨j', List.mem_range.mpr (by omega), ?_⟩
            rw [list_getD_eq_getElem (ψ.getD (i' + 1) []) (0, false) hj']
            simpa [Literal.eval] using hlit
        rw [hany]
        cases CNF.eval σ (ψ.take (i' + 1)) <;> cases Clause.eval σ (ψ.getD (i' + 1) []) <;> simp
  dsimp only [BranchingProgram.eval, cnfFalseBP]
  rcases Nat.eq_zero_or_pos ψ.length with hzero | hpos
  · have hnil : ψ = [] := List.length_eq_zero_iff.mp hzero
    subst hnil
    simp only [cnfFalseStart, List.length_nil, beq_self_eq_true, ↓reduceIte, CNF.eval_nil,
      Bool.not_true]
    exact BranchingProgram.Nodes.eval_ofFn_sink x (cnfFalseStepFn m [] hw) 0 (by omega) (by
      simp [cnfFalseStepFn])
  · set L := ψ.length - 1
    have hL : L < ψ.length := by omega
    have hne : (ψ.length == 0) = false := beq_false_of_ne (by omega)
    have hstart : (⟨cnfFalseStart ψ, cnfFalseStart_lt ψ hw⟩ : Fin (2 + 3 * ψ.length)) =
        ⟨2 + 3 * L + ((ψ.getD L []).length - 1), by
          have := hw _ (list_getD_mem ψ [] hL); omega⟩ := by
      apply Fin.ext
      simp [cnfFalseStart, hne, L]
    rw [hstart, hclause L hL, show L + 1 = ψ.length by omega, List.take_length]

theorem isReadK_cnfFalseBP (m : ℕ) (ψ : CNF ℕ) (hw : ∀ c ∈ ψ, c.length ≤ 3)
    (hocc : ∀ v, ψ.vars.count v ≤ 4) :
    IsReadK 4 (cnfFalseBP m ψ hw) := by
  intro r hr v
  have hcnt := count_route_le_card_queries (cnfFalseBP m ψ hw).nodes (cnfFalseBP m ψ hw).start
    r hr v
  refine hcnt.trans ?_
  let Q := Finset.univ.filter fun w : Fin (2 + 3 * ψ.length) =>
    decide (w.1 ≤ (cnfFalseBP m ψ hw).start.1) &&
      queriesAtBool (cnfFalseBP m ψ hw).nodes w v
  change Q.card ≤ 4
  have hQsub : Q ⊆ Finset.univ.filter fun w : Fin (2 + 3 * ψ.length) =>
      queriesAtBool (cnfFalseBP m ψ hw).nodes w v := by
    intro w hw'; simp only [Q, Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true,
      true_and] at hw' ⊢; exact hw'.2
  refine (Finset.card_le_card hQsub).trans ?_
  let S := (Finset.range ψ.length ×ˢ Finset.range 3).filter fun p : ℕ × ℕ =>
    ∃ (hp : p.2 < (ψ.getD p.1 []).length), ((ψ.getD p.1 []).getD p.2 (0, false)).1 = v.1
  let f : ℕ × ℕ → Fin (2 + 3 * ψ.length) := fun p =>
    if h : 2 + 3 * p.1 + p.2 < 2 + 3 * ψ.length then ⟨2 + 3 * p.1 + p.2, h⟩
    else ⟨0, by omega⟩
  have hmap : (Finset.univ.filter fun w : Fin (2 + 3 * ψ.length) =>
      queriesAtBool (cnfFalseBP m ψ hw).nodes w v) ⊆ S.image f := by
    intro w hw'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
    have hw'' : queriesAtBool (BranchingProgram.Nodes.ofFn (cnfFalseStepFn m ψ hw)) w v = true :=
      hw'
    rw [queriesAtBool_eq_true_iff] at hw''
    obtain ⟨next, hqw⟩ := hw''
    rw [nodesStepLt_ofFn] at hqw
    dsimp only [cnfFalseStepFn] at hqw
    by_cases hk2 : w.1 < 2
    · rw [dite_eq_left hk2] at hqw
      by_cases h0 : (w.1 == 0) = true
      · rw [ite_eq_left h0] at hqw; cases hqw
      · rw [ite_eq_right h0] at hqw; cases hqw
    · rw [dite_eq_right hk2] at hqw
      by_cases hjc : (w.1 - 2) % 3 < (ψ.getD ((w.1 - 2) / 3) []).length ∧
          (ψ.getD ((w.1 - 2) / 3) []).length ≤ 3
      · rw [dite_eq_left hjc] at hqw
        by_cases hlit : ((ψ.getD ((w.1 - 2) / 3) []).getD ((w.1 - 2) % 3) (0, false)).1 < m
        · rw [dite_eq_left hlit] at hqw
          have hv_eq : ((ψ.getD ((w.1 - 2) / 3) []).getD ((w.1 - 2) % 3) (0, false)).1 = v.1 :=
            congrArg Fin.val (BranchingProgram.Step.branch.inj hqw).1
          set i := (w.1 - 2) / 3
          set j := (w.1 - 2) % 3
          have hi : i < ψ.length := by omega
          have hj3 : j < 3 := Nat.mod_lt _ (by decide)
          refine Finset.mem_image.mpr ⟨(i, j), ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            exact ⟨⟨hi, hj3⟩, hjc.1, hv_eq⟩
          · apply Fin.ext
            have hltw : 2 + 3 * i + j < 2 + 3 * ψ.length := by omega
            simp only [f, hltw, ↓reduceDIte]
            dsimp only [i, j]
            omega
        · rw [dite_eq_right hlit] at hqw; cases hqw
      · rw [dite_eq_right hjc] at hqw; cases hqw
  refine (Finset.card_le_card hmap).trans ((Finset.card_image_le).trans ?_)
  have hclause_cnt : ∀ (c : Clause ℕ) (a : ℕ),
      ((Finset.range c.length).filter fun j => (c.getD j (0, false)).1 = a).card =
        (c.map Prod.fst).count a := by
    intro c a
    induction c with
    | nil => simp
    | cons lit t ih =>
      have hsplit : Finset.range (lit :: t).length = insert 0
          ((Finset.range t.length).map ⟨Nat.succ, Nat.succ_injective⟩) := by
        ext k; cases k <;> simp
      rw [hsplit, Finset.filter_insert]
      have hdisj : (0 : ℕ) ∉ ((Finset.range t.length).map ⟨Nat.succ, Nat.succ_injective⟩).filter
          fun j => ((lit :: t).getD j (0, false)).1 = a := by
        simp
      have hshift : (((Finset.range t.length).map ⟨Nat.succ, Nat.succ_injective⟩).filter
          fun j => ((lit :: t).getD j (0, false)).1 = a) =
          ((Finset.range t.length).filter fun j => (t.getD j (0, false)).1 = a).map
            ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext k
        cases k with
        | zero => simp
        | succ k' =>
          simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
            List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
          constructor
          · rintro ⟨⟨a', ha', ha'eq⟩, hval⟩
            have h_eq : a' = k' := Nat.succ.inj ha'eq
            subst h_eq
            exact ⟨a', ⟨ha', hval⟩, rfl⟩
          · rintro ⟨a', ⟨ha', hval⟩, ha'eq⟩
            have h_eq : a' = k' := Nat.succ.inj ha'eq
            subst h_eq
            exact ⟨⟨a', ha', rfl⟩, hval⟩
      by_cases hhead : lit.1 = a
      · have h0val : ((lit :: t).getD 0 (0, false)).1 = a := hhead
        rw [ite_eq_left h0val, Finset.card_insert_of_notMem hdisj,
          hshift, Finset.card_map, ih]
        simp [List.map_cons, hhead]
      · have h0val : ¬ ((lit :: t).getD 0 (0, false)).1 = a := hhead
        rw [ite_eq_right h0val, hshift, Finset.card_map, ih]
        simp [List.map_cons, List.count_cons, beq_false_of_ne hhead]
  have hcnf_cnt : ∀ (φ : CNF ℕ) (a : ℕ),
      (∑ i ∈ Finset.range φ.length, ((φ.getD i []).map Prod.fst).count a) = φ.vars.count a := by
    intro φ a
    induction φ with
    | nil => simp [CNF.vars]
    | cons c t ih =>
      have hsplit : Finset.range (c :: t).length = insert 0
          ((Finset.range t.length).map ⟨Nat.succ, Nat.succ_injective⟩) := by
        ext k; cases k <;> simp
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp only [← List.getD_eq_getElem?_getD, ih, CNF.vars, List.flatten_cons, List.map_append,
        List.count_append]
  have hSsub : S ⊆ (Finset.range ψ.length).biUnion fun i =>
      ((Finset.range (ψ.getD i []).length).filter fun j =>
        ((ψ.getD i []).getD j (0, false)).1 = v.1).map
        ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    intro ⟨i, j⟩ hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨⟨hi, _⟩, hj, hval⟩
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, Finset.mem_filter]
    exact ⟨i, hi, j, ⟨hj, hval⟩, rfl⟩
  calc S.card
      ≤ ((Finset.range ψ.length).biUnion fun i =>
          ((Finset.range (ψ.getD i []).length).filter fun j =>
            ((ψ.getD i []).getD j (0, false)).1 = v.1).map
            ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩).card :=
        Finset.card_le_card hSsub
    _ ≤ ∑ i ∈ Finset.range ψ.length,
          (((Finset.range (ψ.getD i []).length).filter fun j =>
            ((ψ.getD i []).getD j (0, false)).1 = v.1).map
            ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩).card :=
        Finset.card_biUnion_le
    _ = ∑ i ∈ Finset.range ψ.length, ((ψ.getD i [] |>.map Prod.fst).count v.1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_map, hclause_cnt]
    _ = ψ.vars.count v.1 := hcnf_cnt ψ v.1
    _ ≤ 4 := hocc v.1

/-- Polynomial-time decidable check that CNF formula `φ` satisfies the `(3, 4)`-SAT structural
bounds. -/
@[expose] def validThreeSATFour (φ : CNF ℕ) : Bool :=
  (φ.all fun c => decide (c.length ≤ 3)) &&
    (φ.vars.all fun v => decide (φ.vars.count v ≤ 4))

theorem validThreeSATFour_clauses {φ : CNF ℕ} (h : validThreeSATFour φ = true) :
    ∀ c ∈ φ, c.length ≤ 3 := by
  simp only [validThreeSATFour, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem validThreeSATFour_vars {φ : CNF ℕ} (h : validThreeSATFour φ = true) :
    ∀ v ∈ φ.vars, φ.vars.count v ≤ 4 := by
  simp only [validThreeSATFour, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Total polynomial-time reduction from `ThreeSATFourᶜ` to `Read4BPConstantCompression`
(Corollary 30). -/
@[expose] def threeSATFourComplToRead4BP (φ : CNF ℕ) : BPCompressionInstance :=
  if hval : validThreeSATFour φ = true then
    let ψ := φ.compact
    if ψ.eval (fun _ => false) then
      ⟨1, id1BP, 0⟩
    else
      ⟨φ.vars.length, cnfFalseBP φ.vars.length ψ (fun c hc => by
        dsimp only [ψ] at hc
        simp only [CNF.compact, CNF.relabel, List.mem_map] at hc
        obtain ⟨d, hd, rfl⟩ := hc
        simpa [Clause.relabel] using validThreeSATFour_clauses hval d hd), 0⟩
  else
    ⟨0, BranchingProgram.const (Fin 0) Bool false, 0⟩

private theorem nonSinkSize_zero_eval_const {m : ℕ} {B : BranchingProgram (Fin m) Bool}
    (h0 : nonSinkSize B ≤ 0) : ∀ x y : Fin m → Bool, B.eval x = B.eval y := by
  intro x y
  apply eval_eq_of_eq_on_queryVars B.nodes
  intro i hi
  have hle : (queryVars B.nodes).card ≤ nodesNonSinkSize B.nodes :=
    card_queryVars_le_nodesNonSinkSize B.nodes
  change nodesNonSinkSize B.nodes ≤ 0 at h0
  have hcard0 : (queryVars B.nodes).card = 0 := by omega
  rw [Finset.card_eq_zero] at hcard0
  rw [hcard0] at hi
  exact absurd hi (Finset.notMem_empty _)

theorem isReadK_threeSATFourComplToRead4BP (φ : CNF ℕ) :
    IsReadK 4 (threeSATFourComplToRead4BP φ).program := by
  by_cases hval : validThreeSATFour φ = true
  · cases hev0 : φ.compact.eval (fun _ => false)
    · have heq : threeSATFourComplToRead4BP φ = ⟨φ.vars.length,
          cnfFalseBP φ.vars.length φ.compact (fun c hc => by
            simp only [CNF.compact, CNF.relabel, List.mem_map] at hc
            obtain ⟨d, hd, rfl⟩ := hc
            simpa [Clause.relabel] using validThreeSATFour_clauses hval d hd), 0⟩ := by
        simp [threeSATFourComplToRead4BP, hval, hev0]
      rw [heq]
      refine isReadK_cnfFalseBP φ.vars.length φ.compact _ ?_
      have hocc_in := validThreeSATFour_vars hval
      have hocc : ∀ v, φ.vars.count v ≤ 4 := fun v => by
        by_cases hv : v ∈ φ.vars
        · exact hocc_in v hv
        · simp [List.count_eq_zero.mpr hv]
      exact CNF.count_vars_relabel_le_of_injOn φ φ.vars.idxOf
        (fun _ ha _ _ h => (List.idxOf_inj ha).1 h) hocc
    · have heq : threeSATFourComplToRead4BP φ = ⟨1, id1BP, 0⟩ := by
        simp [threeSATFourComplToRead4BP, hval, hev0]
      rw [heq]
      exact isReadK_mono (by decide) id1BP_isReadK1
  · have heq : threeSATFourComplToRead4BP φ =
        ⟨0, BranchingProgram.const (Fin 0) Bool false, 0⟩ := by
      simp [threeSATFourComplToRead4BP, hval]
    rw [heq]
    intro r _ v
    exact Fin.elim0 v

theorem mem_threeSATFourCompl_iff_read4BP (φ : CNF ℕ) :
    φ ∈ ThreeSATFourᶜ ↔ threeSATFourComplToRead4BP φ ∈ Read4BPConstantCompression := by
  have hread4 := isReadK_threeSATFourComplToRead4BP φ
  have hthresh : (threeSATFourComplToRead4BP φ).threshold = 0 := by
    unfold threeSATFourComplToRead4BP; dsimp only; split_ifs <;> rfl
  rw [Read4BPConstantCompression]
  simp only [Set.mem_ofPred_eq, hread4, hthresh, true_and]
  by_cases hval : validThreeSATFour φ = true
  · cases hev0 : φ.compact.eval (fun _ => false)
    · have hw := validThreeSATFour_clauses hval
      have hw_c : ∀ c ∈ φ.compact, c.length ≤ 3 := fun c hc => by
        simp only [CNF.compact, CNF.relabel, List.mem_map] at hc
        obtain ⟨d, hd, rfl⟩ := hc
        simpa [Clause.relabel] using hw d hd
      have heq' : threeSATFourComplToRead4BP φ =
          ⟨φ.vars.length, cnfFalseBP φ.vars.length φ.compact hw_c, 0⟩ := by
        simp [threeSATFourComplToRead4BP, hval, hev0]
      rw [heq']
      have hocc_in := validThreeSATFour_vars hval
      have hocc : ∀ v, φ.vars.count v ≤ 4 := fun v => by
        by_cases hv : v ∈ φ.vars
        · exact hocc_in v hv
        · simp [List.count_eq_zero.mpr hv]
      have hev : ∀ x : Fin φ.vars.length → Bool,
          (cnfFalseBP φ.vars.length φ.compact hw_c).eval x =
            !φ.compact.eval (fun v => if h : v < φ.vars.length then x ⟨v, h⟩ else false) :=
        fun x => eval_cnfFalseBP φ.vars.length φ.compact hw_c
          (fun _ hv => CNF.mem_vars_compact_lt φ hv) x
      simp only [Set.mem_compl_iff, ThreeSATFour, Set.mem_ofPred_eq, BPCompression, not_and]
      constructor
      · intro hunsat
        have hunsat_c : ¬ φ.compact.Satisfiable := by
          intro hc; exact hunsat hw hocc ((CNF.satisfiable_compact φ).mp hc)
        refine ⟨BranchingProgram.const (Fin φ.vars.length) Bool true,
          by simp [nonSinkSize_const], ?_⟩
        funext x
        rw [BranchingProgram.eval_const, hev x]
        have hf : φ.compact.eval (fun v => if h : v < φ.vars.length then x ⟨v, h⟩ else false) =
            false := by
          cases h : φ.compact.eval (fun v => if h : v < φ.vars.length then x ⟨v, h⟩ else false)
          · rfl
          · exact absurd ⟨_, h⟩ hunsat_c
        simp [hf]
      · rintro ⟨B, hle, heq⟩ _ _ hsat
        obtain ⟨τ, hτ⟩ := (CNF.satisfiable_compact φ).mpr hsat
        let x₀ : Fin φ.vars.length → Bool := fun v => τ v.1
        have h0 : (cnfFalseBP φ.vars.length φ.compact hw_c).eval (fun _ => false) = true := by
          rw [hev]
          simp [hev0]
        have h1 : (cnfFalseBP φ.vars.length φ.compact hw_c).eval x₀ = false := by
          rw [hev]
          have hcongr : φ.compact.eval (fun v => if h : v < φ.vars.length then x₀ ⟨v,
            h⟩ else false) =
              φ.compact.eval τ := by
            apply CNF.eval_congr
            intro v hv
            have hvlt := CNF.mem_vars_compact_lt φ hv
            simp [x₀, hvlt]
          rw [hcongr, hτ]
          rfl
        have hconst := nonSinkSize_zero_eval_const hle (fun _ => false) x₀
        rw [heq] at hconst
        rw [h0, h1] at hconst
        cases hconst
    · have heq' : threeSATFourComplToRead4BP φ = ⟨1, id1BP, 0⟩ := by
        simp [threeSATFourComplToRead4BP, hval, hev0]
      rw [heq']
      have hsat_c : φ.compact.Satisfiable := ⟨fun _ => false, hev0⟩
      have hsat : φ.Satisfiable := (CNF.satisfiable_compact φ).mp hsat_c
      have hmem : φ ∈ ThreeSATFour := by
        refine ⟨validThreeSATFour_clauses hval, fun v => ?_, hsat⟩
        by_cases hv : v ∈ φ.vars
        · exact validThreeSATFour_vars hval v hv
        · simp [List.count_eq_zero.mpr hv]
      refine iff_of_false (by simp [hmem]) ?_
      rintro ⟨B, hle, hev⟩
      have hconst := nonSinkSize_zero_eval_const hle (fun _ => false) (fun _ => true)
      rw [hev] at hconst
      have h0 : id1BP.eval (fun _ => false) = false := by rw [id1BP_eval]
      have h1 : id1BP.eval (fun _ => true) = true := by rw [id1BP_eval]
      simp [h0, h1] at hconst
  · have heq' : threeSATFourComplToRead4BP φ =
        ⟨0, BranchingProgram.const (Fin 0) Bool false, 0⟩ := by
      simp [threeSATFourComplToRead4BP, hval]
    rw [heq']
    have hnot : φ ∉ ThreeSATFour := by
      rintro ⟨hw, hocc, _⟩
      apply hval
      rw [validThreeSATFour, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
      simp only [decide_eq_true_eq]
      exact ⟨hw, fun v _ => hocc v⟩
    exact iff_of_true hnot ⟨BranchingProgram.const (Fin 0) Bool false,
      by simp [nonSinkSize_const], rfl⟩

theorem mem_threeSATFourCompl_iff_bpCompression (φ : CNF ℕ) :
    φ ∈ ThreeSATFourᶜ ↔ threeSATFourComplToRead4BP φ ∈ BPCompression := by
  rw [mem_threeSATFourCompl_iff_read4BP φ, Read4BPConstantCompression, Set.mem_ofPred_eq]
  have hread4 := isReadK_threeSATFourComplToRead4BP φ
  have hthresh : (threeSATFourComplToRead4BP φ).threshold = 0 := by
    unfold threeSATFourComplToRead4BP; dsimp only; split_ifs <;> rfl
  simp [hread4, hthresh]

private theorem poly_cnfFalseNodeStep :
    ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => cnfFalseNodeStep q.1.2 q.1.1 q.2)
      (encPair (encPair (encCNFOver encUnary) encUnary) encUnary)
      (encPair encBool (encPair encBool (encPair encUnary (encPair encUnary encUnary)))) := by
  let encQ := encPair (encPair (encCNFOver encUnary) encUnary) encUnary
  let encU5 := encPair encBool (encPair encBool (encPair encUnary (encPair encUnary encUnary)))
  have hm : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => q.1.2) encQ encUnary :=
    (snd _ _).comp (fst _ _)
  have hψ : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => q.1.1)
      encQ (encCNFOver encUnary) := (fst _ _).comp (fst _ _)
  have hk : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => q.2) encQ encUnary := snd _ _
  have hi := (hk.unary_sub' (const 2)).unary_div' (const 3)
  have hj := (hk.unary_sub' (const 2)).unary_mod' (const 3)
  have hc := listGetDWithInput hψ hi []
  have hcp := listGetDWithInput hψ (hi.unary_sub' (const 1)) []
  have hnextC := (hi.decide_eq' (const 0)).ite' (const 0)
    (((const 2).unary_add' ((const 3).unary_mul' (hi.unary_sub' (const 1)))).unary_add'
      ((length_list (encPair encUnary encBool)).comp hcp |>.unary_sub' (const 1)))
  have hlen := (length_list (encPair encUnary encBool)).comp hc
  have hcond := (hj.unary_lt' hlen).bool_and' (hlen.unary_le' (const 3))
  have hlit := listGetDWithInput hc hj (0, false)
  have hlit1 : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ℕ => ((q.1.1.getD ((q.2 - 2) / 3) []).getD ((q.2 -
        2) % 3) (0, false)).1)
      encQ encUnary := (fst encUnary encBool).comp hlit
  have hlit2 : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ℕ => ((q.1.1.getD ((q.2 - 2) / 3) []).getD ((q.2 -
        2) % 3) (0, false)).2)
      encQ encBool := (snd encUnary encBool).comp hlit
  have hfailT := (hj.decide_eq' (const 0)).ite' (const 1) (hk.unary_sub' (const 1))
  have hbr : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ℕ =>
        let lit := (q.1.1.getD ((q.2 - 2) / 3) []).getD ((q.2 - 2) % 3) (0, false)
        let nextC := if decide ((q.2 - 2) / 3 = 0) then 0
          else 2 + 3 * ((q.2 - 2) / 3 - 1) +
            ((q.1.1.getD ((q.2 - 2) / 3 - 1) []).length - 1)
        let failT := if decide ((q.2 - 2) % 3 = 0) then 1 else q.2 - 1
        (false, false, lit.1, (if !lit.2 then nextC else failT),
          (if lit.2 then nextC else failT)))
      encQ encU5 :=
    (const (encOut := encBool) false).prod ((const (encOut := encBool) false).prod
      (hlit1.prod (((bool_not.comp hlit2).ite' hnextC hfailT).prod
        (hlit2.ite' hnextC hfailT))))
  have hbody := hcond.ite' ((hlit1.unary_lt' hm).ite' hbr
    (const (encOut := encU5) (true, true, 0, 0, 0)))
    (const (encOut := encU5) (true, true, 0, 0, 0))
  refine ((hk.decide_eq' (const 0)).ite' (const (encOut := encU5) (true, false, 0, 0, 0))
    ((hk.decide_eq' (const 1)).ite' (const (encOut :=
      encU5) (true, true, 0, 0, 0)) hbody)).of_enc_eq
    fun q => congrArg encU5 ?_
  dsimp only [cnfFalseNodeStep]
  simp only [beq_eq_decide, decide_eq_true_eq]
  rfl

private theorem poly_cnfFalseRaw :
    ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        let ψ := p.1
        let m := p.2
        ((m, if ψ.length == 0 then 0
          else 2 + 3 * (ψ.length - 1) + ((ψ.getD (ψ.length - 1) []).length - 1), 0),
          ((List.range (2 + 3 * ψ.length)).map (cnfFalseNodeStep m ψ)).reverse))
      (encPair (encCNFOver encUnary) encUnary)
      (encPair (encPair encNat (encPair encNat encNat)) (encList encRawBPStep)) := by
  let encP := encPair (encCNFOver encUnary) encUnary
  have hm : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2) encP encUnary := snd _ _
  have hψ : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1) encP (encCNFOver encUnary) :=
    fst _ _
  have hlen : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.length) encP encUnary :=
    (length_list (encList (encPair encUnary encBool))).comp hψ
  have hlast := listGetDWithInput hψ (hlen.unary_sub' (const 1)) []
  have hstartU := (hlen.decide_eq' (const 0)).ite' (const 0)
    (((const 2).unary_add' ((const 3).unary_mul' (hlen.unary_sub' (const 1)))).unary_add'
      (((length_list (encPair encUnary encBool)).comp hlast).unary_sub' (const 1)))
  have hstart : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        if p.1.length == 0 then 0
        else 2 + 3 * (p.1.length - 1) + ((p.1.getD (p.1.length - 1) []).length - 1))
      encP encUnary := by
    refine hstartU.of_enc_eq fun p => congrArg encUnary ?_
    simp only [beq_eq_decide]
    rfl
  have hhdr : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        (p.2, if p.1.length == 0 then 0
          else 2 + 3 * (p.1.length - 1) + ((p.1.getD (p.1.length - 1) []).length - 1), 0))
      encP (encPair encNat (encPair encNat encNat)) :=
    (unary_to_binary.comp hm).prod ((unary_to_binary.comp hstart).prod (const 0))
  have hnode : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ℕ => cnfFalseNodeStep q.1.2 q.1.1 q.2)
      (encPair encP encUnary) encRawBPStep := by
    let encU5 := encPair encBool (encPair encBool (encPair encUnary (encPair encUnary encUnary)))
    have hconv : ComputableInPolyTime (fun r : Bool × Bool × ℕ × ℕ × ℕ => r)
        encU5 encRawBPStep :=
      (fst _ _).prod (((fst _ _).comp (snd _ _)).prod
        ((unary_to_binary.comp ((fst _ _).comp ((snd _ _).comp (snd _ _)))).prod
          ((unary_to_binary.comp ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _))))).prod
            (unary_to_binary.comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _))))))))
    exact hconv.comp poly_cnfFalseNodeStep
  have hlist : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => ((List.range (2 +
        3 * p.1.length)).map (cnfFalseNodeStep p.2 p.1)).reverse)
      encP (encList encRawBPStep) := by
    refine (listReverse encRawBPStep).comp ?_
    exact mapWith hnode id' (unary_range' ((const 2).unary_add' ((const 3).unary_mul' hlen)))
  exact hhdr.prod hlist

theorem computableInPolyTime_threeSATFourComplToRead4BP :
    ComputableInPolyTime threeSATFourComplToRead4BP encCNF encBPInstance := by
  have hvalid : ComputableInPolyTime validThreeSATFour encCNF encBool := by
    fun_prop [validThreeSATFour]
  have hev0 : ComputableInPolyTime (fun φ : CNF ℕ => φ.compact.eval fun _ => false)
      encCNF encBool :=
    CNF.computableInPolyTime_eval (CNF.isPolyTime_compact encNat) (const false)
  have hvars : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars.length) encCNF encUnary := by
    fun_prop
  have hmain := poly_cnfFalseRaw.comp ((CNF.isPolyTime_compact encNat).prod hvars)
  let yesRaw := BPCompressionInstance.toRaw ⟨1, id1BP, 0⟩
  let errRaw := BPCompressionInstance.toRaw ⟨0, BranchingProgram.const (Fin 0) Bool false, 0⟩
  have hraw := ite' hvalid (ite' hev0 (const yesRaw) hmain) (const errRaw)
  refine hraw.of_enc_eq fun φ => ?_
  rw [encBPInstance_apply]
  apply congrArg (encPair (encPair encNat (encPair encNat encNat)) (encList encRawBPStep))
  by_cases hval : validThreeSATFour φ = true
  · cases hev : φ.compact.eval (fun _ => false)
    · have heq' : threeSATFourComplToRead4BP φ = ⟨φ.vars.length,
          cnfFalseBP φ.vars.length φ.compact (fun c hc => by
            simp only [CNF.compact, CNF.relabel, List.mem_map] at hc
            obtain ⟨d, hd, rfl⟩ := hc
            simpa [Clause.relabel] using validThreeSATFour_clauses hval d hd), 0⟩ := by
        simp [threeSATFourComplToRead4BP, hval, hev]
      simp only [hval, Bool.false_eq_true, ↓reduceIte, heq']
      rw [BPCompressionInstance.toRaw_apply]
      dsimp only [cnfFalseBP, cnfFalseStart]
      apply Prod.ext
      · rfl
      · exact bpNodesToList_ofFn_eq_map (2 + 3 * φ.compact.length)
          (cnfFalseStepFn φ.vars.length φ.compact _)
          (cnfFalseNodeStep φ.vars.length φ.compact) fun k hk =>
            (bpStepToRaw_cnfFalseStepFn φ.vars.length φ.compact _ k hk).symm
    · simp [threeSATFourComplToRead4BP, hval, hev, yesRaw]
  · simp [threeSATFourComplToRead4BP, hval, errRaw]

/-- **Corollary 30**: checking whether an input total `4-BP` can be compressed to a constant-size
BP (`nonSinkSize ≤ 0`) is `coNP`-hard. -/
theorem read4BPConstantCompression_coNPHard :
    coNPHard encBPInstance Read4BPConstantCompression :=
  ThreeSATFour_compl_coNPHard.trans ⟨threeSATFourComplToRead4BP,
    computableInPolyTime_threeSATFourComplToRead4BP, mem_threeSATFourCompl_iff_read4BP⟩

/-- General total BP compression `(arity, B, s)` is `coNP`-hard. -/
theorem bpCompression_coNPHard : coNPHard encBPInstance BPCompression :=
  ThreeSATFour_compl_coNPHard.trans ⟨threeSATFourComplToRead4BP,
    computableInPolyTime_threeSATFourComplToRead4BP, mem_threeSATFourCompl_iff_bpCompression⟩

/-- Lift `BPCompressionInstance` to `PartialBPCompressionInstance` via `PartialBP.ofTotal`. -/
@[expose] def liftTotalToPartialBP (x : BPCompressionInstance) : PartialBPCompressionInstance :=
  ⟨x.arity, PartialBP.ofTotal x.program, x.threshold⟩

theorem computableInPolyTime_liftTotalToPartialBP :
    ComputableInPolyTime liftTotalToPartialBP encBPInstance encPartialBPInstance := by
  let encHdr := encPair encNat (encPair encNat encNat)
  have hstep : ComputableInPolyTime
      (fun s : Bool × Bool × ℕ × ℕ × ℕ => (s.1, if s.1 then some s.2.1 else none, s.2.2))
      encRawBPStep encRawPartialStep := by
    rw [encRawBPStep_eq, encRawPartialStep_eq]
    exact (fst _ _).prod ((((fst _ _).ite' ((optionSome encBool).comp ((fst _ _).comp (snd _ _)))
      (const none))).prod ((snd _ _).comp (snd _ _)))
  have htoRaw : ComputableInPolyTime BPCompressionInstance.toRaw encBPInstance
      (encPair encHdr (encList encRawBPStep)) :=
    of_eq (fun _ => rfl)
  have hraw : ComputableInPolyTime
      (fun x : BPCompressionInstance =>
        (x.toRaw.1, x.toRaw.2.map fun s => (s.1, if s.1 then some s.2.1 else none, s.2.2)))
      encBPInstance (encPair encHdr (encList encRawPartialStep)) :=
    ((fst encHdr (encList encRawBPStep)).comp htoRaw).prod
      (mapWith (hstep.comp (snd encBool encRawBPStep))
        (const (encOut := encBool) true) ((snd encHdr (encList encRawBPStep)).comp htoRaw))
  refine hraw.of_enc_eq fun x => ?_
  rw [encPartialBPInstance_apply]
  dsimp only [liftTotalToPartialBP]
  exact congrArg (encPair encHdr (encList encRawPartialStep)) (partialOfTotal_toRaw x)

/-- **Corollary 5 (`coNP`-hardness part)**: checking whether a partial BP over `{0, 1, *}` extends
to a BP of non-sink size at most `s` is `coNP`-hard. -/
theorem partialBPCompression_coNPHard :
    coNPHard encPartialBPInstance PartialBPCompression :=
  bpCompression_coNPHard.trans ⟨liftTotalToPartialBP, computableInPolyTime_liftTotalToPartialBP,
    fun x => by
      rw [mem_partialBPCompression_iff]
      simp only [BPCompression, liftTotalToPartialBP, Set.mem_ofPred_eq,
        PartialBP.agreesWith_ofTotal_iff]⟩

/-- **Corollary 5**: partial BP compression `(arity, B, s)` over `{0, 1, *}` is both `NP`-hard and
`coNP`-hard. -/
theorem corollary5_partialBPCompression_np_and_coNP_hard :
    NPHard encPartialBPInstance PartialBPCompression ∧
      coNPHard encPartialBPInstance PartialBPCompression :=
  ⟨partialBPCompression_npHard, partialBPCompression_coNPHard⟩

end

end Papers.lipics_itcs_2025_54
