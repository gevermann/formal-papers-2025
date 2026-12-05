module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19470.Defs
public import Papers.arxiv_2504_19470.Prelims
public import Papers.arxiv_2504_19470.QuantumHybrid

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2504_19470.Hierarchy

/-!
# Quantum Oracle Separation Between `QMA` and `polyQCPH` (Theorem 4.4)

This module formalizes **Theorem 4.4** of Agarwal and Kundu,
*Non-Standard Oracles for Bounded-Error Complexity Classes* (`arXiv:2504.19470`): there exists a
quantum unitary oracle `U` such that `QMA^U ⊄ polyQCPH^U` (proved both for decision languages and
for promise problems).

## Main definitions

* `Papers.arxiv_2504_19470.unaryReflectionLang`: unary language
  `L^U = {1^n | ∃ ψ, U_n = U_ψ}`.
* `Papers.arxiv_2504_19470.IsReflectionOrIdOracle`: promise that every `U_n` is `I` or `U_ψ`.
* `Papers.arxiv_2504_19470.qmaReflectionVerifier`: uniform `QMA^U` verifier deciding `L^U`.

## Main results

* `Papers.arxiv_2504_19470.unaryReflectionLang_mem_QMAWithOracle`: `L^U ∈ QMA^U`.
* `Papers.arxiv_2504_19470.exists_quantumOracle_QMA_not_subset_polyQCPH`: Theorem 4.4.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM Matrix Finset MeasureTheory
  ProbabilityTheory Metric Set
open scoped ENNReal InnerProductSpace ProbabilityTheory

/-! ### Theorem 4.4: `∃ U, QMA^U ⊄ polyQCPH^U` -/

/-- The unary language `L^U = {1^n | n ≥ 1 ∧ ∃ ψ, U n = reflectionGate ψ}`. -/
@[expose] def unaryReflectionLang (U : QuantumOracle) : Set (List Bool) :=
  {x | ∃ n ≥ 1, x = List.replicate n true ∧ ∃ ψ : ComplexSphere (2 ^ n), U n = reflectionGate ψ}

/-- Every width of `U` is either the identity `1` or a reflection `reflectionGate ψ`. -/
@[expose] def IsReflectionOrIdOracle (U : QuantumOracle) : Prop :=
  ∀ n ≥ 1, U n = 1 ∨ ∃ ψ : ComplexSphere (2 ^ n), U n = reflectionGate ψ

/-- Gate sequence checking that the `n` input qubits are all `1` onto wire `a`, running a
controlled-`U_n` Hadamard test on ancilla `c` and witness `[n..2n-1]`, AND-ing `a ∧ c` onto `out`,
and swapping `out` into qubit `0`. -/
private def qmaReflectionCodes (n : ℕ) : List UnitaryOracleGateCode :=
  if n = 0 then []
  else
    let c := 2 * n
    let out := 2 * n + 1
    let aBase := 2 * n + 2
    -- `aBase + 0` holds `x_0`; `aBase + (j + 1)` holds `aBase + j ∧ x_{j+1}`.
    let initA : List UnitaryOracleGateCode := [.gate (false, false, aBase, [0])]
    let chainA : List UnitaryOracleGateCode :=
      (List.range (n - 1)).map fun j =>
        .gate (false, false, aBase + j + 1, [aBase + j, j + 1])
    let targets : List ℕ := (List.range n).map fun j => n + j
    let hTest : List UnitaryOracleGateCode :=
      [.gate (false, true, c, []), .oracle .fwd (some c) targets, .gate (false, true, c, [])]
    let combine : List UnitaryOracleGateCode :=
      [.gate (false, false, out, [aBase + (n - 1), c])]
    initA ++ chainA ++ hTest ++ combine ++ swapGateCodes 0 out

private theorem wellFormed_qmaReflectionCodes (n : ℕ) :
    ∀ g ∈ qmaReflectionCodes n, g.WellFormed (3 * n + 2) := by
  intro g hg
  unfold qmaReflectionCodes at hg
  split_ifs at hg with hn0
  · cases hg
  · simp only [List.mem_append] at hg
    rcases hg with ((((hg | hg) | hg) | hg) | hg)
    · rw [List.mem_singleton.mp hg]
      exact ⟨by simp, by simp, by simp; omega⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      rw [List.mem_range] at hj
      exact ⟨by simp, by simp; omega, by simp; omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨by omega, rfl⟩
      · refine ⟨?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨?_, (List.nodup_range).map (fun _ _ h => by omega)⟩
          intro hmem
          obtain ⟨j, hj, hEq⟩ := List.mem_map.mp hmem
          rw [List.mem_range] at hj; omega
        · intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · omega
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
            rw [List.mem_range] at hj; omega
      · exact ⟨by omega, rfl⟩
    · rw [List.mem_singleton.mp hg]
      exact ⟨by simp, by simp; omega, by simp; omega⟩
    · exact wellFormed_swapGateCodes (by omega) (by omega) g hg

private theorem computableInPolyTime_qmaReflectionCodes :
    ComputableInPolyTime qmaReflectionCodes encUnary (encList encUnitaryOracleGateCode) := by
  have hinit : ComputableInPolyTime
      (fun n : ℕ => ([UnitaryOracleGateCode.gate (false, false, 2 * n + 2, [0])] :
        List UnitaryOracleGateCode))
      encUnary (encList encUnitaryOracleGateCode) := by
    have h1 : ComputableInPolyTime
        (fun n : ℕ => UnitaryOracleGateCode.gate (false, false, 2 * n + 2, [0]))
        encUnary encUnitaryOracleGateCode :=
      computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop)
    fun_prop
  have hchain : ComputableInPolyTime
      (fun n : ℕ => (List.range (n - 1)).map fun j =>
        UnitaryOracleGateCode.gate (false, false, 2 * n + 2 + j + 1, [2 * n + 2 + j, j + 1]))
      encUnary (encList encUnitaryOracleGateCode) := by
    have hstep : ComputableInPolyTime
        (fun p : ℕ × ℕ => UnitaryOracleGateCode.gate
          (false, false, p.1 + p.2 + 1, [p.1 + p.2, p.2 + 1]))
        (encPair encUnary encUnary) encUnitaryOracleGateCode := by
      have hp : ComputableInPolyTime
          (fun p : ℕ × ℕ => ((false, false, p.1 + p.2 + 1, [p.1 + p.2, p.2 + 1]) : PhaseGateCode))
          (encPair encUnary encUnary) encPhaseGateCode := by fun_prop
      exact computableInPolyTime_unitaryOracleGateCode_gate hp
    exact ComputableInPolyTime.mapWith hstep
      (by fun_prop : ComputableInPolyTime (fun n : ℕ => 2 * n + 2) encUnary encUnary)
      (by fun_prop : ComputableInPolyTime (fun n : ℕ => List.range (n - 1)) encUnary
        (encList encUnary))
  have htargets : ComputableInPolyTime (fun n : ℕ => (List.range n).map fun j => n + j)
      encUnary (encList encUnary) :=
    ComputableInPolyTime.mapWith
      (by fun_prop : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
        (encPair encUnary encUnary) encUnary)
      ComputableInPolyTime.id'
      (by fun_prop : ComputableInPolyTime List.range encUnary (encList encUnary))
  have horacle : ComputableInPolyTime
      (fun n : ℕ => UnitaryOracleGateCode.oracle .fwd (some (2 * n))
        ((List.range n).map fun j => n + j))
      encUnary encUnitaryOracleGateCode := by
    have hpayload : ComputableInPolyTime
        (fun n : ℕ => (OracleOpKind.fwd, some (2 * n), (List.range n).map fun j => n + j))
        encUnary encOracleCallPayload := by
      have hopt : ComputableInPolyTime (fun n : ℕ => some (2 * n)) encUnary (encOption encUnary) :=
        (ComputableInPolyTime.optionSome encUnary).comp (by fun_prop)
      have hkind : ComputableInPolyTime (fun _ : ℕ => OracleOpKind.fwd) encUnary encOracleOpKind :=
        ComputableInPolyTime.const _
      fun_prop
    exact ((ComputableInPolyTime.sumInr encPhaseGateCode encOracleCallPayload).comp
      hpayload).of_enc_eq fun _ => rfl
  have hH : ComputableInPolyTime
      (fun n : ℕ => UnitaryOracleGateCode.gate (false, true, 2 * n, []))
      encUnary encUnitaryOracleGateCode :=
    computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop)
  have hcomb : ComputableInPolyTime
      (fun n : ℕ => ([UnitaryOracleGateCode.gate (false, false, 2 * n + 1,
        [2 * n + 2 + (n - 1), 2 * n])] : List UnitaryOracleGateCode))
      encUnary (encList encUnitaryOracleGateCode) := by
    have h1 : ComputableInPolyTime
        (fun n : ℕ => UnitaryOracleGateCode.gate (false, false, 2 * n + 1,
          [2 * n + 2 + (n - 1), 2 * n]))
        encUnary encUnitaryOracleGateCode :=
      computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop)
    fun_prop
  have hswap : ComputableInPolyTime (fun n : ℕ => swapGateCodes 0 (2 * n + 1))
      encUnary (encList encUnitaryOracleGateCode) := by
    have h1 : ComputableInPolyTime
        (fun n : ℕ => ([UnitaryOracleGateCode.gate (false, false, 0, [2 * n + 1]),
          UnitaryOracleGateCode.gate (false, false, 2 * n + 1, [0]),
          UnitaryOracleGateCode.gate (false, false, 0, [2 * n + 1])] :
          List UnitaryOracleGateCode))
        encUnary (encList encUnitaryOracleGateCode) := by
      have ha : ComputableInPolyTime
          (fun n : ℕ => UnitaryOracleGateCode.gate (false, false, 0, [2 * n + 1]))
          encUnary encUnitaryOracleGateCode :=
        computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop)
      have hb : ComputableInPolyTime
          (fun n : ℕ => UnitaryOracleGateCode.gate (false, false, 2 * n + 1, [0]))
          encUnary encUnitaryOracleGateCode :=
        computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop)
      fun_prop
    exact h1.of_enc_eq fun n => by simp [swapGateCodes_eq]
  have hbody : ComputableInPolyTime
      (fun n : ℕ =>
        [UnitaryOracleGateCode.gate (false, false, 2 * n + 2, [0])] ++
        ((List.range (n - 1)).map fun j =>
          UnitaryOracleGateCode.gate (false, false, 2 * n + 2 + j + 1, [2 * n + 2 + j, j + 1])) ++
        [UnitaryOracleGateCode.gate (false, true, 2 * n, []),
          UnitaryOracleGateCode.oracle .fwd (some (2 * n)) ((List.range n).map fun j => n + j),
          UnitaryOracleGateCode.gate (false, true, 2 * n, [])] ++
        [UnitaryOracleGateCode.gate (false, false, 2 * n + 1,
          [2 * n + 2 + (n - 1), 2 * n])] ++
        swapGateCodes 0 (2 * n + 1))
      encUnary (encList encUnitaryOracleGateCode) := by fun_prop
  have hcond : ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encUnary encBool := by fun_prop
  exact (hcond.ite' (ComputableInPolyTime.const []) hbody).of_enc_eq fun n => by
    simp [qmaReflectionCodes]

/-- The uniform QMA verifier deciding `unaryReflectionLang U` for any reflection-or-identity
oracle `U` with completeness `1` and soundness `0`. -/
def qmaReflectionVerifier : UniformUnitaryOracleVerifierFamily where
  width n := 3 * n + 2
  witnessLength n := n
  gates := qmaReflectionCodes
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_witnessLength := ComputableInPolyTime.id'
  computableInPolyTime_gates := computableInPolyTime_qmaReflectionCodes
  le_width n := by omega
  width_pos n := by omega
  add_witnessLength_le n := by omega
  wellFormed := wellFormed_qmaReflectionCodes

/-- Exact acceptance probability formula for `qmaReflectionVerifier`: on `x = 1^n` (`n ≥ 1`),
it accepts witness `ψ` with probability `‖(I - U n) ψ‖² / 4`; on `x ≠ 1^n` or `n = 0`, it
accepts with probability `0`. -/
private theorem qmaReflectionVerifier_acceptProb (U : QuantumOracle) (x : List Bool)
    (ψ : Qubits x.length) :
    qmaReflectionVerifier.acceptProb U x ψ =
      if x.length ≥ 1 ∧ x = List.replicate x.length true then
        ‖ψ - unitaryEquiv (U x.length) ψ‖ ^ 2 / 4
      else 0 := by
  let n := x.length
  let W := 3 * n + 2
  have hW : W = 3 * n + 2 := rfl
  by_cases hn0 : n = 0
  · obtain rfl : x = [] := List.eq_nil_of_length_eq_zero hn0
    have hgates0 : qmaReflectionVerifier.gates ([] : List Bool).length = [] := rfl
    change measureProb
      ((ofOracleCodes 2 U (qmaReflectionVerifier.gates ([] : List Bool).length)).eval
        (embedState (blockEmb 0 (by omega : 0 + 0 ≤ 2)) (inputState 2 []) ψ)) (accepting 2) = 0
    rw [hgates0, ofOracleCodes_nil, Circuit.eval_nil]
    rw [measureProb]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [embedState_apply]
    have hy0 : y ⟨0, by omega⟩ = true := (mem_accepting (by omega)).mp hy
    have hnot : ¬AgreeOff (blockEmb 0 (by omega : 0 + 0 ≤ 2)) y (inputState 2 []) := by
      intro ha
      have h0 := ha ⟨0, by omega⟩ (fun i => Fin.elim0 i)
      simp [inputState] at h0
      exact Bool.false_ne_true (h0.symm.trans hy0)
    simp [hnot]
  · have hn1 : 1 ≤ n := by omega
    -- Compute the classical prefix `initA ++ chainA` on `glue wQ z (inputState W x)`.
    let allOnes : Bool := decide (x = List.replicate n true)
    let wQ : Fin n ↪ Fin W := qmaReflectionVerifier.witnessQubits n
    have hwQ_val (i : Fin n) : (wQ i).1 = i.1 + n := rfl
    have hchain_run : ∀ (k : ℕ) (hk : k ≤ n - 1) (z : Fin n → Bool),
        let y₀ := glue wQ z (inputState W x)
        (ofOracleCodes W U
          ([.gate (false, false, 2 * n + 2, [0])] ++
            (List.range k).map fun j =>
              .gate (false, false, 2 * n + 2 + j + 1, [2 * n + 2 + j, j + 1]))).eval (ket y₀) =
        ket (fun i : Fin W =>
          if 2 * n + 2 ≤ i.1 ∧ i.1 ≤ 2 * n + 2 + k then
            decide (∀ j ≤ i.1 - (2 * n + 2), x.getD j false = true)
          else y₀ i) := by
      intro k hk z y₀
      have hbase_y (j : ℕ) (hj : j < n) : y₀ ⟨j, by omega⟩ = x.getD j false := by
        have hnot : ∀ i : Fin n, wQ i ≠ ⟨j, by omega⟩ := fun i hi => by
          have := congrArg Fin.val hi; rw [hwQ_val] at this; dsimp only at this; omega
        dsimp only [y₀]
        rw [glue_of_not _ _ _ hnot]
        rfl
      have hzero_y (j : ℕ) (hj : 2 * n ≤ j) (hjW : j < W) : y₀ ⟨j, hjW⟩ = false := by
        have hnot : ∀ i : Fin n, wQ i ≠ ⟨j, hjW⟩ := fun i hi => by
          have := congrArg Fin.val hi; rw [hwQ_val] at this; dsimp only at this; omega
        dsimp only [y₀]
        rw [glue_of_not _ _ _ hnot]
        dsimp only [inputState]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      have hread (y : Fin W → Bool) (idx : Fin W) : (List.ofFn y).getD idx.1 false = y idx := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact idx.2),
          List.getElem_ofFn]
        rfl
      induction k with
      | zero =>
        have h1 : GateCode.toPlacedGate? W (false, 2 * n + 2, [0]) =
            some ⟨2, Gate.cnot, ⟨![⟨0, by omega⟩, ⟨2 * n + 2, by omega⟩], by
              intro i j hij; fin_cases i <;> fin_cases j <;>
                first | rfl | simp [Fin.ext_iff] at hij⟩⟩ := by
          have hc : 0 < W ∧ 2 * n + 2 < W ∧ 0 ≠ 2 * n + 2 := by omega
          rw [GateCode.toPlacedGate?, dite_eq_left_of_eq_true (eq_true hc)]
        simp only [List.range_zero, List.map_nil, List.append_nil, ofOracleCodes_eq_filterMap,
          List.filterMap_cons, List.filterMap_nil, UnitaryOracleGateCode.toPlacedGate?_gate,
          PhaseGateCode.toPlacedGate?, h1, Circuit.eval_cons, Circuit.eval_nil]
        rw [GateCode.eval_toPlacedGate_ket h1 (by omega)]
        congr 1; funext i
        simp only [List.all_cons, List.all_nil, Bool.and_true, hread _ ⟨0, by omega⟩]
        by_cases hi : i = ⟨2 * n + 2, by omega⟩
        · subst hi
          simp only [Function.update_self, hzero_y (2 * n + 2) (by omega) (by omega),
            Bool.false_xor, hbase_y 0 (by omega), le_refl, add_zero, and_self, ↓reduceIte,
            Nat.sub_self, Nat.le_zero, forall_eq, Bool.decide_coe]
        · rw [Function.update_of_ne hi]
          have hne : ¬(2 * n + 2 ≤ i.1 ∧ i.1 ≤ 2 * n + 2 + 0) := by
            intro h; exact hi (Fin.ext (by dsimp only; omega))
          simp [hne]
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc,
          ofOracleCodes_append, Circuit.eval_append, ih (by omega) hbase_y]
        have htof : GateCode.toPlacedGate? W (false, 2 * n + 2 + k + 1, [2 * n + 2 + k, k + 1]) =
            some ⟨3, Gate.toffoli, ⟨![⟨2 * n + 2 + k, by omega⟩, ⟨k + 1, by omega⟩,
              ⟨2 * n + 2 + k + 1, by omega⟩], by
              intro i j hij; fin_cases i <;> fin_cases j <;>
                first | rfl | (simp [Fin.ext_iff] at hij; done) |
                  (simp [Fin.ext_iff] at hij; omega)⟩⟩ := by
          have hc : 2 * n + 2 + k < W ∧ k + 1 < W ∧ 2 * n + 2 + k + 1 < W ∧
              2 * n + 2 + k ≠ k + 1 ∧ 2 * n + 2 + k ≠ 2 * n + 2 + k + 1 ∧
              k + 1 ≠ 2 * n + 2 + k + 1 := by omega
          rw [GateCode.toPlacedGate?, dite_eq_left_of_eq_true (eq_true hc)]
        simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
          UnitaryOracleGateCode.toPlacedGate?_gate,
            PhaseGateCode.toPlacedGate?, htof,
          Circuit.eval_cons, Circuit.eval_nil]
        rw [GateCode.eval_toPlacedGate_ket htof (by omega)]
        congr 1; funext i
        simp only [List.all_cons, List.all_nil, Bool.and_true,
          hread _ ⟨2 * n + 2 + k, by omega⟩, hread _ ⟨k + 1, by omega⟩]
        by_cases hi : i = ⟨2 * n + 2 + k + 1, by omega⟩
        · subst hi
          rw [Function.update_self]
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), hzero_y (2 * n + 2 + k + 1) (by omega) (by omega),
            Bool.false_xor, hbase_y (k + 1) (by omega), Nat.add_sub_cancel_left]
          have hsub : 2 * n + 2 + k + 1 - (2 * n + 2) = k + 1 := by omega
          rw [hsub, Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨hle, hlast⟩ j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hlt | rfl
            · exact hle j (Nat.lt_succ_iff.mp hlt)
            · exact hlast
          · intro hall
            exact ⟨fun j hj => hall j (by omega), hall (k + 1) le_rfl⟩
        · rw [Function.update_of_ne hi]
          have hiff : (2 * n + 2 ≤ i.1 ∧ i.1 ≤ 2 * n + 2 + k) ↔
              (2 * n + 2 ≤ i.1 ∧ i.1 ≤ 2 * n + 2 + (k + 1)) := by
            have hne : i.1 ≠ 2 * n + 2 + k + 1 := fun h => hi (Fin.ext h)
            omega
          by_cases h : 2 * n + 2 ≤ i.1 ∧ i.1 ≤ 2 * n + 2 + k
          · simp [h, hiff.mp h]
          · simp [h, mt hiff.mpr h]
    -- The `aBase + (n - 1)` bit after `initA ++ chainA` equals `allOnes`!
    have hallOnes_eq : decide (∀ j ≤ n - 1, x.getD j false = true) = allOnes := by
      rw [Bool.eq_iff_iff]
      simp only [allOnes, decide_eq_true_eq]
      constructor
      · intro h
        apply List.ext_getElem (by simp [n])
        intro j hj1 _
        have hj := h j (by omega)
        simpa [List.getD_eq_getElem?_getD, hj1] using hj
      · intro hx j hj
        rw [hx]
        simp [List.getD_eq_getElem?_getD, show j < n by omega]
    -- Let `xBase : Fin W → Bool` be the basis state off the witness qubits after `initA ++ chainA`.
    let xBase : Fin W → Bool := fun i =>
      if 2 * n + 2 ≤ i.1 ∧ i.1 ≤ 2 * n + 2 + (n - 1) then
        decide (∀ j ≤ i.1 - (2 * n + 2), x.getD j false = true)
      else inputState W x i
    have hprefix_embed :
        (ofOracleCodes W U
          ([.gate (false, false, 2 * n + 2, [0])] ++
            (List.range (n - 1)).map fun j =>
              .gate (false, false, 2 * n + 2 + j + 1, [2 * n + 2 + j, j + 1]))).eval
          (embedState wQ (inputState W x) ψ) =
        embedState wQ xBase ψ := by
      rw [embedState_eq_sum, embedState_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, hchain_run (n - 1) le_rfl z]
      congr 2; funext i
      by_cases hi : ∃ j : Fin n, wQ j = i
      · obtain ⟨j, rfl⟩ := hi
        have hjv : (wQ j).1 = j.1 + n := hwQ_val j
        have hnot : ¬(2 * n + 2 ≤ (wQ j).1 ∧ (wQ j).1 ≤ 2 * n + 2 + (n - 1)) := by omega
        simp [hnot, glue_apply_emb]
      · push Not at hi
        simp [glue_of_not _ _ _ hi, xBase]
    -- Now compute the Hadamard test `H(c) · c-U_n(c, wQ) · H(c)` on `embedState wQ xBase ψ`!
    have hxBase_c : xBase ⟨2 * n, by omega⟩ = false := by
      simp [xBase, inputState, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show x.length ≤ 2 * n by omega)]
    have hxBase_out : xBase ⟨2 * n + 1, by omega⟩ = false := by
      simp [xBase, inputState, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show x.length ≤ 2 * n + 1 by omega)]
    have hxBase_a : xBase ⟨2 * n + 2 + (n - 1), by omega⟩ = allOnes := by
      have hle1 : 2 * n + 2 ≤ 2 * n + 2 + (n - 1) := by omega
      have hsub : 2 * n + 2 + (n - 1) - (2 * n + 2) = n - 1 := by omega
      simp only [xBase, hle1, le_refl, and_self, ↓reduceIte, hsub]
      exact hallOnes_eq
    let cFin : Fin W := ⟨2 * n, by omega⟩
    let outFin : Fin W := ⟨2 * n + 1, by omega⟩
    let aFin : Fin W := ⟨2 * n + 2 + (n - 1), by omega⟩
    let targets : List ℕ := (List.range n).map fun j => n + j
    have htargets_wf : (2 * n :: targets).Nodup ∧ ∀ i ∈ 2 * n :: targets, i < W := by
      refine ⟨List.nodup_cons.mpr ⟨?_, (List.nodup_range).map (fun _ _ h => by omega)⟩, ?_⟩
      · intro h; obtain ⟨j, hj, hEq⟩ := List.mem_map.mp h; rw [List.mem_range] at hj; omega
      · intro i hi; rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi; rw [List.mem_range] at hj; omega
    have hH : GateCode.toPlacedGate? W (true, 2 * n, []) =
        some ⟨1, Gate.hadamard, ⟨![cFin], fun i j _ => Subsingleton.elim i j⟩⟩ := by
      simp [GateCode.toPlacedGate?, show 2 * n < W by omega, cFin]
    have hH_ket (y : Fin W → Bool) :
        (ofOracleCodes W U [.gate (false, true, 2 * n, [])]).eval (ket y) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update y cFin false) +
          ((if y cFin then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
            ket (Function.update y cFin true) := by
      simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
        UnitaryOracleGateCode.toPlacedGate?_gate,
          PhaseGateCode.toPlacedGate?, hH,
        Circuit.eval_cons, Circuit.eval_nil]
      rw [GateCode.eval_toPlacedGate_hadamard_ket hH (by omega), Fintype.sum_bool]
      simp [cFin, add_comm]
    -- Action of `c-U_n` on `embedState wQ y φ` when `y cFin = false` vs `y cFin = true`:
    have hcU_embed (y : Fin W → Bool) (φ : Qubits n) :
        (ofOracleCodes W U [.oracle .fwd (some (2 * n)) targets]).eval (embedState wQ y φ) =
          embedState wQ y (if y cFin then unitaryEquiv (U n) φ else φ) := by
      have hlen_t : targets.length = n := by simp [targets]
      have horc : UnitaryOracleGateCode.toPlacedGate? W U (.oracle .fwd (some (2 * n)) targets) =
          some ⟨targets.length + 1,
            controlledGate (OracleOpKind.apply .fwd (U targets.length)),
            UnitaryOracleGateCode.wireEmb (2 * n :: targets) htargets_wf.1 htargets_wf.2⟩ := by
        rw [UnitaryOracleGateCode.toPlacedGate?_oracle_some,
          dite_eq_left_of_eq_true (eq_true htargets_wf)]
      simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil, horc,
        Circuit.eval_cons, Circuit.eval_nil]
      let pU : PlacedGate W := ⟨targets.length + 1,
        controlledGate (OracleOpKind.apply .fwd (U targets.length)),
        UnitaryOracleGateCode.wireEmb (2 * n :: targets) htargets_wf.1 htargets_wf.2⟩
      change pU.eval (embedState wQ y φ) = _
      ext z
      rw [embedState_eq_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply, embedState_apply]
      simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, PlacedGate.eval_ket_apply,
        PlacedGate.matrix_apply, smul_eq_mul, pU]
      have hwire_succ (i : Fin targets.length) :
          (UnitaryOracleGateCode.wireEmb (2 * n :: targets) htargets_wf.1 htargets_wf.2 i.succ).1 =
            n + i.1 := by
        have hi : i.1 < n := hlen_t ▸ i.2
        change (2 * n :: targets)[i.1 + 1]'(by simp [targets, hi]) = n + i.1
        simp [targets]
      have hwires_eq : ∀ j : Fin W, (¬∃ i, UnitaryOracleGateCode.wireEmb (2 * n :: targets)
          htargets_wf.1 htargets_wf.2 i = j) ↔ (j ≠ cFin ∧ ∀ i : Fin n, wQ i ≠ j) := by
        intro j
        constructor
        · intro h
          refine ⟨fun hEq => h ⟨0, hEq.symm⟩, fun i hi =>
            h ⟨(⟨i.1, by simp [targets]⟩ : Fin targets.length).succ, ?_⟩⟩
          apply Fin.ext
          rw [hwire_succ]
          have := congrArg Fin.val hi; rw [hwQ_val] at this; dsimp only; omega
        · rintro ⟨hjc, hjw⟩ ⟨i, rfl⟩
          cases i using Fin.cases with
          | zero => exact hjc rfl
          | succ i' =>
            have hi' : i'.1 < n := by simpa [targets] using i'.2
            refine hjw ⟨i'.1, hi'⟩ ?_
            apply Fin.ext
            rw [hwQ_val, hwire_succ]; dsimp only; omega
      have hagree_glue (w : Fin n → Bool) :
          (∀ j, (¬∃ i, UnitaryOracleGateCode.wireEmb (2 * n :: targets)
              htargets_wf.1 htargets_wf.2 i = j) → z j = glue wQ w y j) ↔
          (∀ j, j ≠ cFin → (∀ i : Fin n, wQ i ≠ j) → z j = y j) := by
        refine forall_congr' fun j => ?_
        rw [hwires_eq, and_imp]
        refine imp_congr_right fun _ => imp_congr_right fun hjw => ?_
        rw [glue_of_not _ _ _ hjw]
      have hc_not_wQ : ∀ i : Fin n, wQ i ≠ cFin := fun i hi => by
        have := congrArg Fin.val hi; rw [hwQ_val] at this; dsimp only [cFin] at this; omega
      by_cases hAg : AgreeOff wQ z y
      · rw [ite_eq_left hAg]
        have hzc : z cFin = y cFin := hAg cFin hc_not_wQ
        have hcond (w : Fin n → Bool) : ∀ j, (¬∃ i, UnitaryOracleGateCode.wireEmb (2 * n :: targets)
            htargets_wf.1 htargets_wf.2 i = j) → z j = glue wQ w y j :=
          (hagree_glue w).mpr fun j _ hjw => hAg j hjw
        have htail_glue (w : Fin n → Bool) :
            Fin.tail ((glue wQ w y) ∘
              UnitaryOracleGateCode.wireEmb (2 * n :: targets) htargets_wf.1 htargets_wf.2) =
            fun i : Fin targets.length => w ⟨i.1, hlen_t ▸ i.2⟩ := by
          funext i
          have hi : i.1 < n := hlen_t ▸ i.2
          have hmem : UnitaryOracleGateCode.wireEmb (2 * n :: targets) htargets_wf.1 htargets_wf.2
              i.succ = wQ ⟨i.1, hi⟩ := by
            apply Fin.ext; rw [hwire_succ, hwQ_val]; dsimp only; omega
          change glue wQ w y _ = _
          rw [hmem, glue_apply_emb]
        have htail_z :
            Fin.tail (z ∘
              UnitaryOracleGateCode.wireEmb (2 * n :: targets) htargets_wf.1 htargets_wf.2) =
            fun i : Fin targets.length => z (wQ ⟨i.1, hlen_t ▸ i.2⟩) := by
          funext i
          have hi : i.1 < n := hlen_t ▸ i.2
          have hmem : UnitaryOracleGateCode.wireEmb (2 * n :: targets) htargets_wf.1 htargets_wf.2
              i.succ = wQ ⟨i.1, hi⟩ := by
            apply Fin.ext; rw [hwire_succ, hwQ_val]; dsimp only; omega
          change z _ = _
          rw [hmem]
        have h0_glue (w : Fin n → Bool) :
            (glue wQ w y ∘
              UnitaryOracleGateCode.wireEmb (2 * n :: targets) htargets_wf.1 htargets_wf.2) 0 =
            y cFin := by
          change glue wQ w y cFin = y cFin
          exact glue_of_not _ _ _ hc_not_wQ
        have h0_z : (z ∘
            UnitaryOracleGateCode.wireEmb (2 * n :: targets) htargets_wf.1 htargets_wf.2) 0 =
            z cFin := rfl
        have hU_cast : ∀ (k : ℕ) (hk : k = n) (u v : Fin k → Bool),
            (U k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) u v =
              (U n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (fun j => u ⟨j.1, hk.symm ▸ j.2⟩)
                (fun j => v ⟨j.1, hk.symm ▸ j.2⟩) := by
          rintro k rfl u v; rfl
        have hterm (w : Fin n → Bool) :
            φ.ofLp w * (if ∀ j, (¬∃ i, UnitaryOracleGateCode.wireEmb (2 * n :: targets)
                htargets_wf.1 htargets_wf.2 i = j) → z j = glue wQ w y j then
              (controlledGate (OracleOpKind.apply .fwd (U targets.length)) : Matrix _ _ ℂ)
                (z ∘ UnitaryOracleGateCode.wireEmb (2 * n :: targets) htargets_wf.1 htargets_wf.2)
                (glue wQ w y ∘
                  UnitaryOracleGateCode.wireEmb (2 * n :: targets) htargets_wf.1 htargets_wf.2)
            else 0) =
            if y cFin then (U n : Matrix _ _ ℂ) (z ∘ wQ) w * φ.ofLp w
            else if z ∘ wQ = w then φ.ofLp w else 0 := by
          rw [ite_eq_left (hcond w), controlledGate_apply, h0_z, h0_glue, hzc, ite_eq_left rfl,
            htail_z, htail_glue, OracleOpKind.apply_fwd]
          cases hyc : y cFin
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hEq : ((fun i : Fin targets.length => z (wQ ⟨i.1, hlen_t ▸ i.2⟩)) =
                fun i : Fin targets.length => w ⟨i.1, hlen_t ▸ i.2⟩) ↔ (z ∘ wQ = w) := by
              constructor
              · intro h; funext j
                exact congrFun h ⟨j.1, hlen_t.symm ▸ j.2⟩
              · intro h; funext j; exact congrFun h ⟨j.1, hlen_t ▸ j.2⟩
            by_cases hzw : z ∘ wQ = w
            · rw [ite_eq_left (hEq.mpr hzw), ite_eq_left hzw, mul_one]
            · rw [ite_eq_right (mt hEq.mp hzw), ite_eq_right hzw, mul_zero]
          · simp only [↓reduceIte, mul_comm (φ.ofLp w)]
            congr 1
            exact hU_cast targets.length hlen_t _ _
        refine (Finset.sum_congr rfl fun w _ => hterm w).trans ?_
        cases hyc : y cFin
        · simp [Finset.sum_ite_eq]
        · simp [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
      · rw [ite_eq_right hAg]
        refine Finset.sum_eq_zero fun w _ => ?_
        have hzero : (if ∀ j, (¬∃ i, UnitaryOracleGateCode.wireEmb (2 * n :: targets)
              htargets_wf.1 htargets_wf.2 i = j) → z j = glue wQ w y j then
            (controlledGate (OracleOpKind.apply .fwd (U targets.length)) : Matrix _ _ ℂ)
              (z ∘ UnitaryOracleGateCode.wireEmb (2 * n :: targets) htargets_wf.1 htargets_wf.2)
              (glue wQ w y ∘
                UnitaryOracleGateCode.wireEmb (2 * n :: targets) htargets_wf.1 htargets_wf.2)
          else 0) = 0 := by
          by_cases hcond : ∀ j, (¬∃ i, UnitaryOracleGateCode.wireEmb (2 * n :: targets)
              htargets_wf.1 htargets_wf.2 i = j) → z j = glue wQ w y j
          · have hrest := (hagree_glue w).mp hcond
            have hne_c : z cFin ≠ y cFin := by
              intro heq
              apply hAg
              intro j hjw
              by_cases hjc : j = cFin
              · exact hjc ▸ heq
              · exact hrest j hjc hjw
            rw [ite_eq_left hcond, controlledGate_apply]
            have h0_glue : (glue wQ w y ∘ UnitaryOracleGateCode.wireEmb (2 * n :: targets)
                htargets_wf.1 htargets_wf.2) 0 = y cFin := by
              change glue wQ w y cFin = y cFin; exact glue_of_not _ _ _ hc_not_wQ
            have h0_z : (z ∘ UnitaryOracleGateCode.wireEmb (2 * n :: targets)
                htargets_wf.1 htargets_wf.2) 0 = z cFin := rfl
            rw [h0_z, h0_glue, ite_eq_right hne_c]
          · exact ite_eq_right hcond
        rw [mul_eq_zero]
        exact Or.inr (by convert hzero)
    -- Combine `H(c)`, `c-U_n`, `H(c)`:
    have hH_embed (y : Fin W → Bool) (φ : Qubits n) :
        (ofOracleCodes W U [.gate (false, true, 2 * n, [])]).eval (embedState wQ y φ) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • embedState wQ (Function.update y cFin false) φ +
          ((if y cFin then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
            embedState wQ (Function.update y cFin true) φ := by
      have hc_not_wQ : ∀ i : Fin n, wQ i ≠ cFin := fun i hi => by
        have := congrArg Fin.val hi; rw [hwQ_val] at this; dsimp only [cFin] at this; omega
      have hupd_glue (z : Fin n → Bool) (b : Bool) :
          Function.update (glue wQ z y) cFin b = glue wQ z (Function.update y cFin b) := by
        funext i
        by_cases hic : i = cFin
        · subst hic; simp [glue_of_not _ _ _ hc_not_wQ]
        · rw [Function.update_of_ne hic]
          by_cases hi : ∃ j, wQ j = i
          · obtain ⟨j, rfl⟩ := hi; simp [glue_apply_emb]
          · push Not at hi
            rw [glue_of_not _ _ _ hi, glue_of_not _ _ _ hi, Function.update_of_ne hic]
      rw [embedState_eq_sum, embedState_eq_sum, embedState_eq_sum, map_sum, Finset.smul_sum,
        Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, hH_ket, glue_of_not _ _ _ hc_not_wQ, hupd_glue, hupd_glue, smul_add,
        smul_smul, smul_smul, mul_comm (φ.ofLp z), mul_comm (φ.ofLp z), ← smul_smul, ← smul_smul]
    have hHalf : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hTest_state :
        (ofOracleCodes W U [.gate (false, true, 2 * n, []),
          .oracle .fwd (some (2 * n)) targets, .gate (false, true, 2 * n, [])]).eval
          (embedState wQ xBase ψ) =
        embedState wQ xBase ((1 / 2 : ℂ) • (ψ + unitaryEquiv (U n) ψ)) +
        embedState wQ (Function.update xBase cFin true)
          ((1 / 2 : ℂ) • (ψ - unitaryEquiv (U n) ψ)) := by
      have hsplit : ([UnitaryOracleGateCode.gate (false, true, 2 * n, []),
          .oracle .fwd (some (2 * n)) targets, .gate (false, true, 2 * n, [])] :
          List UnitaryOracleGateCode) =
          [.gate (false, true, 2 * n, [])] ++
            ([.oracle .fwd (some (2 * n)) targets] ++ [.gate (false, true, 2 * n, [])]) := rfl
      have hxBase_c' : xBase cFin = false := hxBase_c
      have hupd_c : Function.update xBase cFin false = xBase :=
        Function.update_eq_self_iff.mpr hxBase_c'.symm
      rw [hsplit, ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append,
        Circuit.eval_append, hH_embed, hxBase_c', hupd_c]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, map_add, map_smul, hcU_embed,
        hxBase_c', Function.update_self, hH_embed, Function.update_idem, hupd_c,
        smul_add, smul_sub, smul_neg, neg_smul, smul_smul, neg_mul, hHalf, map_sub]
      abel
    -- Apply `combine` (`Toffoli out [aFin, cFin]`) and `swapGateCodes 0 out`:
    have htof_out : GateCode.toPlacedGate? W (false, 2 * n + 1, [2 * n + 2 + (n - 1), 2 * n]) =
        some ⟨3, Gate.toffoli, ⟨![aFin, cFin, outFin], by
          intro i j hij; fin_cases i <;> fin_cases j <;>
            first | rfl | (simp [Fin.ext_iff, aFin, cFin, outFin] at hij; done) |
              (simp [Fin.ext_iff, aFin, cFin, outFin] at hij; omega)⟩⟩ := by
      have hcond : 2 * n + 2 + (n - 1) < W ∧ 2 * n < W ∧ 2 * n + 1 < W ∧
          2 * n + 2 + (n - 1) ≠ 2 * n ∧ 2 * n + 2 + (n - 1) ≠ 2 * n + 1 ∧
          2 * n ≠ 2 * n + 1 := by omega
      rw [GateCode.toPlacedGate?, dite_eq_left_of_eq_true (eq_true hcond)]
    have hread (y : Fin W → Bool) (idx : Fin W) : (List.ofFn y).getD idx.1 false = y idx := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact idx.2),
        List.getElem_ofFn]
      rfl
    have hcomb_swap_embed (y : Fin W → Bool) (φ : Qubits n)
        (hy_a : y aFin = allOnes) (hy_out : y outFin = false) :
        let y' := Function.update (Function.update
          (Function.update y outFin (allOnes && y cFin))
          ⟨0, by omega⟩ (allOnes && y cFin)) outFin (y ⟨0, by omega⟩)
        (ofOracleCodes W U ([.gate (false, false, 2 * n + 1, [2 * n + 2 + (n - 1), 2 * n])] ++
          swapGateCodes 0 (2 * n + 1))).eval (embedState wQ y φ) =
        embedState wQ y' φ := by
      intro y'
      have hout_not_wQ : ∀ i : Fin n, wQ i ≠ outFin := fun i hi => by
        have := congrArg Fin.val hi; rw [hwQ_val] at this; dsimp only [outFin] at this; omega
      have h0_not_wQ : ∀ i : Fin n, wQ i ≠ ⟨0, by omega⟩ := fun i hi => by
        have := congrArg Fin.val hi; rw [hwQ_val] at this; dsimp only at this; omega
      have ha_not_wQ : ∀ i : Fin n, wQ i ≠ aFin := fun i hi => by
        have := congrArg Fin.val hi; rw [hwQ_val] at this; dsimp only [aFin] at this; omega
      have hc_not_wQ : ∀ i : Fin n, wQ i ≠ cFin := fun i hi => by
        have := congrArg Fin.val hi; rw [hwQ_val] at this; dsimp only [cFin] at this; omega
      rw [ofOracleCodes_append, Circuit.eval_append, embedState_eq_sum, embedState_eq_sum,
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, map_smul]
      congr 1
      have htof_eval : (ofOracleCodes W U
          [.gate (false, false, 2 * n + 1, [2 * n + 2 + (n - 1), 2 * n])]).eval
            (ket (glue wQ z y)) =
          ket (Function.update (glue wQ z y) ⟨2 * n + 1, by omega⟩ (allOnes && y cFin)) := by
        simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
          UnitaryOracleGateCode.toPlacedGate?_gate,
            PhaseGateCode.toPlacedGate?, htof_out,
          Circuit.eval_cons, Circuit.eval_nil]
        rw [GateCode.eval_toPlacedGate_ket htof_out (by omega)]
        simp only [List.all_cons, List.all_nil, Bool.and_true]
        rw [hread _ aFin, hread _ cFin, glue_of_not _ _ _ ha_not_wQ, glue_of_not _ _ _ hc_not_wQ,
          glue_of_not _ _ _ hout_not_wQ, hy_a, hy_out, Bool.false_xor]
      rw [htof_eval, eval_swapGateCodes_ket (by omega) (by omega) U]
      congr 1; funext i
      have hne0out : (⟨0, by omega⟩ : Fin W) ≠ outFin := fun h => by
        have := congrArg Fin.val h; simp [outFin] at this
      rw [show (⟨2 * n + 1, by omega⟩ : Fin W) = outFin from rfl,
        Function.update_self, Function.update_of_ne hne0out]
      by_cases hi : ∃ j, wQ j = i
      · obtain ⟨j, rfl⟩ := hi
        have h1 : wQ j ≠ outFin := hout_not_wQ j
        have h2 : wQ j ≠ ⟨0, by omega⟩ := h0_not_wQ j
        rw [glue_apply_emb, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h1, glue_apply_emb]
      · push Not at hi
        rw [glue_of_not _ _ _ hi, glue_of_not _ _ _ h0_not_wQ]
        dsimp only [y']
        by_cases hio : i = outFin
        · subst hio; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hio, Function.update_of_ne hio]
          by_cases hi0 : i = ⟨0, by omega⟩
          · subst hi0; rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hi0, Function.update_of_ne hi0,
              Function.update_of_ne hio, Function.update_of_ne hio, glue_of_not _ _ _ hi]
    -- Assemble the whole circuit on `embedState wQ (inputState W x) ψ`:
    have hfinal :
        (ofOracleCodes W U (qmaReflectionCodes n)).eval
          (embedState wQ (inputState W x) ψ) =
        embedState wQ
          (Function.update (Function.update
            (Function.update xBase outFin false) ⟨0, by omega⟩ false)
            outFin (xBase ⟨0, by omega⟩))
          ((1 / 2 : ℂ) • (ψ + unitaryEquiv (U n) ψ)) +
        embedState wQ
          (Function.update (Function.update
            (Function.update (Function.update xBase cFin true) outFin allOnes)
            ⟨0, by omega⟩ allOnes) outFin ((Function.update xBase cFin true) ⟨0, by omega⟩))
          ((1 / 2 : ℂ) • (ψ - unitaryEquiv (U n) ψ)) := by
      unfold qmaReflectionCodes
      rw [ite_eq_right hn0]
      have hassoc :
          (([.gate (false, false, 2 * n + 2, [0])] ++
              (List.range (n - 1)).map fun j =>
                .gate (false, false, 2 * n + 2 + j + 1, [2 * n + 2 + j, j + 1])) ++
            [.gate (false, true, 2 * n, []), .oracle .fwd (some (2 * n)) targets,
              .gate (false, true, 2 * n, [])] ++
            [.gate (false, false, 2 * n + 1, [2 * n + 2 + (n - 1), 2 * n])] ++
            swapGateCodes 0 (2 * n + 1)) =
          (([.gate (false, false, 2 * n + 2, [0])] ++
              (List.range (n - 1)).map fun j =>
                .gate (false, false, 2 * n + 2 + j + 1, [2 * n + 2 + j, j + 1])) ++
            ([.gate (false, true, 2 * n, []), .oracle .fwd (some (2 * n)) targets,
              .gate (false, true, 2 * n, [])] ++
            ([.gate (false, false, 2 * n + 1, [2 * n + 2 + (n - 1), 2 * n])] ++
              swapGateCodes 0 (2 * n + 1)))) := by simp [List.append_assoc]
      rw [hassoc, ofOracleCodes_append, Circuit.eval_append, hprefix_embed,
        ofOracleCodes_append, Circuit.eval_append, hTest_state, map_add]
      have hne_ac : aFin ≠ cFin := fun h => by
        have := congrArg Fin.val h; simp [aFin, cFin] at this; omega
      have hne_oc : outFin ≠ cFin := fun h => by
        have := congrArg Fin.val h; simp [outFin, cFin] at this
      rw [hcomb_swap_embed xBase _ hxBase_a hxBase_out,
        hcomb_swap_embed (Function.update xBase cFin true) _
          (by rw [Function.update_of_ne hne_ac, hxBase_a])
          (by rw [Function.update_of_ne hne_oc, hxBase_out])]
      have hxBase_c' : xBase cFin = false := hxBase_c
      simp [hxBase_c']
    -- Finally compute `measureProb` on `accepting W` (qubit 0 = true)!
    change measureProb ((ofOracleCodes W U (qmaReflectionCodes n)).eval
      (embedState wQ (inputState W x) ψ)) (accepting W) = _
    rw [hfinal]
    have hne0out : (⟨0, by omega⟩ : Fin W) ≠ outFin := fun h => by
      have := congrArg Fin.val h; simp [outFin] at this
    have h0_not_wQ : ∀ i : Fin n, wQ i ≠ ⟨0, by omega⟩ := fun i hi => by
      have := congrArg Fin.val hi; rw [hwQ_val] at this; dsimp only at this; omega
    -- First summand has qubit `0 = false`, so it vanishes on `accepting W`!
    have hfirst_zero (y : Fin W → Bool) (hy : y ∈ accepting W) :
        (embedState wQ
          (Function.update (Function.update
            (Function.update xBase outFin false) ⟨0, by omega⟩ false)
            outFin (xBase ⟨0, by omega⟩))
          ((1 / 2 : ℂ) • (ψ + unitaryEquiv (U n) ψ))).ofLp y = 0 := by
      rw [embedState_apply, ite_eq_right]
      intro ha
      have h0 := ha ⟨0, by omega⟩ h0_not_wQ
      rw [Function.update_of_ne hne0out, Function.update_self] at h0
      rw [(mem_accepting (by omega)).mp hy] at h0
      cases h0
    by_cases hall : x = List.replicate n true
    · have ha_true : allOnes = true := decide_eq_true hall
      rw [ite_eq_left ⟨hn1, hall⟩, measureProb]
      let y1 := Function.update (Function.update
        (Function.update xBase outFin false) ⟨0, by omega⟩ false)
        outFin (xBase ⟨0, by omega⟩)
      let y2 := Function.update (Function.update
        (Function.update (Function.update xBase cFin true) outFin allOnes)
        ⟨0, by omega⟩ allOnes) outFin ((Function.update xBase cFin true) ⟨0, by omega⟩)
      have hsum_eq : ∑ y ∈ accepting W,
          ‖(embedState wQ y1 ((1 / 2 : ℂ) • (ψ + unitaryEquiv (U n) ψ)) +
            embedState wQ y2 ((1 / 2 : ℂ) • (ψ - unitaryEquiv (U n) ψ))).ofLp y‖ ^ 2 =
          ∑ y : Fin W → Bool,
            ‖(embedState wQ
              (Function.update (Function.update
                (Function.update (Function.update xBase cFin true) outFin true)
                ⟨0, by omega⟩ true) outFin ((Function.update xBase cFin true) ⟨0, by omega⟩))
              ((1 / 2 : ℂ) • (ψ - unitaryEquiv (U n) ψ))).ofLp y‖ ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ (accepting W))]
        · refine Finset.sum_congr rfl fun y hy => ?_
          rw [WithLp.ofLp_add, Pi.add_apply, hfirst_zero y hy, zero_add]
          simp only [y2, ha_true]
        · intro y _ hy
          rw [embedState_apply, ite_eq_right]
          · simp
          · intro ha
            apply hy
            rw [mem_accepting (by omega), ha ⟨0, by omega⟩ h0_not_wQ,
              Function.update_of_ne hne0out, Function.update_self]
      rw [hsum_eq, ← EuclideanSpace.norm_sq_eq, LinearIsometry.norm_map, norm_smul]
      norm_num
      ring
    · have ha_false : allOnes = false := decide_eq_false hall
      rw [ite_eq_right (fun h => hall h.2), measureProb]
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [WithLp.ofLp_add, Pi.add_apply, hfirst_zero y hy, zero_add, ha_false, embedState_apply,
        ite_eq_right]
      · simp
      · intro ha
        have h0 := ha ⟨0, by omega⟩ h0_not_wQ
        rw [Function.update_of_ne hne0out, Function.update_self] at h0
        rw [(mem_accepting (by omega)).mp hy] at h0
        cases h0

/-- Reflection gate negates its defining pure state. -/
private theorem unitaryEquiv_reflectionGate_self {n : ℕ} (ψ : ComplexSphere (2 ^ n)) :
    unitaryEquiv (reflectionGate ψ) (bitsVecOfSphere ψ) = -(bitsVecOfSphere ψ) := by
  ext y
  simp only [unitaryEquiv_apply, reflectionGate_val, reflectionMatrix_apply, Matrix.mulVec,
    dotProduct,
    sub_mul, Finset.sum_sub_distrib, WithLp.ofLp_neg, Pi.neg_apply]
  have h1 : ∑ z : Fin n → Bool, (if y = z then (1 : ℂ) else 0) * (bitsVecOfSphere ψ).ofLp z =
      (bitsVecOfSphere ψ).ofLp y := by
    rw [Finset.sum_eq_single y (fun b _ hby => by simp [hby.symm]) (by simp)]
    simp
  have h2 : ∑ z : Fin n → Bool,
      2 * ((bitsVecOfSphere ψ).ofLp y * star ((bitsVecOfSphere ψ).ofLp z)) *
        (bitsVecOfSphere ψ).ofLp z =
      2 * (bitsVecOfSphere ψ).ofLp y := by
    have hvv : ∑ z : Fin n → Bool,
        star ((bitsVecOfSphere ψ).ofLp z) * (bitsVecOfSphere ψ).ofLp z = 1 := by
      have hsq : ∑ z : Fin n → Bool,
          star ((bitsVecOfSphere ψ).ofLp z) * (bitsVecOfSphere ψ).ofLp z =
          ((‖bitsVecOfSphere ψ‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq]; push_cast
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm]
        norm_cast
      rw [hsq, norm_bitsVecOfSphere]; norm_num
    calc ∑ z : Fin n → Bool,
          2 * ((bitsVecOfSphere ψ).ofLp y * star ((bitsVecOfSphere ψ).ofLp z)) *
            (bitsVecOfSphere ψ).ofLp z
        = 2 * (bitsVecOfSphere ψ).ofLp y *
            ∑ z : Fin n → Bool, star ((bitsVecOfSphere ψ).ofLp z) *
              (bitsVecOfSphere ψ).ofLp z := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = 2 * (bitsVecOfSphere ψ).ofLp y := by rw [hvv, mul_one]
  rw [h1, h2]; ring

/-- For any reflection-or-identity quantum oracle `U`, `unaryReflectionLang U ∈ QMAWithOracle U`. -/
theorem unaryReflectionLang_mem_QMAWithOracle {U : QuantumOracle}
    (hU : IsReflectionOrIdOracle U) :
    unaryReflectionLang U ∈ QMAWithOracle U := by
  refine ⟨qmaReflectionVerifier, ?_, ?_⟩
  · rintro x ⟨n, hn1, hrep, ψ, hUn⟩
    have hlen : x.length = n := by rw [hrep, List.length_replicate]
    subst hlen
    let ψ₀ : Qubits x.length := bitsVecOfSphere ψ
    refine ⟨ψ₀, norm_bitsVecOfSphere ψ, ?_⟩
    have hacc := qmaReflectionVerifier_acceptProb U x ψ₀
    have hgoal : (2 : ℝ) / 3 ≤
        if x.length ≥ 1 ∧ x = List.replicate x.length true then
          ‖ψ₀ - unitaryEquiv (U x.length) ψ₀‖ ^ 2 / 4
        else 0 := by
      rw [ite_eq_left ⟨hn1, hrep⟩, hUn]
      dsimp only [ψ₀]
      rw [unitaryEquiv_reflectionGate_self, sub_neg_eq_add, ← two_smul ℂ, norm_smul]
      simp only [Complex.norm_ofNat, norm_bitsVecOfSphere]
      norm_num
    exact hgoal.trans_eq hacc.symm
  · intro x hx ψ _
    let ψ' : Qubits x.length := ψ
    have hacc := qmaReflectionVerifier_acceptProb U x ψ'
    have hgoal : (if x.length ≥ 1 ∧ x = List.replicate x.length true then
        ‖ψ' - unitaryEquiv (U x.length) ψ'‖ ^ 2 / 4
        else 0) ≤ 1 / 3 := by
      split_ifs with h
      · obtain ⟨hn1, hrep⟩ := h
        rcases hU x.length hn1 with h1 | ⟨ψ0, hψ0⟩
        · rw [h1, unitaryEquiv_one, sub_self, norm_zero]; norm_num
        · exact absurd ⟨x.length, hn1, hrep, ψ0, hψ0⟩ hx
      · norm_num
    exact (le_of_eq hacc).trans hgoal

/-- Exponential dominance: for any polynomial bounds `c₁ (n+1)^d₁` and `c₂ (n+1)^d₂`, there exists
`n ≥ N₀` (`n ≥ 1`) with `12 * (c₁ (n+1)^d₁) * √((c₂ (n+1)^d₂ + 1) / 2^n) < 1 / 6`. -/
private theorem exists_large_n_ak07_bound (N₀ c₁ d₁ c₂ d₂ : ℕ) :
    ∃ n ≥ max N₀ 1,
      12 * ((c₁ * (n + 1) ^ d₁ : ℕ) : ℝ) *
        Real.sqrt ((((c₂ * (n + 1) ^ d₂ : ℕ) : ℝ) + 1) / (2 ^ n : ℕ)) < 1 / 6 := by
  let D : ℕ := 2 * d₁ + d₂
  let C : ℕ := 5184 * (c₁ ^ 2 + 1) * (c₂ + 1)
  -- For any `k`, `(n + 1)^k / 2^n → 0`, so pick `n` with `C * (n + 1)^D < 2^n`.
  have hlim : Filter.Tendsto (fun n : ℕ => ((C : ℝ) * ((n + 1 : ℕ) : ℝ) ^ D) / (2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt D (by norm_num : (1 : ℝ) < 2)
    have hshift : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ D / (2 : ℝ) ^ (n + 1))
        Filter.atTop (nhds 0) := h1.comp (Filter.tendsto_add_atTop_nat 1)
    have hmul : Filter.Tendsto
        (fun n : ℕ => (2 * (C : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ D / (2 : ℝ) ^ (n + 1)))
        Filter.atTop (nhds 0) := by simpa using hshift.const_mul (2 * (C : ℝ))
    refine hmul.congr fun n => ?_
    rw [pow_succ]; ring
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim (1 : ℝ) zero_lt_one
  refine ⟨max (max N₀ 1) N₁, le_max_left _ _, ?_⟩
  set n := max (max N₀ 1) N₁
  have hlt1 : (C : ℝ) * ((n + 1 : ℕ) : ℝ) ^ D / (2 : ℝ) ^ n < 1 := by
    have hdist := hN₁ n (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hCD : (C : ℝ) * ((n + 1 : ℕ) : ℝ) ^ D < (2 : ℝ) ^ n := (div_lt_one h2n_pos).mp hlt1
  have hsq_lt : (12 * ((c₁ * (n + 1) ^ d₁ : ℕ) : ℝ) *
      Real.sqrt ((((c₂ * (n + 1) ^ d₂ : ℕ) : ℝ) + 1) / (2 ^ n : ℕ))) ^ 2 < (1 / 6 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : ((c₁ * (n + 1) ^ d₁ : ℕ) : ℝ) ^ 2 ≤
        ((c₁ ^ 2 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (2 * d₁) := by
      push_cast; rw [mul_pow, ← pow_mul, mul_comm d₁ 2]
      have hnn : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (2 * d₁) := by positivity
      nlinarith
    have h2 : (((c₂ * (n + 1) ^ d₂ : ℕ) : ℝ) + 1) ≤
        ((c₂ + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ d₂ := by
      have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ d₂ :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      push_cast; nlinarith
    have hprod : (12 : ℝ) ^ 2 * ((c₁ * (n + 1) ^ d₁ : ℕ) : ℝ) ^ 2 *
        ((((c₂ * (n + 1) ^ d₂ : ℕ) : ℝ) + 1)) * 36 ≤ (C : ℝ) * ((n + 1 : ℕ) : ℝ) ^ D := by
      have hstep : ((c₁ * (n + 1) ^ d₁ : ℕ) : ℝ) ^ 2 * ((((c₂ * (n + 1) ^ d₂ : ℕ) : ℝ) + 1)) ≤
          ((c₁ ^ 2 + 1 : ℕ) : ℝ) * ((c₂ + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ D := by
        calc ((c₁ * (n + 1) ^ d₁ : ℕ) : ℝ) ^ 2 * ((((c₂ * (n + 1) ^ d₂ : ℕ) : ℝ) + 1))
            ≤ (((c₁ ^ 2 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (2 * d₁)) *
                (((c₂ + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ d₂) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = ((c₁ ^ 2 + 1 : ℕ) : ℝ) * ((c₂ + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ D := by
              rw [show D = 2 * d₁ + d₂ from rfl, pow_add]; ring
      have hC_eq : (C : ℝ) = 5184 * ((c₁ ^ 2 + 1 : ℕ) : ℝ) * ((c₂ + 1 : ℕ) : ℝ) := by
        simp [C]
      rw [hC_eq]; nlinarith
    have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
    rw [hcast, mul_pow, mul_div_assoc', div_lt_iff₀ h2n_pos]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq_lt

/-- Stage state of the diagonalization oracle construction for Theorem 4.4. -/
private structure DiagStage where
  cutoff : ℕ
  oracle : QuantumOracle
  isRefl : IsReflectionOrIdOracle oracle
  idAbove : ∀ k ≥ cutoff, oracle k = 1

/-- Canonical polynomial gate-count parameters `(c₁, d₁)` for verifier `V`. -/
private noncomputable def verifierGateBound (V : UniformUnitaryOracleVerifierFamily) : ℕ × ℕ :=
  ((V.exists_gateCount_polyBound).choose, (V.exists_gateCount_polyBound).choose_spec.choose)

private theorem verifierGateBound_spec (V : UniformUnitaryOracleVerifierFamily) (n : ℕ) :
    (V.gates n).length ≤ (verifierGateBound V).1 * (n + 1) ^ (verifierGateBound V).2 :=
  (V.exists_gateCount_polyBound).choose_spec.choose_spec n

/-- Canonical large length `n` chosen by `exists_large_n_ak07_bound`. -/
private noncomputable def pickN (N₀ c₁ d₁ c₂ d₂ : ℕ) : ℕ :=
  (exists_large_n_ak07_bound N₀ c₁ d₁ c₂ d₂).choose

private theorem pickN_spec (N₀ c₁ d₁ c₂ d₂ : ℕ) :
    pickN N₀ c₁ d₁ c₂ d₂ ≥ max N₀ 1 ∧
      12 * ((c₁ * (pickN N₀ c₁ d₁ c₂ d₂ + 1) ^ d₁ : ℕ) : ℝ) *
        Real.sqrt ((((c₂ * (pickN N₀ c₁ d₁ c₂ d₂ + 1) ^ d₂ : ℕ) : ℝ) + 1) /
          (2 ^ pickN N₀ c₁ d₁ c₂ d₂ : ℕ)) < 1 / 6 :=
  (exists_large_n_ak07_bound N₀ c₁ d₁ c₂ d₂).choose_spec

/-- Pick the diagonalization input length `n` for stage `st`, step `k`, and triple `(i, p, V)`. -/
private noncomputable def stageN (st : DiagStage) (k i : ℕ) (p : Polynomial ℕ)
    (V : UniformUnitaryOracleVerifierFamily) : ℕ :=
  pickN (max st.cutoff (k + 1)) (verifierGateBound V).1 (verifierGateBound V).2
    (p.eval 1 + 1) (i + p.natDegree)

private theorem stageN_spec (st : DiagStage) (k i : ℕ) (p : Polynomial ℕ)
    (V : UniformUnitaryOracleVerifierFamily) :
    stageN st k i p V ≥ max (max st.cutoff (k + 1)) 1 ∧
      12 * (((verifierGateBound V).1 * (stageN st k i p V + 1) ^ (verifierGateBound V).2 : ℕ) : ℝ) *
        Real.sqrt (((((p.eval 1 + 1) *
            (stageN st k i p V + 1) ^ (i + p.natDegree) : ℕ) : ℝ) + 1) /
          (2 ^ stageN st k i p V : ℕ)) < 1 / 6 := by
  dsimp only [stageN]
  exact pickN_spec (max st.cutoff (k + 1)) (verifierGateBound V).1 (verifierGateBound V).2
    (p.eval 1 + 1) (i + p.natDegree)

/-- Existence of a good pure state `ψ` for Theorem 4.3 at length `n`. -/
private theorem exists_goodState (st : DiagStage) (V : UniformUnitaryOracleVerifierFamily)
    (n : ℕ) :
    ∃ ψ : ComplexSphere (2 ^ n),
      ∀ w : Fin (V.witnessLength n) → Bool,
        |oracleAcceptProb (V.width n) (overrideOracle st.oracle n (reflectionGate ψ)) (V.gates n)
            (List.replicate n true ++ List.ofFn w) -
          oracleAcceptProb (V.width n) (overrideOracle st.oracle n 1) (V.gates n)
            (List.replicate n true ++ List.ofFn w)| ≤
        12 * (widthOracleQueryCount n (V.gates n) : ℝ) *
          Real.sqrt ((((V.witnessLength n : ℝ) + 1)) / (2 ^ n : ℕ)) := by
  let h43 := ak07_good_witness_lower_bound (W := V.width n) (n := n) (m := V.witnessLength n)
    st.oracle (V.gates n) (List.replicate n true)
  by_contra hnot
  push Not at hnot
  have hemp : {ψ : ComplexSphere (2 ^ n) |
      ∀ w : Fin (V.witnessLength n) → Bool,
        |oracleAcceptProb (V.width n) (overrideOracle st.oracle n (reflectionGate ψ)) (V.gates n)
            (List.replicate n true ++ List.ofFn w) -
          oracleAcceptProb (V.width n) (overrideOracle st.oracle n 1) (V.gates n)
            (List.replicate n true ++ List.ofFn w)| ≤
        12 * (widthOracleQueryCount n (V.gates n) : ℝ) *
          Real.sqrt ((((V.witnessLength n : ℝ) + 1)) / (2 ^ n : ℕ))} = ∅ := by
    ext ψ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
    exact hnot ψ
  have hgp := h43.choose_spec.2.2
  rw [hemp, measureReal_empty] at hgp
  norm_num at hgp

/-- Canonical chosen good state `ψ` for stage `st`, verifier `V`, and length `n`. -/
private noncomputable def chooseGoodState (st : DiagStage) (V : UniformUnitaryOracleVerifierFamily)
    (n : ℕ) : ComplexSphere (2 ^ n) :=
  (exists_goodState st V n).choose

private theorem chooseGoodState_spec (st : DiagStage) (V : UniformUnitaryOracleVerifierFamily)
    (n : ℕ) (w : Fin (V.witnessLength n) → Bool) :
    |oracleAcceptProb (V.width n)
        (overrideOracle st.oracle n (reflectionGate (chooseGoodState st V n))) (V.gates n)
        (List.replicate n true ++ List.ofFn w) -
      oracleAcceptProb (V.width n) (overrideOracle st.oracle n 1) (V.gates n)
        (List.replicate n true ++ List.ofFn w)| ≤
      12 * (widthOracleQueryCount n (V.gates n) : ℝ) *
        Real.sqrt ((((V.witnessLength n : ℝ) + 1)) / (2 ^ n : ℕ)) :=
  (exists_goodState st V n).choose_spec w

/-- Branch predicate for `diagNextStage`. -/
private def diagBranchPred (st : DiagStage) (k i : ℕ) (p : Polynomial ℕ)
    (V : UniformUnitaryOracleVerifierFamily) : Prop :=
  let n := stageN st k i p V
  let Uψ := overrideOracle st.oracle n (reflectionGate (chooseGoodState st V n))
  Alternation true (List.replicate (n ^ i) (p.eval n))
    (fun w => (1 : ℝ) / 2 < V.classicalAcceptProb Uψ (List.replicate n true) w)

/-- One diagonalization step against triple `(i, p, V)` at step index `k`. -/
private noncomputable def diagNextStage (st : DiagStage) (k i : ℕ) (p : Polynomial ℕ)
    (V : UniformUnitaryOracleVerifierFamily) : DiagStage :=
  let n := stageN st k i p V
  let hn_ge := (stageN_spec st k i p V).1
  let ψ := chooseGoodState st V n
  let Uψ := overrideOracle st.oracle n (reflectionGate ψ)
  let U' : QuantumOracle :=
    @ite _ (diagBranchPred st k i p V) (Classical.propDecidable _) st.oracle Uψ
  { cutoff := max (n + 1) (V.width n + 1)
    oracle := U'
    isRefl := fun l hl => by
      dsimp only [U', Uψ]
      split_ifs
      · exact st.isRefl l hl
      · by_cases hln : l = n
        · subst hln; exact Or.inr ⟨ψ, overrideOracle_self _ _ _⟩
        · rw [overrideOracle_of_ne _ hln]; exact st.isRefl l hl
    idAbove := fun l hl => by
      dsimp only [U', Uψ]
      split_ifs
      · exact st.idAbove l (by omega)
      · rw [overrideOracle_of_ne _ (by omega)]
        exact st.idAbove l (by omega) }

/-- **Theorem 4.4**: There exists a quantum unitary oracle `U` relative to which
`QMA^U ⊄ polyQCPH^U` (both for decision languages and promise problems). -/
theorem exists_quantumOracle_QMA_not_subset_polyQCPH :
    ∃ U : QuantumOracle,
      ¬(QMAWithOracle U ⊆ PolyQCPHWithOracle U) ∧
      ¬(PromiseQMAWithOracle U ⊆ PromisePolyQCPHWithOracle U) := by
  classical
  have : Countable UniformUnitaryOracleVerifierFamily :=
    countable_uniformUnitaryOracleVerifierFamily
  have : Countable (Polynomial ℕ) :=
    Function.Injective.countable
      (f := fun p : Polynomial ℕ => (List.range (p.natDegree + 1)).map p.coeff) fun p q h => by
        ext k
        have hlen : p.natDegree = q.natDegree := by
          have := congrArg List.length h
          simp at this; omega
        by_cases hk : k < p.natDegree + 1
        · have := congrArg (fun l => l[k]?) h
          rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hk,
            List.getElem?_range (by omega)] at this
          exact Option.some.inj this
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  let Triple := ℕ × Polynomial ℕ × UniformUnitaryOracleVerifierFamily
  have : Countable Triple := inferInstance
  have : Nonempty Triple := ⟨(0, 0, qmaReflectionVerifier)⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat Triple
  let initStage : DiagStage :=
    { cutoff := 1
      oracle := idQuantumOracle
      isRefl := fun _ _ => Or.inl rfl
      idAbove := fun _ _ => rfl }
  let stages : ℕ → DiagStage := Nat.rec initStage fun k st =>
    let (i, p, V) := enum k
    diagNextStage st k i p V
  have hmono_cut (k : ℕ) : (stages k).cutoff < (stages (k + 1)).cutoff := by
    change (stages k).cutoff < (let (i, p, V) := enum k; diagNextStage (stages k) k i p V).cutoff
    rcases enum k with ⟨i, p, V⟩
    dsimp only [diagNextStage]
    have hge := (stageN_spec (stages k) k i p V).1
    omega
  have hcut_ge (k : ℕ) : k < (stages k).cutoff := by
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k ih => exact lt_of_le_of_lt ih (hmono_cut k)
  have hstab_step (k l : ℕ) (hl : l < (stages k).cutoff) :
      (stages (k + 1)).oracle l = (stages k).oracle l := by
    change (let (i, p, V) := enum k; diagNextStage (stages k) k i p V).oracle l =
      (stages k).oracle l
    rcases enum k with ⟨i, p, V⟩
    dsimp only [diagNextStage]
    split_ifs
    · rfl
    · have hge := (stageN_spec (stages k) k i p V).1
      exact overrideOracle_of_ne _ (by omega) _
  have hcut_le {a b : ℕ} (hab : a ≤ b) : (stages a).cutoff ≤ (stages b).cutoff := by
    induction hab with
    | refl => exact le_rfl
    | @step m _ ihm => exact ihm.trans (le_of_lt (hmono_cut m))
  have hstab (k j l : ℕ) (hkj : k ≤ j) (hl : l < (stages k).cutoff) :
      (stages j).oracle l = (stages k).oracle l := by
    induction hkj with
    | refl => rfl
    | @step j hkj ih =>
      rw [hstab_step j l (lt_of_lt_of_le hl (hcut_le hkj)), ih]
  -- Define the limit oracle `U_final l := (stages l).oracle l`.
  let U : QuantumOracle := fun l => (stages l).oracle l
  have hU_agree (k l : ℕ) (hl : l < (stages k).cutoff) : U l = (stages k).oracle l := by
    rcases le_or_gt k l with hkl | hlk
    · exact hstab k l l hkl hl
    · have hlt : l < (stages l).cutoff := hcut_ge l
      exact (hstab l k l (le_of_lt hlk) hlt).symm
  have hU_refl : IsReflectionOrIdOracle U := fun l hl => (stages l).isRefl l hl
  have hL_qma : unaryReflectionLang U ∈ QMAWithOracle U :=
    unaryReflectionLang_mem_QMAWithOracle hU_refl
  -- Show `unaryReflectionLang U ∉ PolyQCPHWithOracle U`.
  have hL_not_poly : unaryReflectionLang U ∉ PolyQCPHWithOracle U := by
    intro hmem
    rw [mem_PolyQCPHWithOracle_iff, mem_PromisePolyQCPHWithOracle_iff] at hmem
    rcases hmem with ⟨i, p, V, hwit, hyes, hno⟩
    obtain ⟨k, hk⟩ := henum (i, p, V)
    set st := stages k
    set c₁ := (verifierGateBound V).1
    set d₁ := (verifierGateBound V).2
    have hV_len := verifierGateBound_spec V
    set c₂ : ℕ := p.eval 1 + 1
    set d₂ : ℕ := i + p.natDegree
    set n : ℕ := stageN st k i p V
    have hn_spec := stageN_spec st k i p V
    have hn_ge : n ≥ max (max st.cutoff (k + 1)) 1 := hn_spec.1
    have hn_lt : 12 * ((c₁ * (n + 1) ^ d₁ : ℕ) : ℝ) *
        Real.sqrt ((((c₂ * (n + 1) ^ d₂ : ℕ) : ℝ) + 1) / (2 ^ n : ℕ)) < 1 / 6 := hn_spec.2
    have hstage_succ : stages (k + 1) = diagNextStage st k i p V := by
      change (let (i', p', V') := enum k; diagNextStage st k i' p' V') = _
      rw [hk]
    have hcut_next : (stages (k + 1)).cutoff = max (n + 1) (V.width n + 1) := by
      rw [hstage_succ]; rfl
    have hU_eq_next : ∀ l ≤ V.width n, U l = (stages (k + 1)).oracle l := fun l hl =>
      hU_agree (k + 1) l (by omega)
    have hUn_eq : U n = (stages (k + 1)).oracle n :=
      hU_agree (k + 1) n (by omega)
    -- Bound `V.witnessLength n = n^i * p.eval n ≤ c₂ * (n + 1)^d₂`.
    have hm_le : V.witnessLength n ≤ c₂ * (n + 1) ^ d₂ := by
      rw [hwit n]
      have hp_le : p.eval n ≤ p.eval 1 * (n + 1) ^ p.natDegree := by
        rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        simp only [one_pow, mul_one]
        exact Nat.mul_le_mul_left _
          ((Nat.pow_le_pow_left (Nat.le_succ n) j).trans
            (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)))
      have h1 : n ^ i * p.eval n ≤ (p.eval 1 + 1) * (n + 1) ^ d₂ := by
        calc n ^ i * p.eval n
            ≤ (n + 1) ^ i * (p.eval 1 * (n + 1) ^ p.natDegree) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ n) i) hp_le
          _ = p.eval 1 * (n + 1) ^ d₂ := by rw [pow_add]; ring
          _ ≤ (p.eval 1 + 1) * (n + 1) ^ d₂ :=
              Nat.mul_le_mul_right _ (Nat.le_succ _)
      exact h1
    have hT_le : widthOracleQueryCount n (V.gates n) ≤ c₁ * (n + 1) ^ d₁ :=
      ((widthOracleQueryCount_le_oracleQueryCount n _).trans (oracleQueryCount_le_length _)).trans
        (hV_len n)
    let x := List.replicate n true
    have hx_len : x.length = n := List.length_replicate
    set m := V.witnessLength n
    let ψ := chooseGoodState st V n
    let Uψ := overrideOracle st.oracle n (reflectionGate ψ)
    have hst_n_eq_1 : overrideOracle st.oracle n 1 = st.oracle := by
      funext l
      by_cases hln : l = n
      · subst hln; rw [overrideOracle_self, st.idAbove n (by omega)]
      · exact overrideOracle_of_ne _ hln _
    have hgap_lt (w : List Bool) (hw : w.length = m) :
        |V.classicalAcceptProb Uψ x w - V.classicalAcceptProb st.oracle x w| < 1 / 6 := by
      let wf : Fin m → Bool := fun j => w[j.1]'(hw.symm ▸ j.2)
      have hwf : List.ofFn wf = w := by
        apply List.ext_getElem (by simp [hw])
        intro j h1 _
        simp [wf]
      have hbd := chooseGoodState_spec st V n wf
      rw [hwf, hst_n_eq_1] at hbd
      have hle_c : 12 * (widthOracleQueryCount n (V.gates n) : ℝ) *
          Real.sqrt (((m : ℝ) + 1) / (2 ^ n : ℕ)) ≤
          12 * ((c₁ * (n + 1) ^ d₁ : ℕ) : ℝ) *
            Real.sqrt ((((c₂ * (n + 1) ^ d₂ : ℕ) : ℝ) + 1) / (2 ^ n : ℕ)) := by
        gcongr
      have hprob_eq (O' : QuantumOracle) :
          V.classicalAcceptProb O' x w = oracleAcceptProb (V.width n) O' (V.gates n) (x ++ w) := by
        simp [UniformUnitaryOracleVerifierFamily.classicalAcceptProb_eq, hx_len]
      rw [hprob_eq, hprob_eq]
      exact lt_of_le_of_lt (hbd.trans hle_c) hn_lt
    -- Check the two branches of `diagNextStage st k i p V`!
    have hnext_eq : (stages (k + 1)).oracle =
        @ite _ (diagBranchPred st k i p V) (Classical.propDecidable _) st.oracle Uψ := by
      rw [hstage_succ]; rfl
    have hV_congr (w : List Bool) :
        V.classicalAcceptProb U x w = V.classicalAcceptProb (stages (k + 1)).oracle x w :=
      V.classicalAcceptProb_congr x w (fun l hl => hU_eq_next l (by simpa [hx_len] using hl))
    have hlen_mono : ∀ (q0 : Bool) (ns : List ℕ) (P Q : List Bool → Prop),
        (∀ w, w.length = ns.sum → P w → Q w) →
        Alternation q0 ns P → Alternation q0 ns Q := by
      intro q0 ns
      induction ns generalizing q0 with
      | nil => intro P Q hPQ hP; exact hPQ [] rfl hP
      | cons r rs ih =>
        intro P Q hPQ hP
        cases q0
        · exact fun w hw => ih true _ _ (fun v hv => hPQ (w ++ v) (by simp [hw, hv])) (hP w hw)
        · obtain ⟨w, hw, hP'⟩ := hP
          exact ⟨w, hw, ih false _ _ (fun v hv => hPQ (w ++ v) (by simp [hw, hv])) hP'⟩
    by_cases hAlt : diagBranchPred st k i p V
    · -- Branch 1: `U n = st.oracle n = 1`, so `x ∉ unaryReflectionLang U`.
      have hUn1 : U n = 1 := by
        rw [hUn_eq, hnext_eq, ite_eq_left hAlt]
        exact st.idAbove n (by omega)
      have hx_not_mem : x ∉ unaryReflectionLang U := by
        rintro ⟨n', hn'1, hx', ψ', hUn'⟩
        have hnn : n' = n := by
          have := congrArg List.length hx'
          simp [x] at this
          exact this.symm
        subst hnn
        rw [hUn1] at hUn'
        -- `1 ≠ reflectionGate ψ'` since `reflectionGate ψ'` negates `bitsVecOfSphere ψ'`.
        have hvec := congrArg (fun G : Gate n => unitaryEquiv G (bitsVecOfSphere ψ')) hUn'
        rw [unitaryEquiv_one, unitaryEquiv_reflectionGate_self] at hvec
        have hzero : bitsVecOfSphere ψ' = 0 := by
          have : (2 : ℂ) • bitsVecOfSphere ψ' = 0 := by
            rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hvec
          exact (smul_eq_zero.mp this).resolve_left (by norm_num)
        have hnorm := norm_bitsVecOfSphere ψ'
        rw [hzero, norm_zero] at hnorm
        norm_num at hnorm
      have hno_x := hno x hx_not_mem
      rw [hx_len] at hno_x
      have hcontra : Alternation true (List.replicate (n ^ i) (p.eval n))
          (fun w => ¬(V.classicalAcceptProb U x w ≤ 1 / 3)) := by
        refine hlen_mono true _ _ _ (fun w hw hgt => ?_) hAlt
        rw [List.sum_replicate, smul_eq_mul, ← hwit n] at hw
        rw [hV_congr w, hnext_eq, ite_eq_left hAlt, not_le]
        have hlt := hgap_lt w hw
        linarith [(abs_sub_lt_iff.mp hlt).1]
      exact (not_alternation (q := false)).mpr hcontra hno_x
    · -- Branch 2: `U n = reflectionGate ψ`, so `x ∈ unaryReflectionLang U`.
      have hUn_refl : U n = reflectionGate ψ := by
        rw [hUn_eq, hnext_eq, ite_eq_right hAlt]
        exact overrideOracle_self _ _ _
      have hx_mem : x ∈ unaryReflectionLang U := ⟨n, by omega, rfl, ψ, hUn_refl⟩
      have hyes_x := hyes x hx_mem
      rw [hx_len] at hyes_x
      have hAlt_lt : diagBranchPred st k i p V := by
        refine hlen_mono true _ _ _ (fun w _ hw => ?_) hyes_x
        rw [hV_congr w, hnext_eq, ite_eq_right hAlt] at hw
        linarith
      exact hAlt hAlt_lt
  refine ⟨U, fun hsub => hL_not_poly (hsub hL_qma), fun hsub => hL_not_poly (hsub hL_qma)⟩

end Papers.arxiv_2504_19470
