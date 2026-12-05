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

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Reversible
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
public import Papers.arxiv_2504_19470.Defs

import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Reversible Classical and Phase-Kickback Oracle Gadgets

This helper module builds reversible quantum gate gadgets used to compile deterministic classical
oracle computations into uniform unitary oracle circuits in **Lemma 3.2** of Agarwal and Kundu
(`arXiv:2504.19470`): embedded classical circuits, exact `H · c-O_ℓ · H` phase-kickback oracle
queries, bit-vector one-hot Bennett uncomputation gadgets, and CNOT range copies.

## Main definitions

* `Papers.arxiv_2504_19470.embedClassicalCodes`: lifts classical `GateCode` lists to unitary
  oracle gates.
* `Papers.arxiv_2504_19470.oracleKickbackCodes`: `H · c-O_ℓ · H` exact phase-kickback widget.
* `Papers.arxiv_2504_19470.bitVecGadgetCodes`: reversible bit-vector evaluator with uncomputation.
* `Papers.arxiv_2504_19470.copyRange`: self-inverse CNOT range copy.

## Main results

* `Papers.arxiv_2504_19470.eval_oracleKickbackCodes_ket`: exact basis-state action of kickback.
* `Papers.arxiv_2504_19470.readBit_classicalRun_bitVecGadgetCodes`: exact output + clean scratch.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Circuits Cslib.Circuits.Boolean
  Turing.MultiTapeTM Finset

/-! ### Part 2: `PromisePolyPHWithOracle O ⊆ PromisePolyQCPHWithOracle (classicalPhaseOracle O)` -/

/-- Embed a list of classical `GateCode` instructions into `UnitaryOracleGateCode`. -/
@[expose] def embedClassicalCodes (gs : List GateCode) : List UnitaryOracleGateCode :=
  gs.map fun g => UnitaryOracleGateCode.gate (false, g)

theorem embedClassicalCodes_eq_map (gs : List GateCode) :
    embedClassicalCodes gs = gs.map (fun g => UnitaryOracleGateCode.gate (false, g)) := rfl

theorem ofOracleCodes_embedClassicalCodes (W : ℕ) (U : QuantumOracle)
    (gs : List GateCode) :
    ofOracleCodes W U (embedClassicalCodes gs) = Circuit.ofCodes W gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [embedClassicalCodes, List.map_cons, ofOracleCodes_eq_filterMap, List.filterMap_cons,
      UnitaryOracleGateCode.toPlacedGate?_gate,
        PhaseGateCode.toPlacedGate?,
          Circuit.ofCodes]
    cases g.toPlacedGate? W <;> simpa [ofOracleCodes_eq_filterMap, Circuit.ofCodes,
      embedClassicalCodes] using ih

theorem wellFormed_embedClassicalCodes {W : ℕ} {gs : List GateCode}
    (h : IsClassical W gs) :
    ∀ g ∈ embedClassicalCodes gs, g.WellFormed W := by
  intro g hg
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
  obtain ⟨h1, h2⟩ := h c hc
  rcases c with ⟨b, t, cs⟩; subst h1
  exact h2

theorem classicalRun_reverse {W : ℕ} (gs : List GateCode) (x : Fin W → Bool) :
    classicalRun gs.reverse x = classicalUnrun gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, classicalRun_append, ih, classicalRun_cons, classicalRun_nil,
      classicalUnrun_cons]

theorem eval_embedClassicalCodes_ket {W : ℕ} (U : QuantumOracle) {gs : List GateCode}
    (h : IsClassical W gs) (x : Fin W → Bool) :
    (ofOracleCodes W U (embedClassicalCodes gs)).eval (ket x) = ket (classicalRun gs x) := by
  rw [ofOracleCodes_embedClassicalCodes, Circuit.eval_ofCodes_ket h]

theorem isClassical_reverse {W : ℕ} {gs : List GateCode} (h : IsClassical W gs) :
    IsClassical W gs.reverse := fun g hg => h g (List.mem_reverse.mp hg)

theorem isClassical_map_shift {W m o : ℕ} (hmo : m + o ≤ W) {gs : List GateCode}
    (h : IsClassical m gs) : IsClassical W (gs.map (GateCode.shift o)) := by
  intro g hg
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
  obtain ⟨h1, h2⟩ := h c hc
  rcases c with ⟨b, t, cs⟩; subst h1
  exact ⟨rfl, GateCode.WellFormed.shift (by omega : o + m ≤ W) h2⟩

private lemma list_all_congr {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, h a List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem readBit_classicalRun_map_shift {W m o : ℕ} (hmo : m + o ≤ W)
    {gs : List GateCode} (h : IsClassical m gs) (X : Fin W → Bool) :
    (∀ p < m, readBit (classicalRun (gs.map (GateCode.shift o)) X) (p + o) =
      readBit (classicalRun gs (fun i : Fin m => X ⟨i.1 + o, by omega⟩)) p) ∧
    (∀ p, p < o ∨ m + o ≤ p → readBit (classicalRun (gs.map (GateCode.shift o)) X) p =
      readBit X p) := by
  induction gs generalizing X with
  | nil =>
    refine ⟨fun p hp => ?_, fun _ _ => rfl⟩
    rw [List.map_nil, classicalRun_nil, classicalRun_nil, readBit_of_lt _ (by omega),
      readBit_of_lt _ hp]
  | cons g gs ih =>
    obtain ⟨⟨h1, h2⟩, hgs⟩ := IsClassical.cons.mp h
    rcases g with ⟨b, t, cs⟩; subst h1
    have ht : t < m := h2.2.2 t List.mem_cons_self
    have hcs : ∀ c ∈ cs, c < m := fun c hc => h2.2.2 c (List.mem_cons_of_mem _ hc)
    have hstep_in : ∀ i : Fin m,
        classicalStep (GateCode.shift o (false, t, cs)) X ⟨i.1 + o, by omega⟩ =
        classicalStep (false, t, cs) (fun j : Fin m => X ⟨j.1 + o, by omega⟩) i := by
      intro i
      rw [← readBit_of_lt (classicalStep (GateCode.shift o (false, t, cs)) X)
            (by omega : i.1 + o < W),
        ← readBit_of_lt (classicalStep (false, t, cs)
            (fun j : Fin m => X ⟨j.1 + o, by omega⟩)) i.2,
        readBit_classicalStep, readBit_classicalStep]
      simp only [GateCode.shift, target_mk, controls_mk, show t + o < W by omega, ht, and_true]
      have hall : (cs.map (· + o)).all (readBit X) =
          cs.all (readBit (fun j : Fin m => X ⟨j.1 + o, by omega⟩)) := by
        rw [List.all_map]
        refine list_all_congr fun c hc => ?_
        have hcm := hcs c hc
        simp only [Function.comp_apply, readBit_of_lt _ (by omega : c + o < W),
          readBit_of_lt _ hcm]
      rw [hall, readBit_of_lt _ (by omega : i.1 + o < W), readBit_of_lt _ i.2]
      congr 2; exact decide_eq_decide.mpr (by omega)
    have hstep_out : ∀ p, p < o ∨ m + o ≤ p →
        readBit (classicalStep (GateCode.shift o (false, t, cs)) X) p = readBit X p := by
      intro p hp
      rw [readBit_classicalStep]
      simp only [GateCode.shift, target_mk]
      have hne : p ≠ t + o := by omega
      simp [hne]
    obtain ⟨ih1, ih2⟩ := ih hgs (classicalStep (GateCode.shift o (false, t, cs)) X)
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rw [List.map_cons, classicalRun_cons, classicalRun_cons, ih1 p hp]
      congr 2; funext i; exact hstep_in i
    · rw [List.map_cons, classicalRun_cons, ih2 p hp, hstep_out p hp]

/-- Phase-kickback oracle query widget: `H(a) · c-O_ℓ(a, q₀..q_{ℓ-1}) · H(a)` flips ancilla `a`
iff `O (q₀..q_{ℓ-1}) = true`, staying in an exact computational basis state! -/
@[expose] def oracleKickbackCodes (a : ℕ) (qs : List ℕ) : List UnitaryOracleGateCode :=
  [.gate (false, true, a, []), .oracle .fwd (some a) qs, .gate (false, true, a, [])]

theorem oracleKickbackCodes_eq (a : ℕ) (qs : List ℕ) :
    oracleKickbackCodes a qs =
      [.gate (false, true, a, []), .oracle .fwd (some a) qs, .gate (false, true, a, [])] := rfl

theorem eval_oracleKickbackCodes_ket {W : ℕ} (O : ClassicalOracle) (a : ℕ)
    (qs : List ℕ) (ha : a < W) (hqs_lt : ∀ q ∈ qs, q < W) (hnd : (a :: qs).Nodup)
    (x : Fin W → Bool) (hxa : x ⟨a, ha⟩ = false) :
    (ofOracleCodes W (classicalPhaseOracle O) (oracleKickbackCodes a qs)).eval (ket x) =
      ket (Function.update x ⟨a, ha⟩ (O (qs.map (readBit x)))) := by
  let aFin : Fin W := ⟨a, ha⟩
  have hH : GateCode.toPlacedGate? W (true, a, []) =
      some ⟨1, Gate.hadamard, ⟨![aFin], fun i j _ => Subsingleton.elim i j⟩⟩ := by
    simp [GateCode.toPlacedGate?, ha, aFin]
  have hH_ket (y : Fin W → Bool) :
      (ofOracleCodes W (classicalPhaseOracle O) [.gate (false, true, a, [])]).eval (ket y) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update y aFin false) +
        ((if y aFin then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
          ket (Function.update y aFin true) := by
    simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
      UnitaryOracleGateCode.toPlacedGate?_gate,
        PhaseGateCode.toPlacedGate?, hH,
      Circuit.eval_cons, Circuit.eval_nil]
    rw [GateCode.eval_toPlacedGate_hadamard_ket hH ha, Fintype.sum_bool]
    simp [aFin, add_comm]
  have hall_lt : ∀ q ∈ a :: qs, q < W := fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ha
    · exact hqs_lt q hq
  have horc_ket (y : Fin W → Bool) :
      (ofOracleCodes W (classicalPhaseOracle O) [.oracle .fwd (some a) qs]).eval (ket y) =
        (if y aFin && O (qs.map (readBit y)) then (-1 : ℂ) else 1) • ket y := by
    let pgO : PlacedGate W :=
      ⟨qs.length + 1, controlledGate (classicalPhaseOracle O qs.length),
        UnitaryOracleGateCode.wireEmb (a :: qs) hnd hall_lt⟩
    have hpg : UnitaryOracleGateCode.toPlacedGate? W (classicalPhaseOracle O)
        (.oracle .fwd (some a) qs) = some pgO := by
      rw [UnitaryOracleGateCode.toPlacedGate?_oracle_some,
        dite_eq_left_of_eq_true (eq_true ⟨hnd, hall_lt⟩)]
      simp [OracleOpKind.apply_fwd, pgO]
    simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil, hpg,
      Circuit.eval_cons,
      Circuit.eval_nil]
    ext z
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, WithLp.ofLp_smul, Pi.smul_apply,
      ket_apply, smul_eq_mul]
    have htail_list : List.ofFn (Fin.tail (y ∘ pgO.wires)) = qs.map (readBit y) := by
      refine List.ext_getElem (by simp) fun j hj1 _ => ?_
      simp only [List.length_ofFn] at hj1
      simp only [List.getElem_ofFn, Fin.tail, Function.comp_apply, List.getElem_map]
      have hlt : qs[j] < W := hqs_lt _ (List.getElem_mem hj1)
      rw [readBit_of_lt _ hlt]
      rfl
    by_cases hzy : z = y
    · rcases hzy with rfl
      rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl, mul_one]
      change (controlledGate (classicalPhaseOracle O qs.length) :
          Matrix (Fin (qs.length + 1) → Bool) (Fin (qs.length + 1) → Bool) ℂ)
        (z ∘ pgO.wires) (z ∘ pgO.wires) = _
      rw [controlledGate_apply, ite_eq_left rfl]
      have hy0 : (z ∘ pgO.wires) 0 = z aFin := rfl
      rw [hy0]
      cases hya : z aFin
      · simp
      · simp only [↓reduceIte, Bool.true_and, classicalPhaseOracle_apply, htail_list]
    · rw [ite_eq_right hzy, mul_zero]
      by_cases hAg : ∀ j, (¬∃ i, pgO.wires i = j) → z j = y j
      · rw [ite_eq_left hAg]
        change (controlledGate (classicalPhaseOracle O qs.length) :
            Matrix (Fin (qs.length + 1) → Bool) (Fin (qs.length + 1) → Bool) ℂ)
          (z ∘ pgO.wires) (y ∘ pgO.wires) = 0
        rw [controlledGate_apply]
        by_cases h0 : (z ∘ pgO.wires) 0 = (y ∘ pgO.wires) 0
        · rw [ite_eq_left h0]
          have htail_ne : Fin.tail (z ∘ pgO.wires) ≠ Fin.tail (y ∘ pgO.wires) := by
            intro hteq
            apply hzy; funext j
            by_cases hj : ∃ i, pgO.wires i = j
            · obtain ⟨i, rfl⟩ := hj
              cases i using Fin.cases with
              | zero => exact h0
              | succ i' => exact congrFun hteq i'
            · exact hAg j hj
          cases (y ∘ pgO.wires) 0
          · simp [htail_ne]
          · simp [classicalPhaseOracle_apply, htail_ne]
        · exact ite_eq_right h0
      · exact ite_eq_right hAg
  have hmap_upd (b : Bool) : qs.map (readBit (Function.update x aFin b)) = qs.map (readBit x) := by
    refine List.map_congr_left fun q hq => ?_
    have hq_lt := hqs_lt q hq
    have hne : (⟨q, hq_lt⟩ : Fin W) ≠ aFin := fun h => by
      have : q = a := congrArg Fin.val h
      subst this; exact (List.nodup_cons.mp hnd).1 hq
    rw [readBit_of_lt _ hq_lt, readBit_of_lt _ hq_lt, Function.update_of_ne hne]
  have hsplit : oracleKickbackCodes a qs =
      [.gate (false, true, a, [])] ++
        ([.oracle .fwd (some a) qs] ++ [.gate (false, true, a, [])]) := rfl
  have hHalf : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hxa' : x aFin = false := hxa
  have hupd0 : Function.update x aFin false = x := Function.update_eq_self_iff.mpr hxa'.symm
  rw [hsplit, ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append, Circuit.eval_append,
    hH_ket, hxa', hupd0]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, map_add, map_smul, horc_ket, hxa',
    Function.update_self, Bool.false_and, Bool.true_and, hmap_upd, hH_ket, Function.update_idem,
    hupd0]
  cases hO : O (qs.map (readBit x))
  · simp only [Bool.false_eq_true, ↓reduceIte, smul_add, smul_neg, neg_smul, smul_smul,
      hHalf, neg_mul, one_mul]
    have hlin : (1 / 2 : ℂ) • ket x + (1 / 2 : ℂ) • ket (Function.update x aFin true) +
        ((1 / 2 : ℂ) • ket x + -((1 / 2 : ℂ) • ket (Function.update x aFin true))) =
        ((1 / 2 : ℂ) + (1 / 2 : ℂ)) • ket x := by rw [add_smul]; abel
    rw [hlin, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, one_smul]
    exact congrArg ket hupd0.symm
  · simp only [↓reduceIte, neg_smul, smul_add, smul_neg, smul_smul, hHalf, neg_mul, one_mul,
      neg_neg]
    have hlin : (1 / 2 : ℂ) • ket x + (1 / 2 : ℂ) • ket (Function.update x aFin true) +
        (-((1 / 2 : ℂ) • ket x) + (1 / 2 : ℂ) • ket (Function.update x aFin true)) =
        ((1 / 2 : ℂ) + (1 / 2 : ℂ)) • ket (Function.update x aFin true) := by rw [add_smul]; abel
    rw [hlin, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, one_smul]

/-- Reusable one-hot reversible vector-compilation gadget (`Reversible.codes` + `.reverse`) XORing
each bit of a compiled `outLen`-bit classical circuit into `outPos` with clean scratch `scrPos`. -/
@[expose] def bitVecGadgetCodes (inPos outPos scrPos inLen outLen : ℕ)
    (code : List (Op × List ℕ) × List ℕ) : List GateCode :=
  let G := code.1.length
  let z := inLen + outLen + G
  let outW := Reversible.outQubit z (code.2.getD 0 0)
  let copyIn : List GateCode := (List.range inLen).map fun j => (false, scrPos + j, [inPos + j])
  let body := (Reversible.codes (inLen + outLen) z code.1).map (GateCode.shift scrPos)
  let loop : List GateCode := (List.range outLen).flatMap fun j =>
    [(false, scrPos + inLen + j, [])] ++ body ++
      [(false, outPos + j, [scrPos + outW])] ++ body.reverse ++
      [(false, scrPos + inLen + j, [])]
  copyIn ++ loop ++ copyIn

theorem bitVecGadgetCodes_eq (inPos outPos scrPos inLen outLen : ℕ)
    (code : List (Op × List ℕ) × List ℕ) :
    bitVecGadgetCodes inPos outPos scrPos inLen outLen code =
      let G := code.1.length
      let z := inLen + outLen + G
      let outW := Reversible.outQubit z (code.2.getD 0 0)
      let copyIn : List GateCode :=
        (List.range inLen).map fun j => (false, scrPos + j, [inPos + j])
      let body := (Reversible.codes (inLen + outLen) z code.1).map (GateCode.shift scrPos)
      let loop : List GateCode := (List.range outLen).flatMap fun j =>
        [(false, scrPos + inLen + j, [])] ++ body ++
          [(false, outPos + j, [scrPos + outW])] ++ body.reverse ++
          [(false, scrPos + inLen + j, [])]
      copyIn ++ loop ++ copyIn := rfl

theorem isClassical_bitVecGadgetCodes {W inPos outPos scrPos inLen outLen : ℕ}
    {code : List (Op × List ℕ) × List ℕ}
    (h1 : inPos + inLen ≤ outPos) (h2 : outPos + outLen ≤ scrPos)
    (h3 : scrPos + (inLen + outLen + code.1.length + 1) ≤ W) :
    IsClassical W (bitVecGadgetCodes inPos outPos scrPos inLen outLen code) := by
  set G := code.1.length
  set z := inLen + outLen + G
  set outW := Reversible.outQubit z (code.2.getD 0 0)
  have houtW_le : outW ≤ z := Nat.min_le_left _ _
  have hcopy : IsClassical W
      ((List.range inLen).map fun j => (false, scrPos + j, [inPos + j])) := by
    intro g hg; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_range] at hj
    exact ⟨rfl, by simp [WellFormed]; omega⟩
  have hbody : IsClassical W ((Reversible.codes (inLen + outLen) z code.1).map
      (GateCode.shift scrPos)) :=
    isClassical_map_shift (m := z + 1) (by omega)
      (Reversible.isClassical_codes le_rfl (by omega))
  have hloop : IsClassical W ((List.range outLen).flatMap fun j =>
      [(false, scrPos + inLen + j, [])] ++
        (Reversible.codes (inLen + outLen) z code.1).map (GateCode.shift scrPos) ++
        [(false, outPos + j, [scrPos + outW])] ++
        ((Reversible.codes (inLen + outLen) z code.1).map (GateCode.shift scrPos)).reverse ++
        [(false, scrPos + inLen + j, [])]) := by
    refine IsClassical.flatMap fun j hj => ?_
    rw [List.mem_range] at hj
    simp only [IsClassical.append]
    refine ⟨⟨⟨⟨?_, hbody⟩, ?_⟩, isClassical_reverse hbody⟩, ?_⟩
    · intro g hg; obtain rfl := List.mem_singleton.mp hg
      exact ⟨rfl, by simp [WellFormed]; omega⟩
    · intro g hg; obtain rfl := List.mem_singleton.mp hg
      exact ⟨rfl, by simp [WellFormed]; omega⟩
    · intro g hg; obtain rfl := List.mem_singleton.mp hg
      exact ⟨rfl, by simp [WellFormed]; omega⟩
  unfold bitVecGadgetCodes
  simp only [IsClassical.append]
  exact ⟨⟨hcopy, hloop⟩, hcopy⟩

theorem readBit_classicalRun_bitVecGadgetCodes {W inPos outPos scrPos inLen outLen : ℕ}
    {code : List (Op × List ℕ) × List ℕ}
    (h1 : inPos + inLen ≤ outPos) (h2 : outPos + outLen ≤ scrPos)
    (h3 : scrPos + (inLen + outLen + code.1.length + 1) ≤ W)
    (X : Fin W → Bool)
    (hout_zero : ∀ j < outLen, readBit X (outPos + j) = false)
    (hscr_zero : ∀ j < inLen + outLen + code.1.length + 1, readBit X (scrPos + j) = false) :
    let xs := (List.range inLen).map fun j => readBit X (inPos + j)
    let Y := classicalRun (bitVecGadgetCodes inPos outPos scrPos inLen outLen code) X
    (∀ j < outLen, readBit Y (outPos + j) =
      evalOutput (xs ++ (List.range outLen).map fun k => decide (k = j))
        code.1 (code.2.getD 0 0)) ∧
    (∀ p, (p < outPos ∨ outPos + outLen ≤ p) → readBit Y p = readBit X p) := by
  intro xs Y
  set G := code.1.length
  set z := inLen + outLen + G
  set outW := Reversible.outQubit z (code.2.getD 0 0)
  have houtW_lt : outW < z + 1 := by unfold outW Reversible.outQubit; omega
  let copyIn : List GateCode := (List.range inLen).map fun j => (false, scrPos + j, [inPos + j])
  let body := (Reversible.codes (inLen + outLen) z code.1).map (GateCode.shift scrPos)
  have hcopy_cl : IsClassical W copyIn := by
    intro g hg; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_range] at hj; exact ⟨rfl, by simp [WellFormed]; omega⟩
  have hbody_cl : IsClassical (z + 1) (Reversible.codes (inLen + outLen) z code.1) :=
    Reversible.isClassical_codes le_rfl (by omega)
  have hbodyW_cl : IsClassical W body := isClassical_map_shift (m := z + 1) (by omega) hbody_cl
  have hcopy_run (Z : Fin W → Bool) (p : ℕ) :
      readBit (classicalRun copyIn Z) p =
        if scrPos ≤ p ∧ p < scrPos + inLen then
          readBit Z p ^^ readBit Z (inPos + (p - scrPos))
        else readBit Z p := by
    have hread : ∀ g ∈ copyIn, ∀ g' ∈ copyIn, g.2.1 ∉ g'.2.2 := by
      intro g hg g' hg'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hg'
      rw [List.mem_range] at hj hj'; simp; omega
    rw [readBit_classicalRun_of_forall_notMem hcopy_cl hread, List.foldl_map]
    by_cases hp : scrPos ≤ p ∧ p < scrPos + inLen
    · rw [ite_eq_left hp]
      have hfold := foldl_xor_range inLen (p - scrPos)
        (fun j => decide (p = scrPos + j) && [inPos + j].all (readBit Z)) (readBit Z p)
        (fun j _ hne => by simp [show p ≠ scrPos + j by omega])
      rw [hfold, decide_eq_true (by omega : p - scrPos < inLen),
        decide_eq_true (by omega : p = scrPos + (p - scrPos)), Bool.true_and, Bool.true_and,
        List.all_cons, List.all_nil, Bool.and_true]
    · rw [ite_eq_right hp]
      have hfold := foldl_xor_range inLen inLen
        (fun j => decide (p = scrPos + j) && [inPos + j].all (readBit Z)) (readBit Z p)
        (fun j hj _ => by simp [show p ≠ scrPos + j by omega])
      rw [hfold, decide_eq_false (lt_irrefl inLen), Bool.false_and, Bool.xor_false]
  -- After `copyIn`, `X₁` has `xs` at `scrPos .. scrPos + inLen - 1`, zeros on rest of `scrPos`.
  set X₁ := classicalRun copyIn X
  have hX₁_scr_in (j : ℕ) (hj : j < inLen) : readBit X₁ (scrPos + j) = readBit X (inPos + j) := by
    rw [hcopy_run, ite_eq_left (by omega), hscr_zero j (by omega), Bool.false_xor,
      Nat.add_sub_cancel_left]
  have hX₁_scr_hi (j : ℕ) (hj1 : inLen ≤ j) (hj2 : j < z + 1) :
      readBit X₁ (scrPos + j) = false := by
    rw [hcopy_run, ite_eq_right (by omega), hscr_zero j hj2]
  have hX₁_out (p : ℕ) (hp : p < scrPos ∨ scrPos + inLen ≤ p) : readBit X₁ p = readBit X p := by
    rw [hcopy_run, ite_eq_right (by omega)]
  -- Each iteration `j` of the loop writes bit `outPos + j` and leaves ALL other bits intact!
  have hiter (j : ℕ) (hj : j < outLen) (Z : Fin W → Bool)
      (hZ_in : ∀ k < inLen, readBit Z (scrPos + k) = readBit X (inPos + k))
      (hZ_hi : ∀ k, inLen ≤ k → k < z + 1 → readBit Z (scrPos + k) = false)
      (hZ_outj : readBit Z (outPos + j) = false) :
      let step := [(false, scrPos + inLen + j, [])] ++ body ++
        [(false, outPos + j, [scrPos + outW])] ++ body.reverse ++
        [(false, scrPos + inLen + j, [])]
      let Z' := classicalRun step Z
      readBit Z' (outPos + j) =
        evalOutput (xs ++ (List.range outLen).map fun k => decide (k = j))
          code.1 (code.2.getD 0 0) ∧
      ∀ p, p ≠ outPos + j → readBit Z' p = readBit Z p := by
    intro step Z'
    set Z1 := classicalStep (false, scrPos + inLen + j, []) Z
    set Z2 := classicalRun body Z1
    set Z3 := classicalStep (false, outPos + j, [scrPos + outW]) Z2
    set Z4 := classicalRun body.reverse Z3
    have hZ'_eq : Z' = classicalStep (false, scrPos + inLen + j, []) Z4 := by
      simp only [Z', step, classicalRun_append, classicalRun_cons, classicalRun_nil, Z1, Z2, Z3, Z4]
    -- Check `Z1` on `scrPos .. scrPos + z`:
    have hZ1_small : ∀ p, readBit (fun q : Fin (z + 1) => Z1 ⟨q.1 + scrPos, by omega⟩) p =
        (xs ++ (List.range outLen).map fun k => decide (k = j)).getD p false := by
      intro p
      by_cases hp : p < z + 1
      · rw [readBit_of_lt _ hp, ← readBit_of_lt Z1 (by omega : p + scrPos < W),
          readBit_classicalStep]
        simp only [target_mk, controls_mk, List.all_nil, Bool.and_true,
          show scrPos + inLen + j < W by omega, and_true]
        by_cases hp1 : p < inLen
        · have hne : p + scrPos ≠ scrPos + inLen + j := by omega
          rw [show p + scrPos = scrPos + p by omega] at hne ⊢
          simp only [hne, decide_false, Bool.xor_false, hZ_in p hp1]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [xs, hp1])]
          simp [xs, hp1]
        · by_cases hp2 : p < inLen + outLen
          · rw [show p + scrPos = scrPos + p by omega, hZ_hi p (by omega) hp, Bool.false_xor]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [xs]; omega)]
            simp only [xs, List.length_map, List.length_range, List.getElem?_map,
              List.getElem?_range (by omega : p - inLen < outLen), Option.map_some,
              Option.getD_some]
            exact decide_eq_decide.mpr (by omega)
          · have hne : p + scrPos ≠ scrPos + inLen + j := by omega
            have hlen_io : (xs ++ (List.range outLen).map fun k => decide (k = j)).length =
                inLen + outLen := by simp [xs]
            rw [show p + scrPos = scrPos + p by omega] at hne ⊢
            rw [hZ_hi p (by omega) hp, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by omega)]
            simp [hne]
      · rw [readBit_of_le _ (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp [xs]; omega), Option.getD_none]
    -- Compute `readBit Z2 (scrPos + outW)` using `map_shift` and `Reversible.codes`.
    obtain ⟨hshift_in, hshift_out⟩ := readBit_classicalRun_map_shift (W := W) (m := z + 1)
      (o := scrPos) (by omega) hbody_cl Z1
    have hZ2_outW : readBit Z2 (scrPos + outW) =
        evalOutput (xs ++ (List.range outLen).map fun k => decide (k = j))
          code.1 (code.2.getD 0 0) := by
      have hcomm : scrPos + outW = outW + scrPos := by omega
      rw [hcomm, hshift_in outW houtW_lt,
        Reversible.readBit_classicalRun_codes le_rfl (by omega) (by simp [xs]) hZ1_small outW,
        evalOutput]
      unfold outW Reversible.outQubit
      rcases le_or_gt z (code.2.getD 0 0) with h | h
      · have hlen : (evalCode interpretation false
            (xs ++ (List.range outLen).map fun k => decide (k = j)) code.1).length = z := by
          simp [xs, z, G]
        rw [min_eq_left h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      · rw [min_eq_right h.le]
    -- Now `Z3` flips ONLY `outPos + j` (strictly below `scrPos`), so `body.reverse` commutes!
    have hZ3_eq_upd : Z3 = Function.update Z2 ⟨outPos + j, by omega⟩
        (evalOutput (xs ++ (List.range outLen).map fun k => decide (k = j))
          code.1 (code.2.getD 0 0)) := by
      refine funext_readBit fun p => ?_
      rw [readBit_classicalStep]
      simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true,
        show outPos + j < W by omega, and_true]
      by_cases hp : p = outPos + j
      · subst hp
        have hZ2_j : readBit Z2 (outPos + j) = false := by
          rw [hshift_out (outPos + j) (Or.inl (by omega)), readBit_classicalStep]
          simp only [target_mk, controls_mk, show outPos + j ≠ scrPos + inLen + j by omega,
            false_and, decide_false, Bool.false_and, Bool.xor_false, hZ_outj]
        rw [hZ2_j, hZ2_outW, readBit_of_lt _ (by omega : outPos + j < W), Function.update_self]
        simp
      · simp only [hp, decide_false, Bool.false_and, Bool.xor_false]
        by_cases hlt : p < W
        · rw [readBit_of_lt _ hlt, readBit_of_lt _ hlt,
            Function.update_of_ne (fun h => hp (congrArg Fin.val h))]
        · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
    -- Check `Z4` via `body.reverse` only touching `[scrPos, scrPos + z]`!
    have hZ4_on : ∀ p, readBit Z4 p =
        if p = outPos + j then
          evalOutput (xs ++ (List.range outLen).map fun k => decide (k = j))
            code.1 (code.2.getD 0 0)
        else readBit Z1 p := by
      intro p
      have hcomm : classicalRun body.reverse Z3 =
          Function.update (classicalRun body.reverse Z2) ⟨outPos + j, by omega⟩
            (evalOutput (xs ++ (List.range outLen).map fun k => decide (k = j))
              code.1 (code.2.getD 0 0)) := by
        -- Prove for any gate list whose targets & controls are all `≥ scrPos` (≠ `outPos + j`).
        have hgs_ge : ∀ g ∈ body.reverse, g.2.1 ≠ outPos + j ∧ outPos + j ∉ g.2.2 := by
          intro g hg
          rw [List.mem_reverse] at hg
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg
          rcases c with ⟨b, t, cs⟩
          refine ⟨by simp [GateCode.shift]; omega, fun hmem => ?_⟩
          obtain ⟨q, _, hq⟩ := List.mem_map.mp hmem; omega
        rw [hZ3_eq_upd]
        clear Z' Z3 Z4 hZ'_eq hZ2_outW hZ3_eq_upd
        clear_value Z2
        generalize evalOutput (xs ++ (List.range outLen).map fun k => decide (k = j))
          code.1 (code.2.getD 0 0) = val
        generalize body.reverse = gs at hgs_ge
        induction gs generalizing Z2 with
        | nil => rfl
        | cons g gs ih =>
          rw [classicalRun_cons, classicalRun_cons]
          have h1 := hgs_ge g List.mem_cons_self
          have hstep_comm : classicalStep g (Function.update Z2 ⟨outPos + j, by omega⟩ val) =
              Function.update (classicalStep g Z2) ⟨outPos + j, by omega⟩ val := by
            refine funext_readBit fun q => ?_
            have hall : g.2.2.all (readBit (Function.update Z2 ⟨outPos + j, by omega⟩ val)) =
                g.2.2.all (readBit Z2) := by
              refine list_all_congr fun c hc => ?_
              have hne : c ≠ outPos + j := fun h => h1.2 (h ▸ hc)
              by_cases hcW : c < W
              · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW,
                  Function.update_of_ne (fun h => hne (congrArg Fin.val h))]
              · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
            by_cases hq : q = outPos + j
            · subst hq
              rw [readBit_classicalStep, readBit_of_lt _ (by omega : outPos + j < W),
                readBit_of_lt _ (by omega : outPos + j < W), Function.update_self,
                Function.update_self]
              simp [h1.1.symm]
            · by_cases hqW : q < W
              · have hneF : (⟨q, hqW⟩ : Fin W) ≠ ⟨outPos + j, by omega⟩ :=
                  fun h => hq (congrArg Fin.val h)
                rw [readBit_classicalStep, readBit_of_lt _ hqW, Function.update_of_ne hneF,
                  readBit_of_lt (Function.update (classicalStep g Z2) ⟨outPos + j, by omega⟩ val)
                    hqW,
                  Function.update_of_ne hneF, ← readBit_of_lt (classicalStep g Z2) hqW,
                  readBit_classicalStep, readBit_of_lt _ hqW]
                exact congrArg (fun b => Z2 ⟨q, hqW⟩ ^^
                  decide (q = g.target ∧ g.target < W) && b) hall
              · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
          rw [hstep_comm]
          exact ih (classicalStep g Z2) (fun g' hg' => hgs_ge g' (List.mem_cons_of_mem _ hg'))
      have hunrun : classicalRun body.reverse Z2 = Z1 := by
        rw [classicalRun_reverse, classicalUnrun_classicalRun hbodyW_cl]
      rw [show Z4 = classicalRun body.reverse Z3 from rfl, hcomm, hunrun]
      by_cases hp : p = outPos + j
      · subst hp
        rw [ite_eq_left rfl, readBit_of_lt _ (by omega : outPos + j < W), Function.update_self]
      · rw [ite_eq_right hp]
        by_cases hpW : p < W
        · rw [readBit_of_lt _ hpW, readBit_of_lt _ hpW,
            Function.update_of_ne (fun h => hp (congrArg Fin.val h))]
        · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
    -- Finally flip `scrPos + inLen + j` back!
    refine ⟨?_, fun p hp => ?_⟩
    · rw [hZ'_eq, readBit_classicalStep, hZ4_on (outPos + j), ite_eq_left rfl]
      simp only [target_mk, controls_mk, show outPos + j ≠ scrPos + inLen + j by omega,
        false_and, decide_false, Bool.false_and, Bool.xor_false]
    · rw [hZ'_eq, readBit_classicalStep, hZ4_on p, ite_eq_right hp, readBit_classicalStep]
      simp only [target_mk, controls_mk, List.all_nil, Bool.and_true,
        show scrPos + inLen + j < W by omega, and_true, Bool.xor_assoc, Bool.xor_self,
        Bool.xor_false]
  -- Fold over `j = 0 .. outLen - 1`.
  have hloop_inv : ∀ k ≤ outLen,
      let Z := classicalRun ((List.range k).flatMap fun j =>
        [(false, scrPos + inLen + j, [])] ++ body ++
          [(false, outPos + j, [scrPos + outW])] ++ body.reverse ++
          [(false, scrPos + inLen + j, [])]) X₁
      (∀ j < k, readBit Z (outPos + j) =
        evalOutput (xs ++ (List.range outLen).map fun m => decide (m = j))
          code.1 (code.2.getD 0 0)) ∧
      (∀ p, (p < outPos ∨ outPos + k ≤ p) → readBit Z p = readBit X₁ p) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun j hj => by omega, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append]
      set Zprev := classicalRun ((List.range k).flatMap fun j =>
        [(false, scrPos + inLen + j, [])] ++ body ++
          [(false, outPos + j, [scrPos + outW])] ++ body.reverse ++
          [(false, scrPos + inLen + j, [])]) X₁
      obtain ⟨hstep_j, hstep_other⟩ := hiter k (by omega) Zprev
        (fun r hr => by rw [ih2 _ (Or.inr (by omega)), hX₁_scr_in r hr])
        (fun r hr1 hr2 => by rw [ih2 _ (Or.inr (by omega)), hX₁_scr_hi r hr1 hr2])
        (by rw [ih2 _ (Or.inr (by omega)), hX₁_out _ (Or.inl (by omega)), hout_zero k (by omega)])
      refine ⟨fun j hj => ?_, fun p hp => ?_⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
        · exact hstep_j
        · rw [hstep_other _ (by omega), ih1 j hlt]
      · rw [hstep_other _ (by omega), ih2 p (by omega)]
  obtain ⟨hL1, hL2⟩ := hloop_inv outLen le_rfl
  set X₂ := classicalRun ((List.range outLen).flatMap fun j =>
    [(false, scrPos + inLen + j, [])] ++ body ++
      [(false, outPos + j, [scrPos + outW])] ++ body.reverse ++
      [(false, scrPos + inLen + j, [])]) X₁
  have hY_eq : Y = classicalRun copyIn X₂ := by
    simp only [Y, bitVecGadgetCodes, classicalRun_append, X₂, X₁, copyIn, body, outW, z, G]
  refine ⟨fun j hj => ?_, fun p hp => ?_⟩
  · rw [hY_eq, hcopy_run, ite_eq_right (by omega), hL1 j hj]
  · rw [hY_eq, hcopy_run]
    by_cases hsc : scrPos ≤ p ∧ p < scrPos + inLen
    · have hpeq : scrPos + (p - scrPos) = p := by omega
      rw [ite_eq_left hsc, hL2 p (Or.inr (by omega)),
        hL2 (inPos + (p - scrPos)) (Or.inl (by omega)),
        hX₁_out (inPos + (p - scrPos)) (Or.inl (by omega)), ← hpeq,
        hX₁_scr_in (p - scrPos) (by omega), Nat.add_sub_cancel_left, Bool.xor_self,
        hscr_zero (p - scrPos) (by omega)]
    · rw [ite_eq_right hsc, hL2 p hp, hX₁_out p (by omega)]


/-- Copy `len` consecutive bits from `src` to `dst` via CNOT gates (self-inverse). -/
@[expose] def copyRange (src dst len : ℕ) : List GateCode :=
  (List.range len).map fun j => (false, dst + j, [src + j])

theorem computableInPolyTime_copyRange {α : Type} {encA : α ↪ List Bool} {src dst len : α → ℕ}
    (hs : ComputableInPolyTime src encA encUnary)
    (hd : ComputableInPolyTime dst encA encUnary)
    (hl : ComputableInPolyTime len encA encUnary) :
    ComputableInPolyTime (fun a => copyRange (src a) (dst a) (len a))
      encA (encList encGateCode) := by
  unfold copyRange
  exact ComputableInPolyTime.mapWith
    (by fun_prop : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => ((false, p.1.2 + p.2, [p.1.1 + p.2]) : GateCode))
      (encPair (encPair encUnary encUnary) encUnary) encGateCode)
    (hs.prod hd) (by fun_prop)

theorem readBit_classicalRun_copyRange {W src dst len : ℕ}
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (hsrc : src + len ≤ W) (hdst : dst + len ≤ W)
    (X : Fin W → Bool) (p : ℕ) :
    readBit (classicalRun (copyRange src dst len) X) p =
      if dst ≤ p ∧ p < dst + len then readBit X p ^^ readBit X (src + (p - dst))
      else readBit X p := by
  have hcl : IsClassical W (copyRange src dst len) := by
    intro g hg; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hj
    exact ⟨rfl, by simp [WellFormed]; omega⟩
  have hread : ∀ g ∈ copyRange src dst len, ∀ g' ∈ copyRange src dst len, g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hg'
    rw [List.mem_range] at hj hj'; simp; omega
  rw [readBit_classicalRun_of_forall_notMem hcl hread, copyRange, List.foldl_map]
  by_cases hp : dst ≤ p ∧ p < dst + len
  · rw [ite_eq_left hp]
    have hf := foldl_xor_range len (p - dst)
      (fun j => decide (p = dst + j) && [src + j].all (readBit X)) (readBit X p)
      (fun j _ hne => by simp [show p ≠ dst + j by omega])
    rw [hf, decide_eq_true (by omega : p - dst < len),
      decide_eq_true (by omega : p = dst + (p - dst)), Bool.true_and, Bool.true_and,
      List.all_cons, List.all_nil, Bool.and_true]
  · rw [ite_eq_right hp]
    have hf := foldl_xor_range len len
      (fun j => decide (p = dst + j) && [src + j].all (readBit X)) (readBit X p)
      (fun j hj _ => by simp [show p ≠ dst + j by omega])
    rw [hf, decide_eq_false (lt_irrefl len), Bool.false_and, Bool.xor_false]

theorem computableInPolyTime_embedClassicalCodes {α : Type} {encA : α ↪ List Bool}
    {f : α → List GateCode} (hf : ComputableInPolyTime f encA (encList encGateCode)) :
    ComputableInPolyTime (fun a => embedClassicalCodes (f a)) encA
      (encList encUnitaryOracleGateCode) := by
  have hone : ComputableInPolyTime
      (fun g : GateCode => UnitaryOracleGateCode.gate (false, g))
      encGateCode encUnitaryOracleGateCode :=
    computableInPolyTime_unitaryOracleGateCode_gate
      ((ComputableInPolyTime.const false).prod ComputableInPolyTime.id')
  exact (ComputableInPolyTime.map hone).comp hf

theorem computableInPolyTime_bitVecGadgetCodes {α : Type} {encA : α ↪ List Bool}
    {inP outP scrP inL outL : α → ℕ} {cd : α → List (Op × List ℕ) × List ℕ}
    (hiP : ComputableInPolyTime inP encA encUnary)
    (hoP : ComputableInPolyTime outP encA encUnary)
    (hsP : ComputableInPolyTime scrP encA encUnary)
    (hiL : ComputableInPolyTime inL encA encUnary)
    (hoL : ComputableInPolyTime outL encA encUnary)
    (hcd : ComputableInPolyTime cd encA encCode) :
    ComputableInPolyTime
      (fun a => bitVecGadgetCodes (inP a) (outP a) (scrP a) (inL a) (outL a) (cd a))
      encA (encList encGateCode) := by
  unfold bitVecGadgetCodes
  have hcd1 : ComputableInPolyTime (fun a => (cd a).1) encA (encList encGate) :=
    (ComputableInPolyTime.fst (encList encGate) (encList encNat)).comp hcd
  have hcd2 : ComputableInPolyTime (fun a => (cd a).2) encA (encList encNat) :=
    (ComputableInPolyTime.snd (encList encGate) (encList encNat)).comp hcd
  have hz : ComputableInPolyTime (fun a => inL a + outL a + (cd a).1.length)
      encA encUnary := by fun_prop
  have houtW : ComputableInPolyTime
      (fun a => Reversible.outQubit (inL a + outL a + (cd a).1.length) ((cd a).2.getD 0 0))
      encA encUnary :=
    ComputableInPolyTime.binary_min_unary' hz
      (ComputableInPolyTime.listGetDWithInput (encA := encNat) hcd2
        (ComputableInPolyTime.const 0) 0)
  have hcopy : ComputableInPolyTime
      (fun a => (List.range (inL a)).map fun j => ((false, scrP a + j, [inP a + j]) : GateCode))
      encA (encList encGateCode) :=
    ComputableInPolyTime.mapWith
      (by fun_prop : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ => ((false, p.1.1 + p.2, [p.1.2 + p.2]) : GateCode))
        (encPair (encPair encUnary encUnary) encUnary) encGateCode)
      (hsP.prod hiP) (by fun_prop)
  have hrev := Reversible.computableInPolyTime_codes (n := fun a => inL a + outL a)
    (by fun_prop) hz hcd1
  have hshift_one : ComputableInPolyTime
      (fun p : ℕ × GateCode => GateCode.shift p.1 p.2)
      (encPair encUnary encGateCode) encGateCode := by
    unfold GateCode.shift
    have h1 := ComputableInPolyTime.fst encUnary encGateCode
    have h2 := ComputableInPolyTime.snd encUnary encGateCode
    have hb : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.1)
        (encPair encUnary encGateCode) encBool := by fun_prop
    have ht : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.2.1 + p.1)
        (encPair encUnary encGateCode) encUnary := by fun_prop
    have hcs : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.2.2.map (· + p.1))
        (encPair encUnary encGateCode) (encList encUnary) :=
      ComputableInPolyTime.mapWith
        (by fun_prop : ComputableInPolyTime (fun q : ℕ × ℕ => q.2 + q.1)
          (encPair encUnary encUnary) encUnary)
        h1 (by fun_prop)
    exact hb.prod (ht.prod hcs)
  have hbody : ComputableInPolyTime
      (fun a => (Reversible.codes (inL a + outL a) (inL a + outL a + (cd a).1.length)
        (cd a).1).map (GateCode.shift (scrP a))) encA (encList encGateCode) :=
    ComputableInPolyTime.mapWith hshift_one hsP hrev
  have hbodyRev : ComputableInPolyTime
      (fun a => ((Reversible.codes (inL a + outL a) (inL a + outL a + (cd a).1.length)
        (cd a).1).map (GateCode.shift (scrP a))).reverse) encA (encList encGateCode) :=
    (ComputableInPolyTime.listReverse encGateCode).comp hbody
  let encPar := encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    (encPair (encList encGateCode) (encList encGateCode))
  have hpar : ComputableInPolyTime
      (fun a => (((scrP a + inL a, outP a), (scrP a +
        Reversible.outQubit (inL a + outL a + (cd a).1.length) ((cd a).2.getD 0 0), 0)),
        ((Reversible.codes (inL a + outL a) (inL a + outL a + (cd a).1.length)
          (cd a).1).map (GateCode.shift (scrP a)),
         ((Reversible.codes (inL a + outL a) (inL a + outL a + (cd a).1.length)
          (cd a).1).map (GateCode.shift (scrP a))).reverse))) encA encPar :=
    (((by fun_prop : ComputableInPolyTime (fun a => scrP a + inL a) encA encUnary).prod hoP).prod
      ((by fun_prop : ComputableInPolyTime (fun a => scrP a +
        Reversible.outQubit (inL a + outL a + (cd a).1.length) ((cd a).2.getD 0 0))
        encA encUnary).prod (ComputableInPolyTime.const 0))).prod
      (hbody.prod hbodyRev)
  have hloop_item : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List GateCode × List GateCode)) × ℕ =>
        ([(false, q.1.1.1.1 + q.2, [])] : List GateCode) ++ q.1.2.1 ++
          [(false, q.1.1.1.2 + q.2, [q.1.1.2.1])] ++ q.1.2.2 ++
          [(false, q.1.1.1.1 + q.2, [])])
      (encPair encPar encUnary) (encList encGateCode) := by
    let encQ := encPair encPar encUnary
    have hq1 := ComputableInPolyTime.fst encPar encUnary
    have hq2 := ComputableInPolyTime.snd encPar encUnary
    have hflip : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List GateCode × List GateCode)) × ℕ =>
          ([(false, q.1.1.1.1 + q.2, [])] : List GateCode)) encQ (encList encGateCode) := by
      have ha : ComputableInPolyTime
          (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List GateCode × List GateCode)) × ℕ =>
            q.1.1.1.1 + q.2) encQ encUnary :=
        ComputableInPolyTime.unary_add.comp (hq1.fst'.fst'.fst'.prod hq2)
      have hg : ComputableInPolyTime
          (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List GateCode × List GateCode)) × ℕ =>
            ((false, q.1.1.1.1 + q.2, []) : GateCode)) encQ encGateCode :=
        (ComputableInPolyTime.const false).prod (ha.prod (ComputableInPolyTime.const []))
      exact (ComputableInPolyTime.cons encGateCode).comp (hg.prod (ComputableInPolyTime.const []))
    have hmid : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List GateCode × List GateCode)) × ℕ =>
          ([(false, q.1.1.1.2 + q.2, [q.1.1.2.1])] : List GateCode))
        encQ (encList encGateCode) := by
      have ht : ComputableInPolyTime
          (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List GateCode × List GateCode)) × ℕ =>
            q.1.1.1.2 + q.2) encQ encUnary :=
        ComputableInPolyTime.unary_add.comp (hq1.fst'.fst'.snd'.prod hq2)
      have hc : ComputableInPolyTime
          (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List GateCode × List GateCode)) × ℕ =>
            [q.1.1.2.1]) encQ (encList encUnary) :=
        (ComputableInPolyTime.cons encUnary).comp
          (hq1.fst'.snd'.fst'.prod (ComputableInPolyTime.const []))
      have hg : ComputableInPolyTime
          (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List GateCode × List GateCode)) × ℕ =>
            ((false, q.1.1.1.2 + q.2, [q.1.1.2.1]) : GateCode)) encQ encGateCode :=
        (ComputableInPolyTime.const false).prod (ht.prod hc)
      exact (ComputableInPolyTime.cons encGateCode).comp (hg.prod (ComputableInPolyTime.const []))
    have happ := ComputableInPolyTime.listAppend encGateCode
    have h12 := happ.comp (hflip.prod hq1.snd'.fst')
    have h123 := happ.comp (h12.prod hmid)
    have h1234 := happ.comp (h123.prod hq1.snd'.snd')
    exact happ.comp (h1234.prod hflip)
  have hloop := ComputableInPolyTime.flatMapWith hloop_item hpar
    (by fun_prop : ComputableInPolyTime (fun a => List.range (outL a)) encA (encList encUnary))
  have happ := ComputableInPolyTime.listAppend encGateCode
  exact happ.comp ((happ.comp (hcopy.prod hloop)).prod hcopy)

end Papers.arxiv_2504_19470
