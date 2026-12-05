module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Fedoriaka, "Quantum Circuits for
   Elementary Cellular Automata", arXiv:2501.06648, https://arxiv.org/abs/2501.06648. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06648.CoreCircuits
public import Papers.arxiv_2501_06648.Rule166Circuit
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Quantum Circuits for All 22 Reversible ECA Rules, Complexity, and Formalization Witnesses

Formalizes Section 4.6, Table 1, and Section 5.2 of Dmytro Fedoriaka, *Quantum Circuits for
Elementary Cellular Automata* (`arXiv:2501.06648`, `main.tex:215-229`, `main.tex:259-263`,
`main.tex:294-324`), together with compiling witnesses for minor source discrepancies noted in
`Papers/arxiv_2501_06648/README.md`.

## Main definitions

* `Papers.arxiv_2501_06648.reversibleRuleSet`: the `Finset (Fin 256)` of all 22 reversible rules.
* `Papers.arxiv_2501_06648.rule166FamilySet`: the 8 rules reduced to Rule 166.
* `Papers.arxiv_2501_06648.boundedArityRuleSet`: the 14 rules whose circuits use only gates of
  arity `≤ 2` (hence `≤ 3`).
* `Papers.arxiv_2501_06648.IsTableReversible`: the exact Table 1 / Section 3 reversibility
  predicate for `(r, bc, N)`.
* `Papers.arxiv_2501_06648.circuit15`, `circuit45`, `circuit51`, `circuit75`, `circuit85`,
  `circuit89`, `circuit101`, `circuit102`, `circuit105`, `circuit153`, `circuit154`, `circuit165`,
  `circuit180`, `circuit195`, `circuit204`, `circuit210`, `circuit240`, and unified `ecaCircuit`.

## Main results

* Compact Boolean formulas for all 22 reversible rules (`rule<r>_ruleBit`).
* `Papers.arxiv_2501_06648.circuit240_matrix_eq_star_circuit170`:
  `Rev(U_{170}) = U_{170}†` (`main.tex:322`).
* `Papers.arxiv_2501_06648.ecaCircuit_implements`: every Table 1 circuit implements its ECA
  for every `N : ℕ`.
* `Papers.arxiv_2501_06648.ecaCircuit_length_le`: all 22 circuits have `≤ 6 * N` gates (`O(N)`).
* `Papers.arxiv_2501_06648.ecaCircuit_arity_le_two_of_mem_boundedArityRuleSet` and
  `ecaCircuit_arity_le_of_mem_rule166FamilySet`: exact gate-arity bounds (`main.tex:261-262`).
* Compiling counterexample witnesses for Table 1 / §4 typographical discrepancies:
  `rule102_ne_rev_rule160`, `rule160_fixed_not_injective`, `rule195_ne_rule150_formula`,
  `rule154_ne_rule166_at_100`, `rule90_step1_index_out_of_bounds`,
  `rule90_step2_zero_no_embedding`, and `rule166_step2_upper_out_of_bounds`.
-/

public section

namespace Papers.arxiv_2501_06648

open Cslib.Quantum

/-! ### Rule sets and Table 1 reversibility predicate -/

/-- The 22 reversible Elementary Cellular Automata rules (`main.tex:102-110`, Table 1). -/
@[expose] def reversibleRuleSet : Finset (Fin 256) :=
  {15, 45, 51, 60, 75, 85, 89, 90, 101, 102, 105, 150, 153, 154, 165, 166, 170, 180, 195, 204,
    210, 240}

/-- The 8 reversible rules in the Rule 166 equivalence family (`main.tex:105`, `main.tex:261`). -/
@[expose] def rule166FamilySet : Finset (Fin 256) :=
  {45, 75, 89, 101, 154, 166, 180, 210}

/-- The 14 reversible rules outside the Rule 166 family, whose circuits consist exclusively of
1- and 2-qubit gates (`main.tex:261`, `main.tex:287`). -/
@[expose] def boundedArityRuleSet : Finset (Fin 256) :=
  {15, 51, 60, 85, 90, 102, 105, 150, 153, 165, 170, 195, 204, 240}

/-- There are exactly 22 reversible rules (`main.tex:47`, `main.tex:100`). -/
theorem card_reversibleRuleSet : reversibleRuleSet.card = 22 := by decide

/-- The Rule 166 family consists of 8 rules (`main.tex:261`: Rule 166 plus 7 reduced to it). -/
theorem card_rule166FamilySet : rule166FamilySet.card = 8 := by decide

/-- There are 14 reversible rules with bounded-arity (≤ 3, in fact ≤ 2) gates (`main.tex:287`). -/
theorem card_boundedArityRuleSet : boundedArityRuleSet.card = 14 := by decide

/-- `reversibleRuleSet` is the disjoint union of `boundedArityRuleSet` and `rule166FamilySet`. -/
theorem reversibleRuleSet_eq_union :
    reversibleRuleSet = boundedArityRuleSet ∪ rule166FamilySet := by decide

/-- Exact reversibility condition of Section 3 (`main.tex:103-109`) and Table 1
(`main.tex:297-323`) for rule `r`, boundary condition `bc`, and lattice size `N`. -/
@[expose] def IsTableReversible (r : Fin 256) (bc : BoundaryCondition) (N : ℕ) : Prop :=
  if r = 51 ∨ r = 204 then True
  else if r = 15 ∨ r = 85 ∨ r = 170 ∨ r = 240 then bc = .periodic
  else if r = 45 ∨ r = 75 ∨ r = 89 ∨ r = 101 ∨ r = 154 ∨ r = 166 ∨ r = 180 ∨ r = 210 then
    bc = .periodic ∧ Odd N
  else if r = 105 ∨ r = 150 then
    match bc with
    | .periodic => N % 3 ≠ 0
    | .fixed => N % 3 ≠ 2
  else if r = 60 ∨ r = 102 ∨ r = 153 ∨ r = 195 then bc = .fixed
  else if r = 90 ∨ r = 165 then bc = .fixed ∧ Even N
  else False

/-- Exhaustive case enumeration of membership in `reversibleRuleSet`. -/
theorem mem_reversibleRuleSet_cases {r : Fin 256} (hr : r ∈ reversibleRuleSet) :
    r = 15 ∨ r = 45 ∨ r = 51 ∨ r = 60 ∨ r = 75 ∨ r = 85 ∨ r = 89 ∨ r = 90 ∨ r = 101 ∨ r = 102 ∨
      r = 105 ∨ r = 150 ∨ r = 153 ∨ r = 154 ∨ r = 165 ∨ r = 166 ∨ r = 170 ∨ r = 180 ∨ r = 195 ∨
      r = 204 ∨ r = 210 ∨ r = 240 := by
  simpa only [reversibleRuleSet, Finset.mem_insert, Finset.mem_singleton] using hr

/-- Membership in `reversibleRuleSet` is closed under output-complement `complementRule`. -/
theorem mem_reversibleRuleSet_complement (r : Fin 256) :
    complementRule r ∈ reversibleRuleSet ↔ r ∈ reversibleRuleSet := by
  have hfwd : ∀ x : Fin 256, x ∈ reversibleRuleSet → complementRule x ∈ reversibleRuleSet := by
    intro x hx
    rcases mem_reversibleRuleSet_cases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  constructor
  · intro h
    simpa [complementRule_involutive r] using hfwd (complementRule r) h
  · exact hfwd r

/-- Rule 51 is table-reversible for every boundary condition and lattice size. -/
theorem isTableReversible_51 (bc : BoundaryCondition) (N : ℕ) : IsTableReversible 51 bc N := by
  simp [IsTableReversible]

/-- Rule 204 is table-reversible for every boundary condition and lattice size. -/
theorem isTableReversible_204 (bc : BoundaryCondition) (N : ℕ) : IsTableReversible 204 bc N := by
  simp [IsTableReversible]

/-- Shift rules `{15, 85, 170, 240}` are table-reversible iff the boundary condition is periodic. -/
theorem isTableReversible_shift_iff {r : Fin 256} (hr : r = 15 ∨ r = 85 ∨ r = 170 ∨ r = 240)
    (bc : BoundaryCondition) (N : ℕ) :
    IsTableReversible r bc N ↔ bc = .periodic := by
  rcases hr with rfl | rfl | rfl | rfl <;> simp [IsTableReversible]

/-- Rule 166 family rules are table-reversible iff `bc = .periodic` and `Odd N`. -/
theorem isTableReversible_rule166Family_iff {r : Fin 256} (hr : r ∈ rule166FamilySet)
    (bc : BoundaryCondition) (N : ℕ) :
    IsTableReversible r bc N ↔ bc = .periodic ∧ Odd N := by
  simp only [rule166FamilySet, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [IsTableReversible]

/-- Rules `{105, 150}` under periodic BC are table-reversible iff `N % 3 ≠ 0`. -/
theorem isTableReversible_rule150_periodic_iff {r : Fin 256} (hr : r = 105 ∨ r = 150) (N : ℕ) :
    IsTableReversible r .periodic N ↔ N % 3 ≠ 0 := by
  rcases hr with rfl | rfl <;> simp [IsTableReversible]

/-- Rules `{105, 150}` under fixed BC are table-reversible iff `N % 3 ≠ 2`. -/
theorem isTableReversible_rule150_fixed_iff {r : Fin 256} (hr : r = 105 ∨ r = 150) (N : ℕ) :
    IsTableReversible r .fixed N ↔ N % 3 ≠ 2 := by
  rcases hr with rfl | rfl <;> simp [IsTableReversible]

/-- Rule 60 family rules `{60, 102, 153, 195}` are table-reversible iff `bc = .fixed`. -/
theorem isTableReversible_rule60Family_iff {r : Fin 256}
    (hr : r = 60 ∨ r = 102 ∨ r = 153 ∨ r = 195) (bc : BoundaryCondition) (N : ℕ) :
    IsTableReversible r bc N ↔ bc = .fixed := by
  rcases hr with rfl | rfl | rfl | rfl <;> simp [IsTableReversible]

/-- Rule 90 family rules `{90, 165}` are table-reversible iff `bc = .fixed` and `Even N`. -/
theorem isTableReversible_rule90Family_iff {r : Fin 256} (hr : r = 90 ∨ r = 165)
    (bc : BoundaryCondition) (N : ℕ) :
    IsTableReversible r bc N ↔ bc = .fixed ∧ Even N := by
  rcases hr with rfl | rfl <;> simp [IsTableReversible]

/-- Every rule in `reversibleRuleSet` satisfies `IsTableReversible` for some `bc` and `N ≥ 4`. -/
theorem exists_isTableReversible_of_mem {r : Fin 256} (hr : r ∈ reversibleRuleSet) :
    ∃ bc : BoundaryCondition, ∃ N : ℕ, 4 ≤ N ∧ IsTableReversible r bc N := by
  have h5 : Odd 5 := ⟨2, rfl⟩
  have h4 : Even 4 := ⟨2, rfl⟩
  rcases mem_reversibleRuleSet_cases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.periodic, 4, le_rfl, by simp [IsTableReversible]⟩
  · exact ⟨.periodic, 5, by omega, by simp [IsTableReversible, h5]⟩
  · exact ⟨.periodic, 4, le_rfl, by simp [IsTableReversible]⟩
  · exact ⟨.fixed, 4, le_rfl, by simp [IsTableReversible]⟩
  · exact ⟨.periodic, 5, by omega, by simp [IsTableReversible, h5]⟩
  · exact ⟨.periodic, 4, le_rfl, by simp [IsTableReversible]⟩
  · exact ⟨.periodic, 5, by omega, by simp [IsTableReversible, h5]⟩
  · exact ⟨.fixed, 4, le_rfl, by simp [IsTableReversible, h4]⟩
  · exact ⟨.periodic, 5, by omega, by simp [IsTableReversible, h5]⟩
  · exact ⟨.fixed, 4, le_rfl, by simp [IsTableReversible]⟩
  · exact ⟨.periodic, 4, le_rfl, by simp [IsTableReversible]⟩
  · exact ⟨.periodic, 4, le_rfl, by simp [IsTableReversible]⟩
  · exact ⟨.fixed, 4, le_rfl, by simp [IsTableReversible]⟩
  · exact ⟨.periodic, 5, by omega, by simp [IsTableReversible, h5]⟩
  · exact ⟨.fixed, 4, le_rfl, by simp [IsTableReversible, h4]⟩
  · exact ⟨.periodic, 5, by omega, by simp [IsTableReversible, h5]⟩
  · exact ⟨.periodic, 4, le_rfl, by simp [IsTableReversible]⟩
  · exact ⟨.periodic, 5, by omega, by simp [IsTableReversible, h5]⟩
  · exact ⟨.fixed, 4, le_rfl, by simp [IsTableReversible]⟩
  · exact ⟨.periodic, 4, le_rfl, by simp [IsTableReversible]⟩
  · exact ⟨.periodic, 5, by omega, by simp [IsTableReversible, h5]⟩
  · exact ⟨.periodic, 4, le_rfl, by simp [IsTableReversible]⟩

/-! ### Compact Boolean formulas for the remaining 17 rules (Table 1) -/

/-- Rule 15 formula: `a*_i = a_{i-1} ⊕ 1` (`main.tex:301`). -/
theorem rule15_ruleBit (l c ri : Bool) : ruleBit 15 l c ri = !l := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 45 formula: `a*_i = a_{i-1} ⊕ (¬a_i ∧ a_{i+1}) ⊕ 1` (`main.tex:302`). -/
theorem rule45_ruleBit (l c ri : Bool) : ruleBit 45 l c ri = !(xor l ((!c) && ri)) := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 51 formula: `a*_i = a_i ⊕ 1` (`main.tex:303`). -/
theorem rule51_ruleBit (l c ri : Bool) : ruleBit 51 l c ri = !c := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 75 formula: `a*_i = a_{i-1} ⊕ (¬a_{i+1} ∧ a_i) ⊕ 1` (`main.tex:305`). -/
theorem rule75_ruleBit (l c ri : Bool) : ruleBit 75 l c ri = !(xor l ((!ri) && c)) := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 85 formula: `a*_i = a_{i+1} ⊕ 1` (`main.tex:306`). -/
theorem rule85_ruleBit (l c ri : Bool) : ruleBit 85 l c ri = !ri := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 89 formula: `a*_i = a_{i+1} ⊕ (¬a_{i-1} ∧ a_i) ⊕ 1` (`main.tex:307`). -/
theorem rule89_ruleBit (l c ri : Bool) : ruleBit 89 l c ri = !(xor ri ((!l) && c)) := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 101 formula: `a*_i = a_{i+1} ⊕ (¬a_i ∧ a_{i-1}) ⊕ 1` (`main.tex:309`). -/
theorem rule101_ruleBit (l c ri : Bool) : ruleBit 101 l c ri = !(xor ri ((!c) && l)) := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 102 formula: `a*_i = a_i ⊕ a_{i+1}` (`main.tex:310`). -/
theorem rule102_ruleBit (l c ri : Bool) : ruleBit 102 l c ri = xor c ri := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 105 formula: `a*_i = a_{i-1} ⊕ a_i ⊕ a_{i+1} ⊕ 1` (`main.tex:311`). -/
theorem rule105_ruleBit (l c ri : Bool) : ruleBit 105 l c ri = !(xor (xor l c) ri) := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 153 formula: `a*_i = a_i ⊕ a_{i+1} ⊕ 1` (`main.tex:313`). -/
theorem rule153_ruleBit (l c ri : Bool) : ruleBit 153 l c ri = !(xor c ri) := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 154 formula: `a*_i = a_{i+1} ⊕ (¬a_i ∧ a_{i-1})` (`main.tex:314`). -/
theorem rule154_ruleBit (l c ri : Bool) : ruleBit 154 l c ri = xor ri ((!c) && l) := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 165 formula: `a*_i = a_{i-1} ⊕ a_{i+1} ⊕ 1` (`main.tex:315`). -/
theorem rule165_ruleBit (l c ri : Bool) : ruleBit 165 l c ri = !(xor l ri) := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 180 formula: `a*_i = a_{i-1} ⊕ (¬a_{i+1} ∧ a_i)` (`main.tex:318`). -/
theorem rule180_ruleBit (l c ri : Bool) : ruleBit 180 l c ri = xor l ((!ri) && c) := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 195 formula: `a*_i = a_{i-1} ⊕ a_i ⊕ 1` (repaired from Table 1 `main.tex:319`, which
printed `a_{i-1} ⊕ a_i ⊕ a_{i+1}`). -/
theorem rule195_ruleBit (l c ri : Bool) : ruleBit 195 l c ri = !(xor l c) := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 204 formula: `a*_i = a_i` (`main.tex:320`). -/
theorem rule204_ruleBit (l c ri : Bool) : ruleBit 204 l c ri = c := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 210 formula: `a*_i = a_{i-1} ⊕ (¬a_i ∧ a_{i+1})` (`main.tex:321`). -/
theorem rule210_ruleBit (l c ri : Bool) : ruleBit 210 l c ri = xor l ((!c) && ri) := by
  cases l <;> cases c <;> cases ri <;> decide

/-- Rule 240 formula: `a*_i = a_{i-1}` (`main.tex:322`). -/
theorem rule240_ruleBit (l c ri : Bool) : ruleBit 240 l c ri = l := by
  cases l <;> cases c <;> cases ri <;> decide

/-! ### Circuits for the 17 derived / trivial rules (Section 4.6 & Table 1) -/

/-- Circuit for Rule 204 (`I^{⊗ N}`, empty circuit, `main.tex:227`). -/
noncomputable def circuit204 (N : ℕ) : Circuit N := []

/-- Circuit for Rule 51 (`X^{⊗ N}`, `main.tex:303`). -/
noncomputable def circuit51 (N : ℕ) : Circuit N := allXCircuit N

/-- Circuit for Rule 240 (`Rev(U_{170})`, `main.tex:221`, `main.tex:322`). -/
noncomputable def circuit240 (N : ℕ) : Circuit N := revCircuit (circuit170 N)

/-- Circuit for Rule 85 (`X^{⊗ N} · U_{170}`, `main.tex:219`, `main.tex:306`). -/
noncomputable def circuit85 (N : ℕ) : Circuit N := circuit170 N ++ allXCircuit N

/-- Circuit for Rule 15 (`X^{⊗ N} · U_{240}`, `main.tex:219`, `main.tex:301`). -/
noncomputable def circuit15 (N : ℕ) : Circuit N := circuit240 N ++ allXCircuit N

/-- Circuit for Rule 102 (`Rev(U_{60})`, `main.tex:221`). -/
noncomputable def circuit102 (N : ℕ) : Circuit N := revCircuit (circuit60 N)

/-- Circuit for Rule 153 (`X^{⊗ N} · U_{102}`, `main.tex:219`, `main.tex:313`). -/
noncomputable def circuit153 (N : ℕ) : Circuit N := circuit102 N ++ allXCircuit N

/-- Circuit for Rule 195 (`X^{⊗ N} · U_{60}`, `main.tex:219`, `main.tex:319`). -/
noncomputable def circuit195 (N : ℕ) : Circuit N := circuit60 N ++ allXCircuit N

/-- Circuit for Rule 165 (`X^{⊗ N} · U_{90}`, `main.tex:219`, `main.tex:315`). -/
noncomputable def circuit165 (N : ℕ) : Circuit N := circuit90 N ++ allXCircuit N

/-- Circuit for Rule 105 (`X^{⊗ N} · U_{150}`, `main.tex:219`, `main.tex:311`). -/
noncomputable def circuit105 (bc : BoundaryCondition) (N : ℕ) : Circuit N :=
  circuit150 bc N ++ allXCircuit N

/-- Circuit for Rule 89 (`X^{⊗ N} · U_{166}`, `main.tex:219`, `main.tex:307`). -/
noncomputable def circuit89 (N : ℕ) : Circuit N := circuit166 N ++ allXCircuit N

/-- Circuit for Rule 154 (`X^{⊗ N} · U_{166} · X^{⊗ N}`, `main.tex:223-225`, `main.tex:314`). -/
noncomputable def circuit154 (N : ℕ) : Circuit N :=
  allXCircuit N ++ circuit166 N ++ allXCircuit N

/-- Circuit for Rule 101 (`X^{⊗ N} · U_{154}`, `main.tex:219`, `main.tex:309`). -/
noncomputable def circuit101 (N : ℕ) : Circuit N := circuit154 N ++ allXCircuit N

/-- Circuit for Rule 180 (`Rev(U_{166})`, `main.tex:221`, `main.tex:318`). -/
noncomputable def circuit180 (N : ℕ) : Circuit N := revCircuit (circuit166 N)

/-- Circuit for Rule 75 (`X^{⊗ N} · U_{180}`, `main.tex:219`, `main.tex:305`). -/
noncomputable def circuit75 (N : ℕ) : Circuit N := circuit180 N ++ allXCircuit N

/-- Circuit for Rule 210 (`Rev(U_{154})`, `main.tex:221`, `main.tex:321`). -/
noncomputable def circuit210 (N : ℕ) : Circuit N := revCircuit (circuit154 N)

/-- Circuit for Rule 45 (`X^{⊗ N} · U_{210}`, `main.tex:219`, `main.tex:302`). -/
noncomputable def circuit45 (N : ℕ) : Circuit N := circuit210 N ++ allXCircuit N

/-! ### Correctness proofs for all 17 derived rules -/

private lemma circuitImplements_complement {r : Fin 256} {bc : BoundaryCondition} {N : ℕ}
    {C : Circuit N} (hC : CircuitImplements C (ecaStep r bc N)) :
    CircuitImplements (C ++ allXCircuit N) (ecaStep (complementRule r) bc N) := by
  rw [circuitImplements_iff]
  intro a
  rw [Circuit.eval_append, hC.eval_ket a, (circuitImplements_allXCircuit N).eval_ket,
    ecaStep_complementRule]

private lemma circuitImplements_mirror {r : Fin 256} {bc : BoundaryCondition} {N : ℕ}
    {C : Circuit N} (hC : CircuitImplements C (ecaStep r bc N)) :
    CircuitImplements (revCircuit C) (ecaStep (mirrorRule r) bc N) := by
  rw [circuitImplements_iff]
  intro a
  rw [(circuitImplements_revCircuit hC).eval_ket a, ecaStep_mirrorRule]

private lemma circuitImplements_conj_periodic {r : Fin 256} {N : ℕ}
    {C : Circuit N} (hC : CircuitImplements C (ecaStep r .periodic N)) :
    CircuitImplements (allXCircuit N ++ C ++ allXCircuit N)
      (ecaStep (conjRule r) .periodic N) := by
  rw [circuitImplements_iff]
  intro a
  rw [Circuit.eval_append, Circuit.eval_append, (circuitImplements_allXCircuit N).eval_ket,
    hC.eval_ket, (circuitImplements_allXCircuit N).eval_ket, ecaStep_conjRule_periodic]

/-- `circuit204 N` implements Rule 204 for both boundary conditions and all `N` (`main.tex:227`). -/
theorem circuit204_implements (bc : BoundaryCondition) (N : ℕ) :
    CircuitImplements (circuit204 N) (ecaStep 204 bc N) := by
  rw [circuitImplements_iff]
  intro a
  simp only [circuit204, Circuit.eval_nil]
  congr 1; funext i; simp only [ecaStep_apply, rule204_ruleBit]

/-- `circuit51 N` implements Rule 51 for both boundary conditions and all `N` (`main.tex:303`). -/
theorem circuit51_implements (bc : BoundaryCondition) (N : ℕ) :
    CircuitImplements (circuit51 N) (ecaStep 51 bc N) := by
  have hcomp : complementRule 204 = 51 := by decide
  rw [← hcomp]
  simpa [circuit51, circuit204] using circuitImplements_complement (circuit204_implements bc N)

/-- `circuit240 N` implements Rule 240 at periodic BC for all `N`
(`main.tex:221`, `main.tex:322`). -/
theorem circuit240_implements (N : ℕ) :
    CircuitImplements (circuit240 N) (ecaStep 240 .periodic N) := by
  have hm : mirrorRule 170 = 240 := by decide
  rw [← hm]
  exact circuitImplements_mirror (circuit170_implements N)

/-- **Table 1 (`main.tex:322`)**: `Rev(U_{170}) = U_{170}†` as unitary matrices on `N` qubits. -/
theorem circuit240_matrix_eq_star_circuit170 (N : ℕ) :
    (circuit240 N).matrix = star (circuit170 N).matrix := by
  have hmul : (circuit240 N).matrix * (circuit170 N).matrix = 1 := by
    apply Subtype.ext
    ext y x
    have hcomp : (circuit170 N ++ circuit240 N).eval (ket x) = ket x := by
      rw [Circuit.eval_append, (circuit170_implements N).eval_ket x,
        (circuit240_implements N).eval_ket]
      congr 1
      funext i
      have hN : 0 < N := i.pos
      simp only [ecaStep_apply, rule240_ruleBit, rule170_ruleBit, leftNeighbor_periodic,
        rightNeighbor_periodic]
      congr 1
      apply Fin.ext
      dsimp only
      by_cases h0 : i.val = 0
      · have h2 : (N - 1 + 1) % N = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp [h0, h2]
      · have h1 : (i.val + N - 1) % N = i.val - 1 := by
          have : i.val + N - 1 = (i.val - 1) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.isLt]
    have hmat := congrArg (fun ψ : Qubits N ↦ ψ.ofLp y) hcomp
    rw [Circuit.eval_ket_apply, Circuit.matrix_append, ket_apply] at hmat
    simpa [Matrix.one_apply] using hmat
  have hunit := (circuit170 N).matrix.2
  calc (circuit240 N).matrix
      = (circuit240 N).matrix * 1 := (mul_one _).symm
    _ = (circuit240 N).matrix * ((circuit170 N).matrix * star (circuit170 N).matrix) := by
          congr 1; exact (Subtype.ext hunit.2).symm
    _ = ((circuit240 N).matrix * (circuit170 N).matrix) * star (circuit170 N).matrix :=
          (mul_assoc _ _ _).symm
    _ = star (circuit170 N).matrix := by rw [hmul, one_mul]

/-- `circuit85 N` implements Rule 85 at periodic BC for all `N` (`main.tex:306`). -/
theorem circuit85_implements (N : ℕ) :
    CircuitImplements (circuit85 N) (ecaStep 85 .periodic N) := by
  have hc : complementRule 170 = 85 := by decide
  rw [← hc]
  exact circuitImplements_complement (circuit170_implements N)

/-- `circuit15 N` implements Rule 15 at periodic BC for all `N` (`main.tex:301`). -/
theorem circuit15_implements (N : ℕ) :
    CircuitImplements (circuit15 N) (ecaStep 15 .periodic N) := by
  have hc : complementRule 240 = 15 := by decide
  rw [← hc]
  exact circuitImplements_complement (circuit240_implements N)

/-- `circuit102 N` implements Rule 102 at fixed BC for all `N` (`main.tex:221`). -/
theorem circuit102_implements (N : ℕ) :
    CircuitImplements (circuit102 N) (ecaStep 102 .fixed N) := by
  have hm : mirrorRule 60 = 102 := by decide
  rw [← hm]
  exact circuitImplements_mirror (circuit60_implements N)

/-- `circuit153 N` implements Rule 153 at fixed BC for all `N` (`main.tex:313`). -/
theorem circuit153_implements (N : ℕ) :
    CircuitImplements (circuit153 N) (ecaStep 153 .fixed N) := by
  have hc : complementRule 102 = 153 := by decide
  rw [← hc]
  exact circuitImplements_complement (circuit102_implements N)

/-- `circuit195 N` implements Rule 195 at fixed BC for all `N` (`main.tex:319`). -/
theorem circuit195_implements (N : ℕ) :
    CircuitImplements (circuit195 N) (ecaStep 195 .fixed N) := by
  have hc : complementRule 60 = 195 := by decide
  rw [← hc]
  exact circuitImplements_complement (circuit60_implements N)

/-- `circuit165 N` implements Rule 165 at fixed BC for all even `N ≥ 2` (`main.tex:315`). -/
theorem circuit165_implements (N : ℕ) (hN : 2 ≤ N) (hEven : Even N) :
    CircuitImplements (circuit165 N) (ecaStep 165 .fixed N) := by
  have hc : complementRule 90 = 165 := by decide
  rw [← hc]
  exact circuitImplements_complement (circuit90_implements N hN hEven)

/-- `circuit105 .periodic N` implements Rule 105 at periodic BC when `N % 3 ≠ 0`
(`main.tex:311`). -/
theorem circuit105_periodic_implements (N : ℕ) (hMod : N % 3 ≠ 0) :
    CircuitImplements (circuit105 .periodic N) (ecaStep 105 .periodic N) := by
  have hc : complementRule 150 = 105 := by decide
  rw [← hc]
  exact circuitImplements_complement (circuit150_periodic_implements N hMod)

/-- `circuit105 .fixed N` implements Rule 105 at fixed BC when `N % 3 ≠ 2` (`main.tex:311`). -/
theorem circuit105_fixed_implements (N : ℕ) (hMod : N % 3 ≠ 2) :
    CircuitImplements (circuit105 .fixed N) (ecaStep 105 .fixed N) := by
  have hc : complementRule 150 = 105 := by decide
  rw [← hc]
  exact circuitImplements_complement (circuit150_fixed_implements N hMod)

/-- `circuit89 N` implements Rule 89 at periodic BC for all odd `N` (`main.tex:307`). -/
theorem circuit89_implements (N : ℕ) (hOdd : Odd N) :
    CircuitImplements (circuit89 N) (ecaStep 89 .periodic N) := by
  have hc : complementRule 166 = 89 := by decide
  rw [← hc]
  exact circuitImplements_complement (circuit166_implements N hOdd)

/-- `circuit154 N` implements Rule 154 at periodic BC for all odd `N` (`main.tex:223-225`). -/
theorem circuit154_implements (N : ℕ) (hOdd : Odd N) :
    CircuitImplements (circuit154 N) (ecaStep 154 .periodic N) := by
  have hc : conjRule 166 = 154 := by decide
  rw [← hc]
  exact circuitImplements_conj_periodic (circuit166_implements N hOdd)

/-- `circuit101 N` implements Rule 101 at periodic BC for all odd `N` (`main.tex:309`). -/
theorem circuit101_implements (N : ℕ) (hOdd : Odd N) :
    CircuitImplements (circuit101 N) (ecaStep 101 .periodic N) := by
  have hc : complementRule 154 = 101 := by decide
  rw [← hc]
  exact circuitImplements_complement (circuit154_implements N hOdd)

/-- `circuit180 N` implements Rule 180 at periodic BC for all odd `N` (`main.tex:318`). -/
theorem circuit180_implements (N : ℕ) (hOdd : Odd N) :
    CircuitImplements (circuit180 N) (ecaStep 180 .periodic N) := by
  have hm : mirrorRule 166 = 180 := by decide
  rw [← hm]
  exact circuitImplements_mirror (circuit166_implements N hOdd)

/-- `circuit75 N` implements Rule 75 at periodic BC for all odd `N` (`main.tex:305`). -/
theorem circuit75_implements (N : ℕ) (hOdd : Odd N) :
    CircuitImplements (circuit75 N) (ecaStep 75 .periodic N) := by
  have hc : complementRule 180 = 75 := by decide
  rw [← hc]
  exact circuitImplements_complement (circuit180_implements N hOdd)

/-- `circuit210 N` implements Rule 210 at periodic BC for all odd `N` (`main.tex:321`). -/
theorem circuit210_implements (N : ℕ) (hOdd : Odd N) :
    CircuitImplements (circuit210 N) (ecaStep 210 .periodic N) := by
  have hm : mirrorRule 154 = 210 := by decide
  rw [← hm]
  exact circuitImplements_mirror (circuit154_implements N hOdd)

/-- `circuit45 N` implements Rule 45 at periodic BC for all odd `N` (`main.tex:302`). -/
theorem circuit45_implements (N : ℕ) (hOdd : Odd N) :
    CircuitImplements (circuit45 N) (ecaStep 45 .periodic N) := by
  have hc : complementRule 210 = 45 := by decide
  rw [← hc]
  exact circuitImplements_complement (circuit210_implements N hOdd)

/-! ### Unified Table 1 circuit family and Section 5.2 complexity bounds -/

/-- Unified quantum circuit family for all 22 reversible rules (`main.tex:229`, Table 1). -/
noncomputable def ecaCircuit (r : Fin 256) (bc : BoundaryCondition) (N : ℕ) : Circuit N :=
  if r = 15 then circuit15 N
  else if r = 45 then circuit45 N
  else if r = 51 then circuit51 N
  else if r = 60 then circuit60 N
  else if r = 75 then circuit75 N
  else if r = 85 then circuit85 N
  else if r = 89 then circuit89 N
  else if r = 90 then circuit90 N
  else if r = 101 then circuit101 N
  else if r = 102 then circuit102 N
  else if r = 105 then circuit105 bc N
  else if r = 150 then circuit150 bc N
  else if r = 153 then circuit153 N
  else if r = 154 then circuit154 N
  else if r = 165 then circuit165 N
  else if r = 166 then circuit166 N
  else if r = 170 then circuit170 N
  else if r = 180 then circuit180 N
  else if r = 195 then circuit195 N
  else if r = 204 then circuit204 N
  else if r = 210 then circuit210 N
  else if r = 240 then circuit240 N
  else []

/-- `ecaCircuit 60` specializes to `circuit60`. -/
theorem ecaCircuit_60 (bc : BoundaryCondition) (N : ℕ) :
    ecaCircuit 60 bc N = circuit60 N := by simp [ecaCircuit]

/-- `ecaCircuit 90` specializes to `circuit90`. -/
theorem ecaCircuit_90 (bc : BoundaryCondition) (N : ℕ) :
    ecaCircuit 90 bc N = circuit90 N := by simp [ecaCircuit]

/-- `ecaCircuit 150` specializes to `circuit150`. -/
theorem ecaCircuit_150 (bc : BoundaryCondition) (N : ℕ) :
    ecaCircuit 150 bc N = circuit150 bc N := by simp [ecaCircuit]

/-- `ecaCircuit 166` specializes to `circuit166`. -/
theorem ecaCircuit_166 (bc : BoundaryCondition) (N : ℕ) :
    ecaCircuit 166 bc N = circuit166 N := by simp [ecaCircuit]

/-- `ecaCircuit 170` specializes to `circuit170`. -/
theorem ecaCircuit_170 (bc : BoundaryCondition) (N : ℕ) :
    ecaCircuit 170 bc N = circuit170 N := by simp [ecaCircuit]

/-- **Main Construction Theorem (Section 4 & Table 1, `main.tex:229`, `main.tex:294-324`)**:
for every rule `r : Fin 256`, boundary condition `bc`, and `N : ℕ` satisfying the Table 1
reversibility condition `IsTableReversible r bc N`, the explicit circuit `ecaCircuit r bc N`
implements `ecaStep r bc N` on all computational basis states. -/
theorem ecaCircuit_implements (r : Fin 256) (bc : BoundaryCondition) (N : ℕ)
    (h : IsTableReversible r bc N) :
    CircuitImplements (ecaCircuit r bc N) (ecaStep r bc N) := by
  have h0_nil : ∀ (r' : Fin 256) (bc' : BoundaryCondition),
      CircuitImplements ([] : Circuit 0) (ecaStep r' bc' 0) := by
    intro r' bc'
    rw [circuitImplements_iff]
    intro a
    simp only [Circuit.eval_nil]
    congr 1; funext i; exact Fin.elim0 i
  unfold IsTableReversible at h
  unfold ecaCircuit
  by_cases h51 : r = 51
  · subst h51; simpa using circuit51_implements bc N
  · by_cases h204 : r = 204
    · subst h204; simpa using circuit204_implements bc N
    · by_cases h15 : r = 15
      · subst h15
        have hbc : bc = .periodic := by simpa using h
        subst hbc; simpa using circuit15_implements N
      · by_cases h85 : r = 85
        · subst h85
          have hbc : bc = .periodic := by simpa using h
          subst hbc; simpa using circuit85_implements N
        · by_cases h170 : r = 170
          · subst h170
            have hbc : bc = .periodic := by simpa using h
            subst hbc; simpa using circuit170_implements N
          · by_cases h240 : r = 240
            · subst h240
              have hbc : bc = .periodic := by simpa using h
              subst hbc; simpa using circuit240_implements N
            · by_cases h45 : r = 45
              · subst h45
                have ⟨hbc, hodd⟩ : bc = .periodic ∧ Odd N := by simpa using h
                subst hbc; simpa using circuit45_implements N hodd
              · by_cases h75 : r = 75
                · subst h75
                  have ⟨hbc, hodd⟩ : bc = .periodic ∧ Odd N := by simpa using h
                  subst hbc; simpa using circuit75_implements N hodd
                · by_cases h89 : r = 89
                  · subst h89
                    have ⟨hbc, hodd⟩ : bc = .periodic ∧ Odd N := by simpa using h
                    subst hbc; simpa using circuit89_implements N hodd
                  · by_cases h101 : r = 101
                    · subst h101
                      have ⟨hbc, hodd⟩ : bc = .periodic ∧ Odd N := by simpa using h
                      subst hbc; simpa using circuit101_implements N hodd
                    · by_cases h154 : r = 154
                      · subst h154
                        have ⟨hbc, hodd⟩ : bc = .periodic ∧ Odd N := by simpa using h
                        subst hbc; simpa using circuit154_implements N hodd
                      · by_cases h166 : r = 166
                        · subst h166
                          have ⟨hbc, hodd⟩ : bc = .periodic ∧ Odd N := by simpa using h
                          subst hbc; simpa using circuit166_implements N hodd
                        · by_cases h180 : r = 180
                          · subst h180
                            have ⟨hbc, hodd⟩ : bc = .periodic ∧ Odd N := by simpa using h
                            subst hbc; simpa using circuit180_implements N hodd
                          · by_cases h210 : r = 210
                            · subst h210
                              have ⟨hbc, hodd⟩ : bc = .periodic ∧ Odd N := by simpa using h
                              subst hbc; simpa using circuit210_implements N hodd
                            · by_cases h105 : r = 105
                              · subst h105
                                cases bc with
                                | periodic =>
                                  have hmod : N % 3 ≠ 0 := by simpa using h
                                  simpa using circuit105_periodic_implements N hmod
                                | fixed =>
                                  have hmod : N % 3 ≠ 2 := by simpa using h
                                  simpa using circuit105_fixed_implements N hmod
                              · by_cases h150 : r = 150
                                · subst h150
                                  cases bc with
                                  | periodic =>
                                    have hmod : N % 3 ≠ 0 := by simpa using h
                                    simpa using circuit150_periodic_implements N hmod
                                  | fixed =>
                                    have hmod : N % 3 ≠ 2 := by simpa using h
                                    simpa using circuit150_fixed_implements N hmod
                                · by_cases h60 : r = 60
                                  · subst h60
                                    have hbc : bc = .fixed := by simpa using h
                                    subst hbc; simpa using circuit60_implements N
                                  · by_cases h102 : r = 102
                                    · subst h102
                                      have hbc : bc = .fixed := by simpa using h
                                      subst hbc; simpa using circuit102_implements N
                                    · by_cases h153 : r = 153
                                      · subst h153
                                        have hbc : bc = .fixed := by simpa using h
                                        subst hbc; simpa using circuit153_implements N
                                      · by_cases h195 : r = 195
                                        · subst h195
                                          have hbc : bc = .fixed := by simpa using h
                                          subst hbc; simpa using circuit195_implements N
                                        · by_cases h90 : r = 90
                                          · subst h90
                                            have ⟨hbc, hev⟩ : bc = .fixed ∧ Even N := by
                                              simpa using h
                                            subst hbc
                                            by_cases hN2 : 2 ≤ N
                                            · simpa using circuit90_implements N hN2 hev
                                            · obtain rfl : N = 0 := by
                                                obtain ⟨m, hm⟩ := hev; omega
                                              have hnil : circuit90 0 = [] :=
                                                List.eq_nil_of_length_eq_zero
                                                  (Nat.eq_zero_of_le_zero (length_circuit90_le 0))
                                              simpa [hnil] using h0_nil 90 .fixed
                                          · by_cases h165 : r = 165
                                            · subst h165
                                              have ⟨hbc, hev⟩ : bc = .fixed ∧ Even N := by
                                                simpa using h
                                              subst hbc
                                              by_cases hN2 : 2 ≤ N
                                              · simpa using circuit165_implements N hN2 hev
                                              · obtain rfl : N = 0 := by
                                                  obtain ⟨m, hm⟩ := hev; omega
                                                have hnil1 : circuit90 0 = [] :=
                                                  List.eq_nil_of_length_eq_zero
                                                    (Nat.eq_zero_of_le_zero
                                                      (length_circuit90_le 0))
                                                have hnil2 : allXCircuit 0 = [] :=
                                                  List.eq_nil_of_length_eq_zero
                                                    (length_allXCircuit 0)
                                                simpa [circuit165, hnil1, hnil2] using
                                                  h0_nil 165 .fixed
                                            · simp [h51, h204, h15, h85, h170, h240, h45, h75,
                                                h89, h101, h154, h166, h180, h210, h105, h150,
                                                h60, h102, h153, h195, h90, h165] at h

private lemma ite_length_le {P : Prop} [Decidable P] {N M : ℕ} {c₁ c₂ : Circuit N}
    (h₁ : c₁.length ≤ M) (h₂ : c₂.length ≤ M) :
    (if P then c₁ else c₂).length ≤ M := by
  split_ifs <;> assumption

/-- **Section 5.2 (`main.tex:261`)**: every circuit in the 22-rule family has at most `6 * N`
gates (`O(N)` gate count). -/
theorem ecaCircuit_length_le (r : Fin 256) (bc : BoundaryCondition) (N : ℕ) :
    (ecaCircuit r bc N).length ≤ 6 * N := by
  have h170 := length_circuit170 N
  have h60 := length_circuit60 N
  have h90 := length_circuit90_le N
  have h150 := length_circuit150_le bc N
  have h166 := length_circuit166_le N
  unfold ecaCircuit
  repeat (any_goals apply ite_length_le)
  · simp [circuit15, circuit240]; omega
  · simp [circuit45, circuit210, circuit154]; omega
  · simp [circuit51]; omega
  · omega
  · simp [circuit75, circuit180]; omega
  · simp [circuit85]; omega
  · simp [circuit89]; omega
  · omega
  · simp [circuit101, circuit154]; omega
  · simp [circuit102]; omega
  · simp [circuit105]; omega
  · omega
  · simp [circuit153, circuit102]; omega
  · simp [circuit154]; omega
  · simp [circuit165]; omega
  · omega
  · omega
  · simp [circuit180]; omega
  · simp [circuit195]; omega
  · simp [circuit204]
  · simp [circuit210, circuit154]; omega
  · simp [circuit240]; omega
  · simp

private lemma allGatesArityLe_allXCircuit {N k : ℕ} (hk : 1 ≤ k) :
    AllGatesArityLe k (allXCircuit N) := by
  rw [allGatesArityLe_iff]
  intro g hg
  rw [arity_mem_allXCircuit hg]
  exact hk

/-- **Section 5.2 & Conclusion (`main.tex:261`, `main.tex:287`)**: all 14 reversible rules
outside the Rule 166 family have circuits built exclusively from gates acting on at most 2 qubits
(hence at most 3 qubits). -/
theorem ecaCircuit_arity_le_two_of_mem_boundedArityRuleSet {r : Fin 256}
    (hr : r ∈ boundedArityRuleSet) (bc : BoundaryCondition) (N : ℕ) :
    AllGatesArityLe 2 (ecaCircuit r bc N) := by
  have hX : AllGatesArityLe 2 (allXCircuit N) := allGatesArityLe_allXCircuit (by omega)
  have h170 := allGatesArityLe_circuit170 N
  have h60 := allGatesArityLe_circuit60 N
  have h90 := allGatesArityLe_circuit90 N
  have h150 := allGatesArityLe_circuit150 bc N
  simp only [boundedArityRuleSet, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [ecaCircuit, circuit15, circuit240] using
      allGatesArityLe_append (allGatesArityLe_revCircuit h170) hX
  · simpa [ecaCircuit, circuit51] using hX
  · simpa [ecaCircuit] using h60
  · simpa [ecaCircuit, circuit85] using allGatesArityLe_append h170 hX
  · simpa [ecaCircuit] using h90
  · simpa [ecaCircuit, circuit102] using allGatesArityLe_revCircuit h60
  · simpa [ecaCircuit, circuit105] using allGatesArityLe_append h150 hX
  · simpa [ecaCircuit] using h150
  · simpa [ecaCircuit, circuit153, circuit102] using
      allGatesArityLe_append (allGatesArityLe_revCircuit h60) hX
  · simpa [ecaCircuit, circuit165] using allGatesArityLe_append h90 hX
  · simpa [ecaCircuit] using h170
  · simpa [ecaCircuit, circuit195] using allGatesArityLe_append h60 hX
  · simpa [ecaCircuit, circuit204] using allGatesArityLe_nil (N := N) (k := 2)
  · simpa [ecaCircuit, circuit240] using allGatesArityLe_revCircuit h170

/-- **Section 5.2 (`main.tex:261-262`)**: all 14 reversible rules outside the Rule 166 family
consist of gates acting on at most 3 qubits. -/
theorem ecaCircuit_arity_le_three_of_mem_boundedArityRuleSet {r : Fin 256}
    (hr : r ∈ boundedArityRuleSet) (bc : BoundaryCondition) (N : ℕ) :
    AllGatesArityLe 3 (ecaCircuit r bc N) :=
  allGatesArityLe_mono (by omega) (ecaCircuit_arity_le_two_of_mem_boundedArityRuleSet hr bc N)

/-- **Section 5.2 (`main.tex:261-262`)**: all 8 rules in the Rule 166 family have circuits whose
gates act on at most `⌊N / 2⌋ + 2` qubits. -/
theorem ecaCircuit_arity_le_of_mem_rule166FamilySet {r : Fin 256}
    (hr : r ∈ rule166FamilySet) (bc : BoundaryCondition) (N : ℕ) :
    AllGatesArityLe (N / 2 + 2) (ecaCircuit r bc N) := by
  have hX : AllGatesArityLe (N / 2 + 2) (allXCircuit N) := allGatesArityLe_allXCircuit (by omega)
  have h166 := allGatesArityLe_circuit166 N
  have h154 : AllGatesArityLe (N / 2 + 2) (circuit154 N) :=
    allGatesArityLe_append (allGatesArityLe_append hX h166) hX
  simp only [rule166FamilySet, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [ecaCircuit, circuit45, circuit210] using
      allGatesArityLe_append (allGatesArityLe_revCircuit h154) hX
  · simpa [ecaCircuit, circuit75, circuit180] using
      allGatesArityLe_append (allGatesArityLe_revCircuit h166) hX
  · simpa [ecaCircuit, circuit89] using allGatesArityLe_append h166 hX
  · simpa [ecaCircuit, circuit101] using allGatesArityLe_append h154 hX
  · simpa [ecaCircuit] using h154
  · simpa [ecaCircuit] using h166
  · simpa [ecaCircuit, circuit180] using allGatesArityLe_revCircuit h166
  · simpa [ecaCircuit, circuit210] using allGatesArityLe_revCircuit h154

/-! ### Compiling counterexamples for source typographical notes -/

/-- Counterexample to Table 1 (`main.tex:310`) writing `Rev(U_{160})` for Rule 102 (whereas
Section 4.6 `main.tex:221` states `U_{102} = Rev(U_{60})`): Rule 160 under spatial reversal does
not agree with Rule 102. -/
theorem rule102_ne_rev_rule160 :
    ecaStep 102 .fixed 3 ≠ fun a ↦ revConfig (ecaStep 160 .fixed 3 (revConfig a)) := by
  intro h
  have hval := congrFun (congrFun h ![false, true, false]) 0
  revert hval
  decide

/-- Rule 160 is irreversible at fixed BC for every `N ≥ 2` (so no unitary `U_{160}` exists),
confirming `Rev(U_{160})` in Table 1 (`main.tex:310`) is a typographical slip for `Rev(U_{60})`. -/
theorem rule160_fixed_not_injective {N : ℕ} (hN : 2 ≤ N) : ¬ IsReversible 160 .fixed N := by
  intro hinj
  let a : Fin N → Bool := fun _ ↦ false
  let b : Fin N → Bool := fun i ↦ decide (i.val = 0)
  have hne : a ≠ b := by
    intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    simp [a, b] at h0
  have hstep : ecaStep 160 .fixed N a = ecaStep 160 .fixed N b := by
    funext i
    have hr160 : ∀ l c ri, ruleBit 160 l c ri = (l && ri) := by
      intro l c ri; cases l <;> cases c <;> cases ri <;> decide
    simp only [ecaStep_apply, hr160, leftNeighbor_fixed, rightNeighbor_fixed, a, b]
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases hlast : i.val + 1 < N
      · simp [h0, hlast]
      · simp [h0, hlast]
  exact hne (hinj hstep)

/-- Counterexample to Table 1 (`main.tex:319`) writing `$a_{i-1} \oplus a_i \oplus a_{i+1}$`
(Rule 150) as the formula for Rule 195: at `(0, 0, 0)`, Rule 195 outputs `1` while Rule 150
outputs `0`. -/
theorem rule195_ne_rule150_formula :
    ruleBit 195 false false false ≠ ruleBit 150 false false false := by decide

/-- Counterexample to the intermediate algebraic expression in Section 4.6 (`main.tex:224`),
which swapped `a_i` and `a_{i-1}` (giving Rule 166 rather than Rule 154): at `(1, 0, 0)`,
Rule 154 outputs `1` while Rule 166 outputs `0`. -/
theorem rule154_ne_rule166_at_100 :
    ruleBit 154 true false false ≠ ruleBit 166 true false false := by decide

/-- In Section 4.3 Rule 90 Step 1 (`main.tex:150`), the printed second index `i = N - 2` places
target qubit `q_{i+2} = q_N` out of range `[0, N - 1]` (Figure 1c uses `N - 3, N - 4, …, 0`). -/
theorem rule90_step1_index_out_of_bounds {N : ℕ} (hN : 2 ≤ N) : ¬((N - 2) + 2 < N) := by omega

/-- In Section 4.3 Rule 90 Step 2 (`main.tex:152`), the terminal index `i = 0` gives self-target
`CNOT(q_0, q_0)`, admitting no valid 2-qubit wire embedding (Figure 1c stops at `i = 2`). -/
theorem rule90_step2_zero_no_embedding {N : ℕ} (hN : 1 ≤ N) :
    ¬∃ w : Fin 2 ↪ Fin N, w 0 = ⟨0, hN⟩ ∧ w 1 = ⟨0, hN⟩ := by
  rintro ⟨w, h0, h1⟩
  have heq : (0 : Fin 2) = 1 := w.injective (h0.trans h1.symm)
  exact absurd heq (by decide)

/-- In Section 4.5 Rule 166 Step 2 (`main.tex:206, 209`), the printed upper index `i = ⌊N / 2⌋`
places qubits `q_{2i+1} = q_N` and `q_{2i+2} = q_{N+1}` out of range for odd `N` (Figure 1e uses
`i = 0, …, ⌊N / 2⌋ - 1`). -/
theorem rule166_step2_upper_out_of_bounds {N : ℕ} (hOdd : Odd N) :
    ¬(2 * (N / 2) + 1 < N) ∧ ¬(2 * (N / 2) + 2 < N) := by
  obtain ⟨k, rfl⟩ := hOdd
  omega

end Papers.arxiv_2501_06648
