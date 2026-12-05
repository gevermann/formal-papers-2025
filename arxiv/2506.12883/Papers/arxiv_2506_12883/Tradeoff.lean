module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien de Castelnau, Mingfei Yu, Giovanni
   De Micheli, "Cut Tracing with E-Graphs for Boolean FHE Circuit Synthesis", arXiv:2506.12883,
   https://arxiv.org/abs/2506.12883. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12883.Extraction
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# MD/MC Tradeoff and Strict Cut-Tracing Improvement over Baseline Flows

This module constructs an explicit, non-degenerate 9-input, 5-output Boolean XAG and a two-step
cut-tracing optimization flow (`TraceFlow`) proving that cut tracing followed by Algorithm 2
(`heExtraction`) strictly improves homomorphic evaluation cost (`heCost = MD² × MC`) over the
starting MC-optimal circuit (`112`), the intermediate circuit (`128`), and the final all-balanced
destructive baseline (`81`), extracting a hybrid design with `heCost ≤ 72` (Abstract, Sections 1,
3.2, and 4.1 of `arXiv:2506.12883`).

## Main definitions

* `Papers.arxiv_2506_12883.balanceRepl`: shared 3-leaf balancing replacement sub-circuit
  `l₀ ∧ (l₁ ∧ l₂)`.
* `Papers.arxiv_2506_12883.tradeoffInit`, `tradeoffStep1`, `tradeoffStep2`, `tradeoffHybrid`:
  the initial, intermediate, final baseline, and hybrid extracted 9-input, 5-output XAGs.
* `Papers.arxiv_2506_12883.balanceComp2Cand`, `balanceComp1Cand`: the two cut-balancing
  candidates forming the traced flow.

## Main results

* `Papers.arxiv_2506_12883.tradeoffInit_metrics`, `tradeoffStep1_metrics`,
  `tradeoffStep2_metrics`, `tradeoffHybrid_metrics`: exact `(MD, MC, heCost)` metrics.
* `Papers.arxiv_2506_12883.tradeoff_traceFlow`: verified two-step `TraceFlow`.
* `Papers.arxiv_2506_12883.tradeoffHybrid_isExtractedFrom_step2`: extractability of the hybrid
  `HE = 72` XAG from the cut-traced e-graph.
* `Papers.arxiv_2506_12883.three_le_circuitMD_of_computes_tradeoffInit`: unconditional `MD ≥ 3`
  lower bound from the ANF algebraic degree bound.
* `Papers.arxiv_2506_12883.cutTracing_strictly_beats_baselines`: non-vacuous end-to-end strict
  improvement witness for every sweep horizon `k`.
-/

public section

namespace Papers.arxiv_2506_12883

open Cslib.Circuits
open Cslib.Circuits.Boolean

/-- Binary AND line in the Zhegalkin basis. -/
private def lineAndT {n g : ℕ} (a b : Wire n g) : Line Zhegalkin.signature n g where
  op := .and
  wires := ![a, b]

/-! ### Helper Lemmas for `replaceCut` Complexity, Depth, and Unpruned Candidates -/

/-- If every gate of an XAG is an AND gate, its multiplicative complexity equals `c.size`. -/
private theorem circuitMC_eq_size_of_all_and {n m : ℕ} (c : XAG n m)
    (hall : ∀ j : Fin c.size, (c.program.lines j).op = .and) :
    circuitMC c = c.size := by
  rw [circuitMC_eq_program_cost, program_cost_andCost_eq_card_gates]
  have hfilt : (Finset.univ.filter fun j : Fin c.size => (c.program.lines j).op = .and) =
      Finset.univ := Finset.filter_true_of_mem fun j _ => hall j
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

private theorem wireMD_replaceCut_input {n m k : ℕ} (c : XAG n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : XAG k 1) (i : Fin n) :
    wireMD (replaceCut c j₀ leaves hleaves repl).program
      (replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl) (.input i)) = 0 := by
  rw [replaceCutWireMap_input]
  exact wireMD_input _ _

private theorem wireMD_replaceCut_gate_lt {n m k : ℕ} (c : XAG n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : XAG k 1) (q : Fin c.size) (hq : q.val < j₀.val) :
    wireMD (replaceCut c j₀ leaves hleaves repl).program
      (replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl) (.gate q)) =
    wireMD (replaceCut c j₀ leaves hleaves repl).program
      (.gate ⟨q.val, by rw [replaceCut_size]; omega⟩) := by
  rw [replaceCutWireMap_gate_lt j₀ _ hq]; rfl

private theorem wireMD_replaceCut_gate_eq_out {n m k : ℕ} (c : XAG n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : XAG k 1) (idx : Fin repl.size) (hout : repl.outputs 0 = .gate idx) :
    wireMD (replaceCut c j₀ leaves hleaves repl).program
      (replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl) (.gate j₀)) =
    wireMD (replaceCut c j₀ leaves hleaves repl).program
      (.gate ⟨j₀.val + idx.val, by rw [replaceCut_size]; omega⟩) := by
  rw [replaceCutWireMap_gate_eq,
    wireCastLE_replaceCutOutputWire_of_gate j₀ leaves hleaves repl hout]; rfl

private theorem wireMD_replaceCut_gate_gt {n m k : ℕ} (c : XAG n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : XAG k 1) (q : Fin c.size) (hq : j₀.val < q.val) :
    wireMD (replaceCut c j₀ leaves hleaves repl).program
      (replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl) (.gate q)) =
    wireMD (replaceCut c j₀ leaves hleaves repl).program
      (.gate ⟨q.val + repl.size - 1, by rw [replaceCut_size]; omega⟩) := by
  rw [replaceCutWireMap_gate_gt j₀ _ hq]
  exact congrArg (fun idx => wireMD (replaceCut c j₀ leaves hleaves repl).program (.gate idx))
    (Fin.ext (by dsimp only; omega))

/-- Gates strictly before `j₀` preserve their exact `wireMD` under `replaceCut`. -/
private theorem wireMD_replaceCut_lt {n m k : ℕ} (c : XAG n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : XAG k 1) (idx : Fin (replaceCut c j₀ leaves hleaves repl).size)
    (hlt : idx.val < j₀.val) :
    wireMD (replaceCut c j₀ leaves hleaves repl).program (.gate idx) =
      wireMD c.program (.gate ⟨idx.val, by omega⟩) := by
  suffices h : ∀ t (ht : t < j₀.val) (ht' : t < (replaceCut c j₀ leaves hleaves repl).size),
      wireMD (replaceCut c j₀ leaves hleaves repl).program (.gate ⟨t, ht'⟩) =
        wireMD c.program (.gate ⟨t, by omega⟩) from h idx.val hlt idx.isLt
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht ht'
    obtain ⟨hop, hw⟩ := replaceCut_lines_lt c j₀ leaves hleaves repl ⟨t, ht'⟩ ht
    rw [wireMD_gate, wireMD_gate]
    have hcost : Zhegalkin.andCost
        ((replaceCut c j₀ leaves hleaves repl).program.lines ⟨t, ht'⟩).op =
        Zhegalkin.andCost (c.program.lines ⟨t, by omega⟩).op := congrArg Zhegalkin.andCost hop
    rw [hcost]
    congr 1
    have hmatch : ∀ a,
        wireMD (replaceCut c j₀ leaves hleaves repl).program
          (((replaceCut c j₀ leaves hleaves repl).program.lines ⟨t, ht'⟩).wires a) =
        wireMD c.program
          ((c.program.lines ⟨t, by omega⟩).wires
            (Fin.cast (congrArg Zhegalkin.signature.Arity hop) a)) := by
      intro a
      have hwa : ((replaceCut c j₀ leaves hleaves repl).program.lines ⟨t, ht'⟩).wires a =
          replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl)
            ((c.program.lines ⟨t, by omega⟩).wires
              (Fin.cast (congrArg Zhegalkin.signature.Arity hop) a)) := hw a
      rw [hwa]
      cases horig : (c.program.lines ⟨t, by omega⟩).wires
          (Fin.cast (congrArg Zhegalkin.signature.Arity hop) a) with
      | input i =>
        rw [replaceCutWireMap_input]
        exact (wireMD_input _ _).trans (wireMD_input _ _).symm
      | gate q =>
        have hqt : q.val < t :=
          c.program.lt_of_lines_wires_eq_gate ⟨t, by omega⟩ _ q horig
        rw [replaceCutWireMap_gate_lt j₀ _ (by omega)]
        exact ih q.val hqt (by omega) (by rw [replaceCut_size]; omega)
    apply le_antisymm
    · refine Finset.sup_le fun a _ => ?_
      rw [hmatch a]
      exact Finset.le_sup (f := fun b => wireMD c.program ((c.program.lines ⟨t, by omega⟩).wires b))
        (Finset.mem_univ _)
    · refine Finset.sup_le fun b _ => ?_
      let a := Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) b
      have hle := Finset.le_sup
        (f := fun k => wireMD (replaceCut c j₀ leaves hleaves repl).program
          (((replaceCut c j₀ leaves hleaves repl).program.lines ⟨t, ht'⟩).wires k))
        (Finset.mem_univ a)
      rw [hmatch a] at hle
      have hca : Fin.cast (congrArg Zhegalkin.signature.Arity hop) a = b := Fin.ext rfl
      rw [hca] at hle
      exact hle

/-- Depth equation for a binary AND gate given its two argument wires. -/
private theorem wireMD_of_and_lines {n g : ℕ} (p : Program Zhegalkin.signature n g) (j : Fin g)
    (w₀ w₁ : Wire n g) (hop : (p.lines j).op = .and)
    (hw0 : (p.lines j).wires (Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) 0) = w₀)
    (hw1 : (p.lines j).wires (Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) 1) = w₁) :
    wireMD p (.gate j) = 1 + max (wireMD p w₀) (wireMD p w₁) := by
  rw [wireMD_gate]
  have hcost : Zhegalkin.andCost (p.lines j).op = 1 := by rw [hop]; rfl
  rw [hcost]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    have hk : k = Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) 0 ∨
        k = Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) 1 := by
      have : Fin.cast (congrArg Zhegalkin.signature.Arity hop) k = 0 ∨
          Fin.cast (congrArg Zhegalkin.signature.Arity hop) k = 1 := by
        generalize hm : Fin.cast (congrArg Zhegalkin.signature.Arity hop) k = m
        fin_cases m
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases this with h | h
      · exact Or.inl (by rw [← h]; simp)
      · exact Or.inr (by rw [← h]; simp)
    rcases hk with rfl | rfl
    · rw [hw0]; exact le_max_left _ _
    · rw [hw1]; exact le_max_right _ _
  · refine max_le ?_ ?_
    · rw [← hw0]
      exact Finset.le_sup (f := fun k => wireMD p ((p.lines j).wires k)) (Finset.mem_univ _)
    · rw [← hw1]
      exact Finset.le_sup (f := fun k => wireMD p ((p.lines j).wires k)) (Finset.mem_univ _)

private theorem apply_ofUnpruned_size {n m k : ℕ} (c : XAG n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : XAG k 1) :
    (CutCandidate.ofUnpruned c j₀ leaves hleaves repl).apply.size =
      (replaceCut c j₀ leaves hleaves repl).size :=
  Finset.card_fin _

private theorem circuitMC_apply_ofUnpruned {n m k : ℕ} (c : XAG n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : XAG k 1) :
    circuitMC (CutCandidate.ofUnpruned c j₀ leaves hleaves repl).apply =
      circuitMC (replaceCut c j₀ leaves hleaves repl) :=
  circuitMC_pruneCircuit_univ (replaceCut c j₀ leaves hleaves repl) _ _

private theorem circuitMD_apply_ofUnpruned {n m k : ℕ} (c : XAG n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : XAG k 1) :
    circuitMD (CutCandidate.ofUnpruned c j₀ leaves hleaves repl).apply =
      circuitMD (replaceCut c j₀ leaves hleaves repl) :=
  circuitMD_pruneCircuit (replaceCut c j₀ leaves hleaves repl) _ _ _

private theorem wireMD_apply_ofUnpruned_gate {n m k : ℕ} (c : XAG n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : XAG k 1) (i : Fin (CutCandidate.ofUnpruned c j₀ leaves hleaves repl).apply.size) :
    wireMD (CutCandidate.ofUnpruned c j₀ leaves hleaves repl).apply.program (.gate i) =
      wireMD (replaceCut c j₀ leaves hleaves repl).program
        (.gate ⟨i.val, Nat.lt_of_lt_of_eq i.isLt
          (apply_ofUnpruned_size c j₀ leaves hleaves repl)⟩) :=
  (wireMD_pruneProgram (replaceCut c j₀ leaves hleaves repl).program Finset.univ
      (isFaninClosed_univ _) (.gate i)).trans
    (congrArg (wireMD (replaceCut c j₀ leaves hleaves repl).program)
      (embedPrunedWire_univ_gate (n := n) i))

private theorem trace_apply_ofUnpruned_lt {n m k : ℕ} {U : Type*} (c : XAG n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : XAG k 1) (I : Interpretation Zhegalkin.signature U) (x : Fin n → U)
    (hrepl : repl.eval I (fun b => c.program.trace I x (leaves b)) 0 =
      c.program.trace I x (.gate j₀))
    (i : Fin (CutCandidate.ofUnpruned c j₀ leaves hleaves repl).apply.size)
    (hlt : i.val < j₀.val) :
    (CutCandidate.ofUnpruned c j₀ leaves hleaves repl).apply.program.trace I x (.gate i) =
      c.program.trace I x (.gate ⟨i.val, by omega⟩) :=
  (pruneProgram_trace (replaceCut c j₀ leaves hleaves repl).program Finset.univ
      (isFaninClosed_univ _) I x (.gate i)).trans
    ((congrArg ((replaceCut c j₀ leaves hleaves repl).program.trace I x)
        (embedPrunedWire_univ_gate (n := n) i)).trans
      (trace_replaceCut_lt c j₀ leaves hleaves repl I x hrepl
        ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Finset.card_fin _)⟩ hlt))

private theorem cls_applyAndTrace_ofUnpruned_input {n m k : ℕ}
    (st : TraceState Zhegalkin.signature n m) (j₀ : Fin st.circuit.size)
    (leaves : Fin k → Wire n st.circuit.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n st.circuit.size))
    (repl : XAG k 1) (i : Fin n) :
    (st.applyAndTrace (CutCandidate.ofUnpruned st.circuit j₀ leaves hleaves repl)).cls (.input i) =
      st.cls (.input i) := by
  have hemb : embedPrunedWire
      (Finset.univ : Finset (Fin (replaceCut st.circuit j₀ leaves hleaves repl).size))
      (.input i) = .input i := embedPrunedWire_input _ _
  exact (congrArg (replaceCutCls st.egraph.nextId st.circuit st.cls j₀ repl) hemb).trans
    (replaceCutCls_input _ _ _ _ _ _)

private theorem cls_applyAndTrace_ofUnpruned_gate_lt {n m k : ℕ}
    (st : TraceState Zhegalkin.signature n m) (j₀ : Fin st.circuit.size)
    (leaves : Fin k → Wire n st.circuit.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n st.circuit.size))
    (repl : XAG k 1)
    (i : Fin (st.applyAndTrace
      (CutCandidate.ofUnpruned st.circuit j₀ leaves hleaves repl)).circuit.size)
    (hlt : i.val < j₀.val) :
    (st.applyAndTrace (CutCandidate.ofUnpruned st.circuit j₀ leaves hleaves repl)).cls (.gate i) =
      st.cls (.gate ⟨i.val, by omega⟩) :=
  (congrArg (replaceCutCls st.egraph.nextId st.circuit st.cls j₀ repl)
      (embedPrunedWire_univ_gate (n := n) i)).trans
    (replaceCutCls_gate_lt _ _ _ _ _
      ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Finset.card_fin _)⟩ hlt)

private theorem wireMD_of_and_line_eq {n g : ℕ} (p : Program Zhegalkin.signature n g) (j : Fin g)
    (f : Fin 2 → Wire n g) (hl : p.lines j = { op := .and, wires := f }) :
    wireMD p (.gate j) = 1 + max (wireMD p (f 0)) (wireMD p (f 1)) := by
  rw [wireMD_gate, hl]
  change 1 + Finset.univ.sup (fun a : Fin 2 => wireMD p (f a)) = _
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun a _ => ?_
    fin_cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le
      (Finset.le_sup (f := fun a : Fin 2 => wireMD p (f a)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun a : Fin 2 => wireMD p (f a)) (Finset.mem_univ 1))

private theorem wireMD_replaceCut_mid_and {n m k : ℕ} (c : XAG n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : XAG k 1) (idx : Fin (replaceCut c j₀ leaves hleaves repl).size)
    (h1 : ¬ idx.val < j₀.val) (h2 : idx.val < j₀.val + repl.size)
    (f : Fin 2 → Wire k repl.size)
    (hl : repl.program.lines ⟨idx.val - j₀.val, by omega⟩ = { op := .and, wires := f }) :
    let p := (replaceCut c j₀ leaves hleaves repl).program
    let mapW : Wire k repl.size → Wire n (replaceCut c j₀ leaves hleaves repl).size :=
      fun w => match w with
        | .input b => replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl) (leaves b)
        | .gate q => .gate ⟨j₀.val + q.val, by rw [replaceCut_size]; omega⟩
    wireMD p (.gate idx) = 1 + max (wireMD p (mapW (f 0))) (wireMD p (mapW (f 1))) := by
  intro p mapW
  obtain ⟨hop, hw⟩ := replaceCut_lines_mid c j₀ leaves hleaves repl idx h1 h2
  generalize hrl : repl.program.lines ⟨idx.val - j₀.val, by omega⟩ = l at hop hw hl
  subst hl
  have hc0 : Fin.cast (congrArg Zhegalkin.signature.Arity hop)
      (Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) 0) = 0 := Fin.ext rfl
  have hc1 : Fin.cast (congrArg Zhegalkin.signature.Arity hop)
      (Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) 1) = 1 := Fin.ext rfl
  exact wireMD_of_and_lines p idx (mapW (f 0)) (mapW (f 1)) hop
    (by have h := hw (Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) 0)
        dsimp only at h; rw [hc0] at h; cases hf : f 0 <;> simpa [mapW, hf] using h)
    (by have h := hw (Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) 1)
        dsimp only at h; rw [hc1] at h; cases hf : f 1 <;> simpa [mapW, hf] using h)

private theorem replaceCut_lines_lt_wires_mem {n m k : ℕ} (c : XAG n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : XAG k 1) (idx : Fin (replaceCut c j₀ leaves hleaves repl).size) (hlt : idx.val < j₀.val)
    (f : Fin 2 → Wire n c.size)
    (hl : c.program.lines ⟨idx.val, by omega⟩ = { op := .and, wires := f })
    (a : Fin (Zhegalkin.signature.Arity
      ((replaceCut c j₀ leaves hleaves repl).program.lines idx).op)) :
    ((replaceCut c j₀ leaves hleaves repl).program.lines idx).wires a =
        replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl) (f 0) ∨
      ((replaceCut c j₀ leaves hleaves repl).program.lines idx).wires a =
        replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl) (f 1) := by
  obtain ⟨hop, hw⟩ := replaceCut_lines_lt c j₀ leaves hleaves repl idx hlt
  generalize hcl : c.program.lines ⟨idx.val, by omega⟩ = l at hop hw hl
  subst hl
  have hwa := hw a
  generalize hm : Fin.cast (congrArg Zhegalkin.signature.Arity hop) a = m at hwa
  fin_cases m
  · exact Or.inl hwa
  · exact Or.inr hwa

private theorem replaceCut_lines_mid_wires_mem {n m k : ℕ} (c : XAG n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : XAG k 1) (idx : Fin (replaceCut c j₀ leaves hleaves repl).size)
    (h1 : ¬ idx.val < j₀.val) (h2 : idx.val < j₀.val + repl.size)
    (f : Fin 2 → Wire k repl.size)
    (hl : repl.program.lines ⟨idx.val - j₀.val, by omega⟩ = { op := .and, wires := f })
    (a : Fin (Zhegalkin.signature.Arity
      ((replaceCut c j₀ leaves hleaves repl).program.lines idx).op)) :
    let mapW : Wire k repl.size → Wire n (replaceCut c j₀ leaves hleaves repl).size :=
      fun w => match w with
        | .input b => replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl) (leaves b)
        | .gate q => .gate ⟨j₀.val + q.val, by rw [replaceCut_size]; omega⟩
    ((replaceCut c j₀ leaves hleaves repl).program.lines idx).wires a = mapW (f 0) ∨
      ((replaceCut c j₀ leaves hleaves repl).program.lines idx).wires a = mapW (f 1) := by
  intro mapW
  obtain ⟨hop, hw⟩ := replaceCut_lines_mid c j₀ leaves hleaves repl idx h1 h2
  generalize hrl : repl.program.lines ⟨idx.val - j₀.val, by omega⟩ = l at hop hw hl
  subst hl
  have hwa := hw a
  generalize hm : Fin.cast (congrArg Zhegalkin.signature.Arity hop) a = m at hwa
  fin_cases m
  · dsimp only at hwa; exact Or.inl (by cases hf : f 0 <;> simpa [mapW, hf] using hwa)
  · dsimp only at hwa; exact Or.inr (by cases hf : f 1 <;> simpa [mapW, hf] using hwa)

/-! ### Two-Component Tradeoff Circuits and Two-Step Cut-Tracing Flow -/

/-- Shared 3-leaf balancing replacement sub-circuit `repl(l₀, l₁, l₂) = l₀ ∧ (l₁ ∧ l₂)` used to
rebalance `(l₀ ∧ l₁) ∧ l₂` from depth `d + 2` to depth `max (d + 1) 2`. -/
def balanceRepl : XAG 3 1 where
  size := 2
  program :=
    let p0 : Program Zhegalkin.signature 3 0 := .empty
    let p1 := p0.gate (lineAndT (.input 1) (.input 2))     -- r0 = l1 ∧ l2
    p1.gate (lineAndT (.input 0) (.gate 0))                -- r1 = l0 ∧ r0
  outputs := ![.gate 1]

private theorem balanceRepl_size : balanceRepl.size = 2 := rfl

private theorem balanceRepl_all_and (q : Fin balanceRepl.size) :
    (balanceRepl.program.lines q).op = .and := by
  fin_cases q <;> rfl

private theorem balanceRepl_line0 (h : 0 < balanceRepl.size) :
    balanceRepl.program.lines ⟨0, h⟩ = { op := .and, wires := ![.input 1, .input 2] } := by
  have h0 : (⟨0, h⟩ : Fin balanceRepl.size) = Fin.castSucc (Fin.last 0) := rfl
  rw [h0]
  simp only [balanceRepl, lineAndT, Program.lines_gate_castSucc, Program.lines_gate_last]
  exact Line.ext rfl (by funext i; fin_cases i <;> rfl)

private theorem balanceRepl_line1 (h : 1 < balanceRepl.size) :
    balanceRepl.program.lines ⟨1, h⟩ =
      { op := .and, wires := ![.input 0, .gate ⟨0, by decide⟩] } := by
  have h1 : (⟨1, h⟩ : Fin balanceRepl.size) = Fin.last 1 := rfl
  rw [h1]
  simp only [balanceRepl, lineAndT, Program.lines_gate_last]
  exact Line.ext rfl (by funext i; fin_cases i <;> rfl)

private def tradeoffInitWires : ∀ j : Fin 7, Fin 2 → Wire 9 j.val
  | ⟨0, _⟩ => ![.input 0, .input 1]
  | ⟨1, _⟩ => ![.gate ⟨0, by dsimp; omega⟩, .input 2]
  | ⟨2, _⟩ => ![.gate ⟨1, by dsimp; omega⟩, .input 3]
  | ⟨3, _⟩ => ![.gate ⟨2, by dsimp; omega⟩, .input 4]
  | ⟨4, _⟩ => ![.input 5, .input 6]
  | ⟨5, _⟩ => ![.gate ⟨4, by dsimp; omega⟩, .input 7]
  | ⟨6, _⟩ => ![.gate ⟨5, by dsimp; omega⟩, .input 8]

/-- Starting MC-optimal 9-input, 5-output baseline computing the two independent chains
`(x₀∧x₁∧x₂, x₀∧x₁∧x₂∧x₃, x₀∧x₁∧x₂∧x₃∧x₄)` and `(x₅∧x₆∧x₇, x₅∧x₆∧x₇∧x₈)`:
`MD = 4, MC = 7, HE = 112`. -/
def tradeoffInit : XAG 9 5 where
  size := 7
  program := programOfTopological (σ := Zhegalkin.signature)
    (fun _ : Fin 7 => Zhegalkin.Op.and) tradeoffInitWires
  outputs := ![.gate 1, .gate 2, .gate 3, .gate 5, .gate 6]

private theorem tradeoffInit_size : tradeoffInit.size = 7 := rfl

private theorem tradeoffInit_lines (j : Fin tradeoffInit.size) :
    tradeoffInit.program.lines j =
      { op := .and, wires := fun a => wireCastLE (Nat.le_of_lt j.isLt) (tradeoffInitWires j a) } :=
  lines_programOfTopological (σ := Zhegalkin.signature) (fun _ : Fin 7 => Zhegalkin.Op.and)
    tradeoffInitWires j

private def tradeoffHybridWires : ∀ j : Fin 8, Fin 2 → Wire 9 j.val
  | ⟨0, _⟩ => ![.input 0, .input 1]
  | ⟨1, _⟩ => ![.gate ⟨0, by dsimp; omega⟩, .input 2]
  | ⟨2, _⟩ => ![.input 2, .input 3]
  | ⟨3, _⟩ => ![.gate ⟨0, by dsimp; omega⟩, .gate ⟨2, by dsimp; omega⟩]
  | ⟨4, _⟩ => ![.gate ⟨3, by dsimp; omega⟩, .input 4]
  | ⟨5, _⟩ => ![.input 5, .input 6]
  | ⟨6, _⟩ => ![.gate ⟨5, by dsimp; omega⟩, .input 7]
  | ⟨7, _⟩ => ![.gate ⟨6, by dsimp; omega⟩, .input 8]

/-- Hybrid 9-input, 5-output XAG combining the MD-balanced Component 1 with the MC-minimal
Component 2: `MD = 3, MC = 8, HE = 72`. -/
def tradeoffHybrid : XAG 9 5 where
  size := 8
  program := programOfTopological (σ := Zhegalkin.signature)
    (fun _ : Fin 8 => Zhegalkin.Op.and) tradeoffHybridWires
  outputs := ![.gate 1, .gate 3, .gate 4, .gate 6, .gate 7]

private theorem tradeoffHybrid_lines (j : Fin tradeoffHybrid.size) :
    tradeoffHybrid.program.lines j =
      { op := .and,
        wires := fun a => wireCastLE (Nat.le_of_lt j.isLt) (tradeoffHybridWires j a) } :=
  lines_programOfTopological (σ := Zhegalkin.signature) (fun _ : Fin 8 => Zhegalkin.Op.and)
    tradeoffHybridWires j

private theorem tradeoffInit_gate_md :
    wireMD tradeoffInit.program (.gate ⟨0, by decide⟩) = 1 ∧
    wireMD tradeoffInit.program (.gate ⟨1, by decide⟩) = 2 ∧
    wireMD tradeoffInit.program (.gate ⟨2, by decide⟩) = 3 ∧
    wireMD tradeoffInit.program (.gate ⟨3, by decide⟩) = 4 ∧
    wireMD tradeoffInit.program (.gate ⟨4, by decide⟩) = 1 ∧
    wireMD tradeoffInit.program (.gate ⟨5, by decide⟩) = 2 ∧
    wireMD tradeoffInit.program (.gate ⟨6, by decide⟩) = 3 := by
  have hstep : ∀ (j : Fin tradeoffInit.size) (w₀ w₁ : Wire 9 tradeoffInit.size),
      wireCastLE (Nat.le_of_lt j.isLt) (tradeoffInitWires j 0) = w₀ →
      wireCastLE (Nat.le_of_lt j.isLt) (tradeoffInitWires j 1) = w₁ →
      wireMD tradeoffInit.program (.gate j) =
        1 + max (wireMD tradeoffInit.program w₀) (wireMD tradeoffInit.program w₁) := by
    intro j w₀ w₁ h0 h1
    rw [wireMD_of_and_line_eq tradeoffInit.program j _ (tradeoffInit_lines j), h0, h1]
  have h0 : wireMD tradeoffInit.program (.gate ⟨0, by decide⟩) = 1 := by
    rw [hstep ⟨0, by decide⟩ (.input 0) (.input 1) rfl rfl, wireMD_input, wireMD_input]; rfl
  have h1 : wireMD tradeoffInit.program (.gate ⟨1, by decide⟩) = 2 := by
    rw [hstep ⟨1, by decide⟩ (.gate ⟨0, by decide⟩) (.input 2) rfl rfl, h0, wireMD_input]; rfl
  have h2 : wireMD tradeoffInit.program (.gate ⟨2, by decide⟩) = 3 := by
    rw [hstep ⟨2, by decide⟩ (.gate ⟨1, by decide⟩) (.input 3) rfl rfl, h1, wireMD_input]; rfl
  have h3 : wireMD tradeoffInit.program (.gate ⟨3, by decide⟩) = 4 := by
    rw [hstep ⟨3, by decide⟩ (.gate ⟨2, by decide⟩) (.input 4) rfl rfl, h2, wireMD_input]; rfl
  have h4 : wireMD tradeoffInit.program (.gate ⟨4, by decide⟩) = 1 := by
    rw [hstep ⟨4, by decide⟩ (.input 5) (.input 6) rfl rfl, wireMD_input, wireMD_input]; rfl
  have h5 : wireMD tradeoffInit.program (.gate ⟨5, by decide⟩) = 2 := by
    rw [hstep ⟨5, by decide⟩ (.gate ⟨4, by decide⟩) (.input 7) rfl rfl, h4, wireMD_input]; rfl
  have h6 : wireMD tradeoffInit.program (.gate ⟨6, by decide⟩) = 3 := by
    rw [hstep ⟨6, by decide⟩ (.gate ⟨5, by decide⟩) (.input 8) rfl rfl, h5, wireMD_input]; rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

private theorem tradeoffInit_gate_trace (x : Fin 9 → Bool) :
    tradeoffInit.program.trace Zhegalkin.interpretation x (.gate ⟨0, by decide⟩) = (x 0 && x 1) ∧
    tradeoffInit.program.trace Zhegalkin.interpretation x (.gate ⟨1, by decide⟩) =
      ((x 0 && x 1) && x 2) ∧
    tradeoffInit.program.trace Zhegalkin.interpretation x (.gate ⟨2, by decide⟩) =
      (((x 0 && x 1) && x 2) && x 3) ∧
    tradeoffInit.program.trace Zhegalkin.interpretation x (.gate ⟨3, by decide⟩) =
      ((((x 0 && x 1) && x 2) && x 3) && x 4) ∧
    tradeoffInit.program.trace Zhegalkin.interpretation x (.gate ⟨4, by decide⟩) = (x 5 && x 6) ∧
    tradeoffInit.program.trace Zhegalkin.interpretation x (.gate ⟨5, by decide⟩) =
      ((x 5 && x 6) && x 7) ∧
    tradeoffInit.program.trace Zhegalkin.interpretation x (.gate ⟨6, by decide⟩) =
      (((x 5 && x 6) && x 7) && x 8) := by
  have hstep : ∀ (j : Fin tradeoffInit.size) (w₀ w₁ : Wire 9 tradeoffInit.size),
      wireCastLE (Nat.le_of_lt j.isLt) (tradeoffInitWires j 0) = w₀ →
      wireCastLE (Nat.le_of_lt j.isLt) (tradeoffInitWires j 1) = w₁ →
      tradeoffInit.program.trace Zhegalkin.interpretation x (.gate j) =
        (tradeoffInit.program.trace Zhegalkin.interpretation x w₀ &&
         tradeoffInit.program.trace Zhegalkin.interpretation x w₁) := by
    intro j w₀ w₁ h0 h1
    rw [Program.trace_gate, tradeoffInit_lines j]
    change (tradeoffInit.program.trace Zhegalkin.interpretation x
        (wireCastLE (Nat.le_of_lt j.isLt) (tradeoffInitWires j 0)) &&
      tradeoffInit.program.trace Zhegalkin.interpretation x
        (wireCastLE (Nat.le_of_lt j.isLt) (tradeoffInitWires j 1))) = _
    rw [h0, h1]
  have h0 : tradeoffInit.program.trace Zhegalkin.interpretation x (.gate ⟨0, by decide⟩) =
      (x 0 && x 1) := by
    rw [hstep ⟨0, by decide⟩ (.input 0) (.input 1) rfl rfl]; rfl
  have h1 : tradeoffInit.program.trace Zhegalkin.interpretation x (.gate ⟨1, by decide⟩) =
      ((x 0 && x 1) && x 2) := by
    rw [hstep ⟨1, by decide⟩ (.gate ⟨0, by decide⟩) (.input 2) rfl rfl, h0]; rfl
  have h2 : tradeoffInit.program.trace Zhegalkin.interpretation x (.gate ⟨2, by decide⟩) =
      (((x 0 && x 1) && x 2) && x 3) := by
    rw [hstep ⟨2, by decide⟩ (.gate ⟨1, by decide⟩) (.input 3) rfl rfl, h1]; rfl
  have h3 : tradeoffInit.program.trace Zhegalkin.interpretation x (.gate ⟨3, by decide⟩) =
      ((((x 0 && x 1) && x 2) && x 3) && x 4) := by
    rw [hstep ⟨3, by decide⟩ (.gate ⟨2, by decide⟩) (.input 4) rfl rfl, h2]; rfl
  have h4 : tradeoffInit.program.trace Zhegalkin.interpretation x (.gate ⟨4, by decide⟩) =
      (x 5 && x 6) := by
    rw [hstep ⟨4, by decide⟩ (.input 5) (.input 6) rfl rfl]; rfl
  have h5 : tradeoffInit.program.trace Zhegalkin.interpretation x (.gate ⟨5, by decide⟩) =
      ((x 5 && x 6) && x 7) := by
    rw [hstep ⟨5, by decide⟩ (.gate ⟨4, by decide⟩) (.input 7) rfl rfl, h4]; rfl
  have h6 : tradeoffInit.program.trace Zhegalkin.interpretation x (.gate ⟨6, by decide⟩) =
      (((x 5 && x 6) && x 7) && x 8) := by
    rw [hstep ⟨6, by decide⟩ (.gate ⟨5, by decide⟩) (.input 8) rfl rfl, h5]; rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-- Exact metrics of `tradeoffInit`: `MD = 4, MC = 7, HE = 112`. -/
theorem tradeoffInit_metrics :
    circuitMD tradeoffInit = 4 ∧ circuitMC tradeoffInit = 7 ∧ heCost tradeoffInit = 112 := by
  have hmc : circuitMC tradeoffInit = 7 :=
    (circuitMC_eq_size_of_all_and tradeoffInit fun j => by rw [tradeoffInit_lines]).trans
      tradeoffInit_size
  have hmd : circuitMD tradeoffInit = 4 := by
    have hg := tradeoffInit_gate_md
    rw [circuitMD_eq_sup_outputs]
    apply le_antisymm
    · refine Finset.sup_le fun o _ => ?_
      fin_cases o
      · change wireMD tradeoffInit.program (.gate ⟨1, by decide⟩) ≤ 4; rw [hg.2.1]; decide
      · change wireMD tradeoffInit.program (.gate ⟨2, by decide⟩) ≤ 4; rw [hg.2.2.1]; decide
      · change wireMD tradeoffInit.program (.gate ⟨3, by decide⟩) ≤ 4; rw [hg.2.2.2.1]
      · change wireMD tradeoffInit.program (.gate ⟨5, by decide⟩) ≤ 4; rw [hg.2.2.2.2.2.1]; decide
      · change wireMD tradeoffInit.program (.gate ⟨6, by decide⟩) ≤ 4; rw [hg.2.2.2.2.2.2]; decide
    · have hle := Finset.le_sup (f := fun o => wireMD tradeoffInit.program (tradeoffInit.outputs o))
        (Finset.mem_univ (2 : Fin 5))
      change wireMD tradeoffInit.program (.gate ⟨3, by decide⟩) ≤ _ at hle
      rwa [hg.2.2.2.1] at hle
  exact ⟨hmd, hmc, by rw [heCost_eq, hmd, hmc]; decide⟩

/-- Exact metrics of `tradeoffHybrid`: `MD = 3, MC = 8, HE = 72`. -/
theorem tradeoffHybrid_metrics :
    circuitMD tradeoffHybrid = 3 ∧ circuitMC tradeoffHybrid = 8 ∧ heCost tradeoffHybrid = 72 := by
  have hmc : circuitMC tradeoffHybrid = 8 :=
    (circuitMC_eq_size_of_all_and tradeoffHybrid fun j => by rw [tradeoffHybrid_lines]).trans rfl
  have hstep : ∀ (j : Fin tradeoffHybrid.size) (w₀ w₁ : Wire 9 tradeoffHybrid.size),
      wireCastLE (Nat.le_of_lt j.isLt) (tradeoffHybridWires j 0) = w₀ →
      wireCastLE (Nat.le_of_lt j.isLt) (tradeoffHybridWires j 1) = w₁ →
      wireMD tradeoffHybrid.program (.gate j) =
        1 + max (wireMD tradeoffHybrid.program w₀) (wireMD tradeoffHybrid.program w₁) := by
    intro j w₀ w₁ h0 h1
    rw [wireMD_of_and_line_eq tradeoffHybrid.program j _ (tradeoffHybrid_lines j), h0, h1]
  have h0 : wireMD tradeoffHybrid.program (.gate ⟨0, by decide⟩) = 1 := by
    rw [hstep ⟨0, by decide⟩ (.input 0) (.input 1) rfl rfl, wireMD_input, wireMD_input]; rfl
  have h1 : wireMD tradeoffHybrid.program (.gate ⟨1, by decide⟩) = 2 := by
    rw [hstep ⟨1, by decide⟩ (.gate ⟨0, by decide⟩) (.input 2) rfl rfl, h0, wireMD_input]; rfl
  have h2 : wireMD tradeoffHybrid.program (.gate ⟨2, by decide⟩) = 1 := by
    rw [hstep ⟨2, by decide⟩ (.input 2) (.input 3) rfl rfl, wireMD_input, wireMD_input]; rfl
  have h3 : wireMD tradeoffHybrid.program (.gate ⟨3, by decide⟩) = 2 := by
    rw [hstep ⟨3, by decide⟩ (.gate ⟨0, by decide⟩) (.gate ⟨2, by decide⟩) rfl rfl, h0, h2]; rfl
  have h4 : wireMD tradeoffHybrid.program (.gate ⟨4, by decide⟩) = 3 := by
    rw [hstep ⟨4, by decide⟩ (.gate ⟨3, by decide⟩) (.input 4) rfl rfl, h3, wireMD_input]; rfl
  have h5 : wireMD tradeoffHybrid.program (.gate ⟨5, by decide⟩) = 1 := by
    rw [hstep ⟨5, by decide⟩ (.input 5) (.input 6) rfl rfl, wireMD_input, wireMD_input]; rfl
  have h6 : wireMD tradeoffHybrid.program (.gate ⟨6, by decide⟩) = 2 := by
    rw [hstep ⟨6, by decide⟩ (.gate ⟨5, by decide⟩) (.input 7) rfl rfl, h5, wireMD_input]; rfl
  have h7 : wireMD tradeoffHybrid.program (.gate ⟨7, by decide⟩) = 3 := by
    rw [hstep ⟨7, by decide⟩ (.gate ⟨6, by decide⟩) (.input 8) rfl rfl, h6, wireMD_input]; rfl
  have hmd : circuitMD tradeoffHybrid = 3 := by
    rw [circuitMD_eq_sup_outputs]
    apply le_antisymm
    · refine Finset.sup_le fun o _ => ?_
      fin_cases o
      · change wireMD tradeoffHybrid.program (.gate ⟨1, by decide⟩) ≤ 3; rw [h1]; decide
      · change wireMD tradeoffHybrid.program (.gate ⟨3, by decide⟩) ≤ 3; rw [h3]; decide
      · change wireMD tradeoffHybrid.program (.gate ⟨4, by decide⟩) ≤ 3; rw [h4]
      · change wireMD tradeoffHybrid.program (.gate ⟨6, by decide⟩) ≤ 3; rw [h6]; decide
      · change wireMD tradeoffHybrid.program (.gate ⟨7, by decide⟩) ≤ 3; rw [h7]
    · have hle := Finset.le_sup
        (f := fun o => wireMD tradeoffHybrid.program (tradeoffHybrid.outputs o))
        (Finset.mem_univ (2 : Fin 5))
      change wireMD tradeoffHybrid.program (.gate ⟨4, by decide⟩) ≤ _ at hle
      rwa [h4] at hle
  exact ⟨hmd, hmc, by rw [heCost_eq, hmd, hmc]; decide⟩

private def initRoot6 : Fin tradeoffInit.size :=
  ⟨6, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩

private def step1Leaves : Fin 3 → Wire 9 tradeoffInit.size :=
  ![.gate ⟨4, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩, .input 7, .input 8]

private theorem step1Leaves_lt :
    ∀ i, wireRank (step1Leaves i) <
      wireRank (Wire.gate initRoot6 : Wire 9 tradeoffInit.size) :=
  fun i => by fin_cases i <;> decide

/-- Cut candidate balancing Component 2 inside `tradeoffInit` (replacing gate 6 `g5 ∧ x8` with
`g4 ∧ (x7 ∧ x8)`). -/
def balanceComp2Cand : CutCandidate Zhegalkin.signature tradeoffInit :=
  CutCandidate.ofUnpruned tradeoffInit initRoot6 step1Leaves step1Leaves_lt balanceRepl

/-- `balanceComp2Cand` is semantically valid under Boolean Zhegalkin interpretation. -/
theorem balanceComp2Cand_valid : balanceComp2Cand.IsValid Zhegalkin.interpretation := by
  rw [CutCandidate.isValid_iff]
  intro x
  have htr := tradeoffInit_gate_trace x
  have hl : (fun b => tradeoffInit.program.trace Zhegalkin.interpretation x (step1Leaves b)) =
      ![x 5 && x 6, x 7, x 8] := by
    funext b
    fin_cases b
    · exact htr.2.2.2.2.1
    · rfl
    · rfl
  change balanceRepl.eval Zhegalkin.interpretation
      (fun b => tradeoffInit.program.trace Zhegalkin.interpretation x (step1Leaves b)) 0 =
    tradeoffInit.program.trace Zhegalkin.interpretation x (.gate ⟨6, by decide⟩)
  rw [hl, htr.2.2.2.2.2.2]
  change ((x 5 && x 6) && (x 7 && x 8)) = (((x 5 && x 6) && x 7) && x 8)
  cases x 5 <;> cases x 6 <;> cases x 7 <;> cases x 8 <;> rfl

/-- State after Step 1 of the cut-tracing flow (balancing Component 2). -/
def tradeoffStep1 : TraceState Zhegalkin.signature 9 5 :=
  (TraceState.init tradeoffInit).applyAndTrace balanceComp2Cand

private theorem step1Unpruned_size :
    (replaceCut tradeoffInit initRoot6 step1Leaves step1Leaves_lt balanceRepl).size = 8 := by
  rw [replaceCut_size, tradeoffInit_size, balanceRepl_size]

private theorem tradeoffStep1_size : tradeoffStep1.circuit.size = 8 := by
  change (CutCandidate.ofUnpruned tradeoffInit initRoot6 step1Leaves step1Leaves_lt
    balanceRepl).apply.size = 8
  rw [apply_ofUnpruned_size, step1Unpruned_size]

private def step1Root2 : Fin tradeoffStep1.circuit.size :=
  ⟨2, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩

private def step2Leaves : Fin 3 → Wire 9 tradeoffStep1.circuit.size :=
  ![.gate ⟨0, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩, .input 2, .input 3]

private theorem step2Leaves_lt :
    ∀ i, wireRank (step2Leaves i) <
      wireRank (Wire.gate step1Root2 : Wire 9 tradeoffStep1.circuit.size) :=
  fun i => by fin_cases i <;> decide

/-- Cut candidate balancing Component 1 inside `tradeoffStep1.circuit` (replacing gate 2
`g1 ∧ x3` with `g0 ∧ (x2 ∧ x3)`). -/
def balanceComp1Cand : CutCandidate Zhegalkin.signature tradeoffStep1.circuit :=
  CutCandidate.ofUnpruned tradeoffStep1.circuit step1Root2 step2Leaves step2Leaves_lt balanceRepl

/-- `balanceComp1Cand` is semantically valid under Boolean Zhegalkin interpretation. -/
theorem balanceComp1Cand_valid : balanceComp1Cand.IsValid Zhegalkin.interpretation := by
  rw [CutCandidate.isValid_iff]
  intro x
  have hvalid2 := CutCandidate.isValid_iff.mp balanceComp2Cand_valid x
  have htr := tradeoffInit_gate_trace x
  have h0 : tradeoffStep1.circuit.program.trace Zhegalkin.interpretation x
      (.gate ⟨0, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩) = (x 0 && x 1) :=
    (trace_apply_ofUnpruned_lt tradeoffInit initRoot6 step1Leaves step1Leaves_lt balanceRepl
      Zhegalkin.interpretation x hvalid2
      ⟨0, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩ (by decide)).trans htr.1
  have h2 : tradeoffStep1.circuit.program.trace Zhegalkin.interpretation x (.gate step1Root2) =
      (((x 0 && x 1) && x 2) && x 3) :=
    (trace_apply_ofUnpruned_lt tradeoffInit initRoot6 step1Leaves step1Leaves_lt balanceRepl
      Zhegalkin.interpretation x hvalid2 step1Root2 (by decide)).trans htr.2.2.1
  have hl : (fun b => tradeoffStep1.circuit.program.trace Zhegalkin.interpretation x
      (step2Leaves b)) = ![x 0 && x 1, x 2, x 3] := by
    funext b
    fin_cases b
    · exact h0
    · rfl
    · rfl
  change balanceRepl.eval Zhegalkin.interpretation
      (fun b => tradeoffStep1.circuit.program.trace Zhegalkin.interpretation x (step2Leaves b)) 0 =
    tradeoffStep1.circuit.program.trace Zhegalkin.interpretation x (.gate step1Root2)
  rw [hl, h2]
  change ((x 0 && x 1) && (x 2 && x 3)) = (((x 0 && x 1) && x 2) && x 3)
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl

/-- State after Step 2 of the cut-tracing flow (balancing Component 1 after Component 2). -/
def tradeoffStep2 : TraceState Zhegalkin.signature 9 5 :=
  tradeoffStep1.applyAndTrace balanceComp1Cand

/-- The two-step cut-tracing sequence forms a valid `TraceFlow`. -/
theorem tradeoff_traceFlow :
    TraceFlow Zhegalkin.interpretation (TraceState.init tradeoffInit) tradeoffStep1 ∧
    TraceFlow Zhegalkin.interpretation tradeoffStep1 tradeoffStep2 :=
  ⟨Relation.ReflTransGen.single
      (@TraceFlowStep.applyAndTrace _ _ _ _ _ (TraceState.init tradeoffInit)
        balanceComp2Cand balanceComp2Cand_valid),
   Relation.ReflTransGen.single
      (@TraceFlowStep.applyAndTrace _ _ _ _ _ tradeoffStep1
        balanceComp1Cand balanceComp1Cand_valid)⟩

private theorem step2Unpruned_size :
    (replaceCut tradeoffStep1.circuit step1Root2 step2Leaves
      step2Leaves_lt balanceRepl).size = 9 := by
  rw [replaceCut_size, tradeoffStep1_size, balanceRepl_size]

private theorem tradeoffStep1_all_and :
    ∀ i : Fin tradeoffStep1.circuit.size, (tradeoffStep1.circuit.program.lines i).op = .and := by
  intro i
  obtain ⟨j, _, hop, _⟩ := pruneProgram_lines_spec
    (replaceCut tradeoffInit initRoot6 step1Leaves step1Leaves_lt balanceRepl).program
    Finset.univ (isFaninClosed_univ _) i
  change ((pruneProgram (replaceCut tradeoffInit initRoot6 step1Leaves step1Leaves_lt
    balanceRepl).program Finset.univ _).lines i).op = .and
  rw [hop]
  have hjlt : j.val < 8 := Nat.lt_of_lt_of_eq j.isLt step1Unpruned_size
  by_cases h1 : j.val < 6
  · obtain ⟨hop', _⟩ :=
      replaceCut_lines_lt tradeoffInit initRoot6 step1Leaves step1Leaves_lt balanceRepl j h1
    rw [hop', tradeoffInit_lines]
  · obtain ⟨hop', _⟩ :=
      replaceCut_lines_mid tradeoffInit initRoot6 step1Leaves step1Leaves_lt balanceRepl j h1
        (by change j.val < 6 + 2; omega)
    exact hop'.trans (balanceRepl_all_and _)

/-- Wire multiplicative depths of `replaceCut tradeoffInit initRoot6 step1Leaves balanceRepl`. -/
private theorem wireMD_tradeoffStep1_gates :
    let p1 := (replaceCut tradeoffInit initRoot6 step1Leaves step1Leaves_lt balanceRepl).program
    wireMD p1 (.gate ⟨0, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩) = 1 ∧
    wireMD p1 (.gate ⟨1, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩) = 2 ∧
    wireMD p1 (.gate ⟨2, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩) = 3 ∧
    wireMD p1 (.gate ⟨3, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩) = 4 ∧
    wireMD p1 (.gate ⟨4, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩) = 1 ∧
    wireMD p1 (.gate ⟨5, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩) = 2 ∧
    wireMD p1 (.gate ⟨6, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩) = 1 ∧
    wireMD p1 (.gate ⟨7, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩) = 2 := by
  intro p1
  have hg := tradeoffInit_gate_md
  have hlt : ∀ (i : Fin (replaceCut tradeoffInit initRoot6 step1Leaves step1Leaves_lt
        balanceRepl).size) (hi : i.val < 6),
      wireMD p1 (.gate i) =
        wireMD tradeoffInit.program (.gate ⟨i.val, by rw [tradeoffInit_size]; omega⟩) :=
    fun i hi => wireMD_replaceCut_lt tradeoffInit initRoot6 step1Leaves step1Leaves_lt
      balanceRepl i hi
  have h0 : wireMD p1 (.gate ⟨0, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩) = 1 :=
    (hlt _ (by decide)).trans hg.1
  have h1 : wireMD p1 (.gate ⟨1, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩) = 2 :=
    (hlt _ (by decide)).trans hg.2.1
  have h2 : wireMD p1 (.gate ⟨2, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩) = 3 :=
    (hlt _ (by decide)).trans hg.2.2.1
  have h3 : wireMD p1 (.gate ⟨3, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩) = 4 :=
    (hlt _ (by decide)).trans hg.2.2.2.1
  have h4 : wireMD p1 (.gate ⟨4, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩) = 1 :=
    (hlt _ (by decide)).trans hg.2.2.2.2.1
  have h5 : wireMD p1 (.gate ⟨5, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩) = 2 :=
    (hlt _ (by decide)).trans hg.2.2.2.2.2.1
  have h6 : wireMD p1 (.gate ⟨6, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩) = 1 := by
    have h6' := wireMD_replaceCut_mid_and tradeoffInit initRoot6 step1Leaves step1Leaves_lt
      balanceRepl ⟨6, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩
      (by decide) (by change 6 < 6 + 2; decide) ![.input 1, .input 2] (balanceRepl_line0 _)
    dsimp only at h6'
    have h7i := wireMD_replaceCut_input tradeoffInit initRoot6 step1Leaves step1Leaves_lt
      balanceRepl 7
    have h8i := wireMD_replaceCut_input tradeoffInit initRoot6 step1Leaves step1Leaves_lt
      balanceRepl 8
    exact h6'.trans (congrArg (1 + ·) (congrArg₂ max h7i h8i))
  have h7 : wireMD p1 (.gate ⟨7, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩) = 2 := by
    have h7' := wireMD_replaceCut_mid_and tradeoffInit initRoot6 step1Leaves step1Leaves_lt
      balanceRepl ⟨7, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩
      (by decide) (by change 7 < 6 + 2; decide) ![.input 0, .gate ⟨0, by decide⟩]
      (balanceRepl_line1 _)
    dsimp only at h7'
    have h4g := wireMD_replaceCut_gate_lt tradeoffInit initRoot6 step1Leaves step1Leaves_lt
      balanceRepl ⟨4, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩ (by decide)
    exact h7'.trans (congrArg (1 + ·) (congrArg₂ max (h4g.trans h4) h6))
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- Exact metrics of `tradeoffStep1.circuit`: `MD = 4, MC = 8, HE = 128`. -/
theorem tradeoffStep1_metrics :
    circuitMD tradeoffStep1.circuit = 4 ∧ circuitMC tradeoffStep1.circuit = 8 ∧
      heCost tradeoffStep1.circuit = 128 := by
  have hmc : circuitMC tradeoffStep1.circuit = 8 :=
    (circuitMC_eq_size_of_all_and tradeoffStep1.circuit tradeoffStep1_all_and).trans
      tradeoffStep1_size
  have hmd : circuitMD tradeoffStep1.circuit = 4 := by
    have h1 := circuitMD_apply_ofUnpruned tradeoffInit initRoot6 step1Leaves step1Leaves_lt
      balanceRepl
    change circuitMD (CutCandidate.ofUnpruned tradeoffInit initRoot6 step1Leaves step1Leaves_lt
      balanceRepl).apply = 4
    rw [h1, circuitMD_eq_sup_outputs]
    have hg := wireMD_tradeoffStep1_gates
    apply le_antisymm
    · refine Finset.sup_le fun o _ => ?_
      rw [replaceCut_outputs]
      fin_cases o
      · exact ((wireMD_replaceCut_gate_lt tradeoffInit initRoot6 step1Leaves step1Leaves_lt
          balanceRepl ⟨1, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩
          (by decide)).trans hg.2.1).trans_le (by decide)
      · exact ((wireMD_replaceCut_gate_lt tradeoffInit initRoot6 step1Leaves step1Leaves_lt
          balanceRepl ⟨2, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩
          (by decide)).trans hg.2.2.1).trans_le (by decide)
      · exact ((wireMD_replaceCut_gate_lt tradeoffInit initRoot6 step1Leaves step1Leaves_lt
          balanceRepl ⟨3, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩
          (by decide)).trans hg.2.2.2.1).le
      · exact ((wireMD_replaceCut_gate_lt tradeoffInit initRoot6 step1Leaves step1Leaves_lt
          balanceRepl ⟨5, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩
          (by decide)).trans hg.2.2.2.2.2.1).trans_le (by decide)
      · exact ((wireMD_replaceCut_gate_eq_out tradeoffInit initRoot6 step1Leaves step1Leaves_lt
          balanceRepl ⟨1, by decide⟩ rfl).trans hg.2.2.2.2.2.2.2).trans_le (by decide)
    · have hle := Finset.le_sup (f := fun o =>
          wireMD (replaceCut tradeoffInit initRoot6 step1Leaves step1Leaves_lt
            balanceRepl).program
            ((replaceCut tradeoffInit initRoot6 step1Leaves step1Leaves_lt
              balanceRepl).outputs o))
        (Finset.mem_univ (2 : Fin 5))
      rw [replaceCut_outputs] at hle
      exact le_of_eq_of_le (hg.2.2.2.1.symm.trans (wireMD_replaceCut_gate_lt tradeoffInit initRoot6
        step1Leaves step1Leaves_lt balanceRepl
        ⟨3, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩ (by decide)).symm) hle
  exact ⟨hmd, hmc, by rw [heCost_eq, hmd, hmc]; decide⟩

/-- Exact metrics of `tradeoffStep2.circuit`: `MD = 3, MC = 9, HE = 81`. -/
theorem tradeoffStep2_metrics :
    circuitMD tradeoffStep2.circuit = 3 ∧ circuitMC tradeoffStep2.circuit = 9 ∧
      heCost tradeoffStep2.circuit = 81 := by
  have hstep2_op : ∀ i : Fin tradeoffStep2.circuit.size,
      (tradeoffStep2.circuit.program.lines i).op = .and := by
    intro i
    obtain ⟨j, _, hop, _⟩ := pruneProgram_lines_spec
      (replaceCut tradeoffStep1.circuit step1Root2 step2Leaves step2Leaves_lt balanceRepl).program
      Finset.univ (isFaninClosed_univ _) i
    change ((pruneProgram (replaceCut tradeoffStep1.circuit step1Root2 step2Leaves step2Leaves_lt
      balanceRepl).program Finset.univ _).lines i).op = .and
    rw [hop]
    have hjlt : j.val < 9 := Nat.lt_of_lt_of_eq j.isLt step2Unpruned_size
    by_cases h1 : j.val < 2
    · obtain ⟨hop', _⟩ :=
        replaceCut_lines_lt tradeoffStep1.circuit step1Root2 step2Leaves step2Leaves_lt
          balanceRepl j h1
      rw [hop', tradeoffStep1_all_and]
    · by_cases h2 : j.val < 4
      · obtain ⟨hop', _⟩ :=
          replaceCut_lines_mid tradeoffStep1.circuit step1Root2 step2Leaves step2Leaves_lt
            balanceRepl j h1 (by change j.val < 2 + 2; omega)
        exact hop'.trans (balanceRepl_all_and _)
      · obtain ⟨hop', _⟩ :=
          replaceCut_lines_gt tradeoffStep1.circuit step1Root2 step2Leaves step2Leaves_lt
            balanceRepl j h1 (by change ¬ j.val < 2 + 2; omega)
        rw [hop', tradeoffStep1_all_and]
  have hmc : circuitMC tradeoffStep2.circuit = 9 := by
    rw [circuitMC_eq_size_of_all_and tradeoffStep2.circuit hstep2_op]
    change (CutCandidate.ofUnpruned tradeoffStep1.circuit step1Root2 step2Leaves step2Leaves_lt
      balanceRepl).apply.size = 9
    rw [apply_ofUnpruned_size, step2Unpruned_size]
  have hmd : circuitMD tradeoffStep2.circuit = 3 := by
    have h1 := circuitMD_apply_ofUnpruned tradeoffStep1.circuit step1Root2 step2Leaves
      step2Leaves_lt balanceRepl
    change circuitMD (CutCandidate.ofUnpruned tradeoffStep1.circuit step1Root2 step2Leaves
      step2Leaves_lt balanceRepl).apply = 3
    rw [h1, circuitMD_eq_sup_outputs]
    let c1 := tradeoffStep1.circuit
    let c1u := replaceCut tradeoffInit initRoot6 step1Leaves step1Leaves_lt balanceRepl
    let c2 := replaceCut c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl
    have hsz1 : c1.size = c1u.size :=
      apply_ofUnpruned_size tradeoffInit initRoot6 step1Leaves step1Leaves_lt balanceRepl
    have hs1_md : ∀ i : Fin c1.size,
        wireMD c1.program (.gate i) =
          wireMD c1u.program (.gate ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hsz1⟩) :=
      fun i => wireMD_apply_ofUnpruned_gate tradeoffInit initRoot6 step1Leaves step1Leaves_lt
        balanceRepl i
    have hg1 := wireMD_tradeoffStep1_gates
    have h0 : wireMD c2.program
        (.gate ⟨0, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩) = 1 :=
      (wireMD_replaceCut_lt c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl
        ⟨0, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩ (by decide)).trans
        ((hs1_md _).trans hg1.1)
    have h1' : wireMD c2.program
        (.gate ⟨1, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩) = 2 :=
      (wireMD_replaceCut_lt c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl
        ⟨1, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩ (by decide)).trans
        ((hs1_md _).trans hg1.2.1)
    have h2 : wireMD c2.program
        (.gate ⟨2, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩) = 1 := by
      have h2' := wireMD_replaceCut_mid_and c1 step1Root2 step2Leaves step2Leaves_lt
        balanceRepl ⟨2, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩
        (by decide) (by change 2 < 2 + 2; decide) ![.input 1, .input 2] (balanceRepl_line0 _)
      dsimp only at h2'
      have hi2 := wireMD_replaceCut_input c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl 2
      have hi3 := wireMD_replaceCut_input c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl 3
      exact h2'.trans (congrArg (1 + ·) (congrArg₂ max hi2 hi3))
    have h3 : wireMD c2.program
        (.gate ⟨3, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩) = 2 := by
      have h3' := wireMD_replaceCut_mid_and c1 step1Root2 step2Leaves step2Leaves_lt
        balanceRepl ⟨3, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩
        (by decide) (by change 3 < 2 + 2; decide) ![.input 0, .gate ⟨0, by decide⟩]
        (balanceRepl_line1 _)
      dsimp only at h3'
      have hg0 := wireMD_replaceCut_gate_lt c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl
        ⟨0, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩ (by decide)
      exact h3'.trans (congrArg (1 + ·) (congrArg₂ max (hg0.trans h0) h2))
    have hline_c1 : ∀ (i : Fin c1.size)
        (a : Fin (Zhegalkin.signature.Arity (c1.program.lines i).op)),
        ∃ b : Fin (Zhegalkin.signature.Arity
            (c1u.program.lines ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hsz1⟩).op),
          embedPrunedWire (Finset.univ : Finset (Fin c1u.size)) ((c1.program.lines i).wires a) =
            (c1u.program.lines ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hsz1⟩).wires b := by
      intro i a
      revert a
      have : ∀ (i' : Fin (Finset.univ : Finset (Fin c1u.size)).card)
          (a' : Fin (Zhegalkin.signature.Arity
            ((pruneProgram c1u.program Finset.univ (isFaninClosed_univ _)).lines i').op)),
          ∃ b : Fin (Zhegalkin.signature.Arity
              (c1u.program.lines ⟨i'.val, Nat.lt_of_lt_of_eq i'.isLt (Finset.card_fin _)⟩).op),
            embedPrunedWire (Finset.univ : Finset (Fin c1u.size))
              (((pruneProgram c1u.program Finset.univ
                (isFaninClosed_univ _)).lines i').wires a') =
              (c1u.program.lines
                ⟨i'.val, Nat.lt_of_lt_of_eq i'.isLt (Finset.card_fin _)⟩).wires b := by
        intro i' a'
        obtain ⟨j, hj, hop, hw⟩ := pruneProgram_lines_spec c1u.program Finset.univ
          (isFaninClosed_univ _) i'
        rw [embedPrunedWire_univ_gate] at hj
        injection hj with hjfin
        subst hjfin
        exact ⟨Fin.cast (congrArg Zhegalkin.signature.Arity hop) a', hw a'⟩
      exact this i
    let mapC1u : Wire 9 c1u.size → Wire 9 c1.size := fun w =>
      match w with
      | .input r => .input r
      | .gate q => .gate ⟨q.val, Nat.lt_of_lt_of_eq q.isLt hsz1.symm⟩
    have hmap_le : ∀ {w1 w2 : Wire 9 c1u.size} {M : ℕ}, w1 = w2 →
        wireMD c2.program (replaceCutWireMap step1Root2
          (replaceCutOutputWire step1Root2 step2Leaves step2Leaves_lt balanceRepl)
          (mapC1u w2)) ≤ M →
        wireMD c2.program (replaceCutWireMap step1Root2
          (replaceCutOutputWire step1Root2 step2Leaves step2Leaves_lt balanceRepl)
          (mapC1u w1)) ≤ M :=
      fun heq hle => heq ▸ hle
    have hgt_bound : ∀ (idx : Fin c2.size) (h1'' : ¬ idx.val < 2) (h2'' : ¬ idx.val < 4) (M : ℕ),
        (∀ b : Fin (Zhegalkin.signature.Arity (c1u.program.lines
              ⟨idx.val - 1, by
                have := Nat.lt_of_lt_of_eq idx.isLt step2Unpruned_size
                rw [step1Unpruned_size]; omega⟩).op),
          wireMD c2.program
            (replaceCutWireMap step1Root2
              (replaceCutOutputWire step1Root2 step2Leaves step2Leaves_lt balanceRepl)
              (mapC1u ((c1u.program.lines
                ⟨idx.val - 1, by
                  have := Nat.lt_of_lt_of_eq idx.isLt step2Unpruned_size
                  rw [step1Unpruned_size]; omega⟩).wires b))) ≤ M) →
        wireMD c2.program (.gate idx) ≤ 1 + M := by
      intro idx h1'' h2'' M hM
      obtain ⟨hop, hw⟩ := replaceCut_lines_gt c1 step1Root2 step2Leaves step2Leaves_lt
        balanceRepl idx h1'' h2''
      rw [wireMD_gate]
      have hcost : Zhegalkin.andCost (c2.program.lines idx).op = 1 :=
        (congrArg Zhegalkin.andCost (hop.trans (tradeoffStep1_all_and _))).trans rfl
      rw [hcost]
      refine Nat.add_le_add_left (Finset.sup_le fun a _ => ?_) 1
      have hidx_lt : idx.val + 1 - balanceRepl.size < c1.size := by
        have := Nat.lt_of_lt_of_eq idx.isLt step2Unpruned_size
        rw [tradeoffStep1_size, balanceRepl_size]; omega
      obtain ⟨b, hb⟩ := hline_c1 ⟨idx.val + 1 - balanceRepl.size, hidx_lt⟩
        (Fin.cast (congrArg Zhegalkin.signature.Arity hop) a)
      have hidx_eq : (⟨idx.val + 1 - balanceRepl.size,
            Nat.lt_of_lt_of_eq hidx_lt hsz1⟩ : Fin c1u.size) =
          ⟨idx.val - 1, by
            have := Nat.lt_of_lt_of_eq idx.isLt step2Unpruned_size
            rw [step1Unpruned_size]; omega⟩ :=
        Fin.ext (by dsimp only; rw [balanceRepl_size]; omega)
      have hw_eq : (c1.program.lines ⟨idx.val + 1 - balanceRepl.size, hidx_lt⟩).wires
            (Fin.cast (congrArg Zhegalkin.signature.Arity hop) a) =
          mapC1u ((c1u.program.lines
            ⟨idx.val + 1 - balanceRepl.size, Nat.lt_of_lt_of_eq hidx_lt hsz1⟩).wires b) := by
        cases hw1 : (c1.program.lines ⟨idx.val + 1 - balanceRepl.size, hidx_lt⟩).wires
            (Fin.cast (congrArg Zhegalkin.signature.Arity hop) a) with
        | input r =>
          rw [hw1] at hb
          have hemb : embedPrunedWire (Finset.univ : Finset (Fin c1u.size))
              (Wire.input r) = Wire.input r := embedPrunedWire_input _ _
          rw [← hemb.symm.trans hb]
        | gate q =>
          rw [hw1] at hb
          have hemb : embedPrunedWire (Finset.univ : Finset (Fin c1u.size))
              (Wire.gate (inputCount := 9) q) =
              Wire.gate (inputCount := 9) ⟨q.val, Nat.lt_of_lt_of_eq q.isLt hsz1⟩ :=
            embedPrunedWire_univ_gate (n := 9) q
          rw [← hemb.symm.trans hb]
      refine le_of_eq_of_le (congrArg (wireMD c2.program) ((hw a).trans
        (congrArg (replaceCutWireMap step1Root2
          (replaceCutOutputWire step1Root2 step2Leaves step2Leaves_lt balanceRepl)) hw_eq))) ?_
      generalize hfin : (⟨idx.val + 1 - balanceRepl.size,
          Nat.lt_of_lt_of_eq hidx_lt hsz1⟩ : Fin c1u.size) = j' at b hidx_eq
      subst hidx_eq
      exact hM b
    have h4 : wireMD c2.program
        (.gate ⟨4, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩) = 3 := by
      have hle4 : wireMD c2.program
          (.gate ⟨4, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩) ≤ 3 := by
        refine hgt_bound ⟨4, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩
          (by decide) (by decide) 2 fun b => ?_
        rcases replaceCut_lines_lt_wires_mem tradeoffInit initRoot6 step1Leaves step1Leaves_lt
            balanceRepl ⟨3, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩ (by decide) _
            (tradeoffInit_lines ⟨3, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩) b with
            hb | hb
        · refine hmap_le (hb.trans (replaceCutWireMap_gate_lt initRoot6 _ (by decide))) ?_
          exact ((wireMD_replaceCut_gate_eq_out c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl
            ⟨1, by decide⟩ rfl).trans h3).le
        · refine hmap_le (hb.trans (replaceCutWireMap_input _ _ _)) ?_
          exact (wireMD_replaceCut_input c1 step1Root2 step2Leaves step2Leaves_lt
            balanceRepl 4).trans_le (by decide)
      have hge4 : 3 ≤ wireMD c2.program
          (.gate ⟨4, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩) := by
        obtain ⟨hop, hw⟩ := replaceCut_lines_gt c1 step1Root2 step2Leaves step2Leaves_lt
          balanceRepl ⟨4, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩
          (by decide) (by decide)
        rw [wireMD_gate]
        have hop_all : (c2.program.lines
            ⟨4, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩).op = .and :=
          hop.trans (tradeoffStep1_all_and _)
        have hcost : Zhegalkin.andCost (c2.program.lines
            ⟨4, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩).op = 1 :=
          (congrArg Zhegalkin.andCost hop_all).trans rfl
        rw [hcost]
        obtain ⟨j, hj, hop1, hw1⟩ := pruneProgram_lines_spec c1u.program Finset.univ
          (isFaninClosed_univ _)
          ⟨3, Nat.lt_of_lt_of_eq (by decide)
            ((Finset.card_fin _).trans step1Unpruned_size).symm⟩
        rw [embedPrunedWire_univ_gate] at hj
        injection hj with hjfin
        have hj3 : j = ⟨3, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩ :=
          Fin.ext (congrArg Fin.val hjfin).symm
        subst hj3
        obtain ⟨hop2, hw2⟩ := replaceCut_lines_lt tradeoffInit initRoot6 step1Leaves step1Leaves_lt
          balanceRepl ⟨3, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩ (by decide)
        have htr3 := tradeoffInit_lines ⟨3, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩
        generalize hl3 : tradeoffInit.program.lines
            ⟨3, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩ = l3 at hop2 hw2 htr3
        subst htr3
        let a0 : Fin (Zhegalkin.signature.Arity (c2.program.lines
            ⟨4, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩).op) :=
          Fin.cast (congrArg Zhegalkin.signature.Arity hop_all.symm) 0
        have ha : (c2.program.lines
            ⟨4, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩).wires a0 =
            .gate ⟨3, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩ := by
          have h1w := hw1 (Fin.cast (congrArg Zhegalkin.signature.Arity hop) a0)
          have h2w := hw2 (Fin.cast (congrArg Zhegalkin.signature.Arity (hop.trans hop1)) a0)
          have hcast0 : Fin.cast (congrArg Zhegalkin.signature.Arity hop2)
              (Fin.cast (congrArg Zhegalkin.signature.Arity (hop.trans hop1)) a0) = 0 := by
            ext; rfl
          rw [hcast0] at h2w
          have hrm2 : replaceCutWireMap initRoot6
              (replaceCutOutputWire initRoot6 step1Leaves step1Leaves_lt balanceRepl)
              (.gate ⟨2, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩) =
              .gate ⟨2, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩ :=
            replaceCutWireMap_gate_lt initRoot6 _ (by decide)
          have h2w' : (c1u.program.lines
              ⟨3, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩).wires
              (Fin.cast (congrArg Zhegalkin.signature.Arity (hop.trans hop1)) a0) =
              .gate ⟨2, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩ :=
            h2w.trans hrm2
          have hcast2 : Fin.cast (congrArg Zhegalkin.signature.Arity hop1)
              (Fin.cast (congrArg Zhegalkin.signature.Arity hop) a0) =
              Fin.cast (congrArg Zhegalkin.signature.Arity (hop.trans hop1)) a0 := by
            ext; rfl
          rw [hcast2, h2w'] at h1w
          have hc1_eq : (c1.program.lines
              ⟨3, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩).wires
              (Fin.cast (congrArg Zhegalkin.signature.Arity hop) a0) = .gate step1Root2 := by
            cases hc1w : (c1.program.lines
                ⟨3, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩).wires
                (Fin.cast (congrArg Zhegalkin.signature.Arity hop) a0) with
            | input r =>
              have hemb : embedPrunedWire (Finset.univ : Finset (Fin c1u.size))
                  (Wire.input r) = Wire.input r := embedPrunedWire_input _ _
              have hcontra := hemb.symm.trans
                ((congrArg (embedPrunedWire (Finset.univ : Finset (Fin c1u.size))) hc1w).symm.trans
                  h1w)
              cases hcontra
            | gate q =>
              have hemb : embedPrunedWire (Finset.univ : Finset (Fin c1u.size))
                  (Wire.gate (inputCount := 9) q) =
                  Wire.gate (inputCount := 9) ⟨q.val, Nat.lt_of_lt_of_eq q.isLt hsz1⟩ :=
                embedPrunedWire_univ_gate (n := 9) q
              injection hemb.symm.trans
                ((congrArg (embedPrunedWire (Finset.univ : Finset (Fin c1u.size))) hc1w).symm.trans
                  h1w) with hqfin
              exact congrArg Wire.gate (Fin.ext (congrArg Fin.val hqfin))
          exact (hw a0).trans ((congrArg (replaceCutWireMap step1Root2
            (replaceCutOutputWire step1Root2 step2Leaves step2Leaves_lt balanceRepl)) hc1_eq).trans
            ((replaceCutWireMap_gate_eq step1Root2 _).trans
              (wireCastLE_replaceCutOutputWire_of_gate step1Root2 step2Leaves step2Leaves_lt
                balanceRepl (idx := ⟨1, by decide⟩) rfl)))
        have hsup := Finset.le_sup
          (f := fun k => wireMD c2.program
            ((c2.program.lines
              ⟨4, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩).wires k))
          (Finset.mem_univ a0)
        rw [ha, h3] at hsup
        omega
      omega
    have h5 : wireMD c2.program
        (.gate ⟨5, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩) ≤ 1 := by
      refine hgt_bound ⟨5, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩
        (by decide) (by decide) 0 fun b => ?_
      rcases replaceCut_lines_lt_wires_mem tradeoffInit initRoot6 step1Leaves step1Leaves_lt
          balanceRepl ⟨4, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩ (by decide) _
          (tradeoffInit_lines ⟨4, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩) b with
          hb | hb
      · refine hmap_le (hb.trans (replaceCutWireMap_input _ _ _)) ?_
        exact (wireMD_replaceCut_input c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl 5).le
      · refine hmap_le (hb.trans (replaceCutWireMap_input _ _ _)) ?_
        exact (wireMD_replaceCut_input c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl 6).le
    have h6 : wireMD c2.program
        (.gate ⟨6, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩) ≤ 2 := by
      refine hgt_bound ⟨6, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩
        (by decide) (by decide) 1 fun b => ?_
      rcases replaceCut_lines_lt_wires_mem tradeoffInit initRoot6 step1Leaves step1Leaves_lt
          balanceRepl ⟨5, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩ (by decide) _
          (tradeoffInit_lines ⟨5, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩) b with
          hb | hb
      · refine hmap_le (hb.trans (replaceCutWireMap_gate_lt initRoot6 _ (by decide))) ?_
        exact (wireMD_replaceCut_gate_gt c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl
          ⟨4, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩ (by decide)).trans_le h5
      · refine hmap_le (hb.trans (replaceCutWireMap_input _ _ _)) ?_
        exact (wireMD_replaceCut_input c1 step1Root2 step2Leaves step2Leaves_lt
          balanceRepl 7).trans_le (by decide)
    have h7 : wireMD c2.program
        (.gate ⟨7, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩) ≤ 1 := by
      refine hgt_bound ⟨7, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩
        (by decide) (by decide) 0 fun b => ?_
      rcases replaceCut_lines_mid_wires_mem tradeoffInit initRoot6 step1Leaves step1Leaves_lt
          balanceRepl ⟨6, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩
          (by decide) (by change 6 < 6 + 2; decide) ![.input 1, .input 2]
          (balanceRepl_line0 _) b with hb | hb
      · refine hmap_le (hb.trans (replaceCutWireMap_input _ _ _)) ?_
        exact (wireMD_replaceCut_input c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl 7).le
      · refine hmap_le (hb.trans (replaceCutWireMap_input _ _ _)) ?_
        exact (wireMD_replaceCut_input c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl 8).le
    have h8 : wireMD c2.program
        (.gate ⟨8, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩) ≤ 2 := by
      refine hgt_bound ⟨8, Nat.lt_of_lt_of_eq (by decide) step2Unpruned_size.symm⟩
        (by decide) (by decide) 1 fun b => ?_
      rcases replaceCut_lines_mid_wires_mem tradeoffInit initRoot6 step1Leaves step1Leaves_lt
          balanceRepl ⟨7, Nat.lt_of_lt_of_eq (by decide) step1Unpruned_size.symm⟩
          (by decide) (by change 7 < 6 + 2; decide) ![.input 0, .gate ⟨0, by decide⟩]
          (balanceRepl_line1 _) b with hb | hb
      · refine hmap_le (hb.trans (replaceCutWireMap_gate_lt initRoot6 _ (by decide))) ?_
        exact (wireMD_replaceCut_gate_gt c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl
          ⟨4, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩ (by decide)).trans_le h5
      · refine hmap_le hb ?_
        exact (wireMD_replaceCut_gate_gt c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl
          ⟨6, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩ (by decide)).trans_le h7
    have hc1_out : ∀ o : Fin 5,
        c1.outputs o = ![.gate ⟨1, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩,
          .gate step1Root2,
          .gate ⟨3, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩,
          .gate ⟨5, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩,
          .gate ⟨7, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩] o := by
      intro o
      have h := embedPrunedWire_pruneCircuit_outputs c1u Finset.univ (isFaninClosed_univ _)
        (fun _ _ _ => Finset.mem_univ _) o
      change embedPrunedWire (Finset.univ : Finset (Fin c1u.size)) (c1.outputs o) = _ at h
      rw [replaceCut_outputs] at h
      cases ho : c1.outputs o with
      | input r =>
        rw [ho] at h
        have hemb : embedPrunedWire (Finset.univ : Finset (Fin c1u.size))
            (Wire.input r) = Wire.input r := embedPrunedWire_input _ _
        have h' := hemb.symm.trans h
        fin_cases o
        · cases h'.trans (replaceCutWireMap_gate_lt initRoot6 _ (by decide))
        · cases h'.trans (replaceCutWireMap_gate_lt initRoot6 _ (by decide))
        · cases h'.trans (replaceCutWireMap_gate_lt initRoot6 _ (by decide))
        · cases h'.trans (replaceCutWireMap_gate_lt initRoot6 _ (by decide))
        · cases h'.trans ((replaceCutWireMap_gate_eq initRoot6 _).trans
            (wireCastLE_replaceCutOutputWire_of_gate initRoot6 step1Leaves step1Leaves_lt
              balanceRepl (idx := ⟨1, by decide⟩) rfl))
      | gate q =>
        rw [ho] at h
        have hemb : embedPrunedWire (Finset.univ : Finset (Fin c1u.size))
            (Wire.gate (inputCount := 9) q) =
            Wire.gate (inputCount := 9) ⟨q.val, Nat.lt_of_lt_of_eq q.isLt hsz1⟩ :=
          embedPrunedWire_univ_gate (n := 9) q
        have h' := hemb.symm.trans h
        fin_cases o
        · injection h'.trans (replaceCutWireMap_gate_lt initRoot6 _ (by decide)) with hfin
          exact congrArg Wire.gate (Fin.ext (congrArg Fin.val hfin))
        · injection h'.trans (replaceCutWireMap_gate_lt initRoot6 _ (by decide)) with hfin
          exact congrArg Wire.gate (Fin.ext (congrArg Fin.val hfin))
        · injection h'.trans (replaceCutWireMap_gate_lt initRoot6 _ (by decide)) with hfin
          exact congrArg Wire.gate (Fin.ext (congrArg Fin.val hfin))
        · injection h'.trans (replaceCutWireMap_gate_lt initRoot6 _ (by decide)) with hfin
          exact congrArg Wire.gate (Fin.ext (congrArg Fin.val hfin))
        · injection h'.trans ((replaceCutWireMap_gate_eq initRoot6 _).trans
            (wireCastLE_replaceCutOutputWire_of_gate initRoot6 step1Leaves step1Leaves_lt
              balanceRepl (idx := ⟨1, by decide⟩) rfl)) with hfin
          exact congrArg Wire.gate (Fin.ext (congrArg Fin.val hfin))
    apply le_antisymm
    · refine Finset.sup_le fun o _ => ?_
      change wireMD c2.program (c2.outputs o) ≤ 3
      rw [replaceCut_outputs, hc1_out o]
      fin_cases o
      · exact ((wireMD_replaceCut_gate_lt c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl
          ⟨1, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩ (by decide)).trans
          h1').trans_le (by decide)
      · exact ((wireMD_replaceCut_gate_eq_out c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl
          ⟨1, by decide⟩ rfl).trans h3).trans_le (by decide)
      · exact ((wireMD_replaceCut_gate_gt c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl
          ⟨3, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩ (by decide)).trans h4).le
      · exact (wireMD_replaceCut_gate_gt c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl
          ⟨5, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩ (by decide)).trans_le
          (h6.trans (by decide))
      · exact (wireMD_replaceCut_gate_gt c1 step1Root2 step2Leaves step2Leaves_lt balanceRepl
          ⟨7, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩ (by decide)).trans_le
          (h8.trans (by decide))
    · have hle := Finset.le_sup (f := fun o => wireMD c2.program (c2.outputs o))
        (Finset.mem_univ (2 : Fin 5))
      rw [replaceCut_outputs, hc1_out 2] at hle
      exact le_of_eq_of_le (h4.symm.trans (wireMD_replaceCut_gate_gt c1 step1Root2 step2Leaves
        step2Leaves_lt balanceRepl
        ⟨3, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩ (by decide)).symm) hle
  exact ⟨hmd, hmc, by rw [heCost_eq, hmd, hmc]; decide⟩

/-- The hybrid XAG `tradeoffHybrid` (`MD = 3, MC = 8, HE = 72`) is extractable from the traced
e-graph `tradeoffStep2.egraph`, even though it never occurred as any active network along the flow
(`HE = 112 → 128 → 81`). -/
theorem tradeoffHybrid_isExtractedFrom_step2 :
    IsExtractedFrom tradeoffStep2.egraph tradeoffHybrid := by
  let cls : Wire 9 tradeoffHybrid.size → ℕ
    | .input i => i.val
    | .gate j =>
      match j.val with
      | 0 => 9
      | 1 => 10
      | 2 => 18
      | 3 => 19
      | 4 => 12
      | 5 => 13
      | 6 => 14
      | _ => 15
  have hsub01 : (TraceState.init tradeoffInit).egraph.Subset tradeoffStep1.egraph :=
    (TraceState.inv_applyAndTrace (TraceState.inv_init Zhegalkin.interpretation tradeoffInit)
      balanceComp2Cand_valid).2
  have hsub12 : tradeoffStep1.egraph.Subset tradeoffStep2.egraph :=
    (TraceState.inv_applyAndTrace
      (TraceState.inv_applyAndTrace (TraceState.inv_init Zhegalkin.interpretation tradeoffInit)
        balanceComp2Cand_valid).1
      balanceComp1Cand_valid).2
  have hsub02 : (TraceState.init tradeoffInit).egraph.Subset tradeoffStep2.egraph :=
    hsub01.trans hsub12
  have hext0 : IsExtraction tradeoffStep2.egraph tradeoffInit ofCircuitCls :=
    hsub02.isExtraction (isExtraction_ofCircuit tradeoffInit)
  rw [isExtraction_iff] at hext0
  have hnext1 : tradeoffStep1.egraph.nextId = 18 := by
    change ((EGraph.ofCircuit tradeoffInit).traceCut _ _ _ _).nextId = 18
    rw [EGraph.traceCut_nextId, EGraph.ofCircuit_nextId]
    rfl
  have hcls1_in : ∀ i : Fin 9, tradeoffStep1.cls (.input i) = i.val := fun i =>
    cls_applyAndTrace_ofUnpruned_input (TraceState.init tradeoffInit) initRoot6
      step1Leaves step1Leaves_lt balanceRepl i
  have hcls1_lt : ∀ j : Fin tradeoffStep1.circuit.size, j.val < 6 →
      tradeoffStep1.cls (.gate j) = 9 + j.val := fun j hj =>
    cls_applyAndTrace_ofUnpruned_gate_lt (TraceState.init tradeoffInit) initRoot6
      step1Leaves step1Leaves_lt balanceRepl j hj
  have hmerge11_19 : tradeoffStep2.egraph.Equiv 11 19 := by
    have hm := EGraph.mem_merges_traceCut_root tradeoffStep1.egraph tradeoffStep1.cls
      step1Root2 step2Leaves balanceRepl
    have hval1 : tradeoffStep1.cls (.gate step1Root2) = 11 := hcls1_lt step1Root2 (by decide)
    have hval2 : traceReplCls (r := balanceRepl.size) tradeoffStep1.egraph.nextId
        (tradeoffStep1.cls ∘ step2Leaves) (balanceRepl.outputs 0) = 19 := by
      change tradeoffStep1.egraph.nextId + 1 = 19
      omega
    rw [hval1, hval2] at hm
    exact .of_merge hm
  have hnode18 : (18, ENode.gate (σ := Zhegalkin.signature) (n := 9) .and ![2, 3]) ∈
      tradeoffStep2.egraph.enodes := by
    have hm := EGraph.mem_enodes_traceCut_repl tradeoffStep1.egraph tradeoffStep1.cls
      step1Root2 step2Leaves balanceRepl ⟨0, Nat.lt_of_lt_of_eq (by decide) balanceRepl_size.symm⟩
    rw [balanceRepl_line0] at hm
    have h1 : tradeoffStep1.cls (.input ⟨2, by decide⟩) = 2 := hcls1_in ⟨2, by decide⟩
    have h2 : tradeoffStep1.cls (.input ⟨3, by decide⟩) = 3 := hcls1_in ⟨3, by decide⟩
    have hEq : (tradeoffStep1.egraph.nextId + 0,
        ENode.gate (σ := Zhegalkin.signature) (n := 9) .and
          (fun a => traceReplCls (r := balanceRepl.size) tradeoffStep1.egraph.nextId
            (tradeoffStep1.cls ∘ step2Leaves) (![.input 1, .input 2] a))) =
        (18, ENode.gate (σ := Zhegalkin.signature) (n := 9) .and ![2, 3]) := by
      refine Prod.ext (by omega)
        (congrArg (ENode.gate (σ := Zhegalkin.signature) (n := 9) .and) ?_)
      funext a
      fin_cases a
      · simpa [traceReplCls_input, step2Leaves] using h1
      · simpa [traceReplCls_input, step2Leaves] using h2
    exact hEq ▸ hm
  have hnode19 : (19, ENode.gate (σ := Zhegalkin.signature) (n := 9) .and ![9, 18]) ∈
      tradeoffStep2.egraph.enodes := by
    have hm := EGraph.mem_enodes_traceCut_repl tradeoffStep1.egraph tradeoffStep1.cls
      step1Root2 step2Leaves balanceRepl ⟨1, Nat.lt_of_lt_of_eq (by decide) balanceRepl_size.symm⟩
    rw [balanceRepl_line1] at hm
    have h0 : tradeoffStep1.cls
        (.gate ⟨0, Nat.lt_of_lt_of_eq (by decide) tradeoffStep1_size.symm⟩) = 9 :=
      hcls1_lt _ (by decide)
    have hEq : (tradeoffStep1.egraph.nextId + 1,
        ENode.gate (σ := Zhegalkin.signature) (n := 9) .and
          (fun a => traceReplCls (r := balanceRepl.size) tradeoffStep1.egraph.nextId
            (tradeoffStep1.cls ∘ step2Leaves) (![.input 0, .gate ⟨0, by decide⟩] a))) =
        (19, ENode.gate (σ := Zhegalkin.signature) (n := 9) .and ![9, 18]) := by
      refine Prod.ext (by omega)
        (congrArg (ENode.gate (σ := Zhegalkin.signature) (n := 9) .and) ?_)
      funext a
      fin_cases a
      · simpa [traceReplCls_input, step2Leaves] using h0
      · simp [traceReplCls_gate, hnext1]
    exact hEq ▸ hm
  have hinit_gate : ∀ (j : Fin tradeoffInit.size),
      ∃ c' childCls,
        tradeoffStep2.egraph.Equiv (9 + j.val) c' ∧
        (c', ENode.gate (σ := Zhegalkin.signature) (n := 9) .and childCls) ∈
          tradeoffStep2.egraph.enodes ∧
        ∀ a, tradeoffStep2.egraph.Equiv
          (ofCircuitCls (wireCastLE (Nat.le_of_lt j.isLt) (tradeoffInitWires j a)))
          (childCls a) := by
    intro j
    have hj := hext0.2.1 j
    rw [tradeoffInit_lines j] at hj
    exact hj
  rw [isExtractedFrom_iff]
  refine ⟨cls, isExtraction_iff.mpr ⟨fun i => hext0.1 i, fun j => ?_, fun o => ?_⟩⟩
  · rw [tradeoffHybrid_lines j]
    fin_cases j
    · obtain ⟨c', ch, heq, hmem, hch⟩ :=
        hinit_gate ⟨0, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩
      refine ⟨c', ch, heq, hmem, fun a => by fin_cases a <;> first | exact hch 0 | exact hch 1⟩
    · obtain ⟨c', ch, heq, hmem, hch⟩ :=
        hinit_gate ⟨1, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩
      refine ⟨c', ch, heq, hmem, fun a => by fin_cases a <;> first | exact hch 0 | exact hch 1⟩
    · refine ⟨18, ![2, 3], .refl _, hnode18, fun a => by fin_cases a <;> exact .refl _⟩
    · refine ⟨19, ![9, 18], .refl _, hnode19, fun a => by fin_cases a <;> exact .refl _⟩
    · obtain ⟨c', ch, heq, hmem, hch⟩ :=
        hinit_gate ⟨3, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩
      refine ⟨c', ch, heq, hmem, fun a => ?_⟩
      fin_cases a
      · exact .trans (.symm hmerge11_19) (hch 0)
      · exact hch 1
    · obtain ⟨c', ch, heq, hmem, hch⟩ :=
        hinit_gate ⟨4, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩
      refine ⟨c', ch, heq, hmem, fun a => by fin_cases a <;> first | exact hch 0 | exact hch 1⟩
    · obtain ⟨c', ch, heq, hmem, hch⟩ :=
        hinit_gate ⟨5, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩
      refine ⟨c', ch, heq, hmem, fun a => by fin_cases a <;> first | exact hch 0 | exact hch 1⟩
    · obtain ⟨c', ch, heq, hmem, hch⟩ :=
        hinit_gate ⟨6, Nat.lt_of_lt_of_eq (by decide) tradeoffInit_size.symm⟩
      refine ⟨c', ch, heq, hmem, fun a => by fin_cases a <;> first | exact hch 0 | exact hch 1⟩
  · fin_cases o
    · exact hext0.2.2 0
    · exact .trans (.symm hmerge11_19) (hext0.2.2 1)
    · exact hext0.2.2 2
    · exact hext0.2.2 3
    · exact hext0.2.2 4

/-- Any XAG computing the same Boolean function as `tradeoffInit` has multiplicative depth at
least `3` (since output 2 is the degree-5 monomial `x₀ ∧ x₁ ∧ x₂ ∧ x₃ ∧ x₄` and `2² = 4 < 5`). -/
theorem three_le_circuitMD_of_computes_tradeoffInit (c : XAG 9 5)
    (hc : c.Computes Zhegalkin.interpretation (tradeoffInit.eval Zhegalkin.interpretation)) :
    3 ≤ circuitMD c := by
  let S : Finset (Fin 9) := {0, 1, 2, 3, 4}
  have hcube : cubeSum S (fun x => c.eval Zhegalkin.interpretation x 2) = 1 := by
    rw [cubeSum_eq]
    have hterm : ∀ T ∈ S.powerset,
        boolToZMod2 (c.eval Zhegalkin.interpretation (fun i => decide (i ∈ T)) 2) =
          if T = S then (1 : ZMod 2) else 0 := by
      intro T hT
      have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
      rw [hc]
      have hout : tradeoffInit.eval Zhegalkin.interpretation (fun i => decide (i ∈ T)) 2 =
          ((((decide ((0 : Fin 9) ∈ T) && decide ((1 : Fin 9) ∈ T)) &&
              decide ((2 : Fin 9) ∈ T)) &&
            decide ((3 : Fin 9) ∈ T)) && decide ((4 : Fin 9) ∈ T)) :=
        (tradeoffInit_gate_trace (fun i => decide (i ∈ T))).2.2.2.1
      rw [hout]
      by_cases hEq : T = S
      · subst hEq; decide
      · simp only [hEq, ↓reduceIte]
        have hns : ¬ S ⊆ T := fun hST => hEq (Finset.Subset.antisymm hTsub hST)
        rw [Finset.not_subset] at hns
        obtain ⟨i, hiS, hiT⟩ := hns
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hiS
        rcases hiS with rfl | rfl | rfl | rfl | rfl <;> simp [hiT]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S.powerset S (fun _ => (1 : ZMod 2))]
    simp
  have hne : cubeSum S (fun x => c.eval Zhegalkin.interpretation x 2) ≠ 0 := by
    rw [hcube]; decide
  have hpow := card_le_two_pow_circuitMD_of_cubeSum_ne_zero c 2 S hne
  have hcard : S.card = 5 := by decide
  rw [hcard] at hpow
  by_contra hlt
  have hle2 : circuitMD c ≤ 2 := by omega
  have hle4 : 2 ^ circuitMD c ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hle2
  omega

/-- **Strict Cut-Tracing Improvement over Baseline Flows** (Abstract, Sections 1, 3.2, and 4.1):
running Algorithm 2 (`heExtraction`) on the two-step cut-traced e-graph `tradeoffStep2.egraph`
(for any sweep horizon `k`, including `k = 0` or the paper's `k = 2`) yields an XAG computing the
exact same Boolean function as `tradeoffInit` with `heCost ≤ 72`, strictly improving upon:
- the starting MC-optimal circuit `tradeoffInit` (`heCost = 112`),
- the intermediate circuit `tradeoffStep1.circuit` (`heCost = 128`), and
- the final destructive baseline `tradeoffStep2.circuit` (`heCost = 81`). -/
theorem cutTracing_strictly_beats_baselines (k : ℕ) :
    ∃ (mdGreedy : XAG 9 5) (ilp : ℕ → XAG 9 5),
      IsMDOptimal tradeoffStep2.egraph mdGreedy ∧
      (∀ i ≤ k, IsDepthBoundedMCOptimal tradeoffStep2.egraph (circuitMD mdGreedy + i)
        (ilp (circuitMD mdGreedy + i))) ∧
      let cOut := heExtraction mdGreedy ilp k
      cOut.Computes Zhegalkin.interpretation (tradeoffInit.eval Zhegalkin.interpretation) ∧
      heCost cOut ≤ 72 ∧
      heCost cOut < heCost tradeoffInit ∧
      heCost cOut < heCost tradeoffStep1.circuit ∧
      heCost cOut < heCost tradeoffStep2.circuit := by
  classical
  have hflow := tradeoff_traceFlow
  have hinv0 := TraceState.inv_init Zhegalkin.interpretation tradeoffInit
  obtain ⟨hinv1, _⟩ := traceFlow_inv_and_subset hflow.1 hinv0
  obtain ⟨hinv2, _⟩ := traceFlow_inv_and_subset hflow.2 hinv1
  obtain ⟨mdGreedy, hmd⟩ :=
    exists_isMDOptimal ⟨tradeoffHybrid, tradeoffHybrid_isExtractedFrom_step2⟩
  have hilp_ex : ∀ d, ∃ N : XAG 9 5,
      circuitMD mdGreedy ≤ d → IsDepthBoundedMCOptimal tradeoffStep2.egraph d N := by
    intro d
    by_cases hd : circuitMD mdGreedy ≤ d
    · obtain ⟨N, hN⟩ := exists_isDepthBoundedMCOptimal_of_isMDOptimal hmd hd
      exact ⟨N, fun _ => hN⟩
    · exact ⟨mdGreedy, fun h => (hd h).elim⟩
  choose ilp hilp using hilp_ex
  have hilp_k : ∀ i ≤ k, IsDepthBoundedMCOptimal tradeoffStep2.egraph (circuitMD mdGreedy + i)
      (ilp (circuitMD mdGreedy + i)) :=
    fun i _ => hilp (circuitMD mdGreedy + i) (Nat.le_add_right _ _)
  refine ⟨mdGreedy, ilp, hmd, hilp_k, ?_⟩
  have hdom := cutTracing_heExtraction_dominance tradeoffInit hflow.1 hflow.2 hmd hilp_k
  have hhyb_md : circuitMD tradeoffHybrid = 3 := tradeoffHybrid_metrics.1
  have hhyb_he : heCost tradeoffHybrid = 72 := tradeoffHybrid_metrics.2.2
  have hmd_ge_3 : 3 ≤ circuitMD mdGreedy :=
    three_le_circuitMD_of_computes_tradeoffInit mdGreedy
      (computes_of_isExtractedFrom hinv2.sound hmd.isExtractedFrom)
  have hmd_le_3 : circuitMD mdGreedy ≤ 3 :=
    hhyb_md ▸ hmd.le tradeoffHybrid_isExtractedFrom_step2
  have hwin : circuitMD tradeoffHybrid ≤ circuitMD mdGreedy + k := by omega
  have hhyb_le : heCost (heExtraction mdGreedy ilp k) ≤ 72 :=
    (heCost_heExtraction_le_window hmd hilp_k tradeoffHybrid_isExtractedFrom_step2 hwin).trans
      (le_of_eq hhyb_he)
  refine ⟨hdom.1, hhyb_le, ?_, ?_, ?_⟩
  · have := tradeoffInit_metrics.2.2; omega
  · have := tradeoffStep1_metrics.2.2; omega
  · have := tradeoffStep2_metrics.2.2; omega

end Papers.arxiv_2506_12883
