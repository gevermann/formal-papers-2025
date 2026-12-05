module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Lower Bounds for Linear
   Operators", arXiv:2509.02730, https://arxiv.org/abs/2509.02730. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Depth
public import CslibFrontier.Computability.DecisionTree.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2509_02730.Defs
public import Papers.arxiv_2509_02730.MasterContradiction
import Cslib.Computability.Circuit.Program
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wire Lower Bounds for Circuits with Arbitrary Gates

This module formalizes Section 4 (`arbitrary_gates.tex:1-89`) of *Lower Bounds for Linear
Operators* (`arXiv:2509.02730`):

* **Viola's Theorem 2.3 (`thm:viola`, `arbitrary_gates.tex:57-60`)**: proved unconditionally on
  `Cslib.Circuits.Circuit` and `Cslib.DecisionTree` via heavy-gate counting and `seqFin`
  composition.
* **Lemma (`lem:tight_log_bound`, `arbitrary_gates.tex:63-89`)**: tight `Ω(log n)` cell-probe
  lower bound at space `s ≤ 1.01 n` and `m = 10^9 n` for most linear operators, even against
  constant accuracy `2/3` (and general `1/2 + δ/2` per bit).
* **Theorem (`thm:circuitLB`, `arbitrary_gates.tex:41-46`)**: `Ω(n · log^{1/d} n)` wire lower
  bound for depth-`d` circuits with unbounded fan-in arbitrary gates computing most linear
  operators `M : 𝔽₂ⁿ → 𝔽₂^{10^9 n}`, even with `2/3` accuracy per output bit.
* **Non-vacuity witnesses**: explicit non-degenerate constructions inhabiting `StaticCellProbeDS`,
  `DynamicMultiphaseDS`, `MultiphaseNOFProcess`, `arbitraryGateSignature` circuits, and
  `invAckermannLambda`.
-/

public section

namespace Papers.arxiv_2509_02730

open Cslib.Probability.PMF
open scoped ENNReal

/-! ### Viola's Circuit-to-Cell-Probe Reduction (`thm:viola`, `arbitrary_gates.tex:57-60`) -/

/-- Recursive wire-to-decision-tree builder for Viola's reduction: every heavy gate (assigned a
slot `some idx` in the `r` extra memory cells) is read in `1` probe, while every light gate (of
arity `≤ D ≤ B`) evaluates its inputs via `Cslib.DecisionTree.seqFin` and applies `I`. -/
private def violaWireTrees {σ : Cslib.Circuits.Signature} {n r : ℕ}
    (I : Cslib.Circuits.Interpretation σ Bool)
    (D : ℕ) :
    {g : ℕ} → (p : Cslib.Circuits.Program σ n g) →
    (Fin g → Option (Fin r)) →
    Cslib.Circuits.Wire n g → Cslib.DecisionTree (Fin (n + r)) Bool
  | _, .empty, _, .input i =>
      .node ⟨i.1, by omega⟩ (.leaf false) (.leaf true)
  | _, .empty, _, .gate k => k.elim0
  | _ + 1, .gate _ _, _, .input i =>
      .node ⟨i.1, by omega⟩ (.leaf false) (.leaf true)
  | g + 1, .gate q line, heavy, .gate k =>
      Fin.lastCases
        (match heavy (Fin.last g) with
          | some slot => .node ⟨n + slot.1, by omega⟩ (.leaf false) (.leaf true)
          | none =>
              let args : Fin (σ.Arity line.op) → Cslib.DecisionTree (Fin (n + r)) Bool :=
                fun a ↦ violaWireTrees I D q (fun j ↦ heavy j.castSucc) (line.wires a)
              (Cslib.DecisionTree.seqFin args).bind fun vals ↦ .leaf (I line.op vals))
        (fun j ↦ violaWireTrees I D q (fun j' ↦ heavy j'.castSucc) (.gate j))
        k

private theorem eval_violaWireTrees {σ : Cslib.Circuits.Signature} {n r : ℕ}
    (I : Cslib.Circuits.Interpretation σ Bool) (D : ℕ)
    {g : ℕ} (p : Cslib.Circuits.Program σ n g)
    (heavy : Fin g → Option (Fin r))
    (x : Fin n → Bool) (mem : Fin (n + r) → Bool)
    (hin : ∀ i : Fin n, mem ⟨i.1, by omega⟩ = x i)
    (hheavy : ∀ (k : Fin g) (slot : Fin r), heavy k = some slot →
      mem ⟨n + slot.1, by omega⟩ = p.eval I x k)
    (w : Cslib.Circuits.Wire n g) :
    (violaWireTrees I D p heavy w).eval mem = p.trace I x w := by
  induction p with
  | empty =>
    cases w with
    | input i =>
      simp only [violaWireTrees, Cslib.DecisionTree.eval_node, Cslib.DecisionTree.eval_leaf,
        hin i, Cslib.Circuits.Program.trace_input]
      cases x i <;> rfl
    | gate k => exact k.elim0
  | @gate g q line ih =>
    have hheavy_prev : ∀ (j : Fin g) (slot : Fin r), heavy j.castSucc = some slot →
        mem ⟨n + slot.1, by omega⟩ = q.eval I x j := by
      intro j slot hj
      simpa [Cslib.Circuits.Program.eval_gate_castSucc] using hheavy j.castSucc slot hj
    cases w with
    | input i =>
      simp only [violaWireTrees, Cslib.DecisionTree.eval_node, Cslib.DecisionTree.eval_leaf,
        hin i, Cslib.Circuits.Program.trace_input]
      cases x i <;> rfl
    | gate k =>
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp only [violaWireTrees, Fin.lastCases_last, Cslib.Circuits.Program.trace_gateWire,
          Cslib.Circuits.Program.gateFunction_gate_last]
        cases hslot : heavy (Fin.last g) with
        | some slot =>
          simp only [Cslib.DecisionTree.eval_node, Cslib.DecisionTree.eval_leaf]
          have hv := hheavy (Fin.last g) slot hslot
          simp only [Cslib.Circuits.Program.eval_gate_last] at hv
          rw [hv]
          cases line.eval I x (q.eval I x) <;> rfl
        | none =>
          simp only [Cslib.DecisionTree.eval_bind, Cslib.DecisionTree.eval_seqFin,
            Cslib.DecisionTree.eval_leaf]
          have hargs : (fun a ↦ (violaWireTrees I D q (fun j ↦ heavy j.castSucc)
              (line.wires a)).eval mem) = fun a ↦ q.trace I x (line.wires a) :=
            funext fun a ↦ ih (fun j ↦ heavy j.castSucc) hheavy_prev (line.wires a)
          rw [hargs]
          rfl
      · simp only [violaWireTrees, Fin.lastCases_castSucc, Cslib.Circuits.Program.trace_gateWire,
          Cslib.Circuits.Program.gateFunction_gate_castSucc]
        exact ih (fun j' ↦ heavy j'.castSucc) hheavy_prev (.gate j)

private theorem depth_violaWireTrees_le {σ : Cslib.Circuits.Signature} {n r : ℕ}
    (I : Cslib.Circuits.Interpretation σ Bool) (D : ℕ)
    {g : ℕ} (p : Cslib.Circuits.Program σ n g)
    (heavy : Fin g → Option (Fin r))
    (hlight : ∀ k : Fin g, heavy k = none → σ.Arity (p.lines k).op ≤ D)
    (w : Cslib.Circuits.Wire n g) :
    (violaWireTrees I D p heavy w).depth ≤ (max 1 D) ^ (p.wireDepths w) := by
  set B : ℕ := max 1 D
  have hB1 : 1 ≤ B := le_max_left 1 D
  induction p with
  | empty =>
    cases w with
    | input i => simp [violaWireTrees]
    | gate k => exact k.elim0
  | @gate g q line ih =>
    have hlight_prev : ∀ j : Fin g, heavy j.castSucc = none → σ.Arity (q.lines j).op ≤ D := by
      intro j hj
      have := hlight j.castSucc hj
      simpa [Cslib.Circuits.Program.lines_gate_castSucc] using this
    cases w with
    | input i => simp [violaWireTrees]
    | gate k =>
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp only [violaWireTrees, Fin.lastCases_last, Cslib.Circuits.Program.wireDepths_gateWire,
          Cslib.Circuits.Program.depths_gate_last]
        cases hslot : heavy (Fin.last g) with
        | some slot =>
          simp only [Cslib.DecisionTree.depth_node, Cslib.DecisionTree.depth_leaf, max_self,
            Nat.zero_add]
          exact Nat.one_le_pow _ _ hB1
        | none =>
          have harity : σ.Arity line.op ≤ D := by
            have := hlight (Fin.last g) hslot
            simpa [Cslib.Circuits.Program.lines_gate_last] using this
          have hpos : 0 < line.depth q.wireDepths := Cslib.Circuits.Line.depth_pos line q.wireDepths
          set d' : ℕ := line.depth q.wireDepths - 1
          have hd_eq : line.depth q.wireDepths = d' + 1 := by omega
          have harg_d : ∀ a, q.wireDepths (line.wires a) ≤ d' :=
            (Cslib.Circuits.Line.depth_le_add_one_iff line q.wireDepths).mp hd_eq.le
          have hbind := Cslib.DecisionTree.depth_bind_le
            (Cslib.DecisionTree.seqFin fun a ↦
              violaWireTrees I D q (fun j ↦ heavy j.castSucc) (line.wires a))
            (fun vals ↦ .leaf (I line.op vals)) (d := 0) (fun _ ↦ le_rfl)
          have hseq := Cslib.DecisionTree.depth_seqFin_le
            (fun a ↦ violaWireTrees I D q (fun j ↦ heavy j.castSucc) (line.wires a))
            (d := B ^ d') fun a ↦
              (ih (fun j ↦ heavy j.castSucc) hlight_prev (line.wires a)).trans
                (Nat.pow_le_pow_right hB1 (harg_d a))
          rw [hd_eq, pow_succ']
          have hB_ge_a : σ.Arity line.op ≤ B := harity.trans (le_max_right 1 D)
          calc _ ≤ (Cslib.DecisionTree.seqFin fun a ↦
                  violaWireTrees I D q (fun j ↦ heavy j.castSucc) (line.wires a)).depth + 0 := hbind
            _ ≤ σ.Arity line.op * B ^ d' := by simpa using hseq
            _ ≤ B * B ^ d' := Nat.mul_le_mul_right _ hB_ge_a
      · simp only [violaWireTrees, Fin.lastCases_castSucc,
          Cslib.Circuits.Program.wireDepths_gateWire, Cslib.Circuits.Program.depths_gate_castSucc]
        exact ih (fun j' ↦ heavy j'.castSucc) hlight_prev (.gate j)

/-- **Viola's Theorem 2.3 (`thm:viola`, `arbitrary_gates.tex:57-60`, Boolean form)**:
Any circuit `c : Cslib.Circuits.Circuit σ n m` with `w = circuitWireCount c` wires and depth
`d = c.depth` admits, for every `r > 0`, a static `(n + r)`-bit storage map and `m` decision trees
of depth at most `(max 1 (w / r)) ^ d` computing `c.eval I`. -/
public theorem viola_circuit_to_decisionTrees {σ : Cslib.Circuits.Signature} {n m : ℕ}
    (I : Cslib.Circuits.Interpretation σ Bool)
    (c : Cslib.Circuits.Circuit σ n m) {r : ℕ} (hr : 0 < r) :
    ∃ (store : (Fin n → Bool) → (Fin (n + r) → Bool))
      (Q : Fin m → Cslib.DecisionTree (Fin (n + r)) Bool),
      (∀ i, (Q i).depth ≤ (max 1 (circuitWireCount c / r)) ^ c.depth) ∧
      (∀ x i, (Q i).eval (store x) = c.eval I x i) := by
  classical
  set w : ℕ := circuitWireCount c
  set D : ℕ := w / r
  set heavySet : Finset (Fin c.size) :=
    Finset.univ.filter fun k ↦ D < σ.Arity (c.program.lines k).op
  have hheavy_card : heavySet.card ≤ r := by
    have hsum : heavySet.card * (D + 1) ≤ w := by
      calc heavySet.card * (D + 1)
          = ∑ _k ∈ heavySet, (D + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ k ∈ heavySet, σ.Arity (c.program.lines k).op :=
            Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.mp hk).2
        _ ≤ ∑ k : Fin c.size, σ.Arity (c.program.lines k).op :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = w := (circuitWireCount_eq_sum c).symm
    have hlt : w < r * (D + 1) := by
      have := Nat.div_add_mod w r
      have hmod := Nat.mod_lt w hr
      dsimp only [D]
      nlinarith
    have hmul_lt : heavySet.card * (D + 1) < r * (D + 1) := lt_of_le_of_lt hsum hlt
    exact le_of_lt (Nat.lt_of_mul_lt_mul_right hmul_lt)
  let eH : heavySet ≃ Fin heavySet.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe heavySet)
  let heavyFn : Fin c.size → Option (Fin r) := fun k ↦
    if hk : k ∈ heavySet then
      some ⟨(eH ⟨k, hk⟩).1, lt_of_lt_of_le (eH ⟨k, hk⟩).2 hheavy_card⟩
    else none
  let store : (Fin n → Bool) → (Fin (n + r) → Bool) := fun x idx ↦
    if h1 : idx.1 < n then x ⟨idx.1, h1⟩
    else if h2 : idx.1 - n < heavySet.card then
      c.program.eval I x (eH.symm ⟨idx.1 - n, h2⟩).1
    else false
  let Q : Fin m → Cslib.DecisionTree (Fin (n + r)) Bool :=
    fun i ↦ violaWireTrees I D c.program heavyFn (c.outputs i)
  refine ⟨store, Q, ?_, ?_⟩
  · intro i
    have hlight : ∀ k : Fin c.size, heavyFn k = none → σ.Arity (c.program.lines k).op ≤ D := by
      intro k hk
      by_contra hgt
      have hmem : k ∈ heavySet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega⟩
      simp [heavyFn, hmem] at hk
    have hd1 := depth_violaWireTrees_le I D c.program heavyFn hlight (c.outputs i)
    have hd2 : c.program.wireDepths (c.outputs i) ≤ c.depth := c.outputDepths_le_depth i
    exact hd1.trans (Nat.pow_le_pow_right (le_max_left 1 D) hd2)
  · intro x i
    refine eval_violaWireTrees I D c.program heavyFn x (store x) ?_ ?_ (c.outputs i)
    · intro j
      simp [store, j.2]
    · intro k slot hslot
      dsimp only [heavyFn] at hslot
      split_ifs at hslot with hk
      simp only [Option.some.injEq] at hslot
      have hnot : ¬ n + slot.1 < n := by omega
      have hsub : n + slot.1 - n = (eH ⟨k, hk⟩).1 := by
        have := congrArg Fin.val hslot
        dsimp only at this
        omega
      have hlt : n + slot.1 - n < heavySet.card := by rw [hsub]; exact (eH ⟨k, hk⟩).2
      simp only [store, dite_eq_right hnot, dite_eq_left hlt]
      have hidx : (⟨n + slot.1 - n, hlt⟩ : Fin heavySet.card) = eH ⟨k, hk⟩ := Fin.ext hsub
      rw [hidx, Equiv.symm_apply_apply]

/-- **Viola's Theorem 2.3 (`thm:viola`, `arbitrary_gates.tex:57-60`, `StaticCellProbeDS` form)**:
Any circuit `c : Circuit σ n m` with `w = circuitWireCount c` wires and depth `d = c.depth`
admits a `StaticCellProbeDS n m (n + r) ((max 1 (w / r)) ^ d)` computing `c.eval I` on `𝔽₂ⁿ`. -/
public theorem viola_circuit_to_cellProbe {σ : Cslib.Circuits.Signature} {n m : ℕ}
    (I : Cslib.Circuits.Interpretation σ Bool)
    (c : Cslib.Circuits.Circuit σ n m) {r : ℕ} (hr : 0 < r) :
    ∃ ds : StaticCellProbeDS n m (n + r) ((max 1 (circuitWireCount c / r)) ^ c.depth),
      ∀ x i, ds.eval i x = c.eval I (fun j ↦ decide (x j = 1)) i := by
  obtain ⟨store, Q, hdepth, heval⟩ := viola_circuit_to_decisionTrees I c hr
  exact ⟨⟨fun x ↦ store (fun j ↦ decide (x j = 1)), Q, hdepth⟩,
    fun x i ↦ heval (fun j ↦ decide (x j = 1)) i⟩

/-- Exact `(w / r)^d` specialization of **Viola's Theorem 2.3** when `r ≤ circuitWireCount c`. -/
public theorem viola_circuit_to_cellProbe_of_le_wires {σ : Cslib.Circuits.Signature} {n m : ℕ}
    (I : Cslib.Circuits.Interpretation σ Bool)
    (c : Cslib.Circuits.Circuit σ n m) {r : ℕ} (hr : 0 < r) (hrw : r ≤ circuitWireCount c) :
    ∃ ds : StaticCellProbeDS n m (n + r) ((circuitWireCount c / r) ^ c.depth),
      ∀ x i, ds.eval i x = c.eval I (fun j ↦ decide (x j = 1)) i := by
  have h1 : 1 ≤ circuitWireCount c / r := Nat.div_pos hrw hr
  have hmax : max 1 (circuitWireCount c / r) = circuitWireCount c / r := max_eq_right h1
  obtain ⟨ds, hds⟩ := viola_circuit_to_cellProbe I c hr
  exact ⟨⟨ds.preprocess, ds.query, fun i ↦ (ds.depth_le i).trans (by rw [hmax])⟩, hds⟩

/-- Boundary witness for **Theorem (`thm:viola`)**: when `w = 1 < r = 2` and `d = 1` (a 1-wire
identity gate), `(w / r)^d = 0` in `ℕ`, and no `0`-probe `StaticCellProbeDS` can compute a
non-constant output bit (showing that `max 1 (w / r)` is required for `w < r`). -/
public theorem viola_small_wires_boundary_witness :
    ∃ c : Cslib.Circuits.Circuit arbitraryGateSignature 1 1,
      circuitWireCount c = 1 ∧ c.depth = 1 ∧
      ¬ ∃ ds : StaticCellProbeDS 1 1 (1 + 2) ((circuitWireCount c / 2) ^ c.depth),
        ∀ x i, ds.eval i x = c.eval arbitraryGateInterpretation (fun j ↦ decide (x j = 1)) i := by
  let idOp : arbitraryGateSignature.Op := ⟨1, fun v ↦ v 0⟩
  let line : Cslib.Circuits.Line arbitraryGateSignature 1 0 :=
    ⟨idOp, fun _ ↦ .input 0⟩
  let c : Cslib.Circuits.Circuit arbitraryGateSignature 1 1 :=
    ⟨.gate .empty line, fun _ ↦ .gate 0⟩
  have hw : circuitWireCount c = 1 := by
    have h0 : (0 : Fin (0 + 1)) = Fin.last 0 := rfl
    rw [circuitWireCount_eq_sum, Fin.sum_univ_one, h0]
    change arbitraryGateSignature.Arity ((Cslib.Circuits.Program.empty.gate line).lines
      (Fin.last 0)).op = 1
    rw [Cslib.Circuits.Program.lines_gate_last]
    rfl
  have hd : c.depth = 1 := rfl
  refine ⟨c, hw, hd, ?_⟩
  rintro ⟨ds, hds⟩
  have hbound : (circuitWireCount c / 2) ^ c.depth = 0 := by
    rw [hw, hd]; decide
  have h0 : (ds.query 0).depth = 0 := by
    have := ds.depth_le 0
    omega
  cases hq : ds.query 0 with
  | leaf b =>
    have hfalse := hds (fun _ ↦ 0) 0
    have htrue := hds (fun _ ↦ 1) 0
    have hc0 : c.eval arbitraryGateInterpretation (fun _ ↦ decide ((0 : ZMod 2) = 1)) 0 =
        false := rfl
    have hc1 : c.eval arbitraryGateInterpretation (fun _ ↦ decide ((1 : ZMod 2) = 1)) 0 =
        true := rfl
    rw [hc0] at hfalse
    rw [hc1] at htrue
    rw [StaticCellProbeDS.eval_eq_query_eval, hq] at hfalse htrue
    simp only [Cslib.DecisionTree.eval_leaf] at hfalse htrue
    exact Bool.false_ne_true (hfalse.symm.trans htrue)
  | node _ _ _ =>
    rw [hq] at h0
    simp at h0

/-! ### Whole-Tree Compression and Lemma `lem:tight_log_bound` (`arbitrary_gates.tex:63-89`) -/

/-- Reindex a decision tree from `Fin s` into `Fin s'` along `s ≤ s'`. -/
private def padDecisionTree {s s' : ℕ} (h : s ≤ s') :
    Cslib.DecisionTree (Fin s) Bool → Cslib.DecisionTree (Fin s') Bool
  | .leaf b => .leaf b
  | .node c l r => .node ⟨c.1, lt_of_lt_of_le c.2 h⟩ (padDecisionTree h l) (padDecisionTree h r)

private theorem depth_padDecisionTree {s s' : ℕ} (h : s ≤ s')
    (T : Cslib.DecisionTree (Fin s) Bool) :
    (padDecisionTree h T).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | node _ _ _ ihl ihr => simp [padDecisionTree, ihl, ihr]

private theorem eval_padDecisionTree {s s' : ℕ} (h : s ≤ s')
    (T : Cslib.DecisionTree (Fin s) Bool) (u : Fin s → Bool) :
    (padDecisionTree h T).eval (fun k ↦ if hk : k.1 < s then u ⟨k.1, hk⟩ else false) =
      T.eval u := by
  induction T with
  | leaf _ => rfl
  | node c l r ihl ihr =>
    simp only [padDecisionTree, Cslib.DecisionTree.eval_node, dite_eq_left c.2, Fin.eta]
    cases u c <;> [exact ihl; exact ihr]

/-- Whole-tree compression (`arbitrary_gates.tex:72`): Alice sends the ENTIRE padded
`FullDecisionTree s t` (for `t ≤ 0.1 log₂ n`), and Bob always sets `bobFlag = true` and outputs
`T.eval u` deterministically. -/
public noncomputable def wholeTreeCompressedProcess {n m s t : ℕ}
    {S : Finset (Fin n → ZMod 2)} {G : Finset (Fin m → S)}
    (hs : 0 < s) (ds : G → StaticCellProbeDS n m s t) :
    CompressedProcess n m S G (Fin s → Bool) (FullDecisionTree s t) where
  merlin M x := (ds M).preprocess x
  alice M i := FullDecisionTree.ofDecisionTree hs t ((ds M).query i) ((ds M).depth_le i)
  bobFlag _ _ _ _ := true
  bobDetOut _ T u _ := T.eval u

/-- **Remark (`arbitrary_gates.tex:83-89`) & general form of Lemma (`lem:tight_log_bound`)**:
For any advantage `0 < δ ≤ 1` with `2 · log₂(4 / δ) ≤ n / 2`, `n ≥ 16384`, `m` sufficiently large
(`6 · (1.01 n + 1) / ⌊m / 100⌋ ≤ (δ / 4)^2`), space `s ≤ 1.01 n`, and probe bound
`t ≤ 0.1 log₂ n`, strictly more than half of all linear operators `M : Fin m → Fin n → ZMod 2`
(in fact, at least one in every `G` with `|G| ≥ 2^{mn} / 2`) fail to admit an `(s, t)` static
cell-probe data structure with per-bit accuracy `(1 + δ) / 2`. -/
public theorem tight_log_bound_general {n m s t : ℕ} {delta : ℝ}
    (hdelta_pos : 0 < delta)
    (hn : 16384 ≤ n)
    (hdelta_lb : 2 * Real.logb 2 (4 / delta) ≤ (n : ℝ) / 2)
    (hm : 100 ≤ m)
    (hm_delta : 6 * (1.01 * (n : ℝ) + 1) / ((m / 100 : ℕ) : ℝ) ≤ (delta / 4) ^ 2)
    (hs : (s : ℝ) ≤ 1.01 * (n : ℝ))
    (ht : (t : ℝ) ≤ (1 / 10 : ℝ) * Real.logb 2 n)
    (G : Finset (Fin m → (Finset.univ : Finset (Fin n → ZMod 2))))
    (hG_half : ((Finset.univ : Finset (Fin n → ZMod 2)).card ^ m : ℝ) / 2 ≤ G.card) :
    ∃ M ∈ G, ¬ ∃ ds : StaticCellProbeDS n m s t,
      ds.ComputesLinearWithProb (fun i ↦ (M i).1) ((1 + delta) / 2) := by
  classical
  let S : Finset (Fin n → ZMod 2) := Finset.univ
  have hS : S.Nonempty := Finset.univ_nonempty
  have hG : G.Nonempty := by
    rw [← Finset.card_pos]
    have hSpos : (0 : ℝ) < S.card ^ m := pow_pos (by exact_mod_cast hS.card_pos) m
    have hGpos : (0 : ℝ) < G.card := by linarith
    exact_mod_cast hGpos
  by_contra hall
  push Not at hall
  -- Pad space `s` to `s' = max 1 s` so `0 < s'` holds even if `s = 0`.
  set s' : ℕ := max 1 s
  have hs'_pos : 0 < s' := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 s)
  have hs'_le : (s' : ℝ) ≤ 1.01 * (n : ℝ) + 1 := by
    have : s' ≤ s + 1 := by omega
    have : (s' : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast this
    linarith
  let padDS : ∀ M : G, StaticCellProbeDS n m s' t := fun M ↦
    let d0 := (hall M.1 M.2).choose
    { preprocess := fun x k ↦ if hk : k.1 < s then d0.preprocess x ⟨k.1, hk⟩ else false
      query := fun i ↦ padDecisionTree (le_max_right 1 s) (d0.query i)
      depth_le := fun i ↦ by
        rw [depth_padDecisionTree]
        exact d0.depth_le i }
  have hpad_eval (M : G) (i : Fin m) (x : Fin n → ZMod 2) :
      (padDS M).eval i x = (hall M.1 M.2).choose.eval i x :=
    eval_padDecisionTree (le_max_right 1 s) ((hall M.1 M.2).choose.query i)
      ((hall M.1 M.2).choose.preprocess x)
  let P := wholeTreeCompressedProcess (S := S) (G := G) hs'_pos padDS
  set ℓ : ℕ := m / 100
  have hℓ_pos : 0 < ℓ := Nat.div_pos hm (by norm_num)
  have hℓ_lt : ℓ < m := Nat.div_lt_self (by omega) (by norm_num)
  have h100ℓ : 100 * ℓ ≤ m := Nat.mul_div_le m 100
  set gamma : ℝ := Real.logb 2 (4 / delta)
  set beta : ℝ := 3 * (1 + (2 : ℝ) ^ t * (Real.logb 2 s' + 1))
  have hlog_s'_nn : 0 ≤ Real.logb 2 s' :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hs'_pos)
  have hbeta : 2 < beta := by
    have : 0 ≤ (2 : ℝ) ^ t * (Real.logb 2 s' + 1) := by positivity
    linarith
  -- (1) Accuracy `hacc`: since `bobFlag = true`, `P.output` doesn't depend on `r`.
  have hacc : ∀ (M : G) (i : Fin m),
      (1 + delta) / 2 ≤
        ((uniformOfFintype ((Fin n → ZMod 2) × Bool)).toOuterMeasure
          {xr | P.output M xr.1 i xr.2 = decide ((M.1 i).1 ⬝ᵥ xr.1 = 1)}).toReal := by
    intro M i
    have hcomp := (hall M.1 M.2).choose_spec i
    have heq_set :
        ((uniformOfFintype ((Fin n → ZMod 2) × Bool)).toOuterMeasure
          {xr | P.output M xr.1 i xr.2 = decide ((M.1 i).1 ⬝ᵥ xr.1 = 1)}).toReal =
        ((uniformOfFintype (Fin n → ZMod 2)).toOuterMeasure
          {x | (hall M.1 M.2).choose.eval i x = decide ((M.1 i).1 ⬝ᵥ x = 1)}).toReal := by
      rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_bool]
      have hout (r : Bool) : P.output M x i r = (hall M.1 M.2).choose.eval i x := by
        rw [P.output_of_bobFlag_true rfl]
        change (FullDecisionTree.ofDecisionTree hs'_pos t ((padDS M).query i)
          ((padDS M).depth_le i)).eval ((padDS M).preprocess x) = _
        rw [FullDecisionTree.eval_ofDecisionTree]
        exact hpad_eval M i x
      have hu (r : Bool) :
          ((uniformOfFintype ((Fin n → ZMod 2) × Bool)) (x, r)).toReal =
            ((uniformOfFintype (Fin n → ZMod 2)) x).toReal / 2 := by
        rw [uniformOfFintype_apply, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.card_prod, Fintype.card_bool,
          Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev, mul_comm, div_eq_mul_inv]
      by_cases hx : (hall M.1 M.2).choose.eval i x = decide ((M.1 i).1 ⬝ᵥ x = 1)
      · have h1 : (x, true) ∈ {xr : (Fin n → ZMod 2) × Bool |
            P.output M xr.1 i xr.2 = decide ((M.1 i).1 ⬝ᵥ xr.1 = 1)} := by
          simpa [hout true] using hx
        have h2 : (x, false) ∈ {xr : (Fin n → ZMod 2) × Bool |
            P.output M xr.1 i xr.2 = decide ((M.1 i).1 ⬝ᵥ xr.1 = 1)} := by
          simpa [hout false] using hx
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (show x ∈ _ from hx), hu true, hu false]
        ring
      · have h1 : (x, true) ∉ {xr : (Fin n → ZMod 2) × Bool |
            P.output M xr.1 i xr.2 = decide ((M.1 i).1 ⬝ᵥ xr.1 = 1)} := by
          simpa [hout true] using hx
        have h2 : (x, false) ∉ {xr : (Fin n → ZMod 2) × Bool |
            P.output M xr.1 i xr.2 = decide ((M.1 i).1 ⬝ᵥ xr.1 = 1)} := by
          simpa [hout false] using hx
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (show x ∉ _ from hx), add_zero]
    rw [heq_set]
    exact hcomp
  -- (2) Advantage `hadv`: `2 ^ (-gamma + 2) = delta = 2 * ((1 + delta) / 2) - 1`.
  have hadv : (2 : ℝ) ^ (-gamma + 2) ≤ 2 * ((1 + delta) / 2) - 1 := by
    have hpow : (2 : ℝ) ^ (-gamma + 2) = delta := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      norm_num
    linarith
  -- (3) Average KL bound `hS_avg`.
  have hS_avg : Real.logb 2 ((S.card ^ m : ℝ) / G.card) / (m - ℓ : ℝ) +
      (1 + (ℓ : ℝ) / (m - ℓ : ℝ)) * Real.logb 2 (Fintype.card (FullDecisionTree s' t)) ≤
      (3 / 8 : ℝ) * beta := by
    have hG_pos : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
    have hratio_le : (S.card ^ m : ℝ) / G.card ≤ 2 := by rw [div_le_iff₀ hG_pos]; linarith
    have hratio_pos : (0 : ℝ) < (S.card ^ m : ℝ) / G.card :=
      div_pos (pow_pos (by exact_mod_cast hS.card_pos) m) hG_pos
    have hlog_ratio_le : Real.logb 2 ((S.card ^ m : ℝ) / G.card) ≤ 1 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) hratio_pos]; simpa using hratio_le
    have hden_ge1 : (1 : ℝ) ≤ (m - ℓ : ℝ) := by
      have : ℓ + 1 ≤ m := hℓ_lt
      have : (ℓ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    have hterm1 : Real.logb 2 ((S.card ^ m : ℝ) / G.card) / (m - ℓ : ℝ) ≤ 1 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hfrac_le : (ℓ : ℝ) / (m - ℓ : ℝ) ≤ 1 / 99 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have : 100 * (ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast h100ℓ
      linarith
    have hcard_msg : Real.logb 2 (Fintype.card (FullDecisionTree s' t)) ≤
        (2 : ℝ) ^ t * (Real.logb 2 s' + 1) := by
      have hle_nat := FullDecisionTree.card_le_two_mul_pow hs'_pos t
      have hcard_pos : (0 : ℝ) < Fintype.card (FullDecisionTree s' t) := by
        have : Nonempty (FullDecisionTree s' t) :=
          ⟨FullDecisionTree.ofDecisionTree hs'_pos t (.leaf false) (Nat.zero_le t)⟩
        exact_mod_cast Fintype.card_pos
      have hle_r : (Fintype.card (FullDecisionTree s' t) : ℝ) ≤ ((2 * s' : ℕ) : ℝ) ^ (2 ^ t) := by
        exact_mod_cast hle_nat
      refine (Real.logb_le_logb_of_le (by norm_num) hcard_pos hle_r).trans ?_
      rw [Real.logb_pow]
      have hs'_r : (0 : ℝ) < s' := by exact_mod_cast hs'_pos
      push_cast
      rw [Real.logb_mul (by norm_num) hs'_r.ne', Real.logb_self_eq_one (by norm_num)]
      ring_nf; exact le_rfl
    have hmsg_nn : 0 ≤ (2 : ℝ) ^ t * (Real.logb 2 s' + 1) := by positivity
    have hmul : (1 + (ℓ : ℝ) / (m - ℓ : ℝ)) * Real.logb 2 (Fintype.card (FullDecisionTree s' t)) ≤
        (9 / 8 : ℝ) * ((2 : ℝ) ^ t * (Real.logb 2 s' + 1)) := by
      calc _ ≤ (1 + (ℓ : ℝ) / (m - ℓ : ℝ)) * ((2 : ℝ) ^ t * (Real.logb 2 s' + 1)) :=
            mul_le_mul_of_nonneg_left hcard_msg (by positivity)
        _ ≤ (9 / 8 : ℝ) * ((2 : ℝ) ^ t * (Real.logb 2 s' + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) hmsg_nn
    linarith
  -- (4) Average min-entropy bound `hmin`: `2 * gamma + 10 * beta ≤ n`.
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2t_le : (2 : ℝ) ^ t ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ht
    have h2 : (2 : ℝ) ^ ((1 / 10 : ℝ) * Real.logb 2 n) = (n : ℝ) ^ (1 / 10 : ℝ) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    rw [← Real.rpow_natCast, ← h2]
    exact h1
  have hs'_le_2n : (s' : ℝ) ≤ 2 * (n : ℝ) := by
    have : (16384 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlog_s'_le : Real.logb 2 s' + 1 ≤ 22 * (n : ℝ) ^ (1 / 10 : ℝ) := by
    have h1 : Real.logb 2 s' ≤ Real.logb 2 (2 * (n : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hs'_pos) hs'_le_2n
    have h2 : Real.logb 2 (2 * (n : ℝ)) = Real.logb 2 n + 1 := by
      rw [Real.logb_mul (by norm_num) hn_pos.ne', Real.logb_self_eq_one (by norm_num)]; ring
    have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      rw [one_div, Real.log_inv] at h; linarith
    have hlogn_le : Real.logb 2 n ≤ 20 * (n : ℝ) ^ (1 / 10 : ℝ) := by
      rw [Real.logb]
      have h10 : Real.log (n : ℝ) = 10 * Real.log ((n : ℝ) ^ (1 / 10 : ℝ)) := by
        rw [Real.log_rpow hn_pos]; ring
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 10 : ℝ))
      have hlogn_ub : Real.log (n : ℝ) ≤ 10 * (n : ℝ) ^ (1 / 10 : ℝ) := by linarith
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith [Real.rpow_pos_of_pos hn_pos (1 / 10 : ℝ)]
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    linarith
  have h10beta_le : 10 * beta ≤ (n : ℝ) / 2 := by
    have hprod : (2 : ℝ) ^ t * (Real.logb 2 s' + 1) ≤ 22 * (n : ℝ) ^ (1 / 5 : ℝ) := by
      calc (2 : ℝ) ^ t * (Real.logb 2 s' + 1)
          ≤ (n : ℝ) ^ (1 / 10 : ℝ) * (22 * (n : ℝ) ^ (1 / 10 : ℝ)) :=
            mul_le_mul h2t_le hlog_s'_le (by positivity) (by positivity)
        _ = 22 * ((n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ)) := by ring
        _ = 22 * (n : ℝ) ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have h700 : 10 * beta ≤ 700 * (n : ℝ) ^ (1 / 5 : ℝ) := by
      dsimp only [beta]; linarith
    have h1400 : (1400 : ℝ) ≤ (n : ℝ) ^ (4 / 5 : ℝ) := by
      have hpow5 : (1400 : ℝ) ^ (5 : ℕ) ≤ (n : ℝ) ^ (4 : ℕ) := by
        have h16384 : (16384 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16384) h16384 4]
      have h1 := Real.rpow_le_rpow (by positivity) hpow5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1400),
        ← Real.rpow_mul hn_pos.le] at h1
      norm_num at h1
      exact h1
    have hmul : 700 * (n : ℝ) ^ (1 / 5 : ℝ) ≤ ((n : ℝ) ^ (4 / 5 : ℝ) / 2) * (n : ℝ) ^ (1 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hcomb : ((n : ℝ) ^ (4 / 5 : ℝ) / 2) * (n : ℝ) ^ (1 / 5 : ℝ) = (n : ℝ) / 2 := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hn_pos]
      norm_num
    linarith
  -- (5) Correlation bound `hcorr`: `6 * s' / ℓ ≤ 2 ^ (-2 * gamma) = (delta / 4)^2`.
  have hcorr : 6 * Real.logb 2 (Fintype.card (Fin s' → Bool)) / (ℓ : ℝ) ≤
      (2 : ℝ) ^ (-2 * gamma) := by
    have hlogU : Real.logb 2 (Fintype.card (Fin s' → Bool)) = (s' : ℝ) := by
      simp [Real.logb_pow]
    rw [hlogU]
    have hrhs : (2 : ℝ) ^ (-2 * gamma) = (delta / 4) ^ 2 := by
      rw [show (-2 * gamma : ℝ) = -(gamma * 2) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        Real.rpow_two, ← inv_pow, inv_div]
    rw [hrhs]
    have hℓ_pos_r : (0 : ℝ) < ℓ := by exact_mod_cast hℓ_pos
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs'_le (by norm_num : (0 : ℝ) ≤ 6)) hℓ_pos_r.le).trans hm_delta
  have hmin : (n : ℝ) + 2 * gamma ≤ (n : ℝ) + Real.logb 2 S.card - 10 * beta := by
    have hScard : Real.logb 2 (S.card : ℝ) = (n : ℝ) := by
      simp [S, ZMod.card, Real.logb_pow]
    rw [hScard]
    dsimp only [gamma]
    linarith
  exact compressedProcess_impossible hℓ_pos hℓ_lt hS hG P hbeta hacc hadv hS_avg hmin hcorr

/-- **Lemma (`lem:tight_log_bound`, `arbitrary_gates.tex:63-66`)**: For any `n ≥ 16384`,
`m ≥ 10^9 n` (in particular `m = 10^9 n`), space `s ≤ 1.01 n`, and probe bound
`t ≤ 0.1 log₂ n`, strictly more than half of all linear operators `M : 𝔽₂ⁿ → 𝔽₂ᵐ` (at least one
in every family `G` with `|G| ≥ 2^{mn} / 2`) cannot be computed with per-bit accuracy `2 / 3` by
any `(s, t)` static cell-probe data structure. -/
public theorem tight_log_bound {n m s t : ℕ}
    (hn : 16384 ≤ n)
    (hm_ge : 10 ^ 9 * n ≤ m)
    (hs : (s : ℝ) ≤ 1.01 * (n : ℝ))
    (ht : (t : ℝ) ≤ (1 / 10 : ℝ) * Real.logb 2 n)
    (G : Finset (Fin m → (Finset.univ : Finset (Fin n → ZMod 2))))
    (hG_half : ((Finset.univ : Finset (Fin n → ZMod 2)).card ^ m : ℝ) / 2 ≤ G.card) :
    ∃ M ∈ G, ¬ ∃ ds : StaticCellProbeDS n m s t,
      ds.ComputesLinearWithProb (fun i ↦ (M i).1) (2 / 3) := by
  have hdelta_lb : 2 * Real.logb 2 (4 / (1 / 3 : ℝ)) ≤ (n : ℝ) / 2 := by
    have hlog12 : Real.logb 2 (4 / (1 / 3 : ℝ)) ≤ 4 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
      norm_num
    have hn_r : (16384 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hm_100 : 100 ≤ m := by omega
  have hm_delta : 6 * (1.01 * (n : ℝ) + 1) / ((m / 100 : ℕ) : ℝ) ≤ ((1 / 3 : ℝ) / 4) ^ 2 := by
    have hdiv_nat : 10 ^ 7 * n ≤ m / 100 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
    have hdiv_r : (10 ^ 7 : ℝ) * (n : ℝ) ≤ ((m / 100 : ℕ) : ℝ) := by exact_mod_cast hdiv_nat
    have hn_r : (16384 : ℝ) ≤ n := by exact_mod_cast hn
    have hdiv_pos : (0 : ℝ) < ((m / 100 : ℕ) : ℝ) := by linarith
    rw [div_le_iff₀ hdiv_pos]
    nlinarith
  have h23 : ((1 : ℝ) + 1 / 3) / 2 = 2 / 3 := by norm_num
  rw [← h23]
  exact tight_log_bound_general (delta := 1 / 3) (by norm_num) hn hdelta_lb hm_100 hm_delta hs ht
    G hG_half

/-! ### Circuit Wire Lower Bounds (`thm:circuitLB`, `arbitrary_gates.tex:41-53, 83-89`) -/

/-- A Boolean circuit `c` over `arbitraryGateSignature` computes the linear operator `M` with
per-bit accuracy at least `p` over uniform `x ∈ 𝔽₂ⁿ` (`arbitrary_gates.tex:86`). -/
@[expose] public def CircuitComputesLinearWithProb {n m : ℕ}
    (c : Cslib.Circuits.Circuit arbitraryGateSignature n m)
    (M : Fin m → Fin n → ZMod 2) (p : ℝ) : Prop :=
  ∀ i : Fin m,
    p ≤ ((uniformOfFintype (Fin n → ZMod 2)).toOuterMeasure
      {x : Fin n → ZMod 2 |
        c.eval arbitraryGateInterpretation (fun j ↦ decide (x j = 1)) i =
          decide (M i ⬝ᵥ x = 1)}).toReal

/-- Exact computation of a linear operator `M : 𝔽₂ⁿ → 𝔽₂ᵐ` by a circuit over
`arbitraryGateSignature` (`arbitrary_gates.tex:8, 42`). -/
@[expose] public def CircuitComputesLinear {n m : ℕ}
    (c : Cslib.Circuits.Circuit arbitraryGateSignature n m)
    (M : Fin m → Fin n → ZMod 2) : Prop :=
  ∀ (x : Fin n → ZMod 2) (i : Fin m),
    c.eval arbitraryGateInterpretation (fun j ↦ decide (x j = 1)) i =
      decide (M i ⬝ᵥ x = 1)

/-- Exact computation implies per-bit accuracy `p` for every `p ≤ 1`. -/
public theorem CircuitComputesLinear.toWithProb {n m : ℕ}
    {c : Cslib.Circuits.Circuit arbitraryGateSignature n m} {M : Fin m → Fin n → ZMod 2}
    (h : CircuitComputesLinear c M) {p : ℝ} (hp : p ≤ 1) :
    CircuitComputesLinearWithProb c M p := by
  intro i
  have hset : {x : Fin n → ZMod 2 |
      c.eval arbitraryGateInterpretation (fun j ↦ decide (x j = 1)) i =
        decide (M i ⬝ᵥ x = 1)} = Set.univ := by
    ext x; simp [h x i]
  have hone : ((uniformOfFintype (Fin n → ZMod 2)).toOuterMeasure Set.univ).toReal = 1 := by simp
  rw [hset, hone]
  exact hp

/-- A circuit `c` **represents** a linear operator `M : 𝔽₂ⁿ → 𝔽₂ᵐ` (`arbitrary_gates.tex:52`) if
there exists a basis `b` of `𝔽₂ⁿ` on which `c` agrees with `M`. -/
@[expose] public def CircuitRepresentsLinear {n m : ℕ}
    (c : Cslib.Circuits.Circuit arbitraryGateSignature n m)
    (M : Fin m → Fin n → ZMod 2) : Prop :=
  ∃ b : Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2),
    ∀ (k : Fin n) (i : Fin m),
      c.eval arbitraryGateInterpretation (fun j ↦ decide ((b k) j = 1)) i =
        decide (M i ⬝ᵥ b k = 1)

/-- Computing a linear operator implies representing it (on the standard basis of `𝔽₂ⁿ`). -/
public theorem CircuitComputesLinear.represents {n m : ℕ}
    {c : Cslib.Circuits.Circuit arbitraryGateSignature n m} {M : Fin m → Fin n → ZMod 2}
    (h : CircuitComputesLinear c M) : CircuitRepresentsLinear c M :=
  ⟨Module.Basis.ofEquivFun (LinearEquiv.refl (ZMod 2) (Fin n → ZMod 2)), fun _ i ↦ h _ i⟩

/-- **Approximate-circuit wire lower bound (Remark `arbitrary_gates.tex:83-89` & `thm:circuitLB`)**:
For any `n ≥ 16384`, `m ≥ 10^9 n`, and depth bound `d ≥ 1`, strictly more than half of all linear
operators `M : 𝔽₂ⁿ → 𝔽₂ᵐ` (at least one in every `G` with `|G| ≥ 2^{mn} / 2`) cannot be computed
even with `2 / 3` per-bit accuracy by any depth-`≤ d` arbitrary-gate circuit with at most
`(1 / 2000) · n · (log₂ n)^{1 / d}` wires. -/
public theorem circuit_wire_lower_bound_approx {n m d : ℕ}
    (hn : 16384 ≤ n)
    (hm_ge : 10 ^ 9 * n ≤ m)
    (hd : 1 ≤ d)
    (G : Finset (Fin m → (Finset.univ : Finset (Fin n → ZMod 2))))
    (hG_half : ((Finset.univ : Finset (Fin n → ZMod 2)).card ^ m : ℝ) / 2 ≤ G.card) :
    ∃ M ∈ G, ∀ c : Cslib.Circuits.Circuit arbitraryGateSignature n m,
      c.depth ≤ d →
      CircuitComputesLinearWithProb c (fun i ↦ (M i).1) (2 / 3) →
      (1 / 2000 : ℝ) * (n : ℝ) * (Real.logb 2 n) ^ (1 / (d : ℝ)) < (circuitWireCount c : ℝ) := by
  set r : ℕ := n / 100
  have hr_pos : 0 < r := Nat.div_pos (by omega) (by norm_num)
  set t : ℕ := Nat.floor ((1 / 10 : ℝ) * Real.logb 2 n)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge14 : (14 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
    have : (16384 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [show (2 : ℝ) ^ (14 : ℝ) = 16384 by norm_num]
  have ht_le : (t : ℝ) ≤ (1 / 10 : ℝ) * Real.logb 2 n := Nat.floor_le (by linarith)
  have ht_ge1 : 1 ≤ t := Nat.le_floor (by norm_num; linarith)
  have hs_le : ((n + r : ℕ) : ℝ) ≤ 1.01 * (n : ℝ) := by
    have h100r : 100 * r ≤ n := Nat.mul_div_le n 100
    have h100r_r : 100 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast h100r
    push_cast
    linarith
  obtain ⟨M, hMG, hnoDS⟩ := tight_log_bound hn hm_ge hs_le ht_le G hG_half
  refine ⟨M, hMG, fun c hc_depth hc_acc ↦ ?_⟩
  by_contra hw_not_gt
  push Not at hw_not_gt
  obtain ⟨ds₀, hds₀⟩ := viola_circuit_to_cellProbe arbitraryGateInterpretation c hr_pos
  have hdepth_le : (max 1 (circuitWireCount c / r)) ^ c.depth ≤ t := by
    by_cases hcd0 : c.depth = 0
    · simpa [hcd0] using ht_ge1
    · have hcd_pos : 1 ≤ c.depth := Nat.pos_of_ne_zero hcd0
      by_cases hq1 : circuitWireCount c / r ≤ 1
      · have : max 1 (circuitWireCount c / r) = 1 := max_eq_left hq1
        simpa [this] using ht_ge1
      · have hmax_eq : max 1 (circuitWireCount c / r) = circuitWireCount c / r :=
          max_eq_right (by omega)
        rw [hmax_eq]
        refine Nat.le_floor ?_
        have hnr : n ≤ 200 * r := by omega
        have hnr_r : (n : ℝ) / 200 ≤ (r : ℝ) := by
          have : (n : ℝ) ≤ 200 * (r : ℝ) := by exact_mod_cast hnr
          linarith
        have hr_r_pos : (0 : ℝ) < r := by exact_mod_cast hr_pos
        have hbase : ((circuitWireCount c / r : ℕ) : ℝ) ≤
            (1 / 10 : ℝ) * (Real.logb 2 n) ^ (1 / (d : ℝ)) := by
          calc ((circuitWireCount c / r : ℕ) : ℝ)
              ≤ (circuitWireCount c : ℝ) / (r : ℝ) := Nat.cast_div_le
            _ ≤ ((1 / 2000 : ℝ) * (n : ℝ) * (Real.logb 2 n) ^ (1 / (d : ℝ))) / ((n : ℝ) / 200) :=
                div_le_div₀ (by positivity) hw_not_gt (by positivity) hnr_r
            _ = (1 / 10 : ℝ) * (Real.logb 2 n) ^ (1 / (d : ℝ)) := by
                field_simp [hn_pos.ne']
                ring
        have hpow_le : ((circuitWireCount c / r : ℕ) : ℝ) ^ c.depth ≤
            ((1 / 10 : ℝ) * (Real.logb 2 n) ^ (1 / (d : ℝ))) ^ c.depth :=
          pow_le_pow_left₀ (by positivity) hbase c.depth
        rw [mul_pow] at hpow_le
        have h10_le : (1 / 10 : ℝ) ^ c.depth ≤ 1 / 10 := by
          simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 10)
            (by norm_num : (1 / 10 : ℝ) ≤ 1) hcd_pos
        have hd_pos_r : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
        have hlog_pow_le : ((Real.logb 2 n) ^ (1 / (d : ℝ))) ^ c.depth ≤ Real.logb 2 n := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          calc (Real.logb 2 n) ^ (1 / (d : ℝ) * (c.depth : ℝ))
              ≤ (Real.logb 2 n) ^ (1 : ℝ) := by
                refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
                have hcd_le_d : (c.depth : ℝ) ≤ d := by exact_mod_cast hc_depth
                rw [one_div_mul_eq_div, div_le_one hd_pos_r]
                exact hcd_le_d
            _ = Real.logb 2 n := Real.rpow_one _
        push_cast
        exact hpow_le.trans (mul_le_mul h10_le hlog_pow_le (by positivity) (by norm_num))
  let ds : StaticCellProbeDS n m (n + r) t :=
    { preprocess := ds₀.preprocess
      query := ds₀.query
      depth_le := fun i ↦ (ds₀.depth_le i).trans hdepth_le }
  apply hnoDS
  refine ⟨ds, fun i ↦ ?_⟩
  have hset : {x : Fin n → ZMod 2 | ds.eval i x = decide ((M i).1 ⬝ᵥ x = 1)} =
      {x : Fin n → ZMod 2 |
        c.eval arbitraryGateInterpretation (fun j ↦ decide (x j = 1)) i =
          decide ((M i).1 ⬝ᵥ x = 1)} := by
    ext x
    change (ds₀.eval i x = decide ((M i).1 ⬝ᵥ x = 1)) ↔ _
    rw [hds₀ x i]
    rfl
  rw [hset]
  exact hc_acc i

/-- **Theorem (`thm:circuitLB`, `arbitrary_gates.tex:41-46`)**: For any `n ≥ 16384`, `m ≥ 10^9 n`
(in particular `m = 10^9 n`), and depth bound `d ≥ 1`, strictly more than half of all linear
operators `M : 𝔽₂ⁿ → 𝔽₂ᵐ` (at least one in every `G` with `|G| ≥ 2^{mn} / 2`) require strictly
more than `(1 / 2000) · n · (log₂ n)^{1 / d}` wires when computed by any depth-`≤ d` circuit with
unbounded fan-in arbitrary gates. -/
public theorem circuit_wire_lower_bound {n m d : ℕ}
    (hn : 16384 ≤ n)
    (hm_ge : 10 ^ 9 * n ≤ m)
    (hd : 1 ≤ d)
    (G : Finset (Fin m → (Finset.univ : Finset (Fin n → ZMod 2))))
    (hG_half : ((Finset.univ : Finset (Fin n → ZMod 2)).card ^ m : ℝ) / 2 ≤ G.card) :
    ∃ M ∈ G, ∀ c : Cslib.Circuits.Circuit arbitraryGateSignature n m,
      c.depth ≤ d →
      CircuitComputesLinear c (fun i ↦ (M i).1) →
      (1 / 2000 : ℝ) * (n : ℝ) * (Real.logb 2 n) ^ (1 / (d : ℝ)) < (circuitWireCount c : ℝ) := by
  obtain ⟨M, hMG, hM⟩ := circuit_wire_lower_bound_approx hn hm_ge hd G hG_half
  exact ⟨M, hMG, fun c hc_depth hc_comp ↦ hM c hc_depth (hc_comp.toWithProb (by norm_num))⟩

/-! ### Non-Vacuity Witnesses on Non-Degenerate Intended-Domain Objects -/

/-- Non-vacuity witness for `StaticCellProbeDS`: the `2 × 2` identity operator over `𝔽₂`
(with distinct rows) is computed exactly in space `2` and `1 ≤ 2` probes. -/
public theorem nonvacuity_staticCellProbeDS :
    ∃ (M : Fin 2 → Fin 2 → ZMod 2) (ds : StaticCellProbeDS 2 2 2 2),
      M 0 ≠ M 1 ∧ ds.ComputesLinear M := by
  let M : Fin 2 → Fin 2 → ZMod 2 := fun i j ↦ if i = j then 1 else 0
  let ds : StaticCellProbeDS 2 2 2 2 :=
    { preprocess := fun x k ↦ decide (x k = 1)
      query := fun i ↦ .node i (.leaf false) (.leaf true)
      depth_le := fun _ ↦ by simp }
  refine ⟨M, ds, ?_, fun i x ↦ ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [M] at h0
  · have hdot : M i ⬝ᵥ x = x i := by
      fin_cases i <;> simp [M, dotProduct]
    rw [hdot, StaticCellProbeDS.eval_eq_query_eval]
    simp only [ds, Cslib.DecisionTree.eval_node]
    cases decide (x i = 1) <;> rfl

/-- Non-vacuity witness for `DynamicMultiphaseDS`: a concrete `6`-cell dynamic data structure
solving the `2 × 2` Multiphase Problem in `t_u = 2` update probes per bit and `t_q = 4` query
probes, with nontrivial preprocessing distinguishing the identity and zero matrices. -/
public theorem nonvacuity_dynamicMultiphaseDS :
    ∃ ds : DynamicMultiphaseDS 2 2 6 2 4,
      ds.preprocess (fun i j ↦ if i = j then 1 else 0) ≠ ds.preprocess (fun _ _ ↦ 0) := by
  let bitOf : ZMod 2 → Fin 2 := fun z ↦ if z = 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let ds : DynamicMultiphaseDS 2 2 6 2 4 :=
    { preprocess := fun M c ↦ match c.1 with
        | 0 => bitOf (M 0 0)
        | 1 => bitOf (M 0 1)
        | 2 => bitOf (M 1 0)
        | 3 => bitOf (M 1 1)
        | _ => ⟨0, by decide⟩
      update := fun x ↦
        .liftBind (.write ⟨4, by decide⟩ (bitOf (x 0))) fun _ ↦
          .liftBind (.write ⟨5, by decide⟩ (bitOf (x 1))) fun _ ↦ .pure PUnit.unit
      update_probes_le := fun _ _ ↦ by
        simp [Cslib.CellProbe.ProbeTree.probes]
      query := fun i ↦
        let c0 : Fin 6 := if i = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
        let c1 : Fin 6 := if i = 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
        .liftBind (.read c0) fun a0 ↦
          .liftBind (.read c1) fun a1 ↦
            .liftBind (.read ⟨4, by decide⟩) fun b0 ↦
              .liftBind (.read ⟨5, by decide⟩) fun b1 ↦
                .pure (decide ((a0.1 * b0.1 + a1.1 * b1.1) % 2 = 1))
      query_depth_le := fun i ↦ by
        fin_cases i <;> decide
      correct := fun M x i ↦ by
        have hZ (z : ZMod 2) : z = 0 ∨ z = 1 := by
          fin_cases z
          · left; rfl
          · right; rfl
        fin_cases i
        · rcases hZ (M 0 0) with h0 | h0 <;> rcases hZ (M 0 1) with h1 | h1 <;>
            rcases hZ (x 0) with hx0 | hx0 <;> rcases hZ (x 1) with hx1 | hx1 <;>
            simp [Cslib.CellProbe.ProbeTree.nextMem, Cslib.CellProbe.ProbeTree.run,
              Function.update, bitOf, dotProduct, Fin.sum_univ_two, h0, h1, hx0, hx1]
        · rcases hZ (M 1 0) with h0 | h0 <;> rcases hZ (M 1 1) with h1 | h1 <;>
            rcases hZ (x 0) with hx0 | hx0 <;> rcases hZ (x 1) with hx1 | hx1 <;>
            simp [Cslib.CellProbe.ProbeTree.nextMem, Cslib.CellProbe.ProbeTree.run,
              Function.update, bitOf, dotProduct, Fin.sum_univ_two, h0, h1, hx0, hx1] }
  refine ⟨ds, fun h ↦ ?_⟩
  have h0 := congrFun h ⟨0, by decide⟩
  simp [ds, bitOf] at h0

/-- Non-vacuity witness for `MultiphaseNOFProcess`: a concrete `1`-round NOF protocol computing
every `2 × 2` linear operator over `𝔽₂`. -/
public theorem nonvacuity_multiphaseNOFProcess :
    ∃ P : MultiphaseNOFProcess 2 2 (Fin 2 → Bool) (Fin 2 → ZMod 2),
      P.ComputesOn 1 Set.univ := by
  let P : MultiphaseNOFProcess 2 2 (Fin 2 → Bool) (Fin 2 → ZMod 2) :=
    { merlin := fun _ x k ↦ decide (x k = 1)
      aliceSend := fun M i _ _ ↦ M i
      bobReply := fun _ _ u _ msgs ↦
        decide ((msgs 0) ⬝ᵥ (fun k ↦ if u k then (1 : ZMod 2) else 0) = 1)
      aliceOut := fun _ _ t bits ↦ if h : 0 < t then bits ⟨0, h⟩ else false }
  refine ⟨P, fun M _ i x ↦ ?_⟩
  have hZ (z : ZMod 2) : z = 0 ∨ z = 1 := by
    fin_cases z
    · left; rfl
    · right; rfl
  rcases hZ (x 0) with hx0 | hx0 <;> rcases hZ (x 1) with hx1 | hx1 <;>
    simp [P, MultiphaseNOFProcess.eval_eq_aliceOut, MultiphaseNOFProcess.runTranscript_succ,
      MultiphaseNOFProcess.runTranscript_zero, Fin.snoc, dotProduct, hx0, hx1]

/-- Non-vacuity witness for `arbitraryGateSignature` circuits: a depth-`1`, `2`-wire circuit
computing (and hence representing) the `2 × 2` identity operator over `𝔽₂`. -/
public theorem nonvacuity_arbitraryGateCircuit :
    ∃ (M : Fin 2 → Fin 2 → ZMod 2) (c : Cslib.Circuits.Circuit arbitraryGateSignature 2 2),
      M 0 ≠ M 1 ∧ c.depth = 1 ∧ circuitWireCount c = 2 ∧
        CircuitComputesLinear c M ∧ CircuitRepresentsLinear c M := by
  let idOp : arbitraryGateSignature.Op := ⟨1, fun v ↦ v 0⟩
  let line0 : Cslib.Circuits.Line arbitraryGateSignature 2 0 := ⟨idOp, fun _ ↦ .input 0⟩
  let line1 : Cslib.Circuits.Line arbitraryGateSignature 2 1 := ⟨idOp, fun _ ↦ .input 1⟩
  let c : Cslib.Circuits.Circuit arbitraryGateSignature 2 2 :=
    ⟨.gate (.gate .empty line0) line1, fun i ↦ if i = 0 then .gate 0 else .gate 1⟩
  let M : Fin 2 → Fin 2 → ZMod 2 := fun i j ↦ if i = j then 1 else 0
  have hcomp : CircuitComputesLinear c M := fun x i ↦ by
    have hdot : M i ⬝ᵥ x = x i := by
      fin_cases i <;> simp [M, dotProduct]
    rw [hdot]
    fin_cases i <;> rfl
  refine ⟨M, c, ?_, rfl, ?_, hcomp, hcomp.represents⟩
  · intro h
    have h0 := congrFun h 0
    simp [M] at h0
  · have h0 : (0 : Fin (0 + 1 + 1)) = (Fin.last 0).castSucc := rfl
    have h1 : (1 : Fin (0 + 1 + 1)) = Fin.last 1 := rfl
    rw [circuitWireCount_eq_sum, Fin.sum_univ_two]
    change arbitraryGateSignature.Arity
        (((Cslib.Circuits.Program.empty.gate line0).gate line1).lines 0).op +
      arbitraryGateSignature.Arity
        (((Cslib.Circuits.Program.empty.gate line0).gate line1).lines 1).op = 2
    rw [h0, h1, Cslib.Circuits.Program.lines_gate_castSucc,
      Cslib.Circuits.Program.lines_gate_last, Cslib.Circuits.Program.lines_gate_last]
    rfl

/-- Non-vacuity witness for `invAckermannLambda`: `λ₁(16) = 4`, `λ₂(16) = 4`, and `λ₃(16) = 3`. -/
public theorem nonvacuity_invAckermannLambda :
    invAckermannLambda 1 16 = 4 ∧ invAckermannLambda 2 16 = 4 ∧
      invAckermannLambda 3 16 = 3 := by
  have hsq16 : Nat.sqrt 16 = 4 := Nat.sqrt_eq 4
  have hsq4 : Nat.sqrt 4 = 2 := Nat.sqrt_eq 2
  have hsq2 : Nat.sqrt 2 = 1 := by
    have hlt : Nat.sqrt 2 < 2 := Nat.sqrt_lt'.mpr (by norm_num)
    have hge : 1 ≤ Nat.sqrt 2 := Nat.le_sqrt.mpr (by norm_num)
    omega
  have hclog16 : Nat.clog 2 16 = 4 := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
    exact Nat.clog_pow 2 4 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [invAckermannLambda_one, hsq16]
  · rw [invAckermannLambda_two, hclog16]
  · rw [invAckermannLambda_add_three, iterToOne_eq_aux,
      iterToOneAux_succ_of_gt_one _ 15 16 (by omega), invAckermannLambda_one, hsq16,
      iterToOneAux_succ_of_gt_one _ 14 4 (by omega), invAckermannLambda_one, hsq4,
      iterToOneAux_succ_of_gt_one _ 13 2 (by omega), invAckermannLambda_one, hsq2,
      iterToOneAux_succ_of_le_one _ 12 1 (by omega)]

end Papers.arxiv_2509_02730
