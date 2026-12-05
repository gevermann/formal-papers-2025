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

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Composition
public import Cslib.Computability.Circuit.Simulation
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Basis
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Complexity
public import CslibFrontier.Computability.Circuit.Pebbling
public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.ZMod.Defs
import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# XOR-AND Graphs, Multiplicative Depth, Multiplicative Complexity, and HE Cost

This module formalizes the Boolean FHE circuit model and cost metrics from Sections 1, 2.1, and 4.1
of Julien de Castelnau, Mingfei Yu, and Giovanni De Micheli, *Cut Tracing with E-Graphs for Boolean
FHE Circuit Synthesis* (`arXiv:2506.12883`).

## Main definitions

* `Papers.arxiv_2506_12883.XAG`: XOR-AND graphs represented on the canonical Zhegalkin Boolean
  circuit carrier `Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Zhegalkin.signature n m`.
* `Papers.arxiv_2506_12883.zmod2Interpretation`, `boolToZMod2Hom`, `zmod2ToBoolHom`:
  equivalence between mod-2 homomorphic arithmetic circuits (`ZMod 2` addition and multiplication)
  and Boolean XAGs (Section 1).
* `Papers.arxiv_2506_12883.faninDigraph`, `IsPrimaryInput`, `IsPrimaryOutput`:
  fanin directed graph, primary inputs `PI`, and primary outputs `PO` (Section 2.1).
* `Papers.arxiv_2506_12883.wireAndWeight`, `wireMD`, `circuitMD`, `circuitMC`, `heCost`:
  multiplication indicator `d(v)`, multiplicative depth `MD(v)` and `MD`, multiplicative
  complexity `MC`, and homomorphic evaluation cost `MD² × MC` (Sections 2.1 and 4.1).

## Main results

* `Papers.arxiv_2506_12883.eval_zmod2_eq_bool` and `eval_bool_eq_zmod2`:
  isomorphism between `ZMod 2` FHE circuits and Boolean XAGs.
* `Papers.arxiv_2506_12883.wireMD_eq_max_fanin` and `circuitMD_eq_sup_outputs`:
  recursive characterization of `MD(v)` and circuit `MD` matching Section 2.1.
* `Papers.arxiv_2506_12883.pathAndCount_le_wireMD` and
  `exists_dipath_pathAndCount_eq_wireMD`: path characterization of multiplicative depth.
* `Papers.arxiv_2506_12883.circuitMC_eq_card_wires` and `circuitMD_le_circuitMC`:
  cardinality characterization of `MC` and `MD ≤ MC`.
* `Papers.arxiv_2506_12883.circuitMD_append` and `circuitMC_append`:
  composition laws for parallel XAG circuits.
-/

public section

namespace Papers.arxiv_2506_12883

open Cslib.Circuits
open Cslib.Circuits.Boolean

/-! ### Section 1: XAGs and Boolean / `ZMod 2` Equivalence -/

/-- An XOR-AND graph (XAG) with `n` primary inputs and `m` primary outputs, represented on the
canonical Zhegalkin Boolean circuit carrier `{1, ⊕, ∧}`. Constant `1` allows free negation
`¬x = x ⊕ 1` (dashed edges in Figure 2). -/
public abbrev XAG (n m : ℕ) : Type :=
  Circuit Zhegalkin.signature n m

/-- Homomorphic arithmetic interpretation of an XAG over `ZMod 2` (plaintext modulus `p = 2`,
where `+` is homomorphic addition and `*` is homomorphic multiplication). -/
@[expose] def zmod2Interpretation : Interpretation Zhegalkin.signature (ZMod 2)
  | .one, _ => 1
  | .xor, x => x 0 + x 1
  | .and, x => x 0 * x 1

/-- Map `Bool → ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
@[expose] def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- `boolToZMod2` sends `false` to `0`. -/
@[simp] theorem boolToZMod2_false : boolToZMod2 false = 0 := rfl

/-- `boolToZMod2` sends `true` to `1`. -/
@[simp] theorem boolToZMod2_true : boolToZMod2 true = 1 := rfl

/-- Map `ZMod 2 → Bool` sending `0 ↦ false` and `1 ↦ true`. -/
@[expose] def zmod2ToBool (z : ZMod 2) : Bool :=
  decide (z = 1)

/-- Circuit-interpretation homomorphism from Boolean XAG semantics to `ZMod 2` FHE semantics. -/
def boolToZMod2Hom : Homomorphism Zhegalkin.interpretation zmod2Interpretation where
  map := boolToZMod2
  homomorphic op args := by
    cases op with
    | one => rfl
    | xor =>
      change boolToZMod2 (args 0 ^^ args 1) = boolToZMod2 (args 0) + boolToZMod2 (args 1)
      cases args 0 <;> cases args 1 <;> decide
    | and =>
      change boolToZMod2 (args 0 && args 1) = boolToZMod2 (args 0) * boolToZMod2 (args 1)
      cases args 0 <;> cases args 1 <;> decide

/-- Circuit-interpretation homomorphism from `ZMod 2` FHE semantics to Boolean XAG semantics. -/
def zmod2ToBoolHom : Homomorphism zmod2Interpretation Zhegalkin.interpretation where
  map := zmod2ToBool
  homomorphic op args := by
    cases op with
    | one => rfl
    | xor =>
      change zmod2ToBool (args 0 + args 1) = (zmod2ToBool (args 0) ^^ zmod2ToBool (args 1))
      generalize args 0 = a; generalize args 1 = b
      fin_cases a <;> fin_cases b <;> decide
    | and =>
      change zmod2ToBool (args 0 * args 1) = (zmod2ToBool (args 0) && zmod2ToBool (args 1))
      generalize args 0 = a; generalize args 1 = b
      fin_cases a <;> fin_cases b <;> decide

/-- Evaluating an XAG over `ZMod 2` agrees with Boolean evaluation via `boolToZMod2` (Section 1). -/
theorem eval_zmod2_eq_bool {n m : ℕ} (c : XAG n m) (x : Fin n → Bool) :
    c.eval zmod2Interpretation (boolToZMod2 ∘ x) =
      boolToZMod2 ∘ c.eval Zhegalkin.interpretation x :=
  (c.map_eval boolToZMod2Hom x).symm

/-- Evaluating a `ZMod 2` FHE circuit agrees with Boolean XAG evaluation via `zmod2ToBool`
(Section 1). -/
theorem eval_bool_eq_zmod2 {n m : ℕ} (c : XAG n m) (x : Fin n → ZMod 2) :
    c.eval Zhegalkin.interpretation (zmod2ToBool ∘ x) =
      zmod2ToBool ∘ c.eval zmod2Interpretation x :=
  (c.map_eval zmod2ToBoolHom x).symm

/-- Evaluating output `o` of a circuit reads wire `c.outputs o` from its program trace. -/
theorem eval_output_eq_trace {σ : Signature} {U : Type*} {n m : ℕ} (c : Circuit σ n m)
    (I : Interpretation σ U) (x : Fin n → U) (o : Fin m) :
    c.eval I x o = c.program.trace I x (c.outputs o) :=
  rfl

/-! ### Section 2.1: Fanin Digraph, Primary Inputs, and Primary Outputs -/

/-- The fanin directed graph of a straight-line program: an edge `(v, u)` denotes that `u` is a
fanin wire of gate `v` (Section 2.1), reversing the dataflow edge direction of `Program.dag`. -/
def faninDigraph {σ : Signature} {n g : ℕ} (p : Program σ n g) : Digraph (Wire n g) where
  Adj v u := p.dag.Adj u v

/-- Adjacency characterization of `faninDigraph`: `(v, u)` is an edge iff `v` is a gate reading
wire `u`. -/
theorem faninDigraph_adj_iff {σ : Signature} {n g : ℕ} {p : Program σ n g} {v u : Wire n g} :
    (faninDigraph p).Adj v u ↔
      ∃ (j : Fin g) (k : Fin (σ.Arity (p.lines j).op)),
        v = .gate j ∧ (p.lines j).wires k = u :=
  Program.dag_adj

/-- Adjacency from a gate wire in `faninDigraph`: `(gate j, u)` is an edge iff `u` is one of the
argument wires of gate `j`. -/
theorem faninDigraph_adj_gate_iff {σ : Signature} {n g : ℕ} {p : Program σ n g}
    {j : Fin g} {u : Wire n g} :
    (faninDigraph p).Adj (.gate j) u ↔ ∃ k, (p.lines j).wires k = u :=
  Program.dag_adj_gate

/-- Input wires have no outgoing fanin edges in `faninDigraph`. -/
theorem not_faninDigraph_adj_input {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (i : Fin n) (u : Wire n g) : ¬(faninDigraph p).Adj (.input i) u :=
  Program.not_dag_adj_input p u i

/-- Decidability of adjacency in `faninDigraph`. -/
instance instDecidableRelFaninDigraph {σ : Signature} {n g : ℕ} (p : Program σ n g) :
    DecidableRel (faninDigraph p).Adj := by
  intro v u
  cases v with
  | input i => exact isFalse (not_faninDigraph_adj_input p i u)
  | gate j =>
    exact decidable_of_iff (∃ k, (p.lines j).wires k = u) faninDigraph_adj_gate_iff.symm

/-- Every gate-to-gate fanin edge strictly decreases the topological gate index. -/
theorem gate_lt_of_faninDigraph_adj {σ : Signature} {n g : ℕ} {p : Program σ n g}
    {k j : Fin g} (h : (faninDigraph p).Adj (.gate k) (.gate j)) : j < k := by
  obtain ⟨s, hs⟩ := faninDigraph_adj_gate_iff.mp h
  exact p.lt_of_lines_wires_eq_gate k s j hs

/-- Topological rank of a wire: `0` for primary inputs and `j + 1` for gate `j`. -/
@[expose] def wireRank {n g : ℕ} : Wire n g → ℕ
  | .input _ => 0
  | .gate j => j.val + 1

/-- Input wires have topological rank `0`. -/
theorem wireRank_input {n g : ℕ} (i : Fin n) :
    wireRank (Wire.input i : Wire n g) = 0 := rfl

/-- Gate wire `j` has topological rank `j.val + 1`. -/
theorem wireRank_gate {n g : ℕ} (j : Fin g) :
    wireRank (Wire.gate j : Wire n g) = j.val + 1 := rfl

/-- Every edge of `faninDigraph p` strictly decreases `wireRank`, certifying acyclicity. -/
theorem wireRank_lt_of_faninDigraph_adj {σ : Signature} {n g : ℕ} {p : Program σ n g}
    {v u : Wire n g} (h : (faninDigraph p).Adj v u) : wireRank u < wireRank v := by
  obtain ⟨j, k, rfl, hk⟩ := faninDigraph_adj_iff.mp h
  cases u with
  | input i => simp [wireRank]
  | gate m =>
    have hlt := p.lt_of_lines_wires_eq_gate j k m hk
    simp only [wireRank]
    omega

/-- `faninDigraph p` is acyclic: there is no nontrivial directed closed path from a node to
itself. -/
theorem faninDigraph_acyclic {σ : Signature} {n g : ℕ} (p : Program σ n g)
    {v : Wire n g} {q : List (Wire n g)} (hq : (faninDigraph p).IsDipath v v q) :
    q = [v] := by
  rcases q with _ | ⟨a, rest⟩
  · simp [Digraph.IsDipath] at hq
  · rcases hq with ⟨hnodup, hhead, hlast, hchain⟩
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil => rfl
    | cons b tail =>
      exfalso
      have hmem : a ∈ b :: tail := by
        have hlast' : (b :: tail).getLast? = some a := by
          simpa [List.getLast?_cons_cons] using hlast
        exact List.mem_of_getLast? hlast'
      exact (List.nodup_cons.mp hnodup).1 hmem

/-- Primary inputs `PI = { v ∈ V | ∀ v_i, (v, v_i) ∉ E }` (Section 2.1). -/
def IsPrimaryInput {σ : Signature} {n g : ℕ} (p : Program σ n g) (v : Wire n g) : Prop :=
  ∀ u, ¬(faninDigraph p).Adj v u

/-- Characterization of `IsPrimaryInput`. -/
theorem isPrimaryInput_iff {σ : Signature} {n g : ℕ} {p : Program σ n g} {v : Wire n g} :
    IsPrimaryInput p v ↔ ∀ u, ¬(faninDigraph p).Adj v u :=
  Iff.rfl

/-- Primary outputs `PO = { v ∈ V | ∀ v_o, (v_o, v) ∉ E }` (Section 2.1). -/
def IsPrimaryOutput {σ : Signature} {n g : ℕ} (p : Program σ n g) (v : Wire n g) : Prop :=
  ∀ u, ¬(faninDigraph p).Adj u v

/-- Characterization of `IsPrimaryOutput`. -/
theorem isPrimaryOutput_iff {σ : Signature} {n g : ℕ} {p : Program σ n g} {v : Wire n g} :
    IsPrimaryOutput p v ↔ ∀ u, ¬(faninDigraph p).Adj u v :=
  Iff.rfl

/-- Every input wire is a primary input. -/
theorem isPrimaryInput_input {σ : Signature} {n g : ℕ} (p : Program σ n g) (i : Fin n) :
    IsPrimaryInput p (.input i) :=
  not_faninDigraph_adj_input p i

/-- In a program where every gate has positive arity (such as a pure `{∧, ⊕}` XAG), the primary
inputs `PI` are precisely the input wires. -/
theorem isPrimaryInput_iff_isInput_of_pos_arity {σ : Signature} {n g : ℕ} {p : Program σ n g}
    (hpos : ∀ j : Fin g, 0 < σ.Arity (p.lines j).op) (v : Wire n g) :
    IsPrimaryInput p v ↔ ∃ i : Fin n, v = .input i := by
  constructor
  · intro hv
    cases v with
    | input i => exact ⟨i, rfl⟩
    | gate j =>
      exfalso
      let k0 : Fin (σ.Arity (p.lines j).op) := ⟨0, hpos j⟩
      exact hv ((p.lines j).wires k0) (faninDigraph_adj_gate_iff.mpr ⟨k0, rfl⟩)
  · rintro ⟨i, rfl⟩
    exact isPrimaryInput_input p i

/-! ### Section 2.1: Multiplication Weight, Multiplicative Depth, and Multiplicative Complexity -/

/-- Helper lemma expressing `Fin.foldl` with `max` as a `Finset.sup`. -/
private theorem fin_foldl_max_eq_sup {k : ℕ} (f : Fin k → ℕ) (init : ℕ) :
    Fin.foldl k (fun d i => max d (f i)) init = max init (Finset.univ.sup f) := by
  induction k generalizing init with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ, ih, Fin.univ_succ, Finset.sup_cons, Finset.sup_map, Nat.max_assoc]
    rfl

/-- Multiplication indicator `d(v)` of a wire: `1` if `v` is an `.and` gate and `0` otherwise
(Section 2.1). -/
@[expose] def wireAndWeight {n g : ℕ} (p : Program Zhegalkin.signature n g) : Wire n g → ℕ
  | .input _ => 0
  | .gate j => Zhegalkin.andCost (p.lines j).op

/-- Input wires have multiplication weight `0`. -/
@[simp] theorem wireAndWeight_input {n g : ℕ} (p : Program Zhegalkin.signature n g) (i : Fin n) :
    wireAndWeight p (.input i) = 0 := rfl

/-- Gate wires have multiplication weight `Zhegalkin.andCost (p.lines j).op`. -/
@[simp] theorem wireAndWeight_gate {n g : ℕ} (p : Program Zhegalkin.signature n g) (j : Fin g) :
    wireAndWeight p (.gate j) = Zhegalkin.andCost (p.lines j).op := rfl

/-- Multiplicative depth of a single gate line given the multiplicative depths of its fanins. -/
@[expose] def lineMulDepth {n g : ℕ} (line : Line Zhegalkin.signature n g)
    (md : Wire n g → ℕ) : ℕ :=
  Zhegalkin.andCost line.op +
    Fin.foldl (Zhegalkin.signature.Arity line.op) (fun d k => max d (md (line.wires k))) 0

/-- Multiplicative depth of every gate in a Zhegalkin program. -/
@[expose] def programGateMD {n : ℕ} : {g : ℕ} → Program Zhegalkin.signature n g → Fin g → ℕ
  | 0, .empty => Fin.elim0
  | _ + 1, .gate p line =>
    let prior := programGateMD p
    let wmd := Wire.elim (fun _ => 0) prior
    Fin.lastCases (lineMulDepth line wmd) prior

/-- Multiplicative depth `MD(v)` of every wire `v` in a Zhegalkin program (Section 2.1). -/
@[expose] def wireMD {n g : ℕ} (p : Program Zhegalkin.signature n g) : Wire n g → ℕ :=
  Wire.elim (fun _ => 0) (programGateMD p)

/-- Multiplicative depth `MD = max_{v ∈ PO} MD(v)` of an XAG circuit (Section 2.1). -/
@[expose] def circuitMD {n m : ℕ} (c : XAG n m) : ℕ :=
  Fin.foldl m (fun d k => max d (wireMD c.program (c.outputs k))) 0

/-- Multiplicative complexity `MC = |{v ∈ V | d(v) = 1}|` of an XAG circuit, directly reusing
`Cslib.Circuits.Program.cost` and `Cslib.Circuits.Boolean.Zhegalkin.andCost` (Section 2.1). -/
@[expose] def circuitMC {n m : ℕ} (c : XAG n m) : ℕ :=
  c.program.cost Zhegalkin.andCost

/-- `circuitMC c` equals the `.and`-cost of `c.program`. -/
theorem circuitMC_eq_program_cost {n m : ℕ} (c : XAG n m) :
    circuitMC c = c.program.cost Zhegalkin.andCost := rfl

/-- Homomorphic evaluation cost `HE(N) = MD(N)² × MC(N)` (Section 4.1). -/
@[expose] def heCost {n m : ℕ} (c : XAG n m) : ℕ :=
  circuitMD c ^ 2 * circuitMC c

/-- Formula expressing `heCost c` as `circuitMD c ^ 2 * circuitMC c`. -/
theorem heCost_eq {n m : ℕ} (c : XAG n m) :
    heCost c = circuitMD c ^ 2 * circuitMC c := rfl

/-- Input wires have multiplicative depth `0`. -/
@[simp] theorem wireMD_input {n g : ℕ} (p : Program Zhegalkin.signature n g) (i : Fin n) :
    wireMD p (.input i) = 0 := rfl

/-- Extending a program by a gate preserves the multiplicative depth of all earlier wires. -/
@[simp] theorem wireMD_gate_castSucc {n g : ℕ} (p : Program Zhegalkin.signature n g)
    (line : Line Zhegalkin.signature n g) (w : Wire n g) :
    wireMD (p.gate line) w.castSucc = wireMD p w := by
  cases w with
  | input i => rfl
  | gate j => simp [wireMD, programGateMD]

/-- The multiplicative depth of the newly appended gate equals `lineMulDepth`. -/
@[simp] theorem wireMD_gate_last {n g : ℕ} (p : Program Zhegalkin.signature n g)
    (line : Line Zhegalkin.signature n g) :
    wireMD (p.gate line) (.gate (Fin.last g)) = lineMulDepth line (wireMD p) := by
  simp [wireMD, programGateMD]

/-- `lineMulDepth` in terms of `Finset.sup` over argument indices. -/
theorem lineMulDepth_eq_sup {n g : ℕ} (line : Line Zhegalkin.signature n g)
    (md : Wire n g → ℕ) :
    lineMulDepth line md =
      Zhegalkin.andCost line.op + Finset.univ.sup (fun k => md (line.wires k)) := by
  unfold lineMulDepth
  rw [fin_foldl_max_eq_sup, Nat.zero_max]

/-- Recursive equation for gate multiplicative depth in terms of `Program.lines`. -/
theorem wireMD_gate {n g : ℕ} (p : Program Zhegalkin.signature n g) (j : Fin g) :
    wireMD p (.gate j) =
      Zhegalkin.andCost (p.lines j).op +
        Finset.univ.sup (fun k => wireMD p ((p.lines j).wires k)) := by
  induction p with
  | empty => exact j.elim0
  | @gate g p line ih =>
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [wireMD_gate_last, lineMulDepth_eq_sup, Program.lines_gate_last]
      simp only [Line.mapWires_op, Line.mapWires_wires, Wire.Renaming.castSucc_apply,
        wireMD_gate_castSucc]
      rfl
    · rw [show Wire.gate j'.castSucc = (Wire.gate j').castSucc from rfl,
        wireMD_gate_castSucc, ih j', Program.lines_gate_castSucc]
      simp only [Line.mapWires_op, Line.mapWires_wires, Wire.Renaming.castSucc_apply,
        wireMD_gate_castSucc]
      rfl

/-- Exact Section 2.1 recurrence `MD(v) = d(v) + max_{c | (v, c) ∈ E} MD(c)` over `faninDigraph`. -/
theorem wireMD_eq_max_fanin {n g : ℕ} (p : Program Zhegalkin.signature n g) (v : Wire n g) :
    wireMD p v =
      wireAndWeight p v +
        (Finset.univ.filter fun c => (faninDigraph p).Adj v c).sup (wireMD p) := by
  cases v with
  | input i =>
    have hempty : (Finset.univ.filter fun c => (faninDigraph p).Adj (.input i) c) = ∅ := by
      ext c
      simp [not_faninDigraph_adj_input]
    simp [hempty]
  | gate j =>
    rw [wireMD_gate, wireAndWeight_gate]
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      refine Finset.le_sup (f := wireMD p) ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, faninDigraph_adj_gate_iff]
      exact ⟨k, rfl⟩
    · refine Finset.sup_le fun c hc => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, faninDigraph_adj_gate_iff] at hc
      obtain ⟨k, rfl⟩ := hc
      exact Finset.le_sup (f := fun k => wireMD p ((p.lines j).wires k)) (Finset.mem_univ k)

/-- Exact Section 2.1 formula `MD = max_{v ∈ PO} MD(v)` for an XAG circuit. -/
theorem circuitMD_eq_sup_outputs {n m : ℕ} (c : XAG n m) :
    circuitMD c = Finset.univ.sup fun o => wireMD c.program (c.outputs o) := by
  unfold circuitMD
  rw [fin_foldl_max_eq_sup, Nat.zero_max]

/-- A circuit has multiplicative depth at most `d` iff every output wire does. -/
theorem circuitMD_le_iff {n m d : ℕ} {c : XAG n m} :
    circuitMD c ≤ d ↔ ∀ o : Fin m, wireMD c.program (c.outputs o) ≤ d := by
  rw [circuitMD_eq_sup_outputs, Finset.sup_le_iff]
  simp

/-- Every output wire's multiplicative depth is bounded by `circuitMD`. -/
theorem wireMD_output_le_circuitMD {n m : ℕ} (c : XAG n m) (o : Fin m) :
    wireMD c.program (c.outputs o) ≤ circuitMD c :=
  circuitMD_le_iff.mp le_rfl o

private theorem wireDepths_gate_eq_line_depth {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (j : Fin g) :
    p.wireDepths (.gate j) = (p.lines j).depth p.wireDepths := by
  induction p with
  | empty => exact j.elim0
  | @gate g p line ihp =>
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Program.wireDepths_gateWire, Program.depths_gate_last, Program.lines_gate_last]
      simp only [Line.depth, Line.mapWires_op, Line.mapWires_wires, Wire.Renaming.castSucc_apply,
        Program.wireDepths_gate_castSucc]
    · rw [Program.wireDepths_gateWire, Program.depths_gate_castSucc, Program.lines_gate_castSucc]
      have h' := ihp j'
      rw [Program.wireDepths_gateWire] at h'
      rw [h']
      simp only [Line.depth, Line.mapWires_op, Line.mapWires_wires, Wire.Renaming.castSucc_apply,
        Program.wireDepths_gate_castSucc]

/-- Multiplicative depth of a wire is bounded by its ordinary circuit depth. -/
theorem wireMD_le_wireDepths {n g : ℕ} (p : Program Zhegalkin.signature n g) (w : Wire n g) :
    wireMD p w ≤ p.wireDepths w := by
  refine p.wire_induction (P := fun w => wireMD p w ≤ p.wireDepths w) (fun i => by simp) ?_ w
  intro j ih
  rw [wireMD_gate, wireDepths_gate_eq_line_depth, Line.depth, fin_foldl_max_eq_sup, Nat.zero_max]
  have hcost : Zhegalkin.andCost (p.lines j).op ≤ 1 := by
    cases (p.lines j).op <;> decide
  have hsup : Finset.univ.sup (fun k => wireMD p ((p.lines j).wires k)) ≤
      Finset.univ.sup (fun k => p.wireDepths ((p.lines j).wires k)) :=
    Finset.sup_le fun k _ =>
      (ih k).trans (Finset.le_sup (f := fun k => p.wireDepths ((p.lines j).wires k))
        (Finset.mem_univ k))
  omega

/-- The multiplicative depth of an XAG is at most its ordinary gate depth. -/
theorem circuitMD_le_depth {n m : ℕ} (c : XAG n m) : circuitMD c ≤ c.depth := by
  rw [circuitMD_le_iff]
  intro o
  exact (wireMD_le_wireDepths c.program (c.outputs o)).trans (c.outputDepths_le_depth o)

/-! ### Path Characterization of Multiplicative Depth and Cardinality of MC -/

/-- Number of multiplication (`.and`) gates along a list of wires. -/
@[expose] def pathAndCount {n g : ℕ} (p : Program Zhegalkin.signature n g)
    (path : List (Wire n g)) : ℕ :=
  (path.map (wireAndWeight p)).sum

private theorem pathAndCount_le_wireMD_of_chain {n g : ℕ} (p : Program Zhegalkin.signature n g)
    {v : Wire n g} {q : List (Wire n g)} (hhead : q.head? = some v)
    (hchain : q.IsChain (faninDigraph p).Adj) :
    pathAndCount p q ≤ wireMD p v := by
  induction q generalizing v with
  | nil => simp at hhead
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      rw [pathAndCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        wireMD_eq_max_fanin]
      omega
    | cons b tail =>
      rw [List.isChain_cons_cons] at hchain
      obtain ⟨hadj, hchain'⟩ := hchain
      have hih : pathAndCount p (b :: tail) ≤ wireMD p b := ih rfl hchain'
      rw [pathAndCount, List.map_cons, List.sum_cons]
      change wireAndWeight p a + pathAndCount p (b :: tail) ≤ wireMD p a
      rw [wireMD_eq_max_fanin]
      have hle : wireMD p b ≤
          (Finset.univ.filter fun c => (faninDigraph p).Adj a c).sup (wireMD p) :=
        Finset.le_sup (f := wireMD p) (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hadj⟩)
      omega

/-- Every directed fanin path starting at `v` contains at most `wireMD p v` multiplication gates. -/
theorem pathAndCount_le_wireMD {n g : ℕ} (p : Program Zhegalkin.signature n g)
    {v u : Wire n g} {q : List (Wire n g)} (hq : (faninDigraph p).IsDipath v u q) :
    pathAndCount p q ≤ wireMD p v :=
  pathAndCount_le_wireMD_of_chain p hq.2.1 hq.2.2.2

/-- Every wire `v` has a directed fanin path to a primary input (`IsPrimaryInput p u`) whose
number of multiplication gates achieves `wireMD p v` (Abstract and Section 2.1). -/
theorem exists_dipath_pathAndCount_eq_wireMD {n g : ℕ} (p : Program Zhegalkin.signature n g)
    (v : Wire n g) :
    ∃ u q, IsPrimaryInput p u ∧ (faninDigraph p).IsDipath v u q ∧
      pathAndCount p q = wireMD p v := by
  refine p.wire_induction
    (P := fun v => ∃ u q, IsPrimaryInput p u ∧ (faninDigraph p).IsDipath v u q ∧
      pathAndCount p q = wireMD p v)
    (fun i => ?_) (fun j ih => ?_) v
  · refine ⟨.input i, [.input i], isPrimaryInput_input p i, ?_, ?_⟩
    · exact ⟨List.nodup_singleton _, rfl, rfl, List.isChain_singleton _⟩
    · simp [pathAndCount]
  · cases hzero : Zhegalkin.signature.Arity (p.lines j).op with
    | zero =>
      have hpi : IsPrimaryInput p (.gate j) := by
        intro u hu
        obtain ⟨k, _⟩ := faninDigraph_adj_gate_iff.mp hu
        rw [hzero] at k
        exact k.elim0
      refine ⟨.gate j, [.gate j], hpi, ?_, ?_⟩
      · exact ⟨List.nodup_singleton _, rfl, rfl, List.isChain_singleton _⟩
      · rw [wireMD_gate]
        have hsup : Finset.univ.sup (fun k => wireMD p ((p.lines j).wires k)) = 0 := by
          apply Nat.eq_zero_of_le_zero
          refine Finset.sup_le fun k _ => ?_
          rw [hzero] at k
          exact k.elim0
        simp [pathAndCount, hsup]
    | succ r =>
      have hne : (Finset.univ : Finset (Fin (Zhegalkin.signature.Arity (p.lines j).op))).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨k, _, hkmax⟩ := Finset.exists_mem_eq_sup Finset.univ hne
        (fun k => wireMD p ((p.lines j).wires k))
      obtain ⟨u, q, hpi, hdipath, hcnt⟩ := ih k
      have hadj : (faninDigraph p).Adj (.gate j) ((p.lines j).wires k) :=
        faninDigraph_adj_gate_iff.mpr ⟨k, rfl⟩
      have hnotmem : Wire.gate j ∉ q := by
        intro hmem
        have hlt_all : ∀ w ∈ q, wireRank w < wireRank (Wire.gate j : Wire n g) := by
          rcases hdipath with ⟨_, hhead, _, hchain⟩
          have hstep : ∀ (l : List (Wire n g)) (a : Wire n g),
              l.head? = some a → l.IsChain (faninDigraph p).Adj →
              ∀ w ∈ l, wireRank w ≤ wireRank a := by
            intro l
            induction l with
            | nil => intro _ hh; simp at hh
            | cons x xs ihxs =>
              intro a hh hc w hw
              simp only [List.head?_cons, Option.some.injEq] at hh
              subst hh
              rcases List.mem_cons.mp hw with rfl | hwx
              · exact le_rfl
              · cases xs with
                | nil => simp at hwx
                | cons y ys =>
                  rw [List.isChain_cons_cons] at hc
                  exact (ihxs y rfl hc.2 w hwx).trans
                    (le_of_lt (wireRank_lt_of_faninDigraph_adj hc.1))
          intro w hw
          exact (hstep q ((p.lines j).wires k) hhead hchain w hw).trans_lt
            (wireRank_lt_of_faninDigraph_adj hadj)
        exact lt_irrefl _ (hlt_all (.gate j) hmem)
      refine ⟨u, .gate j :: q, hpi, ?_, ?_⟩
      · rcases hdipath with ⟨hnodup, hhead, hlast, hchain⟩
        refine ⟨List.nodup_cons.mpr ⟨hnotmem, hnodup⟩, rfl, ?_, ?_⟩
        · cases q with
          | nil => simp at hhead
          | cons b tail => simpa [List.getLast?_cons_cons] using hlast
        · cases q with
          | nil => simp at hhead
          | cons b tail =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst hhead
            exact List.isChain_cons_cons.mpr ⟨hadj, hchain⟩
      · rw [pathAndCount, List.map_cons, List.sum_cons, wireAndWeight_gate]
        change Zhegalkin.andCost (p.lines j).op + pathAndCount p q = wireMD p (.gate j)
        rw [hcnt, wireMD_gate, hkmax]

/-- Exact gate-cardinality formula for `Program.cost andCost` (Section 2.1). -/
theorem program_cost_andCost_eq_card_gates {n g : ℕ} (p : Program Zhegalkin.signature n g) :
    p.cost Zhegalkin.andCost =
      (Finset.univ.filter fun j : Fin g => (p.lines j).op = .and).card := by
  induction p with
  | empty => simp
  | @gate g p line ih =>
    rw [Program.cost_gate, ih, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [Program.lines_gate_castSucc, Program.lines_gate_last, Line.mapWires_op]
    cases line.op <;> simp

/-- Exact wire-cardinality formula `MC = |{v ∈ V | d(v) = 1}|` matching Section 2.1 verbatim. -/
theorem circuitMC_eq_card_wires {n m : ℕ} (c : XAG n m) :
    circuitMC c =
      (Finset.univ.filter fun w : Wire n c.size => wireAndWeight c.program w = 1).card := by
  rw [circuitMC, program_cost_andCost_eq_card_gates]
  refine Finset.card_nbij (fun j => Wire.gate j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simp [hj]
  · intro a _ b _ h
    exact Wire.gate.inj h
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    cases w with
    | input i => simp at hw
    | gate j =>
      refine ⟨j, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h : (c.program.lines j).op
      · simp [h] at hw
      · simp [h] at hw
      · rfl

/-- Any duplicate-free list of wires has `pathAndCount` bounded by the program's `.and` gate
count. -/
theorem pathAndCount_le_program_cost {n g : ℕ} (p : Program Zhegalkin.signature n g)
    {q : List (Wire n g)} (hnodup : q.Nodup) :
    pathAndCount p q ≤ p.cost Zhegalkin.andCost := by
  have h1 : pathAndCount p q = (q.toFinset.filter fun w => wireAndWeight p w = 1).card := by
    induction q with
    | nil => simp [pathAndCount]
    | cons a rest ih =>
      obtain ⟨hnot, hnodup'⟩ := List.nodup_cons.mp hnodup
      rw [pathAndCount, List.map_cons, List.sum_cons]
      change wireAndWeight p a + pathAndCount p rest = _
      rw [ih hnodup', List.toFinset_cons, Finset.filter_insert]
      have hnot' : a ∉ rest.toFinset.filter (fun w => wireAndWeight p w = 1) := by
        simp [hnot]
      have hcases : wireAndWeight p a = 0 ∨ wireAndWeight p a = 1 := by
        cases a with
        | input _ => left; rfl
        | gate j =>
          rw [wireAndWeight_gate]
          cases (p.lines j).op <;> simp
      rcases hcases with h0 | h1
      · simp [h0]
      · simp [h1, Finset.card_insert_of_notMem hnot', Nat.add_comm]
  rw [h1]
  have hmc : p.cost Zhegalkin.andCost =
      (Finset.univ.filter fun w : Wire n g => wireAndWeight p w = 1).card := by
    exact circuitMC_eq_card_wires (⟨p, Fin.elim0⟩ : XAG n 0)
  rw [hmc]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))

/-- Every wire's multiplicative depth is bounded by the program's multiplicative complexity. -/
theorem wireMD_le_program_cost {n g : ℕ} (p : Program Zhegalkin.signature n g) (v : Wire n g) :
    wireMD p v ≤ p.cost Zhegalkin.andCost := by
  obtain ⟨_, q, _, hdipath, hcnt⟩ := exists_dipath_pathAndCount_eq_wireMD p v
  rw [← hcnt]
  exact pathAndCount_le_program_cost p hdipath.1

/-- The multiplicative depth of any XAG is at most its multiplicative complexity (`MD ≤ MC`). -/
theorem circuitMD_le_circuitMC {n m : ℕ} (c : XAG n m) : circuitMD c ≤ circuitMC c := by
  rw [circuitMD_le_iff]
  intro o
  exact wireMD_le_program_cost c.program (c.outputs o)

/-- Bridge to upstream `Cslib.Circuits.Boolean.Zhegalkin.multiplicativeComplexity`: any XAG
computing `f` has `circuitMC` at least the optimal multiplicative complexity of `f`. -/
theorem multiplicativeComplexity_le_circuitMC {n m : ℕ}
    {f : (Fin n → Bool) → Fin m → Bool} (c : XAG n m)
    (hc : c.Computes Zhegalkin.interpretation f) :
    Zhegalkin.multiplicativeComplexity f ≤ circuitMC c :=
  Zhegalkin.multiplicativeComplexity_le_of_computes c hc

/-! ### Composition Laws for `circuitMC` and `circuitMD` -/

/-- Operation costs add under `Program.append`. -/
theorem program_cost_append {σ : Signature} {n k g₁ g₂ : ℕ} (p : Program σ n g₁)
    (feed : Fin k → Wire n g₁) (q : Program σ k g₂) (w : σ.Op → ℕ) :
    (p.append feed q).cost w = p.cost w + q.cost w := by
  induction q with
  | empty => exact (Nat.add_zero _).symm
  | gate q line ih =>
    change ((p.append feed q).gate (line.mapWires (Program.appendedWire feed))).cost w = _
    rw [Program.cost_gate, Line.mapWires_op, Program.cost_gate, ih, Nat.add_assoc]

/-- Multiplicative complexity adds under sequential circuit composition. -/
theorem circuitMC_comp {n m r : ℕ} (d : XAG m r) (c : XAG n m) :
    circuitMC (d.comp c) = circuitMC c + circuitMC d :=
  program_cost_append c.program c.outputs d.program Zhegalkin.andCost

/-- Multiplicative complexity adds under parallel circuit composition. -/
theorem circuitMC_append {n m r : ℕ} (c : XAG n m) (d : XAG n r) :
    circuitMC (c.append d) = circuitMC c + circuitMC d :=
  program_cost_append c.program Wire.input d.program Zhegalkin.andCost

/-- Continuing a program by `Program.append` preserves the multiplicative depth of earlier wires. -/
theorem wireMD_append_castAdd {n k g₁ g₂ : ℕ} (p : Program Zhegalkin.signature n g₁)
    (feed : Fin k → Wire n g₁) (q : Program Zhegalkin.signature k g₂) (w : Wire n g₁) :
    wireMD (p.append feed q) (w.castAdd g₂) = wireMD p w := by
  induction q with
  | empty => cases w <;> rfl
  | @gate g₂' q line ih =>
    cases w with
    | input i => rfl
    | gate j =>
      have hcast :
          (Wire.gate (j.castAdd (g₂' + 1)) : Wire n (g₁ + (g₂' + 1))) =
            (Wire.gate (j.castAdd g₂') : Wire n (g₁ + g₂')).castSucc := by
        simp [Wire.castSucc]
        rfl
      rw [Wire.castAdd_gate, hcast]
      exact (wireMD_gate_castSucc (p.append feed q) _ (.gate (j.castAdd _))).trans ih

/-- Continuing a program by `Program.append` with `feed = Wire.input` preserves the multiplicative
depth of every wire of `q`. -/
theorem wireMD_append_input_appendedWire {n g₁ g₂ : ℕ} (p : Program Zhegalkin.signature n g₁)
    (q : Program Zhegalkin.signature n g₂) (w : Wire n g₂) :
    wireMD (p.append Wire.input q) (Program.appendedWire Wire.input w) = wireMD q w := by
  induction q with
  | empty =>
    cases w with
    | input i => rfl
    | gate j => exact j.elim0
  | @gate g₂ q line ih =>
    cases w with
    | input i => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · change wireMD
            ((p.append Wire.input q).gate (line.mapWires (Program.appendedWire Wire.input)))
            (.gate (Fin.last (g₁ + g₂))) = wireMD (q.gate line) (.gate (Fin.last g₂))
        rw [wireMD_gate_last, wireMD_gate_last, lineMulDepth_eq_sup, lineMulDepth_eq_sup]
        simp only [Line.mapWires_op, Line.mapWires_wires]
        congr 1
        refine Finset.sup_congr rfl fun a _ => ih (line.wires a)
      · change wireMD ((p.append Wire.input q).gate _) (.gate (Fin.natAdd g₁ j').castSucc) =
          wireMD (q.gate line) (.gate j'.castSucc)
        rw [show (Wire.gate (Fin.natAdd g₁ j').castSucc : Wire n (g₁ + g₂ + 1)) =
            (Wire.gate (Fin.natAdd g₁ j')).castSucc from rfl,
          wireMD_gate_castSucc,
          show (Wire.gate j'.castSucc : Wire n (g₂ + 1)) = (Wire.gate j').castSucc from rfl,
          wireMD_gate_castSucc]
        exact ih (.gate j')

private theorem circuit_append_output_left {σ : Signature} {n m r : ℕ}
    (c : Circuit σ n m) (d : Circuit σ n r) (i : Fin m) :
    (c.append d).outputs (Fin.castAdd r i) = (c.outputs i).castAdd d.size :=
  Fin.append_left (Wire.castAdd d.size ∘ c.outputs)
    (Program.appendedWire Wire.input ∘ d.outputs) i

private theorem circuit_append_output_right {σ : Signature} {n m r : ℕ}
    (c : Circuit σ n m) (d : Circuit σ n r) (j : Fin r) :
    (c.append d).outputs (Fin.natAdd m j) = Program.appendedWire Wire.input (d.outputs j) :=
  Fin.append_right (Wire.castAdd d.size ∘ c.outputs)
    (Program.appendedWire Wire.input ∘ d.outputs) j

/-- Multiplicative depth of a parallel composition `c.append d` is
`max (circuitMD c) (circuitMD d)`. -/
theorem circuitMD_append {n m r : ℕ} (c : XAG n m) (d : XAG n r) :
    circuitMD (c.append d) = max (circuitMD c) (circuitMD d) := by
  apply le_antisymm
  · rw [circuitMD_le_iff]
    intro o
    refine Fin.addCases (fun i => ?_) (fun j => ?_) o
    · rw [circuit_append_output_left]
      exact (wireMD_append_castAdd c.program Wire.input d.program (c.outputs i)).trans_le
        ((wireMD_output_le_circuitMD c i).trans (le_max_left _ _))
    · rw [circuit_append_output_right]
      exact (wireMD_append_input_appendedWire c.program d.program (d.outputs j)).trans_le
        ((wireMD_output_le_circuitMD d j).trans (le_max_right _ _))
  · refine max_le ?_ ?_
    · rw [circuitMD_le_iff]
      intro i
      have h := wireMD_output_le_circuitMD (c.append d) (Fin.castAdd r i)
      rw [circuit_append_output_left] at h
      exact (wireMD_append_castAdd c.program Wire.input d.program (c.outputs i)).symm.trans_le h
    · rw [circuitMD_le_iff]
      intro j
      have h := wireMD_output_le_circuitMD (c.append d) (Fin.natAdd m j)
      rw [circuit_append_output_right] at h
      exact (wireMD_append_input_appendedWire c.program d.program (d.outputs j)).symm.trans_le h

/-- Relabeling inputs preserves `wireMD`. -/
theorem wireMD_mapInputs {n n' g : ℕ} (f : Fin n → Fin n')
    (p : Program Zhegalkin.signature n g) (w : Wire n g) :
    wireMD (p.mapInputs f) (w.mapInputs f) = wireMD p w := by
  induction p with
  | empty =>
    cases w with
    | input i => rfl
    | gate j => exact j.elim0
  | @gate g p line ih =>
    cases w with
    | input i => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Program.mapInputs_gate, Wire.mapInputs_gate, wireMD_gate_last,
          lineMulDepth_eq_sup, Line.mapInputs_op, Line.mapInputs_wires, Function.comp_apply]
        congr 1
        refine Finset.sup_congr rfl fun k _ => ih (line.wires k)
      · simp only [Program.mapInputs_gate, Wire.mapInputs_gate]
        rw [show (Wire.gate j'.castSucc : Wire n' (g + 1)) = (Wire.gate j').castSucc from rfl,
          wireMD_gate_castSucc,
          show (Wire.gate j'.castSucc : Wire n (g + 1)) = (Wire.gate j').castSucc from rfl,
          wireMD_gate_castSucc]
        exact ih (.gate j')

/-- Relabeling inputs preserves `circuitMD`. -/
theorem circuitMD_mapInputs {n n' m : ℕ} (f : Fin n → Fin n') (c : XAG n m) :
    circuitMD (c.mapInputs f) = circuitMD c := by
  rw [circuitMD_eq_sup_outputs, circuitMD_eq_sup_outputs]
  refine Finset.sup_congr rfl fun o _ => ?_
  simp only [Circuit.mapInputs_program, Circuit.mapInputs_outputs, Function.comp_apply]
  exact wireMD_mapInputs f c.program (c.outputs o)

private theorem program_cost_mapInputs {σ : Signature} {n n' g : ℕ} (f : Fin n → Fin n')
    (p : Program σ n g) (w : σ.Op → ℕ) : (p.mapInputs f).cost w = p.cost w := by
  induction p with
  | empty => rfl
  | gate p line ih => simp [Program.mapInputs_gate, ih]

/-- Relabeling inputs preserves `circuitMC`. -/
theorem circuitMC_mapInputs {n n' m : ℕ} (f : Fin n → Fin n') (c : XAG n m) :
    circuitMC (c.mapInputs f) = circuitMC c :=
  program_cost_mapInputs f c.program Zhegalkin.andCost

/-! ### Algebraic Normal Form (ANF) Degree Bound for Multiplicative Depth -/

/-- Evaluate a multilinear `ZMod 2` polynomial (Algebraic Normal Form) with coefficient map `p` on
a Boolean assignment `x`. -/
def anfEval {n : ℕ} (p : Finset (Fin n) → ZMod 2) (x : Fin n → Bool) : ZMod 2 :=
  ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset, p A * ∏ i ∈ A, boolToZMod2 (x i)

/-- A Boolean function has ANF degree at most `d` if it agrees over `ZMod 2` with a multilinear
polynomial supported on monomials of cardinality at most `d`. -/
def HasANFDegreeLE {n : ℕ} (d : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ p : Finset (Fin n) → ZMod 2,
    (∀ A, d < A.card → p A = 0) ∧ ∀ x, boolToZMod2 (f x) = anfEval p x

/-- The `ZMod 2` Möbius / cube sum of a Boolean function `f` over all indicator assignments
supported in `S`. -/
def cubeSum {n : ℕ} (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : ZMod 2 :=
  ∑ T ∈ S.powerset, boolToZMod2 (f fun i => decide (i ∈ T))

/-- Explicit sum formula for `cubeSum`. -/
theorem cubeSum_eq {n : ℕ} (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) :
    cubeSum S f = ∑ T ∈ S.powerset, boolToZMod2 (f fun i => decide (i ∈ T)) := by
  rfl

private theorem boolToZMod2_mul_self (b : Bool) :
    boolToZMod2 b * boolToZMod2 b = boolToZMod2 b := by
  cases b <;> decide

private theorem prod_boolToZMod2_union {n : ℕ} (A B : Finset (Fin n)) (x : Fin n → Bool) :
    (∏ i ∈ A, boolToZMod2 (x i)) * (∏ i ∈ B, boolToZMod2 (x i)) =
      ∏ i ∈ A ∪ B, boolToZMod2 (x i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_assoc, ih, Finset.insert_union]
    by_cases hab : a ∈ s ∪ B
    · rw [Finset.insert_eq_of_mem hab, ← Finset.mul_prod_erase (s ∪ B) _ hab, ← mul_assoc,
        boolToZMod2_mul_self]
    · rw [Finset.prod_insert hab]

private theorem hasANFDegreeLE_mono {n : ℕ} {d₁ d₂ : ℕ} {f : (Fin n → Bool) → Bool}
    (hle : d₁ ≤ d₂) (h : HasANFDegreeLE d₁ f) : HasANFDegreeLE d₂ f :=
  let ⟨p, hdeg, heval⟩ := h
  ⟨p, fun A hA => hdeg A (lt_of_le_of_lt hle hA), heval⟩

/-- **Algebraic Degree Bound for XAG Multiplicative Depth**: every wire `w` of an XAG program `p`
computes a Boolean function of ANF degree at most `2 ^ wireMD p w`. -/
theorem hasANFDegreeLE_wireMD {n g : ℕ} (p : Program Zhegalkin.signature n g) (w : Wire n g) :
    HasANFDegreeLE (2 ^ wireMD p w) (fun x => p.trace Zhegalkin.interpretation x w) := by
  classical
  refine p.wire_induction
    (P := fun w => HasANFDegreeLE (2 ^ wireMD p w) (fun x => p.trace Zhegalkin.interpretation x w))
    (fun i => ?_) (fun j ih => ?_) w
  · refine ⟨fun A => if A = {i} then 1 else 0, fun A hA => ?_, fun x => ?_⟩
    · have hne : A ≠ {i} := by
        intro hEq
        subst hEq
        simp at hA
      simp [hne]
    · simp only [anfEval, Program.trace_input, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_powerset, Finset.subset_univ, ↓reduceIte, Finset.prod_singleton]
  · have hmd := wireMD_gate p j
    cases hop : (p.lines j).op with
    | one =>
      refine ⟨fun A => if A = ∅ then 1 else 0, fun A hA => ?_, fun x => ?_⟩
      · have hne : A ≠ ∅ := by
          intro hEq; subst hEq; simp at hA
        simp [hne]
      · simp only [anfEval, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_powerset, Finset.empty_subset, ↓reduceIte, Finset.prod_empty]
        rw [p.trace_gate]
        generalize hl : p.lines j = l at hop ⊢
        rcases l with ⟨op, ws⟩
        dsimp only at hop ⊢
        subst hop
        rfl
    | xor =>
      have h0 : HasANFDegreeLE (2 ^ wireMD p ((p.lines j).wires
          (Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) 0)))
          (fun x => p.trace Zhegalkin.interpretation x ((p.lines j).wires
            (Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) 0))) := ih _
      have h1 : HasANFDegreeLE (2 ^ wireMD p ((p.lines j).wires
          (Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) 1)))
          (fun x => p.trace Zhegalkin.interpretation x ((p.lines j).wires
            (Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) 1))) := ih _
      have hd0 : wireMD p ((p.lines j).wires
          (Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) 0)) ≤ wireMD p (.gate j) := by
        rw [hmd]
        exact (Finset.le_sup (f := fun k => wireMD p ((p.lines j).wires k))
          (Finset.mem_univ _)).trans (Nat.le_add_left _ _)
      have hd1 : wireMD p ((p.lines j).wires
          (Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) 1)) ≤ wireMD p (.gate j) := by
        rw [hmd]
        exact (Finset.le_sup (f := fun k => wireMD p ((p.lines j).wires k))
          (Finset.mem_univ _)).trans (Nat.le_add_left _ _)
      obtain ⟨p₀, hp₀_deg, hp₀_eval⟩ := hasANFDegreeLE_mono
        (Nat.pow_le_pow_right (by decide) hd0) h0
      obtain ⟨p₁, hp₁_deg, hp₁_eval⟩ := hasANFDegreeLE_mono
        (Nat.pow_le_pow_right (by decide) hd1) h1
      refine ⟨fun A => p₀ A + p₁ A, fun A hA => by simp [hp₀_deg A hA, hp₁_deg A hA], fun x => ?_⟩
      dsimp only
      have htr : p.trace Zhegalkin.interpretation x (.gate j) =
          (p.trace Zhegalkin.interpretation x ((p.lines j).wires
            (Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) 0)) ^^
          p.trace Zhegalkin.interpretation x ((p.lines j).wires
            (Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) 1))) := by
        rw [p.trace_gate]
        generalize hl : p.lines j = l at hop ⊢
        rcases l with ⟨op, ws⟩
        dsimp only at hop ⊢
        subst hop
        rfl
      rw [htr]
      have hxor : ∀ a b : Bool, boolToZMod2 (a ^^ b) = boolToZMod2 a + boolToZMod2 b :=
        fun a b => by cases a <;> cases b <;> decide
      rw [hxor, hp₀_eval x, hp₁_eval x, anfEval, anfEval, anfEval, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      exact (add_mul _ _ _).symm
    | and =>
      let a0 : Fin (Zhegalkin.signature.Arity (p.lines j).op) :=
        Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) 0
      let a1 : Fin (Zhegalkin.signature.Arity (p.lines j).op) :=
        Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) 1
      obtain ⟨p₀, hp₀_deg, hp₀_eval⟩ := ih a0
      obtain ⟨p₁, hp₁_deg, hp₁_eval⟩ := ih a1
      have hcost : Zhegalkin.andCost (p.lines j).op = 1 := by rw [hop]; rfl
      have hd0 : wireMD p ((p.lines j).wires a0) + 1 ≤ wireMD p (.gate j) := by
        rw [hmd, hcost, Nat.add_comm 1]
        exact Nat.add_le_add_right
          (Finset.le_sup (f := fun k => wireMD p ((p.lines j).wires k)) (Finset.mem_univ a0)) 1
      have hd1 : wireMD p ((p.lines j).wires a1) + 1 ≤ wireMD p (.gate j) := by
        rw [hmd, hcost, Nat.add_comm 1]
        exact Nat.add_le_add_right
          (Finset.le_sup (f := fun k => wireMD p ((p.lines j).wires k)) (Finset.mem_univ a1)) 1
      let U : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powerset
      let q : Finset (Fin n) → ZMod 2 := fun S =>
        ∑ A ∈ U, ∑ B ∈ U, if A ∪ B = S then p₀ A * p₁ B else 0
      refine ⟨q, fun S hS => ?_, fun x => ?_⟩
      · refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
        split_ifs with hEq
        · have hle : S.card ≤ A.card + B.card := hEq ▸ Finset.card_union_le A B
          have hpow : 2 ^ wireMD p ((p.lines j).wires a0) +
              2 ^ wireMD p ((p.lines j).wires a1) ≤ 2 ^ wireMD p (.gate j) := by
            have h1' : 2 * 2 ^ wireMD p ((p.lines j).wires a0) ≤ 2 ^ wireMD p (.gate j) := by
              rw [mul_comm, ← pow_succ]
              exact Nat.pow_le_pow_right (by decide) hd0
            have h2' : 2 * 2 ^ wireMD p ((p.lines j).wires a1) ≤ 2 ^ wireMD p (.gate j) := by
              rw [mul_comm, ← pow_succ]
              exact Nat.pow_le_pow_right (by decide) hd1
            omega
          by_cases hA : 2 ^ wireMD p ((p.lines j).wires a0) < A.card
          · simp [hp₀_deg A hA]
          · have hB : 2 ^ wireMD p ((p.lines j).wires a1) < B.card := by omega
            simp [hp₁_deg B hB]
        · rfl
      · dsimp only
        have htr : p.trace Zhegalkin.interpretation x (.gate j) =
            (p.trace Zhegalkin.interpretation x ((p.lines j).wires a0) &&
            p.trace Zhegalkin.interpretation x ((p.lines j).wires a1)) := by
          rw [p.trace_gate]
          change (Zhegalkin.interpretation (p.lines j).op
              (fun k => p.trace Zhegalkin.interpretation x ((p.lines j).wires k))) = _
          dsimp only [a0, a1]
          generalize hl : p.lines j = l at hop ⊢
          rcases l with ⟨op, ws⟩
          dsimp only at hop ⊢
          subst hop
          rfl
        rw [htr]
        have hand : ∀ a b : Bool, boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b :=
          fun a b => by cases a <;> cases b <;> decide
        rw [hand, hp₀_eval x, hp₁_eval x]
        unfold anfEval
        calc
          (∑ A ∈ U, p₀ A * ∏ i ∈ A, boolToZMod2 (x i)) *
              (∑ B ∈ U, p₁ B * ∏ i ∈ B, boolToZMod2 (x i))
            = ∑ A ∈ U, ∑ B ∈ U,
                (p₀ A * ∏ i ∈ A, boolToZMod2 (x i)) * (p₁ B * ∏ i ∈ B, boolToZMod2 (x i)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [Finset.mul_sum]
          _ = ∑ A ∈ U, ∑ B ∈ U, (p₀ A * p₁ B) * ∏ i ∈ A ∪ B, boolToZMod2 (x i) := by
              refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
              rw [← prod_boolToZMod2_union A B x, mul_mul_mul_comm]
          _ = ∑ A ∈ U, ∑ B ∈ U, ∑ S ∈ U,
                if A ∪ B = S then (p₀ A * p₁ B) * ∏ i ∈ S, boolToZMod2 (x i) else 0 := by
              refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
              have hmem : A ∪ B ∈ U := Finset.mem_powerset.mpr (Finset.subset_univ _)
              rw [Finset.sum_ite_eq U (A ∪ B) (fun S => (p₀ A * p₁ B) * ∏ i ∈ S, boolToZMod2 (x i))]
              simp [hmem]
          _ = ∑ S ∈ U, (∑ A ∈ U, ∑ B ∈ U, if A ∪ B = S then p₀ A * p₁ B else 0) *
                ∏ i ∈ S, boolToZMod2 (x i) := by
              rw [Finset.sum_comm]
              have hswap : ∀ A ∈ U,
                  ∑ B ∈ U, ∑ S ∈ U,
                    (if A ∪ B = S then (p₀ A * p₁ B) * ∏ i ∈ S, boolToZMod2 (x i) else 0) =
                  ∑ S ∈ U, ∑ B ∈ U,
                    (if A ∪ B = S then (p₀ A * p₁ B) * ∏ i ∈ S, boolToZMod2 (x i) else 0) :=
                fun _ _ => Finset.sum_comm
              calc
                ∑ B ∈ U, ∑ A ∈ U, ∑ S ∈ U,
                    (if A ∪ B = S then (p₀ A * p₁ B) * ∏ i ∈ S, boolToZMod2 (x i) else 0)
                  = ∑ A ∈ U, ∑ B ∈ U, ∑ S ∈ U,
                      (if A ∪ B = S then (p₀ A * p₁ B) * ∏ i ∈ S, boolToZMod2 (x i) else 0) :=
                    Finset.sum_comm
                _ = ∑ A ∈ U, ∑ S ∈ U, ∑ B ∈ U,
                      (if A ∪ B = S then (p₀ A * p₁ B) * ∏ i ∈ S, boolToZMod2 (x i) else 0) :=
                    Finset.sum_congr rfl hswap
                _ = ∑ S ∈ U, ∑ A ∈ U, ∑ B ∈ U,
                      (if A ∪ B = S then (p₀ A * p₁ B) * ∏ i ∈ S, boolToZMod2 (x i) else 0) :=
                    Finset.sum_comm
                _ = ∑ S ∈ U, (∑ A ∈ U, ∑ B ∈ U, if A ∪ B = S then p₀ A * p₁ B else 0) *
                      ∏ i ∈ S, boolToZMod2 (x i) := by
                    refine Finset.sum_congr rfl fun S _ => ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun A _ => ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun B _ => ?_
                    split_ifs <;> simp

private theorem cubeSum_anfEval {n : ℕ} (p : Finset (Fin n) → ZMod 2) (S : Finset (Fin n)) :
    ∑ T ∈ S.powerset, anfEval p (fun i => decide (i ∈ T)) = p S := by
  classical
  let U : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powerset
  unfold anfEval
  rw [Finset.sum_comm]
  have hinner : ∀ A ∈ U,
      (∑ T ∈ S.powerset, p A * ∏ i ∈ A, boolToZMod2 (decide (i ∈ T))) =
        if A = S then p A else 0 := by
    intro A _
    rw [← Finset.mul_sum]
    have hprod : ∀ T : Finset (Fin n),
        (∏ i ∈ A, boolToZMod2 (decide (i ∈ T))) = if A ⊆ T then (1 : ZMod 2) else 0 := by
      intro T
      by_cases hsub : A ⊆ T
      · simp only [hsub, ↓reduceIte]
        refine Finset.prod_eq_one fun i hi => ?_
        simp [boolToZMod2, hsub hi]
      · simp only [hsub, ↓reduceIte]
        rw [Finset.not_subset] at hsub
        obtain ⟨i, hiA, hiT⟩ := hsub
        refine Finset.prod_eq_zero hiA ?_
        simp [boolToZMod2, hiT]
    simp_rw [hprod]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases hAS : A ⊆ S
    · have hcard : (S.powerset.filter fun T => A ⊆ T).card = 2 ^ (S \ A).card := by
        rw [← Finset.card_powerset]
        symm
        refine Finset.card_nbij (fun R => A ∪ R) ?_ ?_ ?_
        · intro R hR
          simp only [Finset.mem_coe, Finset.mem_powerset] at hR
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset hAS (hR.trans Finset.sdiff_subset), Finset.subset_union_left⟩
        · intro R₁ hR₁ R₂ hR₂ hEq
          simp only [Finset.mem_coe, Finset.mem_powerset] at hR₁ hR₂
          have hd1 : Disjoint A R₁ := Finset.disjoint_sdiff.mono_right hR₁
          have hd2 : Disjoint A R₂ := Finset.disjoint_sdiff.mono_right hR₂
          dsimp only at hEq
          calc
            R₁ = (A ∪ R₁) \ A := (Finset.union_sdiff_cancel_left hd1).symm
            _ = (A ∪ R₂) \ A := by rw [hEq]
            _ = R₂ := Finset.union_sdiff_cancel_left hd2
        · intro T hT
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT
          refine ⟨T \ A, ?_, Finset.union_sdiff_of_subset hT.2⟩
          simp only [Finset.mem_coe, Finset.mem_powerset]
          exact Finset.sdiff_subset_sdiff hT.1 (Finset.Subset.refl A)
      rw [hcard]
      by_cases hEq : A = S
      · subst hEq
        simp
      · have hpos : 0 < (S \ A).card := by
          rw [Finset.card_pos, Finset.sdiff_nonempty]
          intro hSA
          exact hEq (Finset.Subset.antisymm hAS hSA)
        have hpow0 : ((2 ^ (S \ A).card : ℕ) : ZMod 2) = 0 := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
          rw [hk, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
          have h2 : (2 : ZMod 2) = 0 := by decide
          rw [h2, mul_zero]
        simp [hEq, hpow0]
    · have hne : A ≠ S := fun hEq => hAS (hEq ▸ Finset.Subset.refl _)
      have hemp : S.powerset.filter (fun T => A ⊆ T) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro T hT hAT
        exact hAS (hAT.trans (Finset.mem_powerset.mp hT))
      simp [hne, hemp]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' U S p]
  simp [U]

/-- **Multiplicative Depth Lower Bound from ANF Degree**: if the `ZMod 2` cube sum of output `o`
of an XAG `c` over a variable subset `S` is nonzero, then `S.card ≤ 2 ^ circuitMD c`. -/
theorem card_le_two_pow_circuitMD_of_cubeSum_ne_zero {n m : ℕ} (c : XAG n m) (o : Fin m)
    (S : Finset (Fin n)) (h : cubeSum S (fun x => c.eval Zhegalkin.interpretation x o) ≠ 0) :
    S.card ≤ 2 ^ circuitMD c := by
  obtain ⟨p, hdeg, heval⟩ := hasANFDegreeLE_wireMD c.program (c.outputs o)
  have hsum : cubeSum S (fun x => c.eval Zhegalkin.interpretation x o) = p S := by
    rw [cubeSum]
    simp_rw [eval_output_eq_trace, heval]
    exact cubeSum_anfEval p S
  rw [hsum] at h
  have hle_wire : S.card ≤ 2 ^ wireMD c.program (c.outputs o) := by
    by_contra hlt
    exact h (hdeg S (Nat.lt_of_not_le hlt))
  exact hle_wire.trans
    (Nat.pow_le_pow_right (by decide) (wireMD_output_le_circuitMD c o))

end Papers.arxiv_2506_12883
