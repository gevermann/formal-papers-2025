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
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Computability.Circuit.Boolean.MajorityNonlinear
import CslibFrontier.Computability.Circuit.Program

/-!
# Concrete Paper Circuits, Full-Adder MC Optimality, and Cycle-Banning Analysis

This module formalizes the concrete circuits, optimality statements, Algorithm 1 non-vacuity
witnesses, and cycle-banning suboptimality analysis from Julien de Castelnau, Mingfei Yu, and
Giovanni De Micheli, *Cut Tracing with E-Graphs for Boolean FHE Circuit Synthesis*
(`arXiv:2506.12883`):

1. **Figure 1 (`fig:ckt`, Section 1)**: the FHE circuit `(x₁ × x₂) × (x₁ + x₂)` with `MC = 2` and
   `MD = 2`.
2. **Figure 2 (`fig:unopt_fa` and `fig:opt_fa`, Sections 2.2, 2.3, and 3.1)**: the unoptimized
   (`MC = 2`) and MC-optimal (`MC = 1`) full adder XAGs, proved equivalent and optimal via upstream
   `Cslib.Circuits.Boolean.Zhegalkin.sub_sum_digits_le_multiplicativeComplexity_majority`, together
   with a concrete 4-feasible cut witness (`IsKFeasibleCut`) and an end-to-end Algorithm 1
   (`cutBasedOptStep`) MC-reduction witness transforming `MC = 2` to `MC = 1`.
3. **Cycle-Banning Suboptimality (Section 4.3)**: a concrete sound e-graph containing a 2-cycle
   where banning cyclic e-nodes removes the `MC = 0, HE = 0` acyclic circuit and forces every
   remaining extraction to satisfy `1 ≤ MC`, `1 ≤ MD`, and `1 ≤ heCost`.

## Main definitions

* `Papers.arxiv_2506_12883.figCkt`: Figure 1 XAG.
* `Papers.arxiv_2506_12883.fullAdderSpec`, `unoptFullAdder`, `optFullAdder`, `faCoutRepl`,
  `faOptCand`: Figure 2 full adder specification, XAGs, and Algorithm 1 cut-replacement candidate.
* `Papers.arxiv_2506_12883.parity3Spec`, `cyclicExampleEGraph`, `cyclicExampleOpt`,
  `cyclicExampleFallback`: Section 4.3 cycle-banning suboptimality witness.

## Main results

* `Papers.arxiv_2506_12883.figCkt_mc`, `figCkt_md`, `figCkt_heCost`, `figCkt_eval_false`.
* `Papers.arxiv_2506_12883.unoptFullAdder_computes`, `optFullAdder_computes`,
  `fullAdder_multiplicativeComplexity_eq_one`, `unoptFullAdder_isKFeasibleCut`,
  `cutBasedOptStep_fullAdder_witness`.
* `Papers.arxiv_2506_12883.cycleBanning_strictly_worsens_cost`: formal proof of the Section 4.3
  cycle-banning degradation mechanism.
-/

public section

namespace Papers.arxiv_2506_12883

open Cslib.Circuits
open Cslib.Circuits.Boolean

/-! ### Helper Constructors for Concrete Zhegalkin Lines -/

/-- Nullary constant-`1` line in the Zhegalkin basis. -/
private def lineOne {n g : ℕ} : Line Zhegalkin.signature n g where
  op := .one
  wires := Fin.elim0

/-- Binary XOR line in the Zhegalkin basis. -/
private def lineXor {n g : ℕ} (a b : Wire n g) : Line Zhegalkin.signature n g where
  op := .xor
  wires := ![a, b]

/-- Binary AND line in the Zhegalkin basis. -/
private def lineAnd {n g : ℕ} (a b : Wire n g) : Line Zhegalkin.signature n g where
  op := .and
  wires := ![a, b]

/-! ### Figure 1 (`fig:ckt`, Section 1): `(x₁ × x₂) × (x₁ + x₂)` -/

/-- The FHE circuit of Figure 1 (`fig:ckt`, Section 1) computing `(x₁ ∧ x₂) ∧ (x₁ ⊕ x₂)`. -/
def figCkt : XAG 2 1 where
  size := 3
  program :=
    let p0 : Program Zhegalkin.signature 2 0 := .empty
    let p1 := p0.gate (lineAnd (.input 0) (.input 1))
    let p2 := p1.gate (lineXor (.input 0) (.input 1))
    p2.gate (lineAnd (.gate 0) (.gate 1))
  outputs := ![.gate 2]

/-- Figure 1 computes `(x 0 && x 1) && (x 0 ^^ x 1)`. -/
theorem figCkt_eval (x : Fin 2 → Bool) :
    figCkt.eval Zhegalkin.interpretation x 0 = ((x 0 && x 1) && (x 0 ^^ x 1)) := by
  rfl

/-- Over `GF(2)`, the Figure 1 expression `(x₁ ∧ x₂) ∧ (x₁ ⊕ x₂)` evaluates identically to `false`.
-/
theorem figCkt_eval_false (x : Fin 2 → Bool) :
    figCkt.eval Zhegalkin.interpretation x 0 = false := by
  rw [figCkt_eval]
  cases x 0 <;> cases x 1 <;> rfl

/-- Figure 1 has multiplicative complexity `MC = 2`. -/
theorem figCkt_mc : circuitMC figCkt = 2 := by rfl

/-- Figure 1 has multiplicative depth `MD = 2`. -/
theorem figCkt_md : circuitMD figCkt = 2 := by rfl

/-- Figure 1 has homomorphic evaluation cost `HE = 2² × 2 = 8`. -/
theorem figCkt_heCost : heCost figCkt = 8 := by rfl

/-! ### Figure 2 (`fig:unopt_fa` & `fig:opt_fa`, Sections 2.2, 2.3, and 3.1): Full Adder -/

/-- Specification of a 1-bit full adder on inputs `(a, b, cin)` returning `(sum, cout)`, where
`sum = a ⊕ b ⊕ cin` and `cout = majority(a, b, cin)`. -/
def fullAdderSpec (x : Fin 3 → Bool) : Fin 2 → Bool :=
  ![x 0 ^^ x 1 ^^ x 2, Cslib.majority 3 x]

/-- Figure 2(a) (`fig:unopt_fa`): unoptimized full adder XAG with `MC = 2`. The dashed complement
edge on `c_in` is represented by XOR with the free constant `1` gate (`g0`). -/
def unoptFullAdder : XAG 3 2 where
  size := 8
  program :=
    let p0 : Program Zhegalkin.signature 3 0 := .empty
    let p1 := p0.gate lineOne                              -- g0 = 1
    let p2 := p1.gate (lineAnd (.input 0) (.input 1))      -- g1 (n1) = a ∧ b
    let p3 := p2.gate (lineXor (.input 0) (.input 1))      -- g2 (n2) = a ⊕ b
    let p4 := p3.gate (lineXor (.gate 1) (.gate 2))        -- g3 (n3) = n1 ⊕ n2
    let p5 := p4.gate (lineXor (.input 2) (.gate 0))       -- g4 = ¬c_in
    let p6 := p5.gate (lineAnd (.gate 2) (.gate 4))        -- g5 (n4) = n2 ∧ ¬c_in
    let p7 := p6.gate (lineXor (.gate 2) (.input 2))       -- g6 (nsum) = n2 ⊕ c_in
    p7.gate (lineXor (.gate 3) (.gate 5))                  -- g7 (ncout) = n3 ⊕ n4
  outputs := ![.gate 6, .gate 7]

/-- Figure 2(b) (`fig:opt_fa`): MC-optimal full adder XAG with `MC = 1`. The dashed complement
edge on `n2` is represented by XOR with the free constant `1` gate (`g0`). -/
def optFullAdder : XAG 3 2 where
  size := 7
  program :=
    let p0 : Program Zhegalkin.signature 3 0 := .empty
    let p1 := p0.gate lineOne                              -- g0 = 1
    let p2 := p1.gate (lineXor (.input 0) (.input 1))      -- g1 (n1) = a ⊕ b
    let p3 := p2.gate (lineXor (.input 1) (.input 2))      -- g2 (n2) = b ⊕ c_in
    let p4 := p3.gate (lineXor (.gate 2) (.gate 0))        -- g3 = ¬n2
    let p5 := p4.gate (lineAnd (.gate 1) (.gate 3))        -- g4 (n3) = n1 ∧ ¬n2
    let p6 := p5.gate (lineXor (.gate 1) (.input 2))       -- g5 (n4, sum) = n1 ⊕ c_in
    p6.gate (lineXor (.gate 4) (.input 0))                 -- g6 (n5, cout) = n3 ⊕ a
  outputs := ![.gate 5, .gate 6]

/-- The unoptimized full adder of Figure 2(a) computes `fullAdderSpec`. -/
theorem unoptFullAdder_computes :
    unoptFullAdder.Computes Zhegalkin.interpretation fullAdderSpec := by
  intro x
  have h : ∀ a b c : Bool,
      unoptFullAdder.eval Zhegalkin.interpretation ![a, b, c] = fullAdderSpec ![a, b, c] := by
    decide
  have hx : x = ![x 0, x 1, x 2] := by
    funext i; fin_cases i <;> rfl
  rw [hx]
  exact h (x 0) (x 1) (x 2)

/-- The MC-optimal full adder of Figure 2(b) computes `fullAdderSpec`. -/
theorem optFullAdder_computes :
    optFullAdder.Computes Zhegalkin.interpretation fullAdderSpec := by
  intro x
  have h : ∀ a b c : Bool,
      optFullAdder.eval Zhegalkin.interpretation ![a, b, c] = fullAdderSpec ![a, b, c] := by
    decide
  have hx : x = ![x 0, x 1, x 2] := by
    funext i; fin_cases i <;> rfl
  rw [hx]
  exact h (x 0) (x 1) (x 2)

/-- The two full adder XAGs of Figure 2 are functionally equivalent. -/
theorem unoptFullAdder_equiv_optFullAdder :
    unoptFullAdder.eval Zhegalkin.interpretation = optFullAdder.eval Zhegalkin.interpretation := by
  funext x
  exact (unoptFullAdder_computes x).trans (optFullAdder_computes x).symm

/-- Figure 2(a) has multiplicative complexity `MC = 2` (Figure 2a caption and Section 3.1). -/
theorem unoptFullAdder_mc : circuitMC unoptFullAdder = 2 := by rfl

/-- Figure 2(a) has multiplicative depth `MD = 1`. -/
theorem unoptFullAdder_md : circuitMD unoptFullAdder = 1 := by rfl

/-- Figure 2(b) has multiplicative complexity `MC = 1` (Figure 2b caption and Section 3.1). -/
theorem optFullAdder_mc : circuitMC optFullAdder = 1 := by rfl

/-- Figure 2(b) has multiplicative depth `MD = 1`. -/
theorem optFullAdder_md : circuitMD optFullAdder = 1 := by rfl

/-- **Exact MC Optimality of the Full Adder** (Section 3.1): the exact multiplicative complexity of
the 1-bit full adder over `{⊕, ∧, 1}` is `1`, witnessed by `optFullAdder` (upper bound) and the
majority nonlinearity lower bound
`Cslib.Circuits.Boolean.Zhegalkin.sub_sum_digits_le_multiplicativeComplexity_majority`
(lower bound). -/
theorem fullAdder_multiplicativeComplexity_eq_one :
    Zhegalkin.multiplicativeComplexity fullAdderSpec = 1 := by
  apply le_antisymm
  · exact (multiplicativeComplexity_le_circuitMC optFullAdder optFullAdder_computes).trans
      (le_of_eq optFullAdder_mc)
  · obtain ⟨c, hc, hcost⟩ :=
      Zhegalkin.exists_computes_cost_eq_multiplicativeComplexity fullAdderSpec
    have hmaj : (c.comapOutputs (fun _ : Fin 1 => (1 : Fin 2))).Computes
        Zhegalkin.interpretation (single (Cslib.majority 3)) := by
      intro x
      funext o
      simp only [Circuit.eval_comapOutputs, Function.comp_apply, hc x, fullAdderSpec,
        Matrix.cons_val_one, Matrix.cons_val_zero, single_apply]
    have hlb := Zhegalkin.sub_sum_digits_le_multiplicativeComplexity_majority 3
    have hle := Zhegalkin.multiplicativeComplexity_le_of_computes
      (c.comapOutputs (fun _ : Fin 1 => (1 : Fin 2))) hmaj
    have hdigits : 3 - (Nat.digits 2 3).sum = 1 := by decide
    rw [hdigits] at hlb
    change Zhegalkin.multiplicativeComplexity (single (Cslib.majority 3)) ≤
      c.program.cost Zhegalkin.andCost at hle
    omega

private theorem unoptFullAdder_line0 (h : 0 < unoptFullAdder.size) :
    unoptFullAdder.program.lines ⟨0, h⟩ = { op := .one, wires := Fin.elim0 } := by
  have h0 : (⟨0, h⟩ : Fin unoptFullAdder.size) = Fin.castSucc (Fin.castSucc (Fin.castSucc
      (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last 0))))))) := rfl
  rw [h0]
  simp only [unoptFullAdder, lineOne, lineXor, lineAnd,
    Program.lines_gate_castSucc, Program.lines_gate_last]
  exact Line.ext rfl (by funext i; exact i.elim0)

private theorem unoptFullAdder_line1 (h : 1 < unoptFullAdder.size) :
    unoptFullAdder.program.lines ⟨1, h⟩ = { op := .and, wires := ![.input 0, .input 1] } := by
  have h1 : (⟨1, h⟩ : Fin unoptFullAdder.size) = Fin.castSucc (Fin.castSucc (Fin.castSucc
      (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last 1)))))) := rfl
  rw [h1]
  simp only [unoptFullAdder, lineOne, lineXor, lineAnd,
    Program.lines_gate_castSucc, Program.lines_gate_last]
  exact Line.ext rfl (by funext i; fin_cases i <;> rfl)

private theorem unoptFullAdder_line2 (h : 2 < unoptFullAdder.size) :
    unoptFullAdder.program.lines ⟨2, h⟩ = { op := .xor, wires := ![.input 0, .input 1] } := by
  have h2 : (⟨2, h⟩ : Fin unoptFullAdder.size) = Fin.castSucc (Fin.castSucc (Fin.castSucc
      (Fin.castSucc (Fin.castSucc (Fin.last 2))))) := rfl
  rw [h2]
  simp only [unoptFullAdder, lineOne, lineXor, lineAnd,
    Program.lines_gate_castSucc, Program.lines_gate_last]
  exact Line.ext rfl (by funext i; fin_cases i <;> rfl)

private theorem unoptFullAdder_line3 (h : 3 < unoptFullAdder.size) :
    unoptFullAdder.program.lines ⟨3, h⟩ =
      { op := .xor, wires := ![.gate ⟨1, by decide⟩, .gate ⟨2, by decide⟩] } := by
  have h3 : (⟨3, h⟩ : Fin unoptFullAdder.size) = Fin.castSucc (Fin.castSucc (Fin.castSucc
      (Fin.castSucc (Fin.last 3)))) := rfl
  rw [h3]
  simp only [unoptFullAdder, lineOne, lineXor, lineAnd,
    Program.lines_gate_castSucc, Program.lines_gate_last]
  exact Line.ext rfl (by funext i; fin_cases i <;> rfl)

private theorem unoptFullAdder_line4 (h : 4 < unoptFullAdder.size) :
    unoptFullAdder.program.lines ⟨4, h⟩ =
      { op := .xor, wires := ![.input 2, .gate ⟨0, by decide⟩] } := by
  have h4 : (⟨4, h⟩ : Fin unoptFullAdder.size) = Fin.castSucc (Fin.castSucc
      (Fin.castSucc (Fin.last 4))) := rfl
  rw [h4]
  simp only [unoptFullAdder, lineOne, lineXor, lineAnd,
    Program.lines_gate_castSucc, Program.lines_gate_last]
  exact Line.ext rfl (by funext i; fin_cases i <;> rfl)

private theorem unoptFullAdder_line5 (h : 5 < unoptFullAdder.size) :
    unoptFullAdder.program.lines ⟨5, h⟩ =
      { op := .and, wires := ![.gate ⟨2, by decide⟩, .gate ⟨4, by decide⟩] } := by
  have h5 : (⟨5, h⟩ : Fin unoptFullAdder.size) = Fin.castSucc (Fin.castSucc (Fin.last 5)) := rfl
  rw [h5]
  simp only [unoptFullAdder, lineOne, lineXor, lineAnd,
    Program.lines_gate_castSucc, Program.lines_gate_last]
  exact Line.ext rfl (by funext i; fin_cases i <;> rfl)

private theorem unoptFullAdder_line6 (h : 6 < unoptFullAdder.size) :
    unoptFullAdder.program.lines ⟨6, h⟩ =
      { op := .xor, wires := ![.gate ⟨2, by decide⟩, .input 2] } := by
  have h6 : (⟨6, h⟩ : Fin unoptFullAdder.size) = Fin.castSucc (Fin.last 6) := rfl
  rw [h6]
  simp only [unoptFullAdder, lineOne, lineXor, lineAnd,
    Program.lines_gate_castSucc, Program.lines_gate_last]
  exact Line.ext rfl (by funext i; fin_cases i <;> rfl)

private theorem unoptFullAdder_line7 (h : 7 < unoptFullAdder.size) :
    unoptFullAdder.program.lines ⟨7, h⟩ =
      { op := .xor, wires := ![.gate ⟨3, by decide⟩, .gate ⟨5, by decide⟩] } := by
  have h7 : (⟨7, h⟩ : Fin unoptFullAdder.size) = Fin.last 7 := rfl
  rw [h7]
  simp only [unoptFullAdder, lineOne, lineXor, lineAnd, Program.lines_gate_last]
  exact Line.ext rfl (by funext i; fin_cases i <;> rfl)

private theorem unoptFullAdder_size : unoptFullAdder.size = 8 := rfl

private theorem faninDigraph_adj_of_line {n g : ℕ} {p : Program Zhegalkin.signature n g}
    {j : Fin g} {l : Line Zhegalkin.signature n g} (hl : p.lines j = l)
    (k : Fin (Zhegalkin.signature.Arity l.op)) {w : Wire n g} (hw : l.wires k = w) :
    (faninDigraph p).Adj (.gate j) w := by
  rw [faninDigraph_adj_gate_iff, hl]
  exact ⟨k, hw⟩

/-- Non-trivial 4-feasible cut witness on Figure 2(a): the primary inputs and constant-`1` leaf
`{.input 0, .input 1, .input 2, .gate 0}` form a 4-feasible (and hence 6-feasible) cut of the
carry-out gate `ncout` (gate 7) in `unoptFullAdder` (Sections 2.2 and 3.1). -/
theorem unoptFullAdder_isKFeasibleCut :
    IsKFeasibleCut unoptFullAdder.program 4 (.gate ⟨7, by decide⟩)
      ({.input 0, .input 1, .input 2, .gate ⟨0, by decide⟩} :
        Finset (Wire 3 unoptFullAdder.size)) := by
  let L : Finset (Wire 3 unoptFullAdder.size) :=
    {.input 0, .input 1, .input 2, .gate ⟨0, by decide⟩}
  have hpi : ∀ u : Wire 3 unoptFullAdder.size, IsPrimaryInput unoptFullAdder.program u → u ∈ L := by
    intro u hu
    rw [isPrimaryInput_iff] at hu
    cases u with
    | input i => fin_cases i <;> simp [L]
    | gate j =>
      fin_cases j
      · simp [L]
      · exact (hu _ (faninDigraph_adj_of_line (unoptFullAdder_line1 _) 0 rfl)).elim
      · exact (hu _ (faninDigraph_adj_of_line (unoptFullAdder_line2 _) 0 rfl)).elim
      · exact (hu _ (faninDigraph_adj_of_line (unoptFullAdder_line3 _) 0 rfl)).elim
      · exact (hu _ (faninDigraph_adj_of_line (unoptFullAdder_line4 _) 0 rfl)).elim
      · exact (hu _ (faninDigraph_adj_of_line (unoptFullAdder_line5 _) 0 rfl)).elim
      · exact (hu _ (faninDigraph_adj_of_line (unoptFullAdder_line6 _) 0 rfl)).elim
      · exact (hu _ (faninDigraph_adj_of_line (unoptFullAdder_line7 _) 0 rfl)).elim
  rw [isKFeasibleCut_iff, isCut_iff]
  refine ⟨⟨fun u p hu hp => ⟨u, hpi u hu, List.mem_of_getLast? hp.2.2.1⟩, fun v hv => ?_⟩,
    by decide⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · refine ⟨.input 0, [.gate ⟨7, by decide⟩, .gate ⟨3, by decide⟩, .gate ⟨1, by decide⟩, .input 0],
      isPrimaryInput_input _ _, ⟨by decide, rfl, rfl, ?_⟩, by simp⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨faninDigraph_adj_of_line (unoptFullAdder_line7 _) 0 rfl,
      faninDigraph_adj_of_line (unoptFullAdder_line3 _) 0 rfl,
      faninDigraph_adj_of_line (unoptFullAdder_line1 _) 0 rfl⟩
  · refine ⟨.input 1, [.gate ⟨7, by decide⟩, .gate ⟨3, by decide⟩, .gate ⟨1, by decide⟩, .input 1],
      isPrimaryInput_input _ _, ⟨by decide, rfl, rfl, ?_⟩, by simp⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨faninDigraph_adj_of_line (unoptFullAdder_line7 _) 0 rfl,
      faninDigraph_adj_of_line (unoptFullAdder_line3 _) 0 rfl,
      faninDigraph_adj_of_line (unoptFullAdder_line1 _) 1 rfl⟩
  · refine ⟨.input 2, [.gate ⟨7, by decide⟩, .gate ⟨5, by decide⟩, .gate ⟨4, by decide⟩, .input 2],
      isPrimaryInput_input _ _, ⟨by decide, rfl, rfl, ?_⟩, by simp⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨faninDigraph_adj_of_line (unoptFullAdder_line7 _) 1 rfl,
      faninDigraph_adj_of_line (unoptFullAdder_line5 _) 1 rfl,
      faninDigraph_adj_of_line (unoptFullAdder_line4 _) 0 rfl⟩
  · have hpi0 : IsPrimaryInput unoptFullAdder.program (.gate ⟨0, by decide⟩) := by
      rw [isPrimaryInput_iff]
      intro w hw
      rw [faninDigraph_adj_gate_iff, unoptFullAdder_line0] at hw
      obtain ⟨k, _⟩ := hw
      exact k.elim0
    refine ⟨.gate ⟨0, by decide⟩, [.gate ⟨7, by decide⟩, .gate ⟨5, by decide⟩, .gate ⟨4, by decide⟩,
      .gate ⟨0, by decide⟩], hpi0, ⟨by decide, rfl, rfl, ?_⟩, by simp⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨faninDigraph_adj_of_line (unoptFullAdder_line7 _) 1 rfl,
      faninDigraph_adj_of_line (unoptFullAdder_line5 _) 1 rfl,
      faninDigraph_adj_of_line (unoptFullAdder_line4 _) 1 rfl⟩

/-- 1-AND-gate replacement sub-circuit for carry-out `cout = ((a ⊕ b) ∧ ¬(b ⊕ c_in)) ⊕ a` over the
5 cut leaves `(a, b, c_in, 1, a ⊕ b)`. -/
def faCoutRepl : XAG 5 1 where
  size := 4
  program :=
    let p0 : Program Zhegalkin.signature 5 0 := .empty
    let p1 := p0.gate (lineXor (.input 1) (.input 2))      -- r0 = b ⊕ c_in
    let p2 := p1.gate (lineXor (.gate 0) (.input 3))       -- r1 = ¬(b ⊕ c_in)
    let p3 := p2.gate (lineAnd (.input 4) (.gate 1))       -- r2 = (a ⊕ b) ∧ ¬(b ⊕ c_in)
    p3.gate (lineXor (.gate 2) (.input 0))                 -- r3 = r2 ⊕ a
  outputs := ![.gate 3]

private def faRoot : Fin unoptFullAdder.size :=
  ⟨7, Nat.lt_of_lt_of_eq (by decide) unoptFullAdder_size.symm⟩

private def faLeaves : Fin 5 → Wire 3 unoptFullAdder.size :=
  ![.input 0, .input 1, .input 2,
    .gate ⟨0, Nat.lt_of_lt_of_eq (by decide) unoptFullAdder_size.symm⟩,
    .gate ⟨2, Nat.lt_of_lt_of_eq (by decide) unoptFullAdder_size.symm⟩]

private theorem faLeaves_lt :
    ∀ i, wireRank (faLeaves i) < wireRank (Wire.gate faRoot : Wire 3 unoptFullAdder.size) :=
  fun i => by fin_cases i <;> decide

private theorem faRep_size :
    (replaceCut unoptFullAdder faRoot faLeaves faLeaves_lt faCoutRepl).size = 11 := by
  rw [replaceCut_size, unoptFullAdder_size]; rfl

private def faKeep :
    Finset (Fin (replaceCut unoptFullAdder faRoot faLeaves faLeaves_lt faCoutRepl).size) :=
  {⟨0, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩,
   ⟨2, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩,
   ⟨6, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩,
   ⟨7, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩,
   ⟨8, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩,
   ⟨9, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩,
   ⟨10, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩}

private theorem faKeep_closed :
    IsFaninClosed
      (replaceCut unoptFullAdder faRoot faLeaves faLeaves_lt faCoutRepl).program faKeep := by
  rw [isFaninClosed_iff]
  have hsz : unoptFullAdder.size = 8 := rfl
  have hfr : faCoutRepl.size = 4 := rfl
  have hfrv : faRoot.val = 7 := rfl
  let cRep := replaceCut unoptFullAdder faRoot faLeaves faLeaves_lt faCoutRepl
  intro j hj a k hk
  have hlt7 : ∀ (idx : Fin cRep.size) (h1 : idx.val < 7)
      (a' : Fin (Zhegalkin.signature.Arity (cRep.program.lines idx).op)) (k' : Fin cRep.size),
      (cRep.program.lines idx).wires a' = .gate k' →
      ∃ (p q : Fin unoptFullAdder.size), p.val = idx.val ∧ q.val < 7 ∧ k'.val = q.val ∧
        ∃ cIdx : Fin (Zhegalkin.signature.Arity (unoptFullAdder.program.lines p).op),
          (unoptFullAdder.program.lines p).wires cIdx = .gate q := by
    intro idx h1 a' k' hk'
    obtain ⟨hop, hw⟩ :=
      replaceCut_lines_lt unoptFullAdder faRoot faLeaves faLeaves_lt faCoutRepl idx h1
    have hw' := (hw a').symm.trans hk'
    cases horig : (unoptFullAdder.program.lines ⟨idx.val, by omega⟩).wires
        (Fin.cast (congrArg Zhegalkin.signature.Arity hop) a') with
    | input r => rw [horig, replaceCutWireMap_input] at hw'; cases hw'
    | gate q =>
      have hqlt : q.val < idx.val :=
        unoptFullAdder.program.lt_of_lines_wires_eq_gate ⟨idx.val, by omega⟩ _ q horig
      rw [horig, replaceCutWireMap_gate_lt faRoot _ (by change q.val < 7; omega)] at hw'
      injection hw' with hfin
      exact ⟨⟨idx.val, by omega⟩, q, rfl, by omega, (congrArg Fin.val hfin).symm, _, horig⟩
  have hmid7 : ∀ (idx : Fin cRep.size) (h1 : ¬ idx.val < 7) (h2 : idx.val < 7 + faCoutRepl.size)
      (a' : Fin (Zhegalkin.signature.Arity (cRep.program.lines idx).op)) (k' : Fin cRep.size),
      (cRep.program.lines idx).wires a' = .gate k' →
      k'.val = 0 ∨ k'.val = 2 ∨ k'.val = 7 ∨ k'.val = 8 ∨ k'.val = 9 := by
    intro idx h1 h2 a' k' hk'
    obtain ⟨hop, hw⟩ :=
      replaceCut_lines_mid unoptFullAdder faRoot faLeaves faLeaves_lt faCoutRepl idx h1 h2
    have hw' := (hw a').symm.trans hk'
    cases hrepl : (faCoutRepl.program.lines ⟨idx.val - faRoot.val, by omega⟩).wires
        (Fin.cast (congrArg Zhegalkin.signature.Arity hop) a') with
    | input b =>
      rw [hrepl] at hw'
      fin_cases b
      · simp [faLeaves, replaceCutWireMap_input] at hw'
      · simp [faLeaves, replaceCutWireMap_input] at hw'
      · simp [faLeaves, replaceCutWireMap_input] at hw'
      · change replaceCutWireMap faRoot _ (.gate ⟨0, _⟩) = .gate k' at hw'
        rw [replaceCutWireMap_gate_lt faRoot _ (by decide)] at hw'
        injection hw' with hfin
        exact Or.inl (congrArg Fin.val hfin).symm
      · change replaceCutWireMap faRoot _ (.gate ⟨2, _⟩) = .gate k' at hw'
        rw [replaceCutWireMap_gate_lt faRoot _ (by decide)] at hw'
        injection hw' with hfin
        exact Or.inr (Or.inl (congrArg Fin.val hfin).symm)
    | gate q =>
      rw [hrepl] at hw'
      injection hw' with hfin
      have hqval : k'.val = 7 + q.val := (congrArg Fin.val hfin).symm
      have hqlt : q.val < idx.val - faRoot.val :=
        faCoutRepl.program.lt_of_lines_wires_eq_gate ⟨idx.val - faRoot.val, by omega⟩ _ q hrepl
      omega
  have hline0_false : ∀ (p : Fin unoptFullAdder.size), p.val = 0 →
      ∀ (b : Fin (Zhegalkin.signature.Arity (unoptFullAdder.program.lines p).op)), False := by
    intro p hp b
    have heq : p = ⟨0, Nat.lt_of_lt_of_eq (by decide) unoptFullAdder_size.symm⟩ := Fin.ext hp
    subst heq
    rw [unoptFullAdder_line0] at b
    exact b.elim0
  have hline2_wires : ∀ (p : Fin unoptFullAdder.size), p.val = 2 → ∀ b q,
      (unoptFullAdder.program.lines p).wires b ≠ .gate q := by
    intro p hp b q hb
    have heq : p = ⟨2, Nat.lt_of_lt_of_eq (by decide) unoptFullAdder_size.symm⟩ := Fin.ext hp
    subst heq
    have h2 := unoptFullAdder_line2 (Nat.lt_of_lt_of_eq (by decide) unoptFullAdder_size.symm)
    generalize hl : unoptFullAdder.program.lines
        ⟨2, Nat.lt_of_lt_of_eq (by decide) unoptFullAdder_size.symm⟩ = l at b hb h2
    subst h2
    fin_cases b <;> cases hb
  have hline6_wires : ∀ (p : Fin unoptFullAdder.size), p.val = 6 → ∀ b q,
      (unoptFullAdder.program.lines p).wires b = .gate q → q.val = 2 := by
    intro p hp b q hb
    have heq : p = ⟨6, Nat.lt_of_lt_of_eq (by decide) unoptFullAdder_size.symm⟩ := Fin.ext hp
    subst heq
    have h6 := unoptFullAdder_line6 (Nat.lt_of_lt_of_eq (by decide) unoptFullAdder_size.symm)
    generalize hl : unoptFullAdder.program.lines
        ⟨6, Nat.lt_of_lt_of_eq (by decide) unoptFullAdder_size.symm⟩ = l at b hb h6
    subst h6
    fin_cases b
    · injection hb with hq; exact (congrArg Fin.val hq).symm
    · cases hb
  simp only [faKeep, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨p, _, hp, _, _, b, _⟩ := hlt7 _ (by decide) a k hk
    exact (hline0_false p hp b).elim
  · obtain ⟨p, q, hp, _, _, b, hb⟩ := hlt7 _ (by decide) a k hk
    exact (hline2_wires p hp b q hb).elim
  · obtain ⟨p, q, hp, _, hkq, b, hb⟩ := hlt7 _ (by decide) a k hk
    have hq2 := hline6_wires p hp b q hb
    exact Or.inr (Or.inl (Fin.ext (hkq.trans hq2)))
  all_goals
    rcases hmid7 _ (by decide) (by change _ < 7 + 4; decide) a k hk with
        hk0 | hk2 | hk7 | hk8 | hk9
    · exact Or.inl (Fin.ext hk0)
    · exact Or.inr (Or.inl (Fin.ext hk2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hk7))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hk8)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hk9))))))

private theorem faKeep_outs :
    ∀ o j,
      (replaceCut unoptFullAdder faRoot faLeaves faLeaves_lt faCoutRepl).outputs o = .gate j →
      j ∈ faKeep := by
  intro o j hj
  rw [replaceCut_outputs] at hj
  fin_cases o
  · change replaceCutWireMap faRoot _ (.gate ⟨6, _⟩) = .gate j at hj
    rw [replaceCutWireMap_gate_lt faRoot _ (by decide)] at hj
    injection hj with hfin
    have : j = ⟨6, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩ :=
      Fin.ext (congrArg Fin.val hfin).symm
    subst this
    simp only [faKeep, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    decide
  · change replaceCutWireMap faRoot _ (.gate faRoot) = .gate j at hj
    rw [replaceCutWireMap_gate_eq,
      wireCastLE_replaceCutOutputWire_of_gate faRoot faLeaves faLeaves_lt faCoutRepl
        (idx := ⟨3, by decide⟩) rfl] at hj
    injection hj with hfin
    have : j = ⟨10, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩ :=
      Fin.ext (congrArg Fin.val hfin).symm
    subst this
    simp only [faKeep, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    decide

/-- Algorithm 1 cut candidate on Figure 2(a) (`unoptFullAdder`): replaces gate 7 (`ncout`) by
`faCoutRepl` and prunes the dead MFFC `{g1, g3, g4, g5}` (eliminating both old AND gates). -/
def faOptCand : CutCandidate Zhegalkin.signature unoptFullAdder where
  root := faRoot
  arity := 5
  leaves := faLeaves
  leaves_lt := faLeaves_lt
  repl := faCoutRepl
  keep := faKeep
  keep_closed := faKeep_closed
  keep_outs := faKeep_outs

/-- **Algorithm 1 Full-Adder MC-Reduction Witness** (Section 2.3 and Section 3.1): `faOptCand` is
semantically valid on Figure 2(a), and running `cutBasedOptStep` with MC-gain produces a circuit
computing `fullAdderSpec` with `MC = 1 < 2 = circuitMC unoptFullAdder`. -/
theorem cutBasedOptStep_fullAdder_witness :
    faOptCand.IsValid Zhegalkin.interpretation ∧
    let gain : CutCandidate Zhegalkin.signature unoptFullAdder → ℕ :=
      fun cand => circuitMC unoptFullAdder - circuitMC cand.apply
    let cOut := cutBasedOptStep unoptFullAdder [faOptCand] gain
    cOut.Computes Zhegalkin.interpretation fullAdderSpec ∧
    circuitMC cOut = 1 ∧
    circuitMC cOut < circuitMC unoptFullAdder := by
  have hvalid : faOptCand.IsValid Zhegalkin.interpretation := by
    rw [CutCandidate.isValid_iff]
    intro x
    have h7 : unoptFullAdder.program.trace Zhegalkin.interpretation x (.gate faRoot) =
        unoptFullAdder.eval Zhegalkin.interpretation x 1 := rfl
    have hev : unoptFullAdder.eval Zhegalkin.interpretation x 1 = Cslib.majority 3 x := by
      rw [unoptFullAdder_computes x]; rfl
    have h0 : unoptFullAdder.program.trace Zhegalkin.interpretation x (faLeaves 0) = x 0 := rfl
    have h1 : unoptFullAdder.program.trace Zhegalkin.interpretation x (faLeaves 1) = x 1 := rfl
    have h2 : unoptFullAdder.program.trace Zhegalkin.interpretation x (faLeaves 2) = x 2 := rfl
    have h3 : unoptFullAdder.program.trace Zhegalkin.interpretation x (faLeaves 3) = true := by
      change unoptFullAdder.program.trace Zhegalkin.interpretation x
        (.gate ⟨0, Nat.lt_of_lt_of_eq (by decide) unoptFullAdder_size.symm⟩) = true
      rw [Program.trace_gate, unoptFullAdder_line0]
      rfl
    have h4 : unoptFullAdder.program.trace Zhegalkin.interpretation x (faLeaves 4) =
        (x 0 ^^ x 1) := by
      change unoptFullAdder.program.trace Zhegalkin.interpretation x
        (.gate ⟨2, Nat.lt_of_lt_of_eq (by decide) unoptFullAdder_size.symm⟩) = (x 0 ^^ x 1)
      rw [Program.trace_gate, unoptFullAdder_line2]
      rfl
    have hl : (fun i => unoptFullAdder.program.trace Zhegalkin.interpretation x (faLeaves i)) =
        ![x 0, x 1, x 2, true, x 0 ^^ x 1] := by
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    dsimp only [faOptCand]
    rw [hl, h7, hev]
    have hdec : ∀ a b c : Bool,
        faCoutRepl.eval Zhegalkin.interpretation ![a, b, c, true, a ^^ b] 0 =
          Cslib.majority 3 ![a, b, c] := by decide
    have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
    conv_rhs => rw [hx]
    exact hdec (x 0) (x 1) (x 2)
  have hmc_apply : circuitMC faOptCand.apply = 1 := by
    change circuitMC (pruneCircuit
      (replaceCut unoptFullAdder faRoot faLeaves faLeaves_lt faCoutRepl)
      faKeep faKeep_closed faKeep_outs) = 1
    rw [circuitMC_pruneCircuit_eq_sum]
    have h0 : Zhegalkin.andCost ((replaceCut unoptFullAdder faRoot faLeaves faLeaves_lt
        faCoutRepl).program.lines
        ⟨0, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩).op = 0 := by
      obtain ⟨hop, _⟩ :=
        replaceCut_lines_lt unoptFullAdder faRoot faLeaves faLeaves_lt faCoutRepl
          ⟨0, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩ (by decide)
      dsimp only at hop
      exact (congrArg Zhegalkin.andCost hop).trans (by rw [unoptFullAdder_line0]; rfl)
    have h2 : Zhegalkin.andCost ((replaceCut unoptFullAdder faRoot faLeaves faLeaves_lt
        faCoutRepl).program.lines
        ⟨2, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩).op = 0 := by
      obtain ⟨hop, _⟩ :=
        replaceCut_lines_lt unoptFullAdder faRoot faLeaves faLeaves_lt faCoutRepl
          ⟨2, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩ (by decide)
      dsimp only at hop
      exact (congrArg Zhegalkin.andCost hop).trans (by rw [unoptFullAdder_line2]; rfl)
    have h6 : Zhegalkin.andCost ((replaceCut unoptFullAdder faRoot faLeaves faLeaves_lt
        faCoutRepl).program.lines
        ⟨6, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩).op = 0 := by
      obtain ⟨hop, _⟩ :=
        replaceCut_lines_lt unoptFullAdder faRoot faLeaves faLeaves_lt faCoutRepl
          ⟨6, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩ (by decide)
      dsimp only at hop
      exact (congrArg Zhegalkin.andCost hop).trans (by rw [unoptFullAdder_line6]; rfl)
    have hfa_cost : ∀ j : Fin faCoutRepl.size,
        Zhegalkin.andCost (faCoutRepl.program.lines j).op = if j.val = 2 then 1 else 0 := by
      intro j; fin_cases j <;> rfl
    have h7 : Zhegalkin.andCost ((replaceCut unoptFullAdder faRoot faLeaves faLeaves_lt
        faCoutRepl).program.lines
        ⟨7, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩).op = 0 := by
      obtain ⟨hop, _⟩ :=
        replaceCut_lines_mid unoptFullAdder faRoot faLeaves faLeaves_lt faCoutRepl
          ⟨7, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩ (by decide) (by decide)
      exact (congrArg Zhegalkin.andCost hop).trans ((hfa_cost _).trans rfl)
    have h8 : Zhegalkin.andCost ((replaceCut unoptFullAdder faRoot faLeaves faLeaves_lt
        faCoutRepl).program.lines
        ⟨8, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩).op = 0 := by
      obtain ⟨hop, _⟩ :=
        replaceCut_lines_mid unoptFullAdder faRoot faLeaves faLeaves_lt faCoutRepl
          ⟨8, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩ (by decide) (by decide)
      exact (congrArg Zhegalkin.andCost hop).trans ((hfa_cost _).trans rfl)
    have h9 : Zhegalkin.andCost ((replaceCut unoptFullAdder faRoot faLeaves faLeaves_lt
        faCoutRepl).program.lines
        ⟨9, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩).op = 1 := by
      obtain ⟨hop, _⟩ :=
        replaceCut_lines_mid unoptFullAdder faRoot faLeaves faLeaves_lt faCoutRepl
          ⟨9, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩ (by decide) (by decide)
      exact (congrArg Zhegalkin.andCost hop).trans ((hfa_cost _).trans rfl)
    have h10 : Zhegalkin.andCost ((replaceCut unoptFullAdder faRoot faLeaves faLeaves_lt
        faCoutRepl).program.lines
        ⟨10, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩).op = 0 := by
      obtain ⟨hop, _⟩ :=
        replaceCut_lines_mid unoptFullAdder faRoot faLeaves faLeaves_lt faCoutRepl
          ⟨10, Nat.lt_of_lt_of_eq (by decide) faRep_size.symm⟩ (by decide) (by decide)
      exact (congrArg Zhegalkin.andCost hop).trans ((hfa_cost _).trans rfl)
    rw [faKeep]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Fin.mk.injEq, Nat.reduceEqDiff, or_self, not_false_eq_true,
      h0, h2, h6, h7, h8, h9, h10]
    rfl
  have hgain : 0 < circuitMC unoptFullAdder - circuitMC faOptCand.apply := by
    rw [unoptFullAdder_mc, hmc_apply]; decide
  have hstep : cutBasedOptStep unoptFullAdder [faOptCand]
      (fun cand => circuitMC unoptFullAdder - circuitMC cand.apply) = faOptCand.apply :=
    cutBasedOptStep_singleton faOptCand _ hgain
  refine ⟨hvalid, ?_, ?_, ?_⟩
  · intro x
    rw [congrFun (eval_cutBasedOptStep fun cand hc => by
      simp only [List.mem_singleton] at hc; subst hc; exact hvalid) x]
    exact unoptFullAdder_computes x
  · rw [hstep, hmc_apply]
  · rw [hstep, hmc_apply, unoptFullAdder_mc]
    decide

/-! ### Section 4.3: Cycle-Banning Suboptimality Witness -/

/-- Specification of 3-input parity `x₀ ⊕ x₁ ⊕ x₂`. -/
def parity3Spec (x : Fin 3 → Bool) : Fin 1 → Bool :=
  ![x 0 ^^ x 1 ^^ x 2]

/-- Optimal `MC = 0, MD = 0` XAG for `x₀ ⊕ x₁ ⊕ x₂`: `g0 = x₀ ⊕ x₁`, `g1 = g0 ⊕ x₂`. -/
def cyclicExampleOpt : XAG 3 1 where
  size := 2
  program :=
    let p0 : Program Zhegalkin.signature 3 0 := .empty
    let p1 := p0.gate (lineXor (.input 0) (.input 1))
    p1.gate (lineXor (.gate 0) (.input 2))
  outputs := ![.gate 1]

/-- Acyclic-node-only fallback XAG for `x₀ ⊕ x₁ ⊕ x₂` with `MC = 1, MD = 1, HE = 1`:
`g0 = x₀ ∧ x₀`, `g1 = g0 ⊕ x₁`, `g2 = g1 ⊕ x₂`. -/
def cyclicExampleFallback : XAG 3 1 where
  size := 3
  program :=
    let p0 : Program Zhegalkin.signature 3 0 := .empty
    let p1 := p0.gate (lineAnd (.input 0) (.input 0))
    let p2 := p1.gate (lineXor (.gate 0) (.input 1))
    p2.gate (lineXor (.gate 1) (.input 2))
  outputs := ![.gate 2]

/-- Concrete sound e-graph for `x₀ ⊕ x₁ ⊕ x₂` containing a 2-cycle `3 ↔ 4` (from tracing the
valid inverse rewrite `x₀ ⊕ x₁ = (x₀ ⊕ x₁ ⊕ x₂) ⊕ x₂`), plus an acyclic `MC = 1` fallback path
`4 → 6 → 5 → 0`. -/
def cyclicExampleEGraph : EGraph Zhegalkin.signature 3 1 where
  nextId := 7
  enodes :=
    [ (0, .input 0),
      (1, .input 1),
      (2, .input 2),
      (3, .gate .xor ![0, 1]),
      (3, .gate .xor ![4, 2]),
      (4, .gate .xor ![3, 2]),
      (5, .gate .and ![0, 0]),
      (6, .gate .xor ![5, 1]),
      (4, .gate .xor ![6, 2]) ]
  merges := []
  roots := ![4]

/-- Semantic soundness of `cyclicExampleEGraph` for `parity3Spec`. -/
theorem cyclicExampleEGraph_sound :
    cyclicExampleEGraph.Sound Zhegalkin.interpretation parity3Spec := by
  let sem : ℕ → (Fin 3 → Bool) → Bool
    | 0, x => x 0
    | 1, x => x 1
    | 2, x => x 2
    | 3, x => x 0 ^^ x 1
    | 4, x => x 0 ^^ x 1 ^^ x 2
    | 5, x => x 0
    | 6, x => x 0 ^^ x 1
    | _, _ => false
  rw [EGraph.sound_iff]
  refine ⟨sem, EGraph.validValuation_iff.mpr
    ⟨fun p hp x => ?_, fun _ h => (List.not_mem_nil h).elim, fun o x => ?_⟩⟩
  · simp only [cyclicExampleEGraph, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [ENode.eval_input, ENode.eval_gate, Zhegalkin.interpretation_xor,
        Zhegalkin.interpretation_and, Matrix.cons_val_zero, Matrix.cons_val_one, sem] <;>
      cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
  · fin_cases o; rfl

/-- Distinct e-classes in `cyclicExampleEGraph` are never equated by congruence closure. -/
private theorem cyclicExampleEGraph_equiv_iff {a b : ℕ} :
    cyclicExampleEGraph.Equiv a b ↔ a = b := by
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | of_merge hm => exact (List.not_mem_nil hm).elim
    | cong_input ha hb =>
      simp only [cyclicExampleEGraph, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at ha hb
      rcases ha with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ |
        ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
      rcases hb with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
        ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      simp only [ENode.input.injEq, reduceCtorEq] at h1 h2
      all_goals first | rfl | (rw [h1] at h2; cases h2)
    | @cong_gate a b op args₁ args₂ ha hb _ ih =>
      simp only [cyclicExampleEGraph, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at ha hb
      have hargs : args₁ = args₂ := funext ih
      subst hargs
      rcases ha with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ |
        ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases hb with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
        ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      all_goals
        first
        | rfl
        | (cases h1; done)
        | (cases h2; done)
        | (cases h1; cases h2)
        | (cases h1; injection h2 with _ he;
           have h0 := congrFun he 0; simp at h0)
  · rintro rfl; exact .refl _

/-- The `MC = 0, MD = 0, HE = 0` circuit `cyclicExampleOpt` is extractable from
`cyclicExampleEGraph`. -/
theorem cyclicExampleOpt_isExtractedFrom :
    IsExtractedFrom cyclicExampleEGraph cyclicExampleOpt := by
  let cls : Wire 3 cyclicExampleOpt.size → ℕ
    | .input i => i.val
    | .gate j => if j.val = 0 then 3 else 4
  rw [isExtractedFrom_iff]
  refine ⟨cls, isExtraction_iff.mpr ⟨fun i => ?_, fun j => ?_, fun o => ?_⟩⟩
  · fin_cases i
    · exact ⟨0, .refl _, by simp [cyclicExampleEGraph]⟩
    · exact ⟨1, .refl _, by simp [cyclicExampleEGraph]⟩
    · exact ⟨2, .refl _, by simp [cyclicExampleEGraph]⟩
  · fin_cases j
    · refine ⟨3, ![0, 1], .refl _, ?_, fun a => by fin_cases a <;> exact .refl _⟩
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))
    · refine ⟨4, ![3, 2], .refl _, ?_, fun a => by fin_cases a <;> exact .refl _⟩
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · fin_cases o; exact .refl _

/-- The `MC = 0` e-node `(4, xor ![3, 2])` lies on the 2-cycle `4 → 3 → 4` in
`cyclicExampleEGraph`. -/
theorem cyclicExample_enode_isCyclic :
    IsCyclicENode cyclicExampleEGraph 4 (.gate .xor ![3, 2]) := by
  rw [isCyclicENode_iff]
  refine ⟨.xor, ![3, 2], 0, rfl, Or.inr (Relation.TransGen.single ?_)⟩
  rw [EGraph.classAdj_iff]
  exact ⟨3, .xor, ![4, 2], 0, .refl 3, by simp [cyclicExampleEGraph], .refl 4⟩

private theorem cyclicExampleEGraph_classAdj_spec {x y : ℕ}
    (h : cyclicExampleEGraph.ClassAdj x y) :
    (x = 0 → False) ∧ (x = 1 → False) ∧ (x = 2 → False) ∧
    (x = 5 → y = 0) ∧ (x = 6 → y = 5 ∨ y = 1) := by
  rw [EGraph.classAdj_iff] at h
  obtain ⟨id, op, args, k, hxi, hmem, hky⟩ := h
  rw [cyclicExampleEGraph_equiv_iff] at hxi hky
  subst hxi; subst hky
  simp only [cyclicExampleEGraph, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · cases h
  · cases h
  · cases h
  · exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · cases h; exact ⟨by omega, by omega, by omega, fun _ => by fin_cases k <;> rfl, by omega⟩
  · cases h; exact ⟨by omega, by omega, by omega, by omega, fun _ => by
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl⟩
  · exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- No class in `{0, 1, 2}` has any outgoing `ClassAdj` paths in `cyclicExampleEGraph`. -/
private theorem cyclicExampleEGraph_not_reaches_from_input {a b : ℕ}
    (hreach : Relation.TransGen cyclicExampleEGraph.ClassAdj a b)
    (ha : a = 0 ∨ a = 1 ∨ a = 2) : False := by
  refine Relation.TransGen.head_induction_on
    (motive := fun x _ => x = 0 ∨ x = 1 ∨ x = 2 → False)
    hreach (fun h hx => ?_) (fun h _ _ hx => ?_) ha
  · have hs := cyclicExampleEGraph_classAdj_spec h
    rcases hx with rfl | rfl | rfl
    · exact hs.1 rfl
    · exact hs.2.1 rfl
    · exact hs.2.2.1 rfl
  · have hs := cyclicExampleEGraph_classAdj_spec h
    rcases hx with rfl | rfl | rfl
    · exact hs.1 rfl
    · exact hs.2.1 rfl
    · exact hs.2.2.1 rfl

/-- No class in `{5, 6}` can reach `4` or `6` in `cyclicExampleEGraph`. -/
private theorem cyclicExampleEGraph_not_reaches_from_acyclic {a b : ℕ}
    (hreach : Relation.TransGen cyclicExampleEGraph.ClassAdj a b)
    (ha : a = 5 ∨ a = 6) :
    (b = 0 ∨ b = 1 ∨ b = 5) ∧ b ≠ 4 ∧ b ≠ 6 := by
  induction hreach with
  | single h =>
    have hs := cyclicExampleEGraph_classAdj_spec h
    rcases ha with rfl | rfl
    · have hb := hs.2.2.2.1 rfl; subst hb; exact ⟨Or.inl rfl, by omega, by omega⟩
    · rcases hs.2.2.2.2 rfl with rfl | rfl
      · exact ⟨Or.inr (Or.inr rfl), by omega, by omega⟩
      · exact ⟨Or.inr (Or.inl rfl), by omega, by omega⟩
  | tail _ hstep ih =>
    obtain ⟨hc, _, _⟩ := ih
    have hs := cyclicExampleEGraph_classAdj_spec hstep
    rcases hc with rfl | rfl | rfl
    · exact (hs.1 rfl).elim
    · exact (hs.2.1 rfl).elim
    · have hd := hs.2.2.2.1 rfl; subst hd; exact ⟨Or.inl rfl, by omega, by omega⟩

/-- `cyclicExampleFallback` (`MC = 1, MD = 1, HE = 1`) is a valid cycle-banned extraction from
`cyclicExampleEGraph`, showing the restricted extraction set is nonempty. -/
theorem cyclicExampleFallback_isAcyclicNodeExtraction :
    ∃ cls, IsAcyclicNodeExtraction cyclicExampleEGraph cyclicExampleFallback cls := by
  let cls : Wire 3 cyclicExampleFallback.size → ℕ
    | .input i => i.val
    | .gate j =>
      match j.val with
      | 0 => 5
      | 1 => 6
      | _ => 4
  refine ⟨cls, isAcyclicNodeExtraction_iff.mpr ⟨fun i => ?_, fun j => ?_, fun o => ?_⟩⟩
  · fin_cases i
    · exact ⟨0, .refl _, by simp [cyclicExampleEGraph]⟩
    · exact ⟨1, .refl _, by simp [cyclicExampleEGraph]⟩
    · exact ⟨2, .refl _, by simp [cyclicExampleEGraph]⟩
  · fin_cases j
    · refine ⟨5, ![0, 0], .refl _, by simp [cyclicExampleEGraph]; rfl, ?_,
        fun a => by fin_cases a <;> exact .refl _⟩
      rw [isCyclicENode_iff]
      rintro ⟨op, args, k, hEq, hcyc⟩
      cases hEq
      rcases hcyc with heq | hreach
      · rw [cyclicExampleEGraph_equiv_iff] at heq; fin_cases k <;> cases heq
      · have h0 : (![0, 0] : Fin 2 → ℕ) k = 0 := by fin_cases k <;> rfl
        rw [h0] at hreach
        exact cyclicExampleEGraph_not_reaches_from_input hreach (Or.inl rfl)
    · refine ⟨6, ![5, 1], .refl _, by simp [cyclicExampleEGraph]; rfl, ?_,
        fun a => by fin_cases a <;> exact .refl _⟩
      rw [isCyclicENode_iff]
      rintro ⟨op, args, k, hEq, hcyc⟩
      cases hEq
      rcases hcyc with heq | hreach
      · rw [cyclicExampleEGraph_equiv_iff] at heq; fin_cases k <;> cases heq
      · fin_cases k
        · exact (cyclicExampleEGraph_not_reaches_from_acyclic hreach (Or.inl rfl)).2.2 rfl
        · exact cyclicExampleEGraph_not_reaches_from_input hreach (Or.inr (Or.inl rfl))
    · refine ⟨4, ![6, 2], .refl _, ?_, ?_,
        fun a => by fin_cases a <;> exact .refl _⟩
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
      · rw [isCyclicENode_iff]
        rintro ⟨op, args, k, hEq, hcyc⟩
        cases hEq
        rcases hcyc with heq | hreach
        · rw [cyclicExampleEGraph_equiv_iff] at heq; fin_cases k <;> cases heq
        · fin_cases k
          · exact (cyclicExampleEGraph_not_reaches_from_acyclic hreach (Or.inr rfl)).2.1 rfl
          · exact cyclicExampleEGraph_not_reaches_from_input hreach (Or.inr (Or.inr rfl))
  · fin_cases o; exact .refl _

private theorem enode_gate_args_eq {op₁ op₂ : Zhegalkin.Op}
    {f₁ : Fin (Zhegalkin.signature.Arity op₁) → ℕ}
    {f₂ : Fin (Zhegalkin.signature.Arity op₂) → ℕ}
    (hop : op₁ = op₂)
    (h : ENode.gate (σ := Zhegalkin.signature) (n := 3) op₁ f₁ =
      ENode.gate (σ := Zhegalkin.signature) (n := 3) op₂ f₂)
    (k : Fin (Zhegalkin.signature.Arity op₂)) :
    f₁ (Fin.cast (congrArg Zhegalkin.signature.Arity hop.symm) k) = f₂ k := by
  cases h
  rfl

/-- **Section 4.3 Cycle-Banning Degradation Theorem**: in the semantically sound e-graph
`cyclicExampleEGraph`, unrestricted extraction finds `cyclicExampleOpt` with `MC = 0, MD = 0,
HE = 0`, whereas banning cyclic e-nodes (as in `egg`'s default ILP formulation) leaves the
feasible set nonempty (`cyclicExampleFallback`) yet forces every feasible extraction `c` to have
`1 ≤ circuitMC c`, `1 ≤ circuitMD c`, and `1 ≤ heCost c`. -/
theorem cycleBanning_strictly_worsens_cost :
    cyclicExampleEGraph.Sound Zhegalkin.interpretation parity3Spec ∧
    IsExtractedFrom cyclicExampleEGraph cyclicExampleOpt ∧
    circuitMC cyclicExampleOpt = 0 ∧
    heCost cyclicExampleOpt = 0 ∧
    (∃ cls, IsAcyclicNodeExtraction cyclicExampleEGraph cyclicExampleFallback cls) ∧
    ∀ (c : XAG 3 1) (cls : Wire 3 c.size → ℕ),
      IsAcyclicNodeExtraction cyclicExampleEGraph c cls →
      1 ≤ circuitMC c ∧ 1 ≤ circuitMD c ∧ 1 ≤ heCost c := by
  refine ⟨cyclicExampleEGraph_sound, cyclicExampleOpt_isExtractedFrom, rfl, rfl,
    cyclicExampleFallback_isAcyclicNodeExtraction, fun c cls hacyc => ?_⟩
  rw [isAcyclicNodeExtraction_iff] at hacyc
  have hout : cls (c.outputs 0) = 4 := cyclicExampleEGraph_equiv_iff.mp (hacyc.2.2 0)
  have hnot_in : ∀ (i : Fin 3), cls (.input i) ≠ 4 := by
    intro i hi
    obtain ⟨id, heq, hmem⟩ := hacyc.1 i
    rw [cyclicExampleEGraph_equiv_iff] at heq
    rw [← heq, hi] at hmem
    simp [cyclicExampleEGraph] at hmem
  cases ho : c.outputs 0 with
  | input i => exact (hnot_in i (ho ▸ hout)).elim
  | gate j4 =>
    rw [ho] at hout
    obtain ⟨id4, args4, heq4, hmem4, hncyc4, hargs4⟩ := hacyc.2.1 j4
    rw [cyclicExampleEGraph_equiv_iff] at heq4
    rw [← heq4, hout] at hmem4 hncyc4
    simp only [cyclicExampleEGraph, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem4
    rcases hmem4 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h4a⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨_, h4b⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact (hncyc4 (h4a ▸ cyclicExample_enode_isCyclic)).elim
    · omega
    · omega
    · have harg6 : ∃ a4 : Fin (Zhegalkin.signature.Arity (c.program.lines j4).op),
          cls ((c.program.lines j4).wires a4) = 6 := by
        have hop4 : (c.program.lines j4).op = .xor := by injection h4b
        let a4 : Fin (Zhegalkin.signature.Arity (c.program.lines j4).op) :=
          Fin.cast (congrArg Zhegalkin.signature.Arity hop4.symm) 0
        refine ⟨a4, ?_⟩
        have ha4_eq := cyclicExampleEGraph_equiv_iff.mp (hargs4 a4)
        exact ha4_eq.trans (enode_gate_args_eq hop4 h4b 0)
      obtain ⟨a4, ha4⟩ := harg6
      have hnot_in6 : ∀ (i : Fin 3), cls (.input i) ≠ 6 := by
        intro i hi
        obtain ⟨id, heq, hmem⟩ := hacyc.1 i
        rw [cyclicExampleEGraph_equiv_iff] at heq
        rw [← heq, hi] at hmem
        simp [cyclicExampleEGraph] at hmem
      cases hw6 : (c.program.lines j4).wires a4 with
      | input i => exact (hnot_in6 i (hw6 ▸ ha4)).elim
      | gate j6 =>
        rw [hw6] at ha4
        obtain ⟨id6, args6, heq6, hmem6, _, hargs6⟩ := hacyc.2.1 j6
        rw [cyclicExampleEGraph_equiv_iff] at heq6
        rw [← heq6, ha4] at hmem6
        simp only [cyclicExampleEGraph, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hmem6
        rcases hmem6 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨_, h6b⟩ | ⟨h, _⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · have harg5 : ∃ a6 : Fin (Zhegalkin.signature.Arity (c.program.lines j6).op),
              cls ((c.program.lines j6).wires a6) = 5 := by
            have hop6 : (c.program.lines j6).op = .xor := by injection h6b
            let a6 : Fin (Zhegalkin.signature.Arity (c.program.lines j6).op) :=
              Fin.cast (congrArg Zhegalkin.signature.Arity hop6.symm) 0
            refine ⟨a6, ?_⟩
            have ha6_eq := cyclicExampleEGraph_equiv_iff.mp (hargs6 a6)
            exact ha6_eq.trans (enode_gate_args_eq hop6 h6b 0)
          obtain ⟨a6, ha6⟩ := harg5
          have hnot_in5 : ∀ (i : Fin 3), cls (.input i) ≠ 5 := by
            intro i hi
            obtain ⟨id, heq, hmem⟩ := hacyc.1 i
            rw [cyclicExampleEGraph_equiv_iff] at heq
            rw [← heq, hi] at hmem
            simp [cyclicExampleEGraph] at hmem
          cases hw5 : (c.program.lines j6).wires a6 with
          | input i => exact (hnot_in5 i (hw5 ▸ ha6)).elim
          | gate j5 =>
            rw [hw5] at ha6
            obtain ⟨id5, args5, heq5, hmem5, _, _⟩ := hacyc.2.1 j5
            rw [cyclicExampleEGraph_equiv_iff] at heq5
            rw [← heq5, ha6] at hmem5
            simp only [cyclicExampleEGraph, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at hmem5
            rcases hmem5 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h5b⟩ |
              ⟨h, _⟩ | ⟨h, _⟩
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · have hop5 : (c.program.lines j5).op = .and := by
                injection h5b with hop _
              have hcost5 : Zhegalkin.andCost (c.program.lines j5).op = 1 := by
                rw [hop5]; rfl
              have hmd5 : 1 ≤ wireMD c.program (.gate j5) := by
                rw [wireMD_gate, hcost5]; omega
              have hmd6 : 1 ≤ wireMD c.program (.gate j6) := by
                rw [wireMD_gate]
                have hle : wireMD c.program ((c.program.lines j6).wires a6) ≤
                    Finset.univ.sup (fun k => wireMD c.program ((c.program.lines j6).wires k)) :=
                  Finset.le_sup (f := fun k => wireMD c.program ((c.program.lines j6).wires k))
                    (Finset.mem_univ a6)
                rw [hw5] at hle
                omega
              have hmd4 : 1 ≤ wireMD c.program (.gate j4) := by
                rw [wireMD_gate]
                have hle : wireMD c.program ((c.program.lines j4).wires a4) ≤
                    Finset.univ.sup (fun k => wireMD c.program ((c.program.lines j4).wires k)) :=
                  Finset.le_sup (f := fun k => wireMD c.program ((c.program.lines j4).wires k))
                    (Finset.mem_univ a4)
                rw [hw6] at hle
                omega
              have hmd_c : 1 ≤ circuitMD c := by
                have := wireMD_output_le_circuitMD c 0
                rw [ho] at this
                omega
              have hmc_c : 1 ≤ circuitMC c := hmd_c.trans (circuitMD_le_circuitMC c)
              have hhe_c : 1 ≤ heCost c := by
                rw [heCost_eq]
                exact Nat.mul_pos (Nat.pow_pos hmd_c) hmc_c
              exact ⟨hmc_c, hmd_c, hhe_c⟩
            · omega
            · omega
        · omega

end Papers.arxiv_2506_12883
