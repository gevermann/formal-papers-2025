module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Averkov, Gregory Emdin, Viktoriia
   Krivogornitsyna, Alexander S. Kulikov, Fedor Kurmazov, Alexander Smal, Vsevolod Vaskin,
   "Simplifier: A New Tool for Boolean Circuit Simplification", arXiv:2503.19103,
   https://arxiv.org/abs/2503.19103. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Composition
public import Cslib.Foundations.Data.BitString
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2503_19103.Defs

import CslibFrontier.Computability.Circuit.Program
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic

/-!
# Circuit Representation Formats, Symmetries, and Subcircuit Replacement (`arXiv:2503.19103`, §§1–4)

This module formalizes the AIG and BENCH circuit representation formats (Section 2,
`section:formats`), the database symmetry reductions and normal-function invariance (Section 3.1),
soundness of local subcircuit replacement (Section 3.2), the 7-gate and 5-gate full-adder example
(Section 1.2, `fig:fa`), and miter-circuit equivalence checking (Section 4.1) from Averkov et al.,
*Simplifier: A New Tool for Boolean Circuit Simplification* (`arXiv:2503.19103`,
`main.tex`).

## Main definitions

* `AigOp`, `aigSignature`, `aigInterpretation`, `AigCircuit`: And-Inverter Graph (AIG) basis and
  circuits whose size counts binary AND nodes with edge and output negations free (`main.tex:409`).
* `BenchOp`, `benchSignature`, `benchInterpretation`, `BenchCircuit`: BENCH basis (`NOT`, `AND`,
  `NAND`, `OR`, `NOR`, `XOR`, `XNOR`) on `Cslib.Circuits.Circuit` (`main.tex:416`).
* `IsNormalFun`: Knuth's normal Boolean functions satisfying `f 0 = 0` (`main.tex:439-440`).
* `IsAcyclicSubcircuit`: induced subcircuit with no external feedback path from an internal gate
  of the subcircuit back to one of its subcircuit inputs.
* `fullAdderSpec`, `fullAdder7`, `fullAdder5`: specification and size-7 / size-5 BENCH full-adder
  circuits (`main.tex:288-336`, `fig:fa`).
* `miterBenchCircuit`: BENCH miter circuit comparing two `(n, m + 1)` BENCH circuits
  (`main.tex:781-782`).

## Main results

* `aig_hasPositiveArity`, `aig_fanInAtMost_two`, `bench_hasPositiveArity`, `bench_fanInAtMost_two`:
  both AIG and BENCH programs satisfy positive arity and fan-in at most `2`.
* `card_three_distinct_boolPred3`: `Nat.choose (Fintype.card (Cslib.BooleanFunction 3)) 3 = 2763520`
  (`main.tex:432`).
* `Circuit.computes_permuteInputsOutputs`, `AigCircuit.computes_permuteInputsOutputs`:
  input and output permutations preserve circuit size (`main.tex:436`).
* `AigCircuit.eval_negateInputsOutputs`, `exists_normal_aigCircuit_equiv`: input and output
  negations preserve AIG circuit size, reducing the AIG search space to normal functions
  (`main.tex:437-440`).
* `exists_replace_subcircuit`: replacing an acyclic induced subcircuit `G` with an equivalent
  circuit `rep` yields a circuit of size `c.size - |G \ inputs(G)| + rep.size` computing the exact
  same function (`main.tex:603-607`).
* `fullAdder7_computes`, `fullAdder5_computes`: both full-adder circuits compute `fullAdderSpec`.
* `miterBenchCircuit_unsat_iff`: the BENCH miter is identically `false` iff the two circuits
  compute the same function (`main.tex:781-782`).
-/

public section

namespace Papers.arxiv_2503_19103

open Cslib Cslib.Circuits

section Formats

/-- Operations of the AIG (And-Inverter Graph) basis (`main.tex:409-414`): every node is a binary
conjunction with optional Boolean negation flags on its two incoming edges. -/
inductive AigOp where
  /-- Binary conjunction `(xor neg₀ x₀) && (xor neg₁ x₁)`. -/
  | and (neg₀ neg₁ : Bool)
  deriving DecidableEq, Repr

/-- The AIG signature: every operation has arity `2`. -/
abbrev aigSignature : Signature where
  Op := AigOp
  Arity _ := 2

/-- Standard Boolean interpretation of the AIG signature. -/
@[expose] def aigInterpretation : Interpretation aigSignature Bool
  | .and neg₀ neg₁, x => (xor neg₀ (x 0)) && (xor neg₁ (x 1))

/-- Evaluating `aigInterpretation` on `.and neg₀ neg₁`. -/
@[simp] theorem aigInterpretation_and (neg₀ neg₁ : Bool) (x : Fin 2 → Bool) :
    aigInterpretation (.and neg₀ neg₁) x = ((xor neg₀ (x 0)) && (xor neg₁ (x 1))) := by
  rfl

/-- An AIG circuit with `n` inputs and `m` outputs (`main.tex:409-414`): an underlying
`aigSignature` circuit together with free Boolean output-inversion flags. -/
@[ext] structure AigCircuit (n m : ℕ) where
  /-- Underlying circuit of binary AND nodes with negated input edges. -/
  circuit : Circuit aigSignature n m
  /-- Optional output-wire inversion flag for each output. -/
  outNeg : Fin m → Bool

/-- The size of an AIG circuit is its number of binary AND nodes (`main.tex:413-414`). -/
def AigCircuit.size {n m : ℕ} (c : AigCircuit n m) : ℕ :=
  c.circuit.size

/-- Evaluate an AIG circuit on an `n`-bit input string. -/
def AigCircuit.eval {n m : ℕ} (c : AigCircuit n m) (x : BitString n) : BitString m :=
  fun j => xor (c.outNeg j) (c.circuit.eval aigInterpretation x j)

/-- An AIG circuit computes `f : BitString n → BitString m` when `c.eval = f`. -/
def AigCircuit.Computes {n m : ℕ} (c : AigCircuit n m) (f : BitString n → BitString m) : Prop :=
  ∀ x, c.eval x = f x

/-- Every AIG program has strictly positive gate arity. -/
theorem aig_hasPositiveArity {n g : ℕ} (p : Program aigSignature n g) :
    HasPositiveArity p :=
  hasPositiveArity_of_forall_pos (fun _ => Nat.zero_lt_two) p

/-- Every AIG program has fan-in at most `2`. -/
theorem aig_fanInAtMost_two {n g : ℕ} (p : Program aigSignature n g) :
    p.FanInAtMost 2 := by
  induction p with
  | empty => trivial
  | gate p line ih => exact ⟨ih, Nat.le_refl 2⟩

/-- Operations of the BENCH basis (`main.tex:416`): unary `NOT`, and binary `AND`, `OR`, `XOR`
together with their negations `NAND`, `NOR`, `XNOR`. -/
inductive BenchOp where
  /-- Unary negation. -/
  | not
  /-- Binary conjunction. -/
  | and
  /-- Binary negated conjunction. -/
  | nand
  /-- Binary disjunction. -/
  | or
  /-- Binary negated disjunction. -/
  | nor
  /-- Binary exclusive disjunction. -/
  | xor
  /-- Binary equivalence (negated XOR). -/
  | xnor
  deriving DecidableEq, Repr

/-- The BENCH signature (`not` has arity `1`; the six binary connectives have arity `2`). -/
abbrev benchSignature : Signature where
  Op := BenchOp
  Arity
    | .not => 1
    | .and | .nand | .or | .nor | .xor | .xnor => 2

/-- Standard Boolean interpretation of the BENCH signature. -/
@[expose] def benchInterpretation : Interpretation benchSignature Bool
  | .not, x => !x 0
  | .and, x => x 0 && x 1
  | .nand, x => !(x 0 && x 1)
  | .or, x => x 0 || x 1
  | .nor, x => !(x 0 || x 1)
  | .xor, x => xor (x 0) (x 1)
  | .xnor, x => !(xor (x 0) (x 1))

/-- Evaluation simp rule for `BenchOp.not`. -/
@[simp] theorem benchInterpretation_not (x : Fin 1 → Bool) :
    benchInterpretation .not x = !x 0 := by rfl

/-- Evaluation simp rule for `BenchOp.and`. -/
@[simp] theorem benchInterpretation_and (x : Fin 2 → Bool) :
    benchInterpretation .and x = (x 0 && x 1) := by rfl

/-- Evaluation simp rule for `BenchOp.nand`. -/
@[simp] theorem benchInterpretation_nand (x : Fin 2 → Bool) :
    benchInterpretation .nand x = !(x 0 && x 1) := by rfl

/-- Evaluation simp rule for `BenchOp.or`. -/
@[simp] theorem benchInterpretation_or (x : Fin 2 → Bool) :
    benchInterpretation .or x = (x 0 || x 1) := by rfl

/-- Evaluation simp rule for `BenchOp.nor`. -/
@[simp] theorem benchInterpretation_nor (x : Fin 2 → Bool) :
    benchInterpretation .nor x = !(x 0 || x 1) := by rfl

/-- Evaluation simp rule for `BenchOp.xor`. -/
@[simp] theorem benchInterpretation_xor (x : Fin 2 → Bool) :
    benchInterpretation .xor x = xor (x 0) (x 1) := by rfl

/-- Evaluation simp rule for `BenchOp.xnor`. -/
@[simp] theorem benchInterpretation_xnor (x : Fin 2 → Bool) :
    benchInterpretation .xnor x = !(xor (x 0) (x 1)) := by rfl

/-- A BENCH circuit with `n` inputs and `m` outputs (`main.tex:416`). -/
abbrev BenchCircuit (n m : ℕ) : Type := Circuit benchSignature n m

/-- Every BENCH program has strictly positive gate arity. -/
theorem bench_hasPositiveArity {n g : ℕ} (p : Program benchSignature n g) :
    HasPositiveArity p :=
  hasPositiveArity_of_forall_pos (fun op => by cases op <;> decide) p

/-- Every BENCH program has fan-in at most `2`. -/
theorem bench_fanInAtMost_two {n g : ℕ} (p : Program benchSignature n g) :
    p.FanInAtMost 2 := by
  induction p with
  | empty => trivial
  | gate p line ih =>
    refine ⟨ih, ?_⟩
    cases line.op <;> decide

end Formats

section Symmetries

/-- Pointwise characterization of `Circuit.eval` via `Program.trace`. -/
private theorem circuit_eval_apply {σ : Signature} {U : Type*} {n m : ℕ}
    (c : Circuit σ n m) (I : Interpretation σ U) (x : Fin n → U) (o : Fin m) :
    c.eval I x o = c.program.trace I x (c.outputs o) :=
  rfl

/-- The number of unordered triples of distinct `3`-input Boolean predicates is
`Nat.choose (2^(2^3)) 3 = 2763520` (`main.tex:432`). -/
theorem card_three_distinct_boolPred3 :
    (Fintype.card (BooleanFunction 3)).choose 3 = 2763520 := by
  have hcard : Fintype.card (BooleanFunction 3) = 256 := by
    change Fintype.card ((Fin 3 → Bool) → Bool) = 256
    simp
  rw [hcard, Nat.choose_eq_descFactorial_div_factorial]
  simp [Nat.descFactorial_succ, Nat.factorial]

/-- Permuting the inputs and outputs of any `Circuit` preserves its gate count (`main.tex:436`). -/
theorem Circuit.size_permuteInputsOutputs {σ : Signature} {n m : ℕ}
    (c : Circuit σ n m) (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
    ((c.mapInputs π.symm).comapOutputs τ).size = c.size := rfl

/-- Permuting the inputs and outputs of any `Circuit` computing `f` yields a same-size circuit
computing `fun x => f (x ∘ π.symm) ∘ τ` (`main.tex:436`). -/
theorem Circuit.computes_permuteInputsOutputs {σ : Signature} {U : Type*} {n m : ℕ}
    {I : Interpretation σ U} {c : Circuit σ n m} {f : (Fin n → U) → Fin m → U}
    (hc : c.Computes I f) (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
    ((c.mapInputs π.symm).comapOutputs τ).Computes I (fun x => f (x ∘ π.symm) ∘ τ) := by
  intro x
  rw [Circuit.eval_comapOutputs, Circuit.eval_mapInputs, hc]

/-- Permute the inputs and outputs of an `AigCircuit`. -/
def AigCircuit.permuteInputsOutputs {n m : ℕ} (c : AigCircuit n m)
    (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) : AigCircuit n m where
  circuit := (c.circuit.mapInputs π.symm).comapOutputs τ
  outNeg := c.outNeg ∘ τ

/-- Permuting inputs and outputs preserves AIG circuit size (`main.tex:436`). -/
theorem AigCircuit.size_permuteInputsOutputs {n m : ℕ} (c : AigCircuit n m)
    (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
    (c.permuteInputsOutputs π τ).size = c.size := by
  rfl

/-- Permuting inputs and outputs of an AIG circuit computing `f` computes
`fun x => f (x ∘ π.symm) ∘ τ` (`main.tex:436`). -/
theorem AigCircuit.computes_permuteInputsOutputs {n m : ℕ} {c : AigCircuit n m}
    {f : BitString n → BitString m} (hc : c.Computes f)
    (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
    (c.permuteInputsOutputs π τ).Computes (fun x => f (x ∘ π.symm) ∘ τ) := by
  intro x
  funext j
  have h := congrFun (hc (x ∘ π.symm)) (τ j)
  simpa [AigCircuit.eval, AigCircuit.permuteInputsOutputs, Circuit.eval_comapOutputs,
    Circuit.eval_mapInputs] using h

/-- Wire-level input-negation lookup: returns `inMask i` on `.input i` and `false` on gates. -/
private def wireInMask {n g : ℕ} (inMask : BitString n) : Wire n g → Bool
  | .input i => inMask i
  | .gate _ => false

/-- Absorb input negations `inMask` into the edge-negation flags of a single AIG line. -/
private def negAigLine {n g : ℕ} (inMask : BitString n)
    (line : Line aigSignature n g) : Line aigSignature n g where
  op := match line.op with
    | .and b₀ b₁ =>
      .and (xor b₀ (wireInMask inMask (line.wires 0)))
        (xor b₁ (wireInMask inMask (line.wires 1)))
  wires := line.wires

/-- Absorb input negations `inMask` into all gate lines of an AIG program. -/
private def negAigProgram {n : ℕ} (inMask : BitString n) :
    {g : ℕ} → Program aigSignature n g → Program aigSignature n g
  | _, .empty => .empty
  | _, .gate p line => .gate (negAigProgram inMask p) (negAigLine inMask line)

/-- Internal gate wires retain identical values when input negations are absorbed into the
edge-negation flags of an AIG program. -/
private theorem trace_negAigProgram {n g : ℕ} (inMask : BitString n)
    (p : Program aigSignature n g) (x : BitString n) (w : Wire n g) :
    (negAigProgram inMask p).trace aigInterpretation x w =
      xor (wireInMask inMask w)
        (p.trace aigInterpretation (fun i => xor (inMask i) (x i)) w) := by
  induction p with
  | empty =>
    cases w with
    | input i =>
      simp [negAigProgram, wireInMask, Program.trace_input]
    | gate j => exact j.elim0
  | gate q line ih =>
    cases w with
    | input i =>
      simp [negAigProgram, wireInMask, Program.trace_input]
    | gate j =>
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [negAigProgram, wireInMask, Bool.false_xor]
        change ((negAigProgram inMask q).gate (negAigLine inMask line)).eval
            aigInterpretation x (Fin.last _) =
          (q.gate line).eval aigInterpretation (fun i => xor (inMask i) (x i)) (Fin.last _)
        rw [Program.eval_gate_last, Program.eval_gate_last]
        cases hop : line.op with
        | and b₀ b₁ =>
          simp only [Line.eval, negAigLine, hop, aigInterpretation_and, Function.comp_apply]
          rw [hop, aigInterpretation_and]
          simp only [Function.comp_apply]
          have h0 := ih (line.wires 0)
          have h1 := ih (line.wires 1)
          have hw0 : Wire.elim x ((negAigProgram inMask q).eval aigInterpretation x)
              (line.wires 0) =
              (negAigProgram inMask q).trace aigInterpretation x (line.wires 0) := rfl
          have hw1 : Wire.elim x ((negAigProgram inMask q).eval aigInterpretation x)
              (line.wires 1) =
              (negAigProgram inMask q).trace aigInterpretation x (line.wires 1) := rfl
          have hr0 : Wire.elim (fun i => xor (inMask i) (x i))
              (q.eval aigInterpretation (fun i => xor (inMask i) (x i))) (line.wires 0) =
              q.trace aigInterpretation (fun i => xor (inMask i) (x i)) (line.wires 0) := rfl
          have hr1 : Wire.elim (fun i => xor (inMask i) (x i))
              (q.eval aigInterpretation (fun i => xor (inMask i) (x i))) (line.wires 1) =
              q.trace aigInterpretation (fun i => xor (inMask i) (x i)) (line.wires 1) := rfl
          rw [hw0, hw1, hr0, hr1, h0, h1]
          cases b₀ <;> cases b₁ <;>
            cases wireInMask inMask (line.wires 0) <;>
            cases wireInMask inMask (line.wires 1) <;>
            cases q.trace aigInterpretation (fun i => xor (inMask i) (x i)) (line.wires 0) <;>
            cases q.trace aigInterpretation (fun i => xor (inMask i) (x i)) (line.wires 1) <;> rfl
      · simp only [negAigProgram, wireInMask, Bool.false_xor]
        change ((negAigProgram inMask q).gate (negAigLine inMask line)).trace
            aigInterpretation x (Wire.gate k).castSucc =
          (q.gate line).trace aigInterpretation (fun i => xor (inMask i) (x i))
            (Wire.gate k).castSucc
        rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
        simpa [wireInMask] using ih (.gate k)

/-- Negate arbitrary subsets of inputs (`inMask`) and outputs (`outMask`) of an AIG circuit
without changing its number of AND gates (`main.tex:437-438`). -/
def AigCircuit.negateInputsOutputs {n m : ℕ} (inMask : BitString n) (outMask : BitString m)
    (c : AigCircuit n m) : AigCircuit n m where
  circuit := ⟨negAigProgram inMask c.circuit.program, c.circuit.outputs⟩
  outNeg j := xor (outMask j) (xor (c.outNeg j) (wireInMask inMask (c.circuit.outputs j)))

/-- Input and output negation preserves AIG circuit size (`main.tex:437-438`). -/
theorem AigCircuit.size_negateInputsOutputs {n m : ℕ} (inMask : BitString n)
    (outMask : BitString m) (c : AigCircuit n m) :
    (c.negateInputsOutputs inMask outMask).size = c.size := by
  rfl

/-- Evaluating `c.negateInputsOutputs inMask outMask` negates the inputs by `inMask` and the
outputs by `outMask` (`main.tex:437-438`). -/
theorem AigCircuit.eval_negateInputsOutputs {n m : ℕ} (inMask : BitString n)
    (outMask : BitString m) (c : AigCircuit n m) (x : BitString n) (j : Fin m) :
    (c.negateInputsOutputs inMask outMask).eval x j =
      xor (outMask j) (c.eval (fun i => xor (inMask i) (x i)) j) := by
  simp only [AigCircuit.eval, AigCircuit.negateInputsOutputs, circuit_eval_apply]
  rw [trace_negAigProgram]
  cases outMask j <;> cases c.outNeg j <;>
    cases wireInMask inMask (c.circuit.outputs j) <;>
    cases c.circuit.program.trace aigInterpretation (fun i => xor (inMask i) (x i))
      (c.circuit.outputs j) <;> rfl

/-- Knuth's normal Boolean functions (`main.tex:439-440`): `f (0, ..., 0) = (0, ..., 0)`. -/
def IsNormalFun {n m : ℕ} (f : BitString n → BitString m) : Prop :=
  f (fun _ => false) = fun _ => false

/-- Output-negating any function `f` by its zero-input value yields a normal function with the
exact same achievable AIG circuit sizes (`main.tex:437-440`). -/
theorem exists_normal_aigCircuit_equiv {n m : ℕ} (f : BitString n → BitString m) :
    ∃ f' : BitString n → BitString m,
      IsNormalFun f' ∧
      (∀ x j, f x j = xor (f (fun _ => false) j) (f' x j)) ∧
      (∀ s : ℕ, (∃ c : AigCircuit n m, c.size = s ∧ c.Computes f) ↔
        ∃ c' : AigCircuit n m, c'.size = s ∧ c'.Computes f') := by
  let outMask : BitString m := f (fun _ => false)
  let f' : BitString n → BitString m := fun x j => xor (outMask j) (f x j)
  refine ⟨f', ?_, ?_, ?_⟩
  · funext j
    simp [f', outMask]
  · intro x j
    simp only [f', outMask]
    cases f (fun _ => false) j <;> cases f x j <;> rfl
  · intro s
    constructor
    · rintro ⟨c, hs, hc⟩
      refine ⟨c.negateInputsOutputs (fun _ => false) outMask, hs, fun x => ?_⟩
      funext j
      rw [AigCircuit.eval_negateInputsOutputs]
      have hx : (fun i => xor false (x i)) = x := by funext i; simp
      rw [hx, hc x]
    · rintro ⟨c', hs, hc'⟩
      refine ⟨c'.negateInputsOutputs (fun _ => false) outMask, hs, fun x => ?_⟩
      funext j
      rw [AigCircuit.eval_negateInputsOutputs]
      have hx : (fun i => xor false (x i)) = x := by funext i; simp
      rw [hx, hc' x]
      simp only [f', outMask]
      cases f (fun _ => false) j <;> cases f x j <;> rfl

end Symmetries

section SubcircuitReplacement

variable {σ : Signature} {U : Type*}

/-- An induced subcircuit `G` is *acyclic* (replaceable without creating directed cycles) when no
internal gate of `G` (`G \ inputs(G)`) is a strict ancestor of an input of `G`. -/
def IsAcyclicSubcircuit {n g : ℕ} (p : Program σ n g) (G : Finset (Wire n g)) : Prop :=
  InducesSubcircuit p G ∧
    ∀ a ∈ subcircuitInputs p G, ∀ b ∈ G \ subcircuitInputs p G,
      ¬ Relation.TransGen p.dag.Adj b a

/-- Characterization of `IsAcyclicSubcircuit`. -/
theorem isAcyclicSubcircuit_iff {n g : ℕ} {p : Program σ n g} {G : Finset (Wire n g)} :
    IsAcyclicSubcircuit p G ↔
      InducesSubcircuit p G ∧
        ∀ a ∈ subcircuitInputs p G, ∀ b ∈ G \ subcircuitInputs p G,
          ¬ Relation.TransGen p.dag.Adj b a :=
  Iff.rfl

/-- Bundled result of appending a filtered subprogram onto a prefix program `pref`. -/
private structure FilteredAppend (U : Type*) (σ : Signature) (n g₀ g : ℕ)
    (pref : Program σ n g₀) (p : Program σ n g) (keep : Fin g → Bool)
    (extMap : Wire n g → Option (Wire n g₀)) where
  /-- Number of kept gates appended after `pref`. -/
  added : ℕ
  /-- Combined program `pref` followed by all kept gates of `p`. -/
  prog : Program σ n (g₀ + added)
  /-- Partial map from wires of `p` to wires of `prog`. -/
  wireMap : Wire n g → Option (Wire n (g₀ + added))
  /-- Exact gate count equals the number of `j` with `keep j = true`. -/
  added_eq : added = (Finset.univ.filter fun j : Fin g => keep j = true).card
  /-- Every kept gate is defined under `wireMap`. -/
  kept_isSome : ∀ j : Fin g, keep j = true → (wireMap (.gate j)).isSome = true
  /-- Non-kept wires fall back to `extMap` lifted by `Wire.castAdd added`. -/
  not_kept_eq : ∀ w : Wire n g, (∀ j : Fin g, w = .gate j → keep j = false) →
    wireMap w = (extMap w).map (·.castAdd added)
  /-- Wires of `pref` retain their values after appending. -/
  trace_castAdd : ∀ (I : Interpretation σ U) (x : Fin n → U) (w : Wire n g₀),
    prog.trace I x (w.castAdd added) = pref.trace I x w
  /-- Every kept gate evaluates to its original value in `p` whenever `extMap` is sound on
  non-kept dependencies of kept gates. -/
  trace_kept : ∀ (I : Interpretation σ U) (x : Fin n → U),
    (∀ (j : Fin g) (u : Wire n g) (w₀ : Wire n g₀), keep j = true → p.dag.Adj u (.gate j) →
      (∀ k : Fin g, u = .gate k → keep k = false) → extMap u = some w₀ →
      pref.trace I x w₀ = p.trace I x u) →
    ∀ (j : Fin g) (hj : keep j = true),
      prog.trace I x ((wireMap (.gate j)).get (kept_isSome j hj)) = p.trace I x (.gate j)

/-- Helper: if `u` feeds gate `j` in `q`, then `u.castSucc` feeds `j.castSucc` in `q.gate line`. -/
private theorem dag_adj_gate_castSucc {n g : ℕ} (q : Program σ n g) (line : Line σ n g)
    {u : Wire n g} {j : Fin g} (h : q.dag.Adj u (.gate j)) :
    (q.gate line).dag.Adj u.castSucc (.gate j.castSucc) := by
  obtain ⟨a, ha⟩ := Program.dag_adj_gate.mp h
  rw [Program.dag_adj_gate]
  dsimp only [Program.lines]
  rw [Fin.lastCases_castSucc]
  exact ⟨a, by simp [Line.mapWires, ha]⟩

/-- Helper: every argument `line.wires a` feeds the last gate of `q.gate line`. -/
private theorem dag_adj_gate_last {n g : ℕ} (q : Program σ n g) (line : Line σ n g)
    (a : Fin (σ.Arity line.op)) :
    (q.gate line).dag.Adj (line.wires a).castSucc (.gate (Fin.last g)) := by
  rw [Program.dag_adj_gate]
  dsimp only [Program.lines]
  rw [Fin.lastCases_last]
  exact ⟨a, rfl⟩

/-- Helper: `Wire.castSucc u = .gate k` forces `u` to be a gate `k₀` with `k₀.castSucc = k`. -/
private theorem wire_castSucc_eq_gate {n g : ℕ} {u : Wire n g} {k : Fin (g + 1)}
    (h : u.castSucc = .gate k) : ∃ k₀ : Fin g, u = .gate k₀ ∧ k₀.castSucc = k := by
  cases u with
  | input i =>
    simp only [Wire.castSucc_input] at h
    exact nomatch h
  | gate k₀ =>
    simp only [Wire.castSucc_gate, Wire.gate.injEq] at h
    exact ⟨k₀, rfl, h⟩

/-- Construct `FilteredAppend` by structural recursion on `p` (zero dependent-index casts). -/
private def buildFilteredAppend {n g₀ : ℕ} (pref : Program σ n g₀) :
    {g : ℕ} → (p : Program σ n g) → (keep : Fin g → Bool) →
      (extMap : Wire n g → Option (Wire n g₀)) →
      (∀ (j : Fin g) (u : Wire n g), keep j = true → p.dag.Adj u (.gate j) →
        (∃ k : Fin g, u = .gate k ∧ keep k = true) ∨ (extMap u).isSome = true) →
      FilteredAppend U σ n g₀ g pref p keep extMap
  | 0, .empty, keep, extMap, _ =>
    { added := 0
      prog := pref
      wireMap := fun w => (extMap w).map (·.castAdd 0)
      added_eq := by simp
      kept_isSome := fun j => j.elim0
      not_kept_eq := fun _ _ => rfl
      trace_castAdd := fun _ _ w => by cases w <;> rfl
      trace_kept := fun _ _ _ j => j.elim0 }
  | g + 1, .gate q line, keep, extMap, hvalid =>
    let hq_valid : ∀ (j' : Fin g) (u : Wire n g),
        (keep ∘ Fin.castSucc) j' = true → q.dag.Adj u (.gate j') →
        (∃ k : Fin g, u = .gate k ∧ (keep ∘ Fin.castSucc) k = true) ∨
          ((extMap ∘ Wire.castSucc) u).isSome = true := fun j' u hj' hadj => by
      rcases hvalid j'.castSucc u.castSucc hj' (dag_adj_gate_castSucc q line hadj) with
        ⟨k, huk, hk⟩ | hsome
      · obtain ⟨k₀, rfl, hk0⟩ := wire_castSucc_eq_gate huk
        exact Or.inl ⟨k₀, rfl, by simpa [hk0] using hk⟩
      · exact Or.inr hsome
    let prev := buildFilteredAppend pref q (keep ∘ Fin.castSucc) (extMap ∘ Wire.castSucc) hq_valid
    have hsplit_card :
        (Finset.univ.filter fun j : Fin (g + 1) => keep j = true).card =
          (Finset.univ.filter fun j : Fin g => keep j.castSucc = true).card +
            if keep (Fin.last g) = true then 1 else 0 := by
      have hsplit :
          (Finset.univ.filter fun j : Fin (g + 1) => keep j = true) =
            (Finset.univ.filter fun j : Fin g => keep j.castSucc = true).map
              ⟨Fin.castSucc, Fin.castSucc_injective g⟩ ∪
            (if keep (Fin.last g) = true then {Fin.last g} else ∅) := by
        ext j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · by_cases h : keep (Fin.last g) = true <;> simp [h]
        · by_cases h : keep (Fin.last g) = true <;> simp [h, Fin.castSucc_ne_last]
      rw [hsplit, Finset.card_union_of_disjoint]
      · rw [Finset.card_map]
        by_cases h : keep (Fin.last g) = true <;> simp [h]
      · rw [Finset.disjoint_left]
        intro x hx hy
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at hx
        obtain ⟨k, _, rfl⟩ := hx
        by_cases h : keep (Fin.last g) = true
        · simp only [h, ↓reduceIte, Finset.mem_singleton] at hy
          exact Fin.castSucc_ne_last k hy
        · simp [h] at hy
    have hq_ext : ∀ (I : Interpretation σ U) (x : Fin n → U),
        (∀ (j : Fin (g + 1)) (u : Wire n (g + 1)) (w₀ : Wire n g₀),
          keep j = true → (q.gate line).dag.Adj u (.gate j) →
          (∀ k : Fin (g + 1), u = .gate k → keep k = false) → extMap u = some w₀ →
          pref.trace I x w₀ = (q.gate line).trace I x u) →
        ∀ (j' : Fin g) (u : Wire n g) (w₀ : Wire n g₀),
          (keep ∘ Fin.castSucc) j' = true → q.dag.Adj u (.gate j') →
          (∀ k : Fin g, u = .gate k → (keep ∘ Fin.castSucc) k = false) →
          (extMap ∘ Wire.castSucc) u = some w₀ →
          pref.trace I x w₀ = q.trace I x u := by
      intro I x hext j' u w₀ hj' hadj hnot hmap
      have hnot' : ∀ k : Fin (g + 1), u.castSucc = .gate k → keep k = false := by
        intro k hk
        obtain ⟨k₀, rfl, hk0⟩ := wire_castSucc_eq_gate hk
        exact hk0 ▸ hnot k₀ rfl
      have h := hext j'.castSucc u.castSucc w₀ hj' (dag_adj_gate_castSucc q line hadj) hnot' hmap
      rw [Program.trace_gate_castSucc] at h
      exact h
    match hlast : keep (Fin.last g) with
    | true =>
      have hprev_arg_isSome : ∀ a : Fin (σ.Arity line.op),
          (prev.wireMap (line.wires a)).isSome = true := fun a => by
        rcases hvalid (Fin.last g) (line.wires a).castSucc hlast (dag_adj_gate_last q line a) with
          ⟨k, huk, hk⟩ | hsome
        · obtain ⟨k₀, hw, hk0⟩ := wire_castSucc_eq_gate huk
          rw [hw]
          exact prev.kept_isSome k₀ (by simpa [hk0] using hk)
        · by_cases hkept : ∃ k₀ : Fin g, line.wires a = .gate k₀ ∧ keep k₀.castSucc = true
          · obtain ⟨k₀, hw, hk0⟩ := hkept
            rw [hw]
            exact prev.kept_isSome k₀ hk0
          · have hnot : ∀ k₀ : Fin g, line.wires a = .gate k₀ →
                (keep ∘ Fin.castSucc) k₀ = false := by
              intro k₀ hk₀
              cases hbk : keep k₀.castSucc
              · exact hbk
              · exact absurd ⟨k₀, hk₀, hbk⟩ hkept
            rw [prev.not_kept_eq (line.wires a) hnot, Option.isSome_map]
            exact hsome
      let newLine : Line σ n (g₀ + prev.added) :=
        { op := line.op
          wires := fun a => (prev.wireMap (line.wires a)).get (hprev_arg_isSome a) }
      { added := prev.added + 1
        prog := prev.prog.gate newLine
        wireMap := fun
          | .input i => (prev.wireMap (.input i)).map Wire.castSucc
          | .gate j =>
            Fin.lastCases (some (.gate (Fin.last (g₀ + prev.added))))
              (fun k => (prev.wireMap (.gate k)).map Wire.castSucc) j
        added_eq := by
          simp only [hsplit_card, hlast, ↓reduceIte]
          exact congrArg (· + 1) prev.added_eq
        kept_isSome := fun j hj => by
          refine Fin.lastCases (fun _ => by simp) (fun k hk => ?_) j hj
          simp only [Fin.lastCases_castSucc, Option.isSome_map]
          exact prev.kept_isSome k hk
        not_kept_eq := fun w hnot => by
          have hcast : ∀ o : Option (Wire n g₀),
              (o.map (·.castAdd prev.added)).map Wire.castSucc =
                o.map (·.castAdd (prev.added + 1)) := by
            intro o
            cases o with
            | none => rfl
            | some u => cases u <;> rfl
          cases w with
          | input i =>
            dsimp only
            rw [prev.not_kept_eq (.input i) (fun _ h => nomatch h)]
            exact hcast (extMap (.input i))
          | gate j =>
            refine Fin.lastCases (fun hnot' => ?_) (fun k hnot' => ?_) j hnot
            · exfalso
              have hf := hnot' (Fin.last g) rfl
              rw [hlast] at hf
              exact Bool.noConfusion hf
            · dsimp only
              simp only [Fin.lastCases_castSucc]
              rw [prev.not_kept_eq (.gate k) (fun k' hk => by
                have hkk : k = k' := Wire.gate.inj hk
                exact hnot' k'.castSucc (by rw [hkk]))]
              exact hcast (extMap (.gate k.castSucc))
        trace_castAdd := fun I x w => by
          have hcast : w.castAdd (prev.added + 1) = (w.castAdd prev.added).castSucc := by
            cases w <;> rfl
          rw [hcast, Program.trace_gate_castSucc]
          exact prev.trace_castAdd I x w
        trace_kept := fun I x hext j hj => by
          refine Fin.lastCases (fun _ => ?_) (fun k hk => ?_) j hj
          · dsimp only
            simp only [Fin.lastCases_last, Option.get_some]
            change (prev.prog.gate newLine).eval I x (Fin.last _) =
              (q.gate line).eval I x (Fin.last _)
            rw [Program.eval_gate_last, Program.eval_gate_last]
            simp only [Line.eval, newLine]
            congr 1
            funext a
            change prev.prog.trace I x ((prev.wireMap (line.wires a)).get (hprev_arg_isSome a)) =
              q.trace I x (line.wires a)
            by_cases hu_kept : ∃ k : Fin g, line.wires a = .gate k ∧ keep k.castSucc = true
            · obtain ⟨k, hw, hk⟩ := hu_kept
              have hget : (prev.wireMap (line.wires a)).get (hprev_arg_isSome a) =
                  (prev.wireMap (.gate k)).get (prev.kept_isSome k hk) := by
                congr 1; exact congrArg prev.wireMap hw
              rw [hget, hw]
              exact prev.trace_kept I x (hq_ext I x hext) k hk
            · have hnot_u : ∀ k : Fin g, line.wires a = .gate k →
                  (keep ∘ Fin.castSucc) k = false := by
                intro k hk
                cases hbk : keep k.castSucc
                · exact hbk
                · exact absurd ⟨k, hk, hbk⟩ hu_kept
              have hnot' : ∀ k : Fin (g + 1), (line.wires a).castSucc = .gate k →
                  keep k = false := by
                intro k hk
                obtain ⟨k₀, hw, hk0⟩ := wire_castSucc_eq_gate hk
                exact hk0 ▸ hnot_u k₀ hw
              have hsome : (extMap (line.wires a).castSucc).isSome = true := by
                rcases hvalid (Fin.last g) (line.wires a).castSucc hlast
                    (dag_adj_gate_last q line a) with ⟨k, huk, hk⟩ | hs
                · exfalso
                  have hf := hnot' k huk
                  rw [hk] at hf
                  exact Bool.noConfusion hf
                · exact hs
              obtain ⟨w₀, hw₀⟩ := Option.isSome_iff_exists.mp hsome
              have hmap_u : prev.wireMap (line.wires a) = some (w₀.castAdd prev.added) := by
                rw [prev.not_kept_eq (line.wires a) hnot_u]
                simp [hw₀]
              have hget_u : (prev.wireMap (line.wires a)).get (hprev_arg_isSome a) =
                  w₀.castAdd prev.added := by
                simp [hmap_u]
              rw [hget_u, prev.trace_castAdd]
              have h := hext (Fin.last g) (line.wires a).castSucc w₀ hlast
                (dag_adj_gate_last q line a) hnot' hw₀
              rw [Program.trace_gate_castSucc] at h
              exact h
          · obtain ⟨wk, hwk⟩ := Option.isSome_iff_exists.mp (prev.kept_isSome k hk)
            have hprev_k := prev.trace_kept I x (hq_ext I x hext) k hk
            dsimp only
            simp only [Fin.lastCases_castSucc, hwk, Option.map_some, Option.get_some]
            rw [Program.trace_gate_castSucc,
              show Wire.gate k.castSucc = (Wire.gate k).castSucc from rfl,
              Program.trace_gate_castSucc]
            simpa [hwk] using hprev_k }
    | false =>
      { added := prev.added
        prog := prev.prog
        wireMap := fun
          | .input i => prev.wireMap (.input i)
          | .gate j =>
            Fin.lastCases ((extMap (.gate (Fin.last g))).map (·.castAdd prev.added))
              (fun k => prev.wireMap (.gate k)) j
        added_eq := by
          rw [hsplit_card, hlast]
          simpa using prev.added_eq
        kept_isSome := fun j hj => by
          refine Fin.lastCases (fun h => by rw [hlast] at h; exact Bool.noConfusion h)
            (fun k hk => ?_) j hj
          dsimp only
          simp only [Fin.lastCases_castSucc]
          exact prev.kept_isSome k hk
        not_kept_eq := fun w hnot => by
          cases w with
          | input i =>
            exact prev.not_kept_eq (.input i) (fun _ h => nomatch h)
          | gate j =>
            refine Fin.lastCases (fun _ => by simp) (fun k hnot' => ?_) j hnot
            dsimp only
            simp only [Fin.lastCases_castSucc]
            exact prev.not_kept_eq (.gate k) (fun k' hk => by
              have hkk : k = k' := Wire.gate.inj hk
              exact hnot' k'.castSucc (by rw [hkk]))
        trace_castAdd := prev.trace_castAdd
        trace_kept := fun I x hext j hj => by
          refine Fin.lastCases (fun h => by rw [hlast] at h; exact Bool.noConfusion h)
            (fun k hk => ?_) j hj
          dsimp only
          simp only [Fin.lastCases_castSucc]
          rw [show Wire.gate k.castSucc = (Wire.gate k).castSucc from rfl,
            Program.trace_gate_castSucc]
          exact prev.trace_kept I x (hq_ext I x hext) k hk }

/-- **Soundness of Subcircuit Replacement (`main.tex:603-607`)**: Let `G` be an acyclic induced
subcircuit of `c` with inputs enumerated by `inEnum : Fin k ≃ subcircuitInputs c.program G` and
outputs enumerated by `outEnum : Fin r ≃ subcircuitOutputs c G`. If `rep : Circuit σ k r` computes
the same output values as `G` on every input assignment of `c`, then replacing the internal gates
`G \ subcircuitInputs c.program G` with `rep` produces a circuit `c'` satisfying
`c'.size + (G \ subcircuitInputs c.program G).card = c.size + rep.size` and
`c'.eval I x = c.eval I x` for all `x`. -/
theorem exists_replace_subcircuit {n m k r : ℕ} (I : Interpretation σ U)
    (c : Circuit σ n m) (G : Finset (Wire n c.size)) (hG : IsAcyclicSubcircuit c.program G)
    (inEnum : Fin k ≃ subcircuitInputs c.program G)
    (outEnum : Fin r ≃ subcircuitOutputs c G)
    (rep : Circuit σ k r)
    (hrep : ∀ (x : Fin n → U) (o : Fin r),
      rep.eval I (fun i => c.program.trace I x (inEnum i).1) o =
        c.program.trace I x (outEnum o).1) :
    ∃ c' : Circuit σ n m,
      c'.size + (G \ subcircuitInputs c.program G).card = c.size + rep.size ∧
      ∀ x : Fin n → U, c'.eval I x = c.eval I x := by
  classical
  let Gint : Finset (Wire n c.size) := G \ subcircuitInputs c.program G
  let isBeforeWire : Wire n c.size → Prop := fun w =>
    w ∉ Gint ∧ ∃ a ∈ subcircuitInputs c.program G, Relation.ReflTransGen c.program.dag.Adj w a
  let keepBefore : Fin c.size → Bool := fun j => decide (isBeforeWire (.gate j))
  let keepAfter : Fin c.size → Bool := fun j =>
    decide (Wire.gate j ∉ Gint ∧ ¬ isBeforeWire (.gate j))
  have hbefore_closed : ∀ u v : Wire n c.size, isBeforeWire v → c.program.dag.Adj u v →
      isBeforeWire u := by
    intro u v ⟨_, a, ha_in, hva⟩ huv
    refine ⟨?_, a, ha_in, Relation.ReflTransGen.head huv hva⟩
    intro hu_int
    exact hG.2 a ha_in u hu_int (Relation.TransGen.head' huv hva)
  have hin_not_int : ∀ i : Fin n, Wire.input i ∉ Gint := by
    intro i hi
    obtain ⟨hiG, hi_notIn⟩ := Finset.mem_sdiff.mp hi
    exact hi_notIn (mem_subcircuitInputs.mpr
      ⟨hiG, fun u hadj _ => c.program.not_dag_adj_input u i hadj⟩)
  -- Phase 1: emit all gates in `Before`.
  let extMap₁ : Wire n c.size → Option (Wire n 0) := fun
    | .input i => some (.input i)
    | .gate _ => none
  have hvalid₁ : ∀ (j : Fin c.size) (u : Wire n c.size),
      keepBefore j = true → c.program.dag.Adj u (.gate j) →
      (∃ l : Fin c.size, u = .gate l ∧ keepBefore l = true) ∨ (extMap₁ u).isSome = true := by
    intro j u hj hadj
    have hbef_j : isBeforeWire (.gate j) := of_decide_eq_true hj
    have hbef_u : isBeforeWire u := hbefore_closed u (.gate j) hbef_j hadj
    cases u with
    | input i => exact Or.inr rfl
    | gate l => exact Or.inl ⟨l, rfl, decide_eq_true hbef_u⟩
  let res₁ := buildFilteredAppend (U := U) .empty c.program keepBefore extMap₁ hvalid₁
  have hmap₁_before : ∀ w : Wire n c.size, isBeforeWire w →
      (res₁.wireMap w).isSome = true := by
    intro w hw
    cases w with
    | input i =>
      rw [res₁.not_kept_eq (.input i) (fun _ h => nomatch h), Option.isSome_map]
      rfl
    | gate j =>
      exact res₁.kept_isSome j (decide_eq_true hw)
  have htrace₁ : ∀ (x : Fin n → U) (w : Wire n c.size) (hw : isBeforeWire w),
      res₁.prog.trace I x ((res₁.wireMap w).get (hmap₁_before w hw)) =
        c.program.trace I x w := by
    intro x w hw
    cases w with
    | input i =>
      have hmap : res₁.wireMap (.input i) =
          some ((Wire.input i : Wire n 0).castAdd res₁.added) := by
        rw [res₁.not_kept_eq (.input i) (fun _ h => nomatch h)]
        rfl
      have hget : (res₁.wireMap (.input i)).get (hmap₁_before (.input i) hw) =
          (Wire.input i : Wire n 0).castAdd res₁.added := by
        simp [hmap]
      rw [hget, res₁.trace_castAdd]
      simp [Program.trace_input]
    | gate j =>
      refine res₁.trace_kept I x (fun j' u w₀ _ _ _ hmap => ?_) j (decide_eq_true hw)
      cases u with
      | input i =>
        have hw₀ : w₀ = .input i := Option.some.inj hmap.symm
        rw [hw₀, Program.trace_input, Program.trace_input]
      | gate _ => exact nomatch hmap
  -- Phase 2: append `rep` feeding from `subcircuitInputs c.program G` in `res₁`.
  have hin_isBefore : ∀ a ∈ subcircuitInputs c.program G, isBeforeWire a := by
    intro a ha
    exact ⟨fun ha_int => (Finset.mem_sdiff.mp ha_int).2 ha, a, ha, Relation.ReflTransGen.refl⟩
  let feed : Fin k → Wire n (0 + res₁.added) := fun i =>
    (res₁.wireMap (inEnum i).1).get
      (hmap₁_before (inEnum i).1 (hin_isBefore (inEnum i).1 (inEnum i).2))
  let p₂ : Program σ n ((0 + res₁.added) + rep.size) :=
    res₁.prog.append feed rep.program
  -- Phase 3: append all gates in `After`, wiring external inputs via `p₂`.
  let extMap₃ : Wire n c.size → Option (Wire n ((0 + res₁.added) + rep.size)) := fun w =>
    if hbef : isBeforeWire w then
      some (((res₁.wireMap w).get (hmap₁_before w hbef)).castAdd rep.size)
    else if hout : w ∈ subcircuitOutputs c G then
      some (Program.appendedWire feed (rep.outputs (outEnum.symm ⟨w, hout⟩)))
    else match w with
      | .input i => some (.input i)
      | .gate _ => none
  have hvalid₃ : ∀ (j : Fin c.size) (u : Wire n c.size),
      keepAfter j = true → c.program.dag.Adj u (.gate j) →
      (∃ l : Fin c.size, u = .gate l ∧ keepAfter l = true) ∨ (extMap₃ u).isSome = true := by
    intro j u hj hadj
    obtain ⟨hj_not_int, hj_not_bef⟩ := of_decide_eq_true hj
    by_cases hubef : isBeforeWire u
    · exact Or.inr (by simp [extMap₃, hubef])
    · by_cases huint : u ∈ Gint
      · have huG : u ∈ G := (Finset.mem_sdiff.mp huint).1
        have hj_notG : Wire.gate j ∉ G := by
          intro hjG
          have hj_in : Wire.gate j ∈ subcircuitInputs c.program G := by
            by_contra hnotIn
            exact hj_not_int (Finset.mem_sdiff.mpr ⟨hjG, hnotIn⟩)
          exact hj_not_bef (hin_isBefore (.gate j) hj_in)
        have hu_out : u ∈ subcircuitOutputs c G :=
          mem_subcircuitOutputs.mpr ⟨huG, Or.inl ⟨.gate j, hj_notG, hadj⟩⟩
        exact Or.inr (by simp [extMap₃, hubef, hu_out])
      · cases u with
        | input i =>
          exact Or.inr (by
            by_cases hout : Wire.input i ∈ subcircuitOutputs c G <;>
              simp [extMap₃, hubef, hout])
        | gate l => exact Or.inl ⟨l, rfl, decide_eq_true ⟨huint, hubef⟩⟩
  let res₃ := buildFilteredAppend (U := U) p₂ c.program keepAfter extMap₃ hvalid₃
  have htrace_extMap₃ : ∀ (x : Fin n → U) (w : Wire n c.size) (w₀),
      extMap₃ w = some w₀ → p₂.trace I x w₀ = c.program.trace I x w := by
    intro x w w₀ hmap
    dsimp only [extMap₃] at hmap
    split_ifs at hmap with hbef hout
    · have hw₀ := Option.some.inj hmap.symm
      rw [hw₀, Program.trace_append_castAdd, htrace₁ x w hbef]
    · have hw₀ := Option.some.inj hmap.symm
      rw [hw₀, Program.trace_append_appendedWire]
      have hfeed : (fun i => res₁.prog.trace I x (feed i)) =
          fun i => c.program.trace I x (inEnum i).1 := by
        funext i
        exact htrace₁ x (inEnum i).1 (hin_isBefore (inEnum i).1 (inEnum i).2)
      rw [hfeed]
      have hrep_o := hrep x (outEnum.symm ⟨w, hout⟩)
      simpa [circuit_eval_apply, Equiv.apply_symm_apply] using hrep_o
    · cases w with
      | input i =>
        have hw₀ := Option.some.inj hmap.symm
        rw [hw₀, Program.trace_input, Program.trace_input]
      | gate _ => exact nomatch hmap
  have hmap₃_out : ∀ o : Fin m, (res₃.wireMap (c.outputs o)).isSome = true := by
    intro o
    set w := c.outputs o
    by_cases hkept : ∃ l : Fin c.size, w = .gate l ∧ keepAfter l = true
    · obtain ⟨l, hwl, hl⟩ := hkept
      rw [hwl]
      exact res₃.kept_isSome l hl
    · have hnot : ∀ l : Fin c.size, w = .gate l → keepAfter l = false := by
        intro l hl
        cases hbl : keepAfter l
        · rfl
        · exact absurd ⟨l, hl, hbl⟩ hkept
      rw [res₃.not_kept_eq w hnot, Option.isSome_map]
      by_cases hbef : isBeforeWire w
      · simp [extMap₃, hbef]
      · by_cases hint : w ∈ Gint
        · have hw_out : w ∈ subcircuitOutputs c G :=
            mem_subcircuitOutputs.mpr ⟨(Finset.mem_sdiff.mp hint).1, Or.inr ⟨o, rfl⟩⟩
          simp [extMap₃, hbef, hw_out]
        · cases hw : w with
          | input i =>
            by_cases hout : Wire.input i ∈ subcircuitOutputs c G <;>
              simp [extMap₃, hw ▸ hbef, hout]
          | gate l =>
            exfalso
            exact hkept ⟨l, hw, decide_eq_true ⟨hw ▸ hint, hw ▸ hbef⟩⟩
  let c' : Circuit σ n m :=
    { size := ((0 + res₁.added) + rep.size) + res₃.added
      program := res₃.prog
      outputs := fun o => (res₃.wireMap (c.outputs o)).get (hmap₃_out o) }
  refine ⟨c', ?_, ?_⟩
  · -- Size accounting: `|Before| + |After| + |Gint| = c.size`.
    let S_Gint := Finset.univ.filter fun j : Fin c.size => Wire.gate j ∈ Gint
    have hGint_eq : Gint.card = S_Gint.card := by
      have hbij : Gint = S_Gint.map ⟨Wire.gate, fun _ _ h => Wire.gate.inj h⟩ := by
        ext w
        cases w with
        | input i => simp [hin_not_int i]
        | gate j =>
          rw [Finset.mem_map]
          constructor
          · intro hj
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩
          · rintro ⟨a, ha, heq⟩
            have hjeq : a = j := Wire.gate.inj heq
            exact hjeq ▸ (Finset.mem_filter.mp ha).2
      rw [hbij, Finset.card_map]
    have hpart : (Finset.univ.filter fun j : Fin c.size => keepBefore j = true).card +
        (Finset.univ.filter fun j : Fin c.size => keepAfter j = true).card +
        S_Gint.card = c.size := by
      let S₁ := Finset.univ.filter fun j : Fin c.size => keepBefore j = true
      let S₂ := Finset.univ.filter fun j : Fin c.size => keepAfter j = true
      have hd12 : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        have hb : isBeforeWire (.gate j) := of_decide_eq_true (Finset.mem_filter.mp h1).2
        have ha : Wire.gate j ∉ Gint ∧ ¬ isBeforeWire (.gate j) :=
          of_decide_eq_true (Finset.mem_filter.mp h2).2
        exact ha.2 hb
      have hd12_3 : Disjoint (S₁ ∪ S₂) S_Gint := by
        rw [Finset.disjoint_left]
        intro j h12 h3
        have hg : Wire.gate j ∈ Gint := (Finset.mem_filter.mp h3).2
        rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (of_decide_eq_true (Finset.mem_filter.mp h1).2).1 hg
        · exact (of_decide_eq_true (Finset.mem_filter.mp h2).2).1 hg
      have hunion : S₁ ∪ S₂ ∪ S_Gint = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          S₁, S₂, S_Gint, keepBefore, keepAfter, decide_eq_true_eq]
        by_cases hg : Wire.gate j ∈ Gint
        · exact Or.inr hg
        · by_cases hb : isBeforeWire (.gate j)
          · exact Or.inl (Or.inl hb)
          · exact Or.inl (Or.inr ⟨hg, hb⟩)
      have hcard := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
        Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    change (((0 + res₁.added) + rep.size) + res₃.added) + Gint.card = c.size + rep.size
    have h1 := res₁.added_eq
    have h3 := res₃.added_eq
    omega
  · -- Functional equivalence: `c'.eval I x = c.eval I x`.
    intro x
    funext o
    rw [circuit_eval_apply, circuit_eval_apply]
    dsimp only [c']
    set w := c.outputs o
    by_cases hkept : ∃ l : Fin c.size, w = .gate l ∧ keepAfter l = true
    · obtain ⟨l, hwl, hl⟩ := hkept
      have htr := res₃.trace_kept I x
        (fun _ u w₀ _ _ _ hmap => htrace_extMap₃ x u w₀ hmap) l hl
      have heq_get : (res₃.wireMap w).get (hmap₃_out o) =
          (res₃.wireMap (.gate l)).get (res₃.kept_isSome l hl) := by
        congr 1; exact congrArg res₃.wireMap hwl
      rw [heq_get, htr, ← hwl]
    · have hnot : ∀ l : Fin c.size, w = .gate l → keepAfter l = false := by
        intro l hl
        cases hbl : keepAfter l
        · rfl
        · exact absurd ⟨l, hl, hbl⟩ hkept
      have hsome : (extMap₃ w).isSome = true := by
        have h1 := hmap₃_out o
        rw [res₃.not_kept_eq w hnot, Option.isSome_map] at h1
        exact h1
      obtain ⟨w₀, hw₀⟩ := Option.isSome_iff_exists.mp hsome
      have hmap_w : res₃.wireMap w = some (w₀.castAdd res₃.added) := by
        rw [res₃.not_kept_eq w hnot]
        simp [hw₀]
      have hget_w : (res₃.wireMap w).get (hmap₃_out o) = w₀.castAdd res₃.added := by
        simp [hmap_w]
      rw [hget_w, res₃.trace_castAdd, htrace_extMap₃ x w w₀ hw₀]

end SubcircuitReplacement

section ExamplesAndMiter

/-- Specification of the 3-bit full adder (`main.tex:288-292`): output `0` is the sum bit
`x₁ ⊕ x₂ ⊕ x₃` and output `1` is the carry bit `(x₁ ∧ x₂) ∨ (x₁ ∧ x₃) ∨ (x₂ ∧ x₃)`. -/
def fullAdderSpec (x : BitString 3) : BitString 2
  | ⟨0, _⟩ => xor (xor (x 0) (x 1)) (x 2)
  | ⟨1, _⟩ => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

/-- Arithmetic correctness of `fullAdderSpec`: `x₁ + x₂ + x₃ = 2c + s` (`main.tex:289`). -/
theorem fullAdderSpec_arith (x : BitString 3) :
    (x 0).toNat + (x 1).toNat + (x 2).toNat =
      2 * (fullAdderSpec x 1).toNat + (fullAdderSpec x 0).toNat := by
  dsimp only [fullAdderSpec]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-- Helper constructor for a binary BENCH gate line. -/
private def benchBinLine {n g : ℕ} (op : BenchOp) (h : benchSignature.Arity op = 2)
    (w₀ w₁ : Wire n g) : Line benchSignature n g where
  op := op
  wires := fun a => if (h ▸ a : Fin 2) = 0 then w₀ else w₁

/-- Helper for 2-output wire arrays without vector-notation imports. -/
private def pairOut {n g : ℕ} (w₀ w₁ : Wire n g) : Fin 2 → Wire n g
  | ⟨0, _⟩ => w₀
  | ⟨1, _⟩ => w₁

/-- Size-7 BENCH full-adder circuit from `fig:fa` (left, `main.tex:308-315`). -/
def fullAdder7 : BenchCircuit 3 2 where
  size := 7
  program :=
    let p0 : Program benchSignature 3 0 := .empty
    let p1 := p0.gate (benchBinLine .and rfl (.input 0) (.input 1))
    let p2 := p1.gate (benchBinLine .and rfl (.input 0) (.input 2))
    let p3 := p2.gate (benchBinLine .xor rfl (.input 1) (.input 2))
    let p4 := p3.gate (benchBinLine .and rfl (.input 1) (.input 2))
    let p5 := p4.gate (benchBinLine .xor rfl (.input 0) (.gate 2))
    let p6 := p5.gate (benchBinLine .or rfl (.gate 1) (.gate 3))
    p6.gate (benchBinLine .or rfl (.gate 0) (.gate 5))
  outputs := pairOut (.gate 4) (.gate 6)

/-- Size-5 BENCH full-adder circuit from `fig:fa` (right, `main.tex:326-330`). -/
def fullAdder5 : BenchCircuit 3 2 where
  size := 5
  program :=
    let p0 : Program benchSignature 3 0 := .empty
    let p1 := p0.gate (benchBinLine .xor rfl (.input 0) (.input 1))
    let p2 := p1.gate (benchBinLine .xor rfl (.input 2) (.gate 0))
    let p3 := p2.gate (benchBinLine .and rfl (.input 0) (.input 1))
    let p4 := p3.gate (benchBinLine .and rfl (.input 2) (.gate 0))
    p4.gate (benchBinLine .xor rfl (.gate 2) (.gate 3))
  outputs := pairOut (.gate 1) (.gate 4)

/-- `fullAdder7` has size `7` (`main.tex:293`). -/
theorem fullAdder7_size : fullAdder7.size = 7 := by rfl

/-- `fullAdder5` has size `5` (`main.tex:296`). -/
theorem fullAdder5_size : fullAdder5.size = 5 := by rfl

/-- Helper to decompose any `BitString 3` by its three coordinates. -/
private def mkBits3 (b₀ b₁ b₂ : Bool) : BitString 3
  | ⟨0, _⟩ => b₀
  | ⟨1, _⟩ => b₁
  | ⟨2, _⟩ => b₂

private theorem bitString3_eq (x : BitString 3) : x = mkBits3 (x 0) (x 1) (x 2) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-- `fullAdder7` computes `fullAdderSpec` (`main.tex:293`). -/
theorem fullAdder7_computes : fullAdder7.Computes benchInterpretation fullAdderSpec := by
  intro x
  rw [bitString3_eq x]
  funext ⟨j, hj⟩
  match j, hj with
  | 0, _ => cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
  | 1, _ => cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- `fullAdder5` computes `fullAdderSpec` (`main.tex:296`). -/
theorem fullAdder5_computes : fullAdder5.Computes benchInterpretation fullAdderSpec := by
  intro x
  rw [bitString3_eq x]
  funext ⟨j, hj⟩
  match j, hj with
  | 0, _ => cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
  | 1, _ => cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- Comparator BENCH circuit computing `⋁_{i=0}^m (y_i ⊕ z_i)` from `Fin.append y z`
(`main.tex:781-782`). -/
private def miterComparator : (m : ℕ) → BenchCircuit ((m + 1) + (m + 1)) 1
  | 0 =>
    { size := 1
      program := Program.empty.gate (benchBinLine .xor rfl (.input 0) (.input 1))
      outputs := fun _ => .gate 0 }
  | m + 1 =>
    let prev := miterComparator m
    let liftIn : Fin ((m + 1) + (m + 1)) → Fin ((m + 2) + (m + 2)) :=
      Fin.addCases (fun i => Fin.castAdd (m + 2) i.castSucc)
        (fun i => Fin.natAdd (m + 2) i.castSucc)
    let lifted := prev.mapInputs liftIn
    let p1 := lifted.program.gate
      (benchBinLine .xor rfl
        (.input (Fin.castAdd (m + 2) (Fin.last (m + 1))))
        (.input (Fin.natAdd (m + 2) (Fin.last (m + 1)))))
    let p2 := p1.gate (benchBinLine .or rfl ((lifted.outputs 0).castSucc) (.gate (Fin.last _)))
    { size := lifted.size + 2
      program := p2
      outputs := fun _ => .gate (Fin.last _) }

/-- Size of `miterComparator m` is `2 * m + 1`. -/
private theorem miterComparator_size (m : ℕ) : (miterComparator m).size = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (miterComparator m).size + 2 = 2 * (m + 1) + 1
    omega

/-- Semantic correctness of `miterComparator`: outputs `true` iff `y ≠ z`. -/
private theorem miterComparator_eval (m : ℕ) (y z : BitString (m + 1)) :
    (miterComparator m).eval benchInterpretation (Fin.append y z) 0 =
      decide (∃ i : Fin (m + 1), xor (y i) (z i) = true) := by
  induction m with
  | zero =>
    change (Program.empty.gate (benchBinLine .xor rfl (.input 0) (.input 1))).eval
        benchInterpretation (Fin.append y z) (Fin.last 0) = _
    rw [Program.eval_gate_last]
    simp only [Line.eval, benchBinLine, benchInterpretation_xor, Function.comp_apply]
    change xor (Fin.append y z 0) (Fin.append y z 1) = decide (∃ i : Fin 1, xor (y i) (z i) = true)
    have h0 : Fin.append y z 0 = y 0 := Fin.append_left y z 0
    have h1 : Fin.append y z 1 = z 0 := Fin.append_right y z 0
    rw [h0, h1]
    cases hy : y 0 <;> cases hz : z 0 <;> simp [hy, hz]
  | succ m ih =>
    let liftIn : Fin ((m + 1) + (m + 1)) → Fin ((m + 2) + (m + 2)) :=
      Fin.addCases (fun i => Fin.castAdd (m + 2) i.castSucc)
        (fun i => Fin.natAdd (m + 2) i.castSucc)
    have hcomp : Fin.append y z ∘ liftIn =
        Fin.append (y ∘ Fin.castSucc) (z ∘ Fin.castSucc) := by
      funext i
      induction i using Fin.addCases with
      | left j =>
        simp [liftIn, Fin.append_left]
      | right j =>
        change Fin.append y z (liftIn (Fin.natAdd (m + 1) j)) =
          Fin.append (y ∘ Fin.castSucc) (z ∘ Fin.castSucc) (Fin.natAdd (m + 1) j)
        simp only [liftIn, Fin.addCases_right, Fin.append_right, Function.comp_apply]
    have hlifted : ((miterComparator m).mapInputs liftIn).eval benchInterpretation
        (Fin.append y z) 0 =
        decide (∃ i : Fin (m + 1), xor (y i.castSucc) (z i.castSucc) = true) := by
      rw [Circuit.eval_mapInputs, hcomp]
      exact ih (y ∘ Fin.castSucc) (z ∘ Fin.castSucc)
    let lifted := (miterComparator m).mapInputs liftIn
    let p1 := lifted.program.gate
      (benchBinLine .xor rfl
        (.input (Fin.castAdd (m + 2) (Fin.last (m + 1))))
        (.input (Fin.natAdd (m + 2) (Fin.last (m + 1)))))
    let p2 := p1.gate (benchBinLine .or rfl ((lifted.outputs 0).castSucc) (.gate (Fin.last _)))
    change p2.eval benchInterpretation (Fin.append y z) (Fin.last _) = _
    rw [show p2 = p1.gate _ from rfl, Program.eval_gate_last]
    simp only [Line.eval, benchBinLine, benchInterpretation_or, Function.comp_apply]
    have hleft : p1.trace benchInterpretation (Fin.append y z) ((lifted.outputs 0).castSucc) =
        lifted.eval benchInterpretation (Fin.append y z) 0 := by
      rw [show p1 = lifted.program.gate _ from rfl, Program.trace_gate_castSucc]
      rfl
    have hright : p1.trace benchInterpretation (Fin.append y z) (.gate (Fin.last _)) =
        xor (y (Fin.last (m + 1))) (z (Fin.last (m + 1))) := by
      change p1.eval benchInterpretation (Fin.append y z) (Fin.last _) = _
      rw [show p1 = lifted.program.gate _ from rfl, Program.eval_gate_last]
      simp only [Line.eval, benchBinLine, benchInterpretation_xor, Function.comp_apply]
      change xor (Fin.append y z (Fin.castAdd (m + 2) (Fin.last (m + 1))))
        (Fin.append y z (Fin.natAdd (m + 2) (Fin.last (m + 1)))) = _
      rw [Fin.append_left, Fin.append_right]
    change (p1.trace benchInterpretation (Fin.append y z) ((lifted.outputs 0).castSucc) ||
        p1.trace benchInterpretation (Fin.append y z) (.gate (Fin.last _))) = _
    rw [hleft, hright, hlifted]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last (m + 1), hlast⟩
    · rintro ⟨i, hi⟩
      refine Fin.lastCases (fun h => Or.inr h) (fun j hj => Or.inl ⟨j, hj⟩) i hi

/-- **Miter BENCH circuit (`main.tex:781-782`)**: combines two BENCH circuits
`c₁, c₂ : BenchCircuit n (m + 1)` into a single-output circuit computing
`⋁_{i=0}^m (c₁(x)_i ⊕ c₂(x)_i)`. -/
def miterBenchCircuit {n m : ℕ} (c₁ c₂ : BenchCircuit n (m + 1)) : BenchCircuit n 1 :=
  (miterComparator m).comp (c₁.append c₂)

/-- Gate count of `miterBenchCircuit c₁ c₂`. -/
theorem miterBenchCircuit_size {n m : ℕ} (c₁ c₂ : BenchCircuit n (m + 1)) :
    (miterBenchCircuit c₁ c₂).size = c₁.size + c₂.size + (2 * m + 1) := by
  simp [miterBenchCircuit, miterComparator_size]

/-- **Miter Equivalence Checking (`main.tex:781-782`)**: `miterBenchCircuit c₁ c₂` is unsatisfiable
(evaluates to `false` on all inputs) if and only if `c₁` and `c₂` compute the same function. -/
theorem miterBenchCircuit_unsat_iff {n m : ℕ} (c₁ c₂ : BenchCircuit n (m + 1)) :
    (∀ x : BitString n, (miterBenchCircuit c₁ c₂).eval benchInterpretation x 0 = false) ↔
      ∀ x : BitString n, c₁.eval benchInterpretation x = c₂.eval benchInterpretation x := by
  constructor
  · intro h x
    have hx := h x
    simp only [miterBenchCircuit, Circuit.eval_comp, Circuit.eval_append] at hx
    rw [miterComparator_eval] at hx
    have hnone : ¬ ∃ i : Fin (m + 1),
        xor (c₁.eval benchInterpretation x i) (c₂.eval benchInterpretation x i) = true :=
      of_decide_eq_false hx
    push Not at hnone
    funext i
    have hi := hnone i
    cases h1 : c₁.eval benchInterpretation x i <;>
      cases h2 : c₂.eval benchInterpretation x i <;> simp_all
  · intro h x
    simp only [miterBenchCircuit, Circuit.eval_comp, Circuit.eval_append]
    rw [miterComparator_eval, h x]
    apply decide_eq_false
    rintro ⟨i, hi⟩
    simp at hi

end ExamplesAndMiter

end Papers.arxiv_2503_19103
