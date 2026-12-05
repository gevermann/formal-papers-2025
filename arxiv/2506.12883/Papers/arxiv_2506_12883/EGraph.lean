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

public import Papers.arxiv_2506_12883.Cuts
public import Mathlib.Logic.Relation
import CslibFrontier.Computability.Circuit.Program

/-!
# E-Graphs, Congruence Closure, DAG Extraction, and Cut Tracing

This module formalizes e-graphs over arbitrary circuit signatures (in particular XAGs), congruence
closure, acyclic DAG extraction onto `Cslib.Circuits.Circuit`, cut tracing (Section 3.2),
multi-step flow composition and dominance (Section 3.2 and Figure 4), and the cycle-banning
extraction restriction discussed in Section 4.3 of Julien de Castelnau, Mingfei Yu, and Giovanni
De Micheli, *Cut Tracing with E-Graphs for Boolean FHE Circuit Synthesis* (`arXiv:2506.12883`).

## Main definitions

* `Papers.arxiv_2506_12883.ENode`, `ENode.eval`: e-nodes representing primary inputs or gates
  applied to child e-class identifiers.
* `Papers.arxiv_2506_12883.EGraph`, `EGraph.Equiv`: e-graphs storing e-nodes, merge pairs, and
  root e-classes, with inductive congruence closure modeling hashconsing and rebuilding.
* `Papers.arxiv_2506_12883.EGraph.Sound`, `IsExtraction`, `IsExtractedFrom`: semantic soundness
  and acyclic DAG extraction directly into `Cslib.Circuits.Circuit`.
* `Papers.arxiv_2506_12883.EGraph.ofCircuit`, `EGraph.traceCut`: e-graph initialization from an
  input circuit and cut tracing of a replacement sub-circuit (Section 3.2).
* `Papers.arxiv_2506_12883.TraceState`, `TraceAction`, `TraceState.runFlow`: multi-step cut
  tracing flows supporting both cut-replacing and record-only steps (Sections 3.2 and 4.1).
* `Papers.arxiv_2506_12883.IsCyclicENode`, `IsAcyclicNodeExtraction`: cycle-banning restriction
  corresponding to `egg`'s default ILP acyclicity handling (Section 4.3).

## Main results

* `Papers.arxiv_2506_12883.computes_of_isExtractedFrom`: every circuit extracted from a
  semantically sound e-graph computes the target function.
* `Papers.arxiv_2506_12883.EGraph.Subset.isExtractedFrom`: e-graph extension never destroys
  extractable circuits ("information is never destroyed, only added", Section 3.2).
* `Papers.arxiv_2506_12883.sound_traceCut`, `isExtraction_traceCut_replaceCut`,
  `isExtraction_traceCut_cand`: cut tracing preserves semantic soundness and represents both all
  previously represented circuits and the newly replaced (and pruned) circuit.
* `Papers.arxiv_2506_12883.cutTracing_dominance`: optimal extraction from a traced e-graph is at
  least as good under any cost metric as every circuit produced along the traced optimization flow
  (Section 3.2).
-/

public section

namespace Papers.arxiv_2506_12883

open Cslib.Circuits
open Cslib.Circuits.Boolean

/-! ### E-Nodes, E-Graphs, and Congruence Closure -/

/-- An e-node over signature `σ` and `n` primary inputs: either a primary input or a gate applied
to child e-class identifiers. -/
inductive ENode (σ : Signature) (n : ℕ) where
  /-- Primary input wire `i`. -/
  | input (i : Fin n)
  /-- Gate operation `op` applied to child e-class identifiers `args`. -/
  | gate (op : σ.Op) (args : Fin (σ.Arity op) → ℕ)

/-- Evaluate an e-node under interpretation `I`, input `x`, and e-class valuation `clsVal`. -/
@[expose] def ENode.eval {σ : Signature} {n : ℕ} {U : Type*} (I : Interpretation σ U)
    (x : Fin n → U) (clsVal : ℕ → U) : ENode σ n → U
  | .input i => x i
  | .gate op args => I op (fun a => clsVal (args a))

private theorem enode_gate_cast_eq {σ : Signature} {n : ℕ} {op₁ op₂ : σ.Op}
    (hop : op₁ = op₂) (args : Fin (σ.Arity op₂) → ℕ) :
    ENode.gate (n := n) op₁ (fun a => args (Fin.cast (congrArg σ.Arity hop) a)) =
      ENode.gate (n := n) op₂ args := by
  subst hop; rfl

/-- Evaluation of an input e-node. -/
@[simp] theorem ENode.eval_input {σ : Signature} {n : ℕ} {U : Type*} (I : Interpretation σ U)
    (x : Fin n → U) (clsVal : ℕ → U) (i : Fin n) :
    (ENode.input (σ := σ) i).eval I x clsVal = x i := rfl

/-- Evaluation of a gate e-node. -/
@[simp] theorem ENode.eval_gate {σ : Signature} {n : ℕ} {U : Type*} (I : Interpretation σ U)
    (x : Fin n → U) (clsVal : ℕ → U) (op : σ.Op) (args : Fin (σ.Arity op) → ℕ) :
    (ENode.gate (n := n) op args).eval I x clsVal = I op (fun a => clsVal (args a)) := rfl

/-- An e-graph representing equivalent `n`-input, `m`-output circuits over signature `σ`. -/
structure EGraph (σ : Signature) (n m : ℕ) where
  /-- Next fresh e-class identifier. -/
  nextId : ℕ
  /-- Stored `(e-class id, e-node)` memberships. -/
  enodes : List (ℕ × ENode σ n)
  /-- Recorded equivalence merges `(a, b)` between e-class identifiers. -/
  merges : List (ℕ × ℕ)
  /-- Designated root e-class identifier for each primary output. -/
  roots : Fin m → ℕ

/-- An e-graph is well-formed when all referenced e-class identifiers lie below `nextId`. -/
def EGraph.WellFormed {σ : Signature} {n m : ℕ} (E : EGraph σ n m) : Prop :=
  (∀ p ∈ E.enodes, p.1 < E.nextId ∧
    match p.2 with
    | .input _ => True
    | .gate _ args => ∀ a, args a < E.nextId) ∧
  (∀ p ∈ E.merges, p.1 < E.nextId ∧ p.2 < E.nextId) ∧
  (∀ o : Fin m, E.roots o < E.nextId)

/-- Inductive congruence closure on e-class identifiers generated by `E.merges` and structural
hashconsing of `E.enodes` (modeling `egg`'s union-find and rebuilding). -/
inductive EGraph.Equiv {σ : Signature} {n m : ℕ} (E : EGraph σ n m) : ℕ → ℕ → Prop where
  /-- Reflexivity. -/
  | refl (a : ℕ) : E.Equiv a a
  /-- Symmetry. -/
  | symm {a b : ℕ} : E.Equiv a b → E.Equiv b a
  /-- Transitivity. -/
  | trans {a b c : ℕ} : E.Equiv a b → E.Equiv b c → E.Equiv a c
  /-- Direct recorded merge. -/
  | of_merge {a b : ℕ} : (a, b) ∈ E.merges → E.Equiv a b
  /-- Hashconsing / congruence for primary input e-nodes. -/
  | cong_input {a b : ℕ} {i : Fin n} :
      (a, .input i) ∈ E.enodes → (b, .input i) ∈ E.enodes → E.Equiv a b
  /-- Hashconsing / congruence for gate e-nodes with equivalent children. -/
  | cong_gate {a b : ℕ} {op : σ.Op} {args₁ args₂ : Fin (σ.Arity op) → ℕ} :
      (a, .gate op args₁) ∈ E.enodes → (b, .gate op args₂) ∈ E.enodes →
      (∀ k, E.Equiv (args₁ k) (args₂ k)) → E.Equiv a b

/-! ### Semantic Soundness and Acyclic DAG Extraction -/

/-- A valuation `sem : ℕ → (Fin n → U) → U` validates `E` for target function `f` under `I` when
every stored e-node evaluates to its class's function, every merge equates semantically equal
classes, and the root classes compute `f`. -/
def EGraph.ValidValuation {σ : Signature} {n m : ℕ} {U : Type*} (E : EGraph σ n m)
    (I : Interpretation σ U) (f : (Fin n → U) → Fin m → U)
    (sem : ℕ → (Fin n → U) → U) : Prop :=
  (∀ p ∈ E.enodes, ∀ x, p.2.eval I x (fun id => sem id x) = sem p.1 x) ∧
  (∀ p ∈ E.merges, sem p.1 = sem p.2) ∧
  (∀ o x, sem (E.roots o) x = f x o)

/-- An e-graph is semantically sound for `f` under `I` if it admits a valid semantic valuation. -/
def EGraph.Sound {σ : Signature} {n m : ℕ} {U : Type*} (E : EGraph σ n m)
    (I : Interpretation σ U) (f : (Fin n → U) → Fin m → U) : Prop :=
  ∃ sem, E.ValidValuation I f sem

/-- Characterization of `EGraph.ValidValuation`. -/
theorem EGraph.validValuation_iff {σ : Signature} {n m : ℕ} {U : Type*} {E : EGraph σ n m}
    {I : Interpretation σ U} {f : (Fin n → U) → Fin m → U} {sem : ℕ → (Fin n → U) → U} :
    E.ValidValuation I f sem ↔
      (∀ p ∈ E.enodes, ∀ x, p.2.eval I x (fun id => sem id x) = sem p.1 x) ∧
      (∀ p ∈ E.merges, sem p.1 = sem p.2) ∧
      (∀ o x, sem (E.roots o) x = f x o) :=
  Iff.rfl

/-- Characterization of `EGraph.Sound`. -/
theorem EGraph.sound_iff {σ : Signature} {n m : ℕ} {U : Type*} {E : EGraph σ n m}
    {I : Interpretation σ U} {f : (Fin n → U) → Fin m → U} :
    E.Sound I f ↔ ∃ sem, E.ValidValuation I f sem :=
  Iff.rfl

/-- Congruence closure preserves semantic equality under any valid valuation. -/
theorem EGraph.ValidValuation.equiv {σ : Signature} {n m : ℕ} {U : Type*}
    {E : EGraph σ n m} {I : Interpretation σ U} {f : (Fin n → U) → Fin m → U}
    {sem : ℕ → (Fin n → U) → U} (hval : E.ValidValuation I f sem) {a b : ℕ}
    (h : E.Equiv a b) : sem a = sem b := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | of_merge hm => exact hval.2.1 _ hm
  | cong_input ha hb =>
    funext x
    have h1 := hval.1 _ ha x
    have h2 := hval.1 _ hb x
    simpa only [ENode.eval_input] using h1.symm.trans h2
  | cong_gate ha hb _ ih =>
    funext x
    have h1 := hval.1 _ ha x
    have h2 := hval.1 _ hb x
    rw [← h1, ← h2]
    simp only [ENode.eval_gate]
    congr 1
    funext k
    exact congrFun (ih k) x

/-- A wire-to-e-class assignment `cls` certifies that the acyclic circuit `c` is extracted from
e-graph `E`: every input and gate wire of `c` matches an e-node in an equivalent e-class, and
every output wire matches the corresponding root e-class. -/
def IsExtraction {σ : Signature} {n m : ℕ} (E : EGraph σ n m)
    (c : Circuit σ n m) (cls : Wire n c.size → ℕ) : Prop :=
  (∀ i : Fin n, ∃ id, E.Equiv (cls (.input i)) id ∧ (id, .input i) ∈ E.enodes) ∧
  (∀ j : Fin c.size, ∃ id args,
    E.Equiv (cls (.gate j)) id ∧
    (id, .gate (c.program.lines j).op args) ∈ E.enodes ∧
    ∀ a, E.Equiv (cls ((c.program.lines j).wires a)) (args a)) ∧
  (∀ o : Fin m, E.Equiv (cls (c.outputs o)) (E.roots o))

/-- A circuit `c` is extractable from e-graph `E` if it admits a valid extraction assignment. -/
def IsExtractedFrom {σ : Signature} {n m : ℕ} (E : EGraph σ n m) (c : Circuit σ n m) : Prop :=
  ∃ cls, IsExtraction E c cls

/-- Characterization of `IsExtraction`. -/
theorem isExtraction_iff {σ : Signature} {n m : ℕ} {E : EGraph σ n m}
    {c : Circuit σ n m} {cls : Wire n c.size → ℕ} :
    IsExtraction E c cls ↔
      (∀ i : Fin n, ∃ id, E.Equiv (cls (.input i)) id ∧ (id, .input i) ∈ E.enodes) ∧
      (∀ j : Fin c.size, ∃ id args,
        E.Equiv (cls (.gate j)) id ∧
        (id, .gate (c.program.lines j).op args) ∈ E.enodes ∧
        ∀ a, E.Equiv (cls ((c.program.lines j).wires a)) (args a)) ∧
      (∀ o : Fin m, E.Equiv (cls (c.outputs o)) (E.roots o)) :=
  Iff.rfl

/-- Characterization of `IsExtractedFrom`. -/
theorem isExtractedFrom_iff {σ : Signature} {n m : ℕ} {E : EGraph σ n m} {c : Circuit σ n m} :
    IsExtractedFrom E c ↔ ∃ cls, IsExtraction E c cls :=
  Iff.rfl

/-- Wire-level semantic soundness of an extraction: every wire evaluates to the semantic value of
its assigned e-class. -/
theorem trace_eq_sem_of_isExtraction {σ : Signature} {n m : ℕ} {U : Type*}
    {E : EGraph σ n m} {I : Interpretation σ U} {f : (Fin n → U) → Fin m → U}
    {sem : ℕ → (Fin n → U) → U} (hval : E.ValidValuation I f sem)
    {c : Circuit σ n m} {cls : Wire n c.size → ℕ} (hext : IsExtraction E c cls)
    (x : Fin n → U) (w : Wire n c.size) :
    c.program.trace I x w = sem (cls w) x := by
  refine c.program.wire_induction
    (P := fun w => c.program.trace I x w = sem (cls w) x)
    (fun i => ?_) (fun j ih => ?_) w
  · obtain ⟨id, heq, hmem⟩ := hext.1 i
    have hsem := congrFun (hval.equiv heq) x
    have hnode := hval.1 _ hmem x
    simp only [Program.trace_input, ENode.eval_input] at hnode ⊢
    exact hnode.trans hsem.symm
  · obtain ⟨id, args, heq, hmem, hargs⟩ := hext.2.1 j
    rw [c.program.trace_gate]
    have hsem := congrFun (hval.equiv heq) x
    have hnode := hval.1 _ hmem x
    simp only [ENode.eval_gate] at hnode
    rw [hsem, ← hnode]
    congr 1
    funext a
    rw [ih a, congrFun (hval.equiv (hargs a)) x]

/-- **Extraction Soundness**: every acyclic circuit extracted from a semantically sound e-graph
computes the target function `f`. -/
theorem computes_of_isExtractedFrom {σ : Signature} {n m : ℕ} {U : Type*}
    {E : EGraph σ n m} {I : Interpretation σ U} {f : (Fin n → U) → Fin m → U}
    (hsound : E.Sound I f) {c : Circuit σ n m} (hext : IsExtractedFrom E c) :
    c.Computes I f := by
  obtain ⟨sem, hval⟩ := hsound
  obtain ⟨cls, hcls⟩ := hext
  intro x
  funext o
  rw [eval_output_eq_trace]
  rw [trace_eq_sem_of_isExtraction hval hcls x (c.outputs o),
    congrFun (hval.equiv (hcls.2.2 o)) x, hval.2.2 o x]

/-! ### Monotonicity of E-Graph Extension ("Information Is Never Destroyed") -/

/-- E-graph `E₁` is a sub-e-graph of `E₂` when every e-node and merge of `E₁` is present in `E₂`
and the roots of `E₁` are equivalent to the roots of `E₂` in `E₂`. -/
def EGraph.Subset {σ : Signature} {n m : ℕ} (E₁ E₂ : EGraph σ n m) : Prop :=
  (∀ p ∈ E₁.enodes, p ∈ E₂.enodes) ∧
  (∀ p ∈ E₁.merges, p ∈ E₂.merges) ∧
  (∀ o : Fin m, E₂.Equiv (E₁.roots o) (E₂.roots o))

/-- Reflexivity of `EGraph.Subset`. -/
theorem EGraph.Subset.refl {σ : Signature} {n m : ℕ} (E : EGraph σ n m) : E.Subset E :=
  ⟨fun _ h => h, fun _ h => h, fun o => .refl (E.roots o)⟩

/-- E-class equivalences are monotone under `EGraph.Subset`. -/
theorem EGraph.Subset.equiv {σ : Signature} {n m : ℕ} {E₁ E₂ : EGraph σ n m}
    (hsub : E₁.Subset E₂) {a b : ℕ} (h : E₁.Equiv a b) : E₂.Equiv a b := by
  induction h with
  | refl a => exact .refl a
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | of_merge hm => exact .of_merge (hsub.2.1 _ hm)
  | cong_input ha hb => exact .cong_input (hsub.1 _ ha) (hsub.1 _ hb)
  | cong_gate ha hb _ ih => exact .cong_gate (hsub.1 _ ha) (hsub.1 _ hb) ih

/-- Transitivity of `EGraph.Subset`. -/
theorem EGraph.Subset.trans {σ : Signature} {n m : ℕ} {E₁ E₂ E₃ : EGraph σ n m}
    (h12 : E₁.Subset E₂) (h23 : E₂.Subset E₃) : E₁.Subset E₃ :=
  ⟨fun p hp => h23.1 p (h12.1 p hp),
   fun p hp => h23.2.1 p (h12.2.1 p hp),
   fun o => .trans (h23.equiv (h12.2.2 o)) (h23.2.2 o)⟩

/-- Valid extraction witnesses are preserved under `EGraph.Subset`. -/
theorem EGraph.Subset.isExtraction {σ : Signature} {n m : ℕ} {E₁ E₂ : EGraph σ n m}
    (hsub : E₁.Subset E₂) {c : Circuit σ n m} {cls : Wire n c.size → ℕ}
    (hext : IsExtraction E₁ c cls) : IsExtraction E₂ c cls := by
  refine ⟨fun i => ?_, fun j => ?_, fun o => ?_⟩
  · obtain ⟨id, heq, hmem⟩ := hext.1 i
    exact ⟨id, hsub.equiv heq, hsub.1 _ hmem⟩
  · obtain ⟨id, args, heq, hmem, hargs⟩ := hext.2.1 j
    exact ⟨id, args, hsub.equiv heq, hsub.1 _ hmem, fun a => hsub.equiv (hargs a)⟩
  · exact .trans (hsub.equiv (hext.2.2 o)) (hsub.2.2 o)

/-- **Information Monotonicity** (Section 3.2): extending an e-graph preserves every previously
extractable circuit. -/
theorem EGraph.Subset.isExtractedFrom {σ : Signature} {n m : ℕ} {E₁ E₂ : EGraph σ n m}
    (hsub : E₁.Subset E₂) {c : Circuit σ n m} (hext : IsExtractedFrom E₁ c) :
    IsExtractedFrom E₂ c :=
  let ⟨cls, hcls⟩ := hext
  ⟨cls, hsub.isExtraction hcls⟩

/-- Dead-gate pruning preserves e-graph extraction: if `c` is extracted from `E`, then any pruned
circuit `pruneCircuit c S hclosed houts` is also extracted from `E`. -/
theorem IsExtraction.pruneCircuit {σ : Signature} {n m : ℕ} {E : EGraph σ n m}
    {c : Circuit σ n m} {cls : Wire n c.size → ℕ} (hext : IsExtraction E c cls)
    (S : Finset (Fin c.size)) (hclosed : IsFaninClosed c.program S)
    (houts : ∀ o : Fin m, ∀ j : Fin c.size, c.outputs o = .gate j → j ∈ S) :
    IsExtraction E (pruneCircuit c S hclosed houts) (cls ∘ embedPrunedWire S) := by
  refine ⟨fun i => ?_, fun i => ?_, fun o => ?_⟩
  · change ∃ id, E.Equiv (cls (embedPrunedWire S (.input i))) id ∧ (id, .input i) ∈ E.enodes
    rw [embedPrunedWire_input]
    exact hext.1 i
  · obtain ⟨j, hj, hop, hwires⟩ := pruneProgram_lines_spec c.program S hclosed i
    obtain ⟨id, args, heq, hmem, hargs⟩ := hext.2.1 j
    change ∃ id args, E.Equiv (cls (embedPrunedWire S (.gate i))) id ∧ _
    rw [hj]
    refine ⟨id, fun a => args (Fin.cast (congrArg σ.Arity hop) a), heq, ?_, fun a => ?_⟩
    · change (id, ENode.gate (n := n) ((pruneProgram c.program S hclosed).lines i).op
          (fun a => args (Fin.cast (congrArg σ.Arity hop) a))) ∈ E.enodes
      rw [enode_gate_cast_eq hop args]
      exact hmem
    · change E.Equiv (cls (embedPrunedWire S
          (((pruneProgram c.program S hclosed).lines i).wires a)))
        (args (Fin.cast (congrArg σ.Arity hop) a))
      rw [hwires a]
      exact hargs (Fin.cast (congrArg σ.Arity hop) a)
  · change E.Equiv (cls (embedPrunedWire S
      ((arxiv_2506_12883.pruneCircuit c S hclosed houts).outputs o))) (E.roots o)
    rw [embedPrunedWire_pruneCircuit_outputs]
    exact hext.2.2 o

/-! ### E-Graph Initialization from a Circuit (Section 3.2) -/

/-- Canonical wire-to-e-class numbering used when initializing an e-graph from a circuit:
input `i` gets id `i.val`, and gate `j` gets id `n + j.val`. -/
@[expose] def ofCircuitCls {n g : ℕ} : Wire n g → ℕ
  | .input i => i.val
  | .gate j => n + j.val

/-- Initialize an e-graph holding the input circuit `c` (Section 3.2). -/
def EGraph.ofCircuit {σ : Signature} {n m : ℕ} (c : Circuit σ n m) : EGraph σ n m where
  nextId := n + c.size
  enodes :=
    List.ofFn (fun i : Fin n => (i.val, ENode.input (σ := σ) i)) ++
    List.ofFn (fun j : Fin c.size =>
      (n + j.val, ENode.gate (n := n) (c.program.lines j).op
        (fun a => ofCircuitCls ((c.program.lines j).wires a))))
  merges := []
  roots o := ofCircuitCls (c.outputs o)

private theorem ofCircuitCls_lt {n g : ℕ} (w : Wire n g) : ofCircuitCls w < n + g := by
  cases w with
  | input i => simp only [ofCircuitCls]; omega
  | gate j => simp only [ofCircuitCls]; omega

/-- `EGraph.ofCircuit c` is well-formed. -/
theorem wellFormed_ofCircuit {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    (EGraph.ofCircuit c).WellFormed := by
  refine ⟨fun p hp => ?_, fun _ hp => (List.not_mem_nil hp).elim,
    fun o => ofCircuitCls_lt (c.outputs o)⟩
  simp only [EGraph.ofCircuit, List.mem_append, List.mem_ofFn] at hp ⊢
  rcases hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨by omega, trivial⟩
  · exact ⟨by omega, fun a => ofCircuitCls_lt _⟩

/-- `EGraph.ofCircuit c` is semantically sound for `c.eval I`. -/
theorem sound_ofCircuit {σ : Signature} {n m : ℕ} {U : Type*} [Inhabited U]
    (c : Circuit σ n m) (I : Interpretation σ U) :
    (EGraph.ofCircuit c).Sound I (c.eval I) := by
  let sem : ℕ → (Fin n → U) → U := fun id x =>
    if h1 : id < n then x ⟨id, h1⟩
    else if h2 : id < n + c.size then c.program.trace I x (.gate ⟨id - n, by omega⟩)
    else default
  have hsem : ∀ (w : Wire n c.size) (x : Fin n → U),
      sem (ofCircuitCls w) x = c.program.trace I x w := by
    intro w x
    cases w with
    | input i => simp only [sem, ofCircuitCls, i.isLt, ↓reduceDIte, Program.trace_input]
    | gate j =>
      have h1 : ¬ (n + j.val < n) := by omega
      have h2 : n + j.val < n + c.size := by omega
      simp only [sem, ofCircuitCls, h1, ↓reduceDIte]
      simp only [h2, ↓reduceDIte]
      have hj : (⟨n + j.val - n, by omega⟩ : Fin c.size) = j := by ext; simp
      rw [hj]
  refine ⟨sem, fun p hp x => ?_, fun _ hp => (List.not_mem_nil hp).elim, fun o x => ?_⟩
  · simp only [EGraph.ofCircuit, List.mem_append, List.mem_ofFn] at hp
    rcases hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · have hi : sem i.val x = x i := hsem (.input i) x
      simpa only [ENode.eval_input] using hi.symm
    · simp only [ENode.eval_gate]
      rw [show sem (n + j.val) x = c.program.trace I x (.gate j) from hsem (.gate j) x,
        c.program.trace_gate]
      congr 1
      funext a
      exact hsem _ x
  · exact hsem (c.outputs o) x

/-- The initial circuit `c` is directly extracted from `EGraph.ofCircuit c`. -/
theorem isExtraction_ofCircuit {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    IsExtraction (EGraph.ofCircuit c) c ofCircuitCls := by
  refine ⟨fun i => ?_, fun j => ?_, fun o => .refl _⟩
  · refine ⟨i.val, .refl _, ?_⟩
    simp only [EGraph.ofCircuit, List.mem_append, List.mem_ofFn]
    exact Or.inl ⟨i, rfl⟩
  · refine ⟨n + j.val, fun a => ofCircuitCls ((c.program.lines j).wires a), .refl _, ?_,
      fun _ => .refl _⟩
    simp only [EGraph.ofCircuit, List.mem_append, List.mem_ofFn]
    exact Or.inr ⟨j, rfl⟩

/-- Next fresh e-class ID of `EGraph.ofCircuit c`. -/
@[simp] theorem EGraph.ofCircuit_nextId {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    (EGraph.ofCircuit c).nextId = n + c.size := by rfl

/-- `c` is extractable from `EGraph.ofCircuit c`. -/
theorem isExtractedFrom_ofCircuit {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    IsExtractedFrom (EGraph.ofCircuit c) c :=
  ⟨ofCircuitCls, isExtraction_ofCircuit c⟩

/-! ### Cut Tracing Operation (Section 3.2 and Figure 3) -/

/-- Map wires of a replacement sub-circuit `repl : Circuit σ k 1` into e-class IDs: leaf inputs
map to `leafCls`, and internal gates map to fresh IDs starting at `base`. -/
@[expose] def traceReplCls {k r : ℕ} (base : ℕ) (leafCls : Fin k → ℕ) : Wire k r → ℕ
  | .input b => leafCls b
  | .gate q => base + q.val

/-- `traceReplCls` maps replacement input `b` to `leafCls b`. -/
@[simp] theorem traceReplCls_input {k r : ℕ} (base : ℕ) (leafCls : Fin k → ℕ) (b : Fin k) :
    traceReplCls (r := r) base leafCls (.input b) = leafCls b := rfl

/-- `traceReplCls` maps replacement gate `q` to `base + q.val`. -/
@[simp] theorem traceReplCls_gate {k r : ℕ} (base : ℕ) (leafCls : Fin k → ℕ) (q : Fin r) :
    traceReplCls base leafCls (.gate q) = base + q.val := rfl

/-- **Cut Tracing Step** (Section 3.2 and Figure 3): add the e-nodes of the replacement sub-circuit
`repl` (attached to leaf e-classes `cls ∘ leaves`) into `E` and merge the replacement root e-class
with the original cut root e-class `cls (.gate j₀)`. -/
def EGraph.traceCut {σ : Signature} {n m g k : ℕ} (E : EGraph σ n m)
    (cls : Wire n g → ℕ) (j₀ : Fin g) (leaves : Fin k → Wire n g)
    (repl : Circuit σ k 1) : EGraph σ n m :=
  let base := E.nextId
  let replCls := traceReplCls (r := repl.size) base (cls ∘ leaves)
  let newNodes : List (ℕ × ENode σ n) :=
    List.ofFn fun q : Fin repl.size =>
      (base + q.val, ENode.gate (n := n) (repl.program.lines q).op
        (fun a => replCls ((repl.program.lines q).wires a)))
  { nextId := base + repl.size
    enodes := E.enodes ++ newNodes
    merges := (cls (.gate j₀), replCls (repl.outputs 0)) :: E.merges
    roots := E.roots }

/-- Next fresh e-class ID after `EGraph.traceCut`. -/
@[simp] theorem EGraph.traceCut_nextId {σ : Signature} {n m g k : ℕ} (E : EGraph σ n m)
    (cls : Wire n g → ℕ) (j₀ : Fin g) (leaves : Fin k → Wire n g) (repl : Circuit σ k 1) :
    (E.traceCut cls j₀ leaves repl).nextId = E.nextId + repl.size := by rfl

/-- Merge-pair recorded at the head of `(E.traceCut cls j₀ leaves repl).merges`. -/
theorem EGraph.mem_merges_traceCut_root {σ : Signature} {n m g k : ℕ} (E : EGraph σ n m)
    (cls : Wire n g → ℕ) (j₀ : Fin g) (leaves : Fin k → Wire n g) (repl : Circuit σ k 1) :
    (cls (.gate j₀), traceReplCls (r := repl.size) E.nextId (cls ∘ leaves) (repl.outputs 0)) ∈
      (E.traceCut cls j₀ leaves repl).merges :=
  List.mem_cons_self

/-- Each replacement gate `q` is stored as an e-node in `(E.traceCut cls j₀ leaves repl).enodes`. -/
theorem EGraph.mem_enodes_traceCut_repl {σ : Signature} {n m g k : ℕ} (E : EGraph σ n m)
    (cls : Wire n g → ℕ) (j₀ : Fin g) (leaves : Fin k → Wire n g) (repl : Circuit σ k 1)
    (q : Fin repl.size) :
    (E.nextId + q.val, ENode.gate (n := n) (repl.program.lines q).op
      (fun a => traceReplCls (r := repl.size) E.nextId (cls ∘ leaves)
        ((repl.program.lines q).wires a))) ∈
      (E.traceCut cls j₀ leaves repl).enodes := by
  refine List.mem_append_right _ ?_
  rw [List.mem_ofFn]
  exact ⟨q, rfl⟩

private theorem traceReplCls_lt {k r : ℕ} {base : ℕ} {leafCls : Fin k → ℕ}
    (hleaf : ∀ b, leafCls b < base) (w : Wire k r) :
    traceReplCls base leafCls w < base + r := by
  cases w with
  | input b => simp only [traceReplCls]; have := hleaf b; omega
  | gate q => simp only [traceReplCls]; omega

/-- `EGraph.traceCut` preserves e-graph well-formedness. -/
theorem wellFormed_traceCut {σ : Signature} {n m g k : ℕ} {E : EGraph σ n m}
    (hwf : E.WellFormed) {cls : Wire n g → ℕ} (hcls_lt : ∀ w, cls w < E.nextId)
    (j₀ : Fin g) (leaves : Fin k → Wire n g) (repl : Circuit σ k 1) :
    (E.traceCut cls j₀ leaves repl).WellFormed := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun o => ?_⟩
  · simp only [EGraph.traceCut, List.mem_append, List.mem_ofFn] at hp ⊢
    rcases hp with hpE | ⟨q, rfl⟩
    · obtain ⟨h1, h2⟩ := hwf.1 p hpE
      refine ⟨by omega, ?_⟩
      cases hp2 : p.2 with
      | input _ => trivial
      | gate op args =>
        rw [hp2] at h2
        intro a
        have := h2 a
        omega
    · refine ⟨by omega, fun a => traceReplCls_lt (fun b => hcls_lt (leaves b)) _⟩
  · simp only [EGraph.traceCut, List.mem_cons] at hp ⊢
    rcases hp with rfl | hpE
    · exact ⟨by have := hcls_lt (.gate j₀); omega,
        traceReplCls_lt (fun b => hcls_lt (leaves b)) _⟩
    · obtain ⟨h1, h2⟩ := hwf.2.1 p hpE
      exact ⟨by omega, by omega⟩
  · have := hwf.2.2 o
    simp only [EGraph.traceCut]
    omega

/-- `EGraph.traceCut` monotonically extends the e-graph (no e-nodes or merges are removed). -/
theorem subset_traceCut {σ : Signature} {n m g k : ℕ} (E : EGraph σ n m)
    (cls : Wire n g → ℕ) (j₀ : Fin g) (leaves : Fin k → Wire n g) (repl : Circuit σ k 1) :
    E.Subset (E.traceCut cls j₀ leaves repl) :=
  ⟨fun _ hp => List.mem_append_left _ hp,
   fun _ hp => List.mem_cons_of_mem _ hp,
   fun o => .refl (E.roots o)⟩

/-- **Semantic Soundness of Cut Tracing** (Section 3.2): tracing a semantically equivalent
replacement cut into a well-formed, semantically sound e-graph preserves semantic soundness. -/
theorem sound_traceCut {σ : Signature} {n m k : ℕ} {U : Type*}
    {E : EGraph σ n m} {I : Interpretation σ U} {f : (Fin n → U) → Fin m → U}
    (hwf : E.WellFormed) (hsound : E.Sound I f)
    {c : Circuit σ n m} {cls : Wire n c.size → ℕ}
    (hext : IsExtraction E c cls) (hcls_lt : ∀ w, cls w < E.nextId)
    (j₀ : Fin c.size) (leaves : Fin k → Wire n c.size) (repl : Circuit σ k 1)
    (hrepl : ∀ x, repl.eval I (fun b => c.program.trace I x (leaves b)) 0 =
      c.program.trace I x (.gate j₀)) :
    (E.traceCut cls j₀ leaves repl).Sound I f := by
  obtain ⟨sem, hval⟩ := hsound
  let base := E.nextId
  let sem' : ℕ → (Fin n → U) → U := fun id x =>
    if h1 : id < base then sem id x
    else if h2 : id < base + repl.size then
      repl.program.trace I (fun b => c.program.trace I x (leaves b)) (.gate ⟨id - base, by omega⟩)
    else sem id x
  have hsem'_old : ∀ id < base, sem' id = sem id := fun id hid => by
    funext x; simp only [sem', hid, ↓reduceDIte]
  have hsem'_repl : ∀ (w : Wire k repl.size) (x : Fin n → U),
      sem' (traceReplCls base (cls ∘ leaves) w) x =
        repl.program.trace I (fun b => c.program.trace I x (leaves b)) w := by
    intro w x
    cases w with
    | input b =>
      simp only [traceReplCls, Function.comp_apply, Program.trace_input]
      rw [congrFun (hsem'_old (cls (leaves b)) (hcls_lt (leaves b))) x]
      exact (trace_eq_sem_of_isExtraction hval hext x (leaves b)).symm
    | gate q =>
      have h1 : ¬ (base + q.val < base) := by omega
      have h2 : base + q.val < base + repl.size := by omega
      simp only [traceReplCls, sem', h1, ↓reduceDIte]
      simp only [h2, ↓reduceDIte]
      have hq : (⟨base + q.val - base, by omega⟩ : Fin repl.size) = q := by ext; simp
      rw [hq]
  refine ⟨sem', fun p hp x => ?_, fun p hp => ?_, fun o x => ?_⟩
  · simp only [EGraph.traceCut, List.mem_append, List.mem_ofFn] at hp
    rcases hp with hpE | ⟨q, rfl⟩
    · obtain ⟨h1, h2⟩ := hwf.1 p hpE
      rw [congrFun (hsem'_old p.1 h1) x, ← hval.1 p hpE x]
      cases hp2 : p.2 with
      | input i => rfl
      | gate op args =>
        rw [hp2] at h2
        simp only [ENode.eval_gate]
        congr 1
        funext a
        exact congrFun (hsem'_old (args a) (h2 a)) x
    · simp only [ENode.eval_gate]
      change I (repl.program.lines q).op
          (fun a => sem' (traceReplCls base (cls ∘ leaves) ((repl.program.lines q).wires a)) x) =
        sem' (traceReplCls base (cls ∘ leaves) (.gate q)) x
      rw [hsem'_repl (.gate q) x, repl.program.trace_gate]
      congr 1
      funext a
      exact hsem'_repl ((repl.program.lines q).wires a) x
  · simp only [EGraph.traceCut, List.mem_cons] at hp
    rcases hp with rfl | hpE
    · funext x
      rw [congrFun (hsem'_old (cls (.gate j₀)) (hcls_lt (.gate j₀))) x,
        hsem'_repl (repl.outputs 0) x]
      exact (trace_eq_sem_of_isExtraction hval hext x (.gate j₀)).symm.trans (hrepl x).symm
    · obtain ⟨h1, h2⟩ := hwf.2.1 p hpE
      rw [hsem'_old p.1 h1, hsem'_old p.2 h2]
      exact hval.2.1 p hpE
  · change sem' (E.roots o) x = f x o
    rw [congrFun (hsem'_old (E.roots o) (hwf.2.2 o)) x]
    exact hval.2.2 o x

/-- Extraction map for `replaceCut c j₀ leaves hleaves repl` inside
`E.traceCut cls j₀ leaves repl`. -/
def replaceCutCls {σ : Signature} {n m k : ℕ} (base : ℕ)
    (c : Circuit σ n m) (cls : Wire n c.size → ℕ) (j₀ : Fin c.size)
    (repl : Circuit σ k 1) : Wire n (c.size - 1 + repl.size) → ℕ
  | .input i => cls (.input i)
  | .gate idx =>
    if h1 : idx.val < j₀.val then
      cls (.gate ⟨idx.val, by omega⟩)
    else if h2 : idx.val < j₀.val + repl.size then
      base + (idx.val - j₀.val)
    else
      cls (.gate ⟨idx.val + 1 - repl.size, by omega⟩)

/-- `replaceCutCls` preserves input e-classes. -/
@[simp] theorem replaceCutCls_input {σ : Signature} {n m k : ℕ} (base : ℕ)
    (c : Circuit σ n m) (cls : Wire n c.size → ℕ) (j₀ : Fin c.size)
    (repl : Circuit σ k 1) (i : Fin n) :
    replaceCutCls base c cls j₀ repl (.input i) = cls (.input i) := by rfl

/-- `replaceCutCls` preserves gate e-classes strictly preceding `j₀`. -/
theorem replaceCutCls_gate_lt {σ : Signature} {n m k : ℕ} (base : ℕ)
    (c : Circuit σ n m) (cls : Wire n c.size → ℕ) (j₀ : Fin c.size)
    (repl : Circuit σ k 1) (idx : Fin (c.size - 1 + repl.size)) (h1 : idx.val < j₀.val) :
    replaceCutCls base c cls j₀ repl (.gate idx) = cls (.gate ⟨idx.val, by omega⟩) := by
  simp only [replaceCutCls, h1, ↓reduceDIte]

private theorem replaceCutCls_lt {σ : Signature} {n m k : ℕ} {base : ℕ}
    (c : Circuit σ n m) {cls : Wire n c.size → ℕ} (hcls_lt : ∀ w, cls w < base)
    (j₀ : Fin c.size) (repl : Circuit σ k 1) (w : Wire n (c.size - 1 + repl.size)) :
    replaceCutCls base c cls j₀ repl w < base + repl.size := by
  cases w with
  | input i => simp only [replaceCutCls]; have := hcls_lt (.input i); omega
  | gate idx =>
    simp only [replaceCutCls]
    split_ifs with h1 h2
    · have := hcls_lt (.gate ⟨idx.val, by omega⟩); omega
    · omega
    · have := hcls_lt (.gate ⟨idx.val + 1 - repl.size, by omega⟩); omega

private theorem replaceCutCls_wireMap_equiv {σ : Signature} {n m k : ℕ} (E : EGraph σ n m)
    (c : Circuit σ n m) (cls : Wire n c.size → ℕ) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : Circuit σ k 1) (w : Wire n c.size) :
    (E.traceCut cls j₀ leaves repl).Equiv
      (replaceCutCls E.nextId c cls j₀ repl
        (replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl) w))
      (cls w) := by
  let E' := E.traceCut cls j₀ leaves repl
  cases w with
  | input i =>
    rw [replaceCutWireMap_input]
    exact .refl _
  | gate q =>
    by_cases hq1 : q.val < j₀.val
    · rw [replaceCutWireMap_gate_lt j₀ _ hq1]
      simp only [replaceCutCls, hq1, ↓reduceDIte]
      exact .refl _
    · by_cases hq2 : q.val = j₀.val
      · have hqeq : q = j₀ := Fin.ext hq2
        subst hqeq
        rw [replaceCutWireMap_gate_eq]
        have hmerge : E'.Equiv (traceReplCls E.nextId (cls ∘ leaves) (repl.outputs 0))
            (cls (.gate q)) :=
          .symm (.of_merge (List.mem_cons_self))
        suffices heq :
            replaceCutCls E.nextId c cls q repl
              (wireCastLE (by omega) (replaceCutOutputWire q leaves hleaves repl)) =
            traceReplCls E.nextId (cls ∘ leaves) (repl.outputs 0) by
          rw [heq]; exact hmerge
        cases hro : repl.outputs 0 with
        | input b =>
          rw [wireCastLE_replaceCutOutputWire_of_input q leaves hleaves repl hro]
          simp only [traceReplCls, Function.comp_apply]
          cases hlb : leaves b with
          | input i =>
            rw [replaceCutWireMap_input]
            rfl
          | gate j =>
            have hjlt : j.val < q.val := by
              have hlt := hleaves b; rw [hlb, wireRank_gate, wireRank_gate] at hlt; omega
            rw [replaceCutWireMap_gate_lt q _ hjlt]
            simp only [replaceCutCls, hjlt, ↓reduceDIte]
        | gate idx =>
          rw [wireCastLE_replaceCutOutputWire_of_gate q leaves hleaves repl hro]
          have h1 : ¬ (q.val + idx.val < q.val) := by omega
          have h2 : q.val + idx.val < q.val + repl.size := by omega
          simp only [replaceCutCls, h1, ↓reduceDIte]
          simp only [h2, ↓reduceDIte, traceReplCls]
          omega
      · have hgt : j₀.val < q.val := by omega
        rw [replaceCutWireMap_gate_gt j₀ _ hgt]
        have h1 : ¬ (q.val - 1 + repl.size < j₀.val) := by omega
        have h2 : ¬ (q.val - 1 + repl.size < j₀.val + repl.size) := by omega
        simp only [replaceCutCls, h1, ↓reduceDIte]
        simp only [h2, ↓reduceDIte]
        have hqeq : (⟨q.val - 1 + repl.size + 1 - repl.size, by omega⟩ : Fin c.size) = q := by
          ext; simp only; omega
        rw [hqeq]
        exact .refl _

/-- **Trace Completeness for `replaceCut`** (Section 3.2): the circuit obtained by replacing gate
`j₀` with `repl` is extractable from the traced e-graph `E.traceCut cls j₀ leaves repl`. -/
theorem isExtraction_traceCut_replaceCut {σ : Signature} {n m k : ℕ}
    {E : EGraph σ n m} {c : Circuit σ n m} {cls : Wire n c.size → ℕ}
    (hext : IsExtraction E c cls) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : Circuit σ k 1) :
    IsExtraction (E.traceCut cls j₀ leaves repl)
      (replaceCut c j₀ leaves hleaves repl) (replaceCutCls E.nextId c cls j₀ repl) := by
  let E' := E.traceCut cls j₀ leaves repl
  have hsub : E.Subset E' := subset_traceCut E cls j₀ leaves repl
  have hext' : IsExtraction E' c cls := hsub.isExtraction hext
  refine ⟨fun i => hext'.1 i, fun idx => ?_, fun o => ?_⟩
  · have hidx : idx.val < c.size - 1 + repl.size := idx.isLt
    by_cases h1 : idx.val < j₀.val
    · obtain ⟨hop, hwires⟩ := replaceCut_lines_lt c j₀ leaves hleaves repl idx h1
      obtain ⟨id, args, heq, hmem, hargs⟩ := hext'.2.1 ⟨idx.val, by omega⟩
      refine ⟨id, fun a => args (Fin.cast (congrArg σ.Arity hop) a), ?_, ?_, fun a => ?_⟩
      · simpa only [replaceCutCls, h1, ↓reduceDIte] using heq
      · rw [enode_gate_cast_eq hop args]
        exact hmem
      · rw [hwires a]
        exact .trans (replaceCutCls_wireMap_equiv E c cls j₀ leaves hleaves repl _)
          (hargs (Fin.cast (congrArg σ.Arity hop) a))
    · by_cases h2 : idx.val < j₀.val + repl.size
      · obtain ⟨hop, hwires⟩ := replaceCut_lines_mid c j₀ leaves hleaves repl idx h1 h2
        let q : Fin repl.size := ⟨idx.val - j₀.val, by omega⟩
        let args := fun a => traceReplCls E.nextId (cls ∘ leaves)
          ((repl.program.lines q).wires (Fin.cast (congrArg σ.Arity hop) a))
        refine ⟨E.nextId + q.val, args, ?_, ?_, fun a => ?_⟩
        · simp only [replaceCutCls, h1, ↓reduceDIte]
          simp only [h2, ↓reduceDIte]
          exact .refl _
        · rw [enode_gate_cast_eq hop
            (fun a => traceReplCls E.nextId (cls ∘ leaves) ((repl.program.lines q).wires a))]
          simp only [EGraph.traceCut, List.mem_append, List.mem_ofFn]
          exact Or.inr ⟨q, rfl⟩
        · rw [hwires a]
          dsimp only [args]
          cases hrw : (repl.program.lines q).wires (Fin.cast (congrArg σ.Arity hop) a) with
          | input b =>
            simpa only [traceReplCls, Function.comp_apply] using
              replaceCutCls_wireMap_equiv E c cls j₀ leaves hleaves repl (leaves b)
          | gate r =>
            have hr1 : ¬ (j₀.val + r.val < j₀.val) := by omega
            have hr2 : j₀.val + r.val < j₀.val + repl.size := by omega
            simp only [replaceCutCls, hr1, ↓reduceDIte]
            simp only [hr2, ↓reduceDIte, traceReplCls]
            have hadd : j₀.val + r.val - j₀.val = r.val := by omega
            rw [hadd]
            exact .refl _
      · obtain ⟨hop, hwires⟩ := replaceCut_lines_gt c j₀ leaves hleaves repl idx h1 h2
        obtain ⟨id, args, heq, hmem, hargs⟩ := hext'.2.1 ⟨idx.val + 1 - repl.size, by omega⟩
        refine ⟨id, fun a => args (Fin.cast (congrArg σ.Arity hop) a), ?_, ?_, fun a => ?_⟩
        · simp only [replaceCutCls, h1, ↓reduceDIte]
          simp only [h2, ↓reduceDIte]
          exact heq
        · rw [enode_gate_cast_eq hop args]
          exact hmem
        · rw [hwires a]
          exact .trans (replaceCutCls_wireMap_equiv E c cls j₀ leaves hleaves repl _)
            (hargs (Fin.cast (congrArg σ.Arity hop) a))
  · rw [replaceCut_outputs]
    exact .trans (replaceCutCls_wireMap_equiv E c cls j₀ leaves hleaves repl (c.outputs o))
      (hext'.2.2 o)

/-- **Trace Completeness for `CutCandidate.apply`** (including dead-gate pruning): the pruned
replaced circuit `cand.apply` is extractable from
`E.traceCut cls cand.root cand.leaves cand.repl`. -/
theorem isExtraction_traceCut_cand {σ : Signature} {n m : ℕ}
    {E : EGraph σ n m} {c : Circuit σ n m} {cls : Wire n c.size → ℕ}
    (hext : IsExtraction E c cls) (cand : CutCandidate σ c) :
    IsExtraction (E.traceCut cls cand.root cand.leaves cand.repl) cand.apply
      (replaceCutCls E.nextId c cls cand.root cand.repl ∘ embedPrunedWire cand.keep) :=
  IsExtraction.pruneCircuit
    (isExtraction_traceCut_replaceCut hext cand.root cand.leaves cand.leaves_lt cand.repl)
    cand.keep cand.keep_closed cand.keep_outs

/-! ### Multi-Step Cut Tracing Flow and Dominance Theorem (Section 3.2 and Figure 4) -/

/-- State maintained by a cut-tracing optimization flow: current active circuit, accumulated
e-graph, and extraction witness embedding the current circuit into the e-graph. -/
structure TraceState (σ : Signature) (n m : ℕ) where
  /-- Current active circuit being transformed by cut-based optimization. -/
  circuit : Circuit σ n m
  /-- Accumulated e-graph storing all traced cuts across composed passes. -/
  egraph : EGraph σ n m
  /-- Wire-to-e-class embedding of `circuit` in `egraph`. -/
  cls : Wire n circuit.size → ℕ

/-- Invariant maintained at every step of a cut-tracing flow. -/
def TraceState.Inv {σ : Signature} {n m : ℕ} {U : Type*}
    (I : Interpretation σ U) (f : (Fin n → U) → Fin m → U)
    (st : TraceState σ n m) : Prop :=
  st.egraph.WellFormed ∧
  st.egraph.Sound I f ∧
  IsExtraction st.egraph st.circuit st.cls ∧
  (∀ w, st.cls w < st.egraph.nextId)

/-- Initialize a cut-tracing flow from a starting circuit `c₀`. -/
@[expose] def TraceState.init {σ : Signature} {n m : ℕ} (c₀ : Circuit σ n m) :
    TraceState σ n m where
  circuit := c₀
  egraph := EGraph.ofCircuit c₀
  cls := ofCircuitCls

/-- The active circuit of `TraceState.init c₀` is `c₀`. -/
@[simp] theorem TraceState.init_circuit {σ : Signature} {n m : ℕ} (c₀ : Circuit σ n m) :
    (TraceState.init c₀).circuit = c₀ := by rfl

/-- The e-graph invariant implies semantic soundness of `st.egraph`. -/
theorem TraceState.Inv.sound {σ : Signature} {n m : ℕ} {U : Type*}
    {I : Interpretation σ U} {f : (Fin n → U) → Fin m → U} {st : TraceState σ n m}
    (hinv : st.Inv I f) : st.egraph.Sound I f :=
  hinv.2.1

/-- The e-graph invariant implies that `st.circuit` is extractable from `st.egraph`. -/
theorem TraceState.Inv.isExtractedFrom {σ : Signature} {n m : ℕ} {U : Type*}
    {I : Interpretation σ U} {f : (Fin n → U) → Fin m → U} {st : TraceState σ n m}
    (hinv : st.Inv I f) : IsExtractedFrom st.egraph st.circuit :=
  ⟨st.cls, hinv.2.2.1⟩

/-- Initialization satisfies `TraceState.Inv`. -/
theorem TraceState.inv_init {σ : Signature} {n m : ℕ} {U : Type*} [Inhabited U]
    (I : Interpretation σ U) (c₀ : Circuit σ n m) :
    (TraceState.init c₀).Inv I (c₀.eval I) :=
  ⟨wellFormed_ofCircuit c₀, sound_ofCircuit c₀ I, isExtraction_ofCircuit c₀,
    fun w => ofCircuitCls_lt w⟩

/-- Apply a cut candidate in the active circuit AND trace it into the e-graph (Section 3.2). -/
@[expose] def TraceState.applyAndTrace {σ : Signature} {n m : ℕ} (st : TraceState σ n m)
    (cand : CutCandidate σ st.circuit) : TraceState σ n m where
  circuit := cand.apply
  egraph := st.egraph.traceCut st.cls cand.root cand.leaves cand.repl
  cls := replaceCutCls st.egraph.nextId st.circuit st.cls cand.root cand.repl ∘
    embedPrunedWire cand.keep

/-- Record a candidate cut into the e-graph without modifying the active circuit (as in ESOP
balancing, Section 4.1: "we record all cuts, even those that do not improve the depth locally"). -/
@[expose] def TraceState.recordCut {σ : Signature} {n m : ℕ} (st : TraceState σ n m)
    (cand : CutCandidate σ st.circuit) : TraceState σ n m where
  circuit := st.circuit
  egraph := st.egraph.traceCut st.cls cand.root cand.leaves cand.repl
  cls := st.cls

/-- `TraceState.applyAndTrace` preserves `TraceState.Inv` and monotonically extends the e-graph. -/
theorem TraceState.inv_applyAndTrace {σ : Signature} {n m : ℕ} {U : Type*}
    {I : Interpretation σ U} {f : (Fin n → U) → Fin m → U}
    {st : TraceState σ n m} (hinv : st.Inv I f)
    {cand : CutCandidate σ st.circuit} (hvalid : cand.IsValid I) :
    (st.applyAndTrace cand).Inv I f ∧ st.egraph.Subset (st.applyAndTrace cand).egraph := by
  refine ⟨⟨wellFormed_traceCut hinv.1 hinv.2.2.2 cand.root cand.leaves cand.repl,
    sound_traceCut hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 cand.root cand.leaves cand.repl
      (CutCandidate.isValid_iff.mp hvalid),
    isExtraction_traceCut_cand hinv.2.2.1 cand, fun w => ?_⟩,
    subset_traceCut st.egraph st.cls cand.root cand.leaves cand.repl⟩
  exact replaceCutCls_lt st.circuit hinv.2.2.2 cand.root cand.repl (embedPrunedWire cand.keep w)

/-- `TraceState.recordCut` preserves `TraceState.Inv` and monotonically extends the e-graph. -/
theorem TraceState.inv_recordCut {σ : Signature} {n m : ℕ} {U : Type*}
    {I : Interpretation σ U} {f : (Fin n → U) → Fin m → U}
    {st : TraceState σ n m} (hinv : st.Inv I f)
    {cand : CutCandidate σ st.circuit} (hvalid : cand.IsValid I) :
    (st.recordCut cand).Inv I f ∧ st.egraph.Subset (st.recordCut cand).egraph := by
  have hsub := subset_traceCut st.egraph st.cls cand.root cand.leaves cand.repl
  refine ⟨⟨wellFormed_traceCut hinv.1 hinv.2.2.2 cand.root cand.leaves cand.repl,
    sound_traceCut hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 cand.root cand.leaves cand.repl
      (CutCandidate.isValid_iff.mp hvalid),
    hsub.isExtraction hinv.2.2.1, fun w => ?_⟩, hsub⟩
  have := hinv.2.2.2 w
  simp only [TraceState.recordCut, EGraph.traceCut]
  omega

/-- Single-step transition relation of a sound cut-tracing flow: either apply-and-trace a valid cut
replacement, or record a valid cut without altering the active circuit. -/
inductive TraceFlowStep {σ : Signature} {n m : ℕ} {U : Type*} (I : Interpretation σ U) :
    TraceState σ n m → TraceState σ n m → Prop where
  /-- Replace a cut in the active network and trace the equivalence into the e-graph. -/
  | applyAndTrace {st : TraceState σ n m} (cand : CutCandidate σ st.circuit)
      (hvalid : cand.IsValid I) :
      TraceFlowStep I st (st.applyAndTrace cand)
  /-- Record an alternative cut equivalence into the e-graph without modifying the network. -/
  | recordCut {st : TraceState σ n m} (cand : CutCandidate σ st.circuit)
      (hvalid : cand.IsValid I) :
      TraceFlowStep I st (st.recordCut cand)

/-- Multi-step composition of sound cut-tracing optimization passes (modeling the full flow of
Section 3.2 and Figure 4: rewriting, resubstitution, and ESOP balancing in sequence). -/
abbrev TraceFlow {σ : Signature} {n m : ℕ} {U : Type*} (I : Interpretation σ U) :
    TraceState σ n m → TraceState σ n m → Prop :=
  Relation.ReflTransGen (TraceFlowStep I)

/-- **Flow Soundness and History Preservation** (Section 3.2): along any multi-step cut-tracing
flow `st₁ →* st₂`, the invariant is preserved and the final e-graph monotonically extends the
starting e-graph (hence retains every circuit extractable at `st₁`, including `st₁.circuit` and
`st₂.circuit`). -/
theorem traceFlow_inv_and_subset {σ : Signature} {n m : ℕ} {U : Type*}
    {I : Interpretation σ U} {f : (Fin n → U) → Fin m → U}
    {st₁ st₂ : TraceState σ n m} (hflow : TraceFlow I st₁ st₂) (hinv : st₁.Inv I f) :
    st₂.Inv I f ∧ st₁.egraph.Subset st₂.egraph := by
  induction hflow with
  | refl => exact ⟨hinv, EGraph.Subset.refl _⟩
  | tail _ hstep ih =>
    cases hstep with
    | applyAndTrace cand hvalid =>
      obtain ⟨hinv', hsub'⟩ := TraceState.inv_applyAndTrace ih.1 hvalid
      exact ⟨hinv', ih.2.trans hsub'⟩
    | recordCut cand hvalid =>
      obtain ⟨hinv', hsub'⟩ := TraceState.inv_recordCut ih.1 hvalid
      exact ⟨hinv', ih.2.trans hsub'⟩

/-- **Cut Tracing Dominance Theorem** (Section 3.2): for any cut-tracing flow starting from `c₀`
and passing through an intermediate state `st_mid` to a final state `st_final`, the final e-graph
is semantically sound for `c₀.eval I`, contains `c₀`, `st_mid.circuit`, and `st_final.circuit`,
and therefore any `cost`-optimal circuit `cOpt` extracted from `st_final.egraph` computes
`c₀.eval I` and satisfies `cost cOpt ≤ cost c₀`, `cost cOpt ≤ cost st_mid.circuit`, and
`cost cOpt ≤ cost st_final.circuit`. -/
theorem cutTracing_dominance {σ : Signature} {n m : ℕ} {U : Type*} [Inhabited U]
    (I : Interpretation σ U) (c₀ : Circuit σ n m)
    {stMid stFinal : TraceState σ n m}
    (h1 : TraceFlow I (TraceState.init c₀) stMid)
    (h2 : TraceFlow I stMid stFinal)
    (cost : Circuit σ n m → ℕ)
    {cOpt : Circuit σ n m}
    (hOptExt : IsExtractedFrom stFinal.egraph cOpt)
    (hOptMin : ∀ d, IsExtractedFrom stFinal.egraph d → cost cOpt ≤ cost d) :
    cOpt.Computes I (c₀.eval I) ∧
    cost cOpt ≤ cost c₀ ∧
    cost cOpt ≤ cost stMid.circuit ∧
    cost cOpt ≤ cost stFinal.circuit := by
  have hinv0 := TraceState.inv_init I c₀
  obtain ⟨hinvMid, hsub0Mid⟩ := traceFlow_inv_and_subset h1 hinv0
  obtain ⟨hinvFin, hsubMidFin⟩ := traceFlow_inv_and_subset h2 hinvMid
  have hsub0Fin := hsub0Mid.trans hsubMidFin
  have hc0 : IsExtractedFrom stFinal.egraph c₀ :=
    hsub0Fin.isExtractedFrom (isExtractedFrom_ofCircuit c₀)
  have hmid : IsExtractedFrom stFinal.egraph stMid.circuit :=
    hsubMidFin.isExtractedFrom ⟨stMid.cls, hinvMid.2.2.1⟩
  have hfin : IsExtractedFrom stFinal.egraph stFinal.circuit :=
    ⟨stFinal.cls, hinvFin.2.2.1⟩
  exact ⟨computes_of_isExtractedFrom hinvFin.2.1 hOptExt,
    hOptMin c₀ hc0, hOptMin stMid.circuit hmid, hOptMin stFinal.circuit hfin⟩

/-! ### Section 4.3: E-Graph Cycles and Cycle-Banning Extraction -/

/-- One-step dependency relation between e-classes in `E`: e-class `a` depends on e-class `b` if
some e-node in `a`'s equivalence class has a child equivalent to `b`. -/
def EGraph.ClassAdj {σ : Signature} {n m : ℕ} (E : EGraph σ n m) (a b : ℕ) : Prop :=
  ∃ id op args k, E.Equiv a id ∧ (id, ENode.gate op args) ∈ E.enodes ∧ E.Equiv (args k) b

/-- An e-node `(id, node)` lies on an e-graph cycle in `E` if it is a gate e-node having a child
that can reach `id` in zero or more `E.ClassAdj` steps (Section 4.3). -/
def IsCyclicENode {σ : Signature} {n m : ℕ} (E : EGraph σ n m)
    (id : ℕ) (node : ENode σ n) : Prop :=
  ∃ op args k, node = ENode.gate op args ∧
    (E.Equiv (args k) id ∨ Relation.TransGen E.ClassAdj (args k) id)

/-- Extraction restricted to e-nodes that do not participate in any e-graph cycle (modeling `egg`'s
default ILP cycle-banning heuristic described in Section 4.3). -/
def IsAcyclicNodeExtraction {σ : Signature} {n m : ℕ} (E : EGraph σ n m)
    (c : Circuit σ n m) (cls : Wire n c.size → ℕ) : Prop :=
  (∀ i : Fin n, ∃ id, E.Equiv (cls (.input i)) id ∧ (id, .input i) ∈ E.enodes) ∧
  (∀ j : Fin c.size, ∃ id args,
    E.Equiv (cls (.gate j)) id ∧
    (id, .gate (c.program.lines j).op args) ∈ E.enodes ∧
    ¬IsCyclicENode E id (.gate (c.program.lines j).op args) ∧
    ∀ a, E.Equiv (cls ((c.program.lines j).wires a)) (args a)) ∧
  (∀ o : Fin m, E.Equiv (cls (c.outputs o)) (E.roots o))

/-- Every cycle-banned extraction is in particular a valid extraction from `E`. -/
theorem IsAcyclicNodeExtraction.isExtraction {σ : Signature} {n m : ℕ} {E : EGraph σ n m}
    {c : Circuit σ n m} {cls : Wire n c.size → ℕ}
    (h : IsAcyclicNodeExtraction E c cls) : IsExtraction E c cls :=
  ⟨h.1, fun j =>
    let ⟨id, args, heq, hmem, _, hargs⟩ := h.2.1 j
    ⟨id, args, heq, hmem, hargs⟩, h.2.2⟩

/-- Characterization of `EGraph.ClassAdj`. -/
theorem EGraph.classAdj_iff {σ : Signature} {n m : ℕ} {E : EGraph σ n m} {a b : ℕ} :
    E.ClassAdj a b ↔
      ∃ id op args k, E.Equiv a id ∧ (id, ENode.gate op args) ∈ E.enodes ∧ E.Equiv (args k) b :=
  Iff.rfl

/-- Characterization of `IsCyclicENode`. -/
theorem isCyclicENode_iff {σ : Signature} {n m : ℕ} {E : EGraph σ n m}
    {id : ℕ} {node : ENode σ n} :
    IsCyclicENode E id node ↔
      ∃ op args k, node = ENode.gate op args ∧
        (E.Equiv (args k) id ∨ Relation.TransGen E.ClassAdj (args k) id) :=
  Iff.rfl

/-- Characterization of `IsAcyclicNodeExtraction`. -/
theorem isAcyclicNodeExtraction_iff {σ : Signature} {n m : ℕ} {E : EGraph σ n m}
    {c : Circuit σ n m} {cls : Wire n c.size → ℕ} :
    IsAcyclicNodeExtraction E c cls ↔
      (∀ i : Fin n, ∃ id, E.Equiv (cls (.input i)) id ∧ (id, .input i) ∈ E.enodes) ∧
      (∀ j : Fin c.size, ∃ id args,
        E.Equiv (cls (.gate j)) id ∧
        (id, .gate (c.program.lines j).op args) ∈ E.enodes ∧
        ¬IsCyclicENode E id (.gate (c.program.lines j).op args) ∧
        ∀ a, E.Equiv (cls ((c.program.lines j).wires a)) (args a)) ∧
      (∀ o : Fin m, E.Equiv (cls (c.outputs o)) (E.roots o)) :=
  Iff.rfl

end Papers.arxiv_2506_12883
