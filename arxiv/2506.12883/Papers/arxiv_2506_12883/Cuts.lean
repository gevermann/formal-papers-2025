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

public import Papers.arxiv_2506_12883.Defs
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max

/-!
# Cuts, Cut Replacement, Dead-Gate Pruning, and Cut-Based Optimization (Algorithm 1)

This module formalizes cuts, `k`-feasible cuts, cut locality, constructive cut replacement,
dead-gate pruning, and the generic cut-based optimization loop (Algorithm 1) from Sections 2.2–2.3
of Julien de Castelnau, Mingfei Yu, and Giovanni De Micheli, *Cut Tracing with E-Graphs for Boolean
FHE Circuit Synthesis* (`arXiv:2506.12883`).

## Main definitions

* `Papers.arxiv_2506_12883.IsCut`, `IsKFeasibleCut`: Section 2.2 definition of a cut `(v, L)` and
  `k`-feasibility (`|L| ≤ k`) over `faninDigraph`.
* `Papers.arxiv_2506_12883.cutEval`: local evaluation of a cut root from leaf values.
* `Papers.arxiv_2506_12883.programOfTopological`: construction of a straight-line `Program` from
  a topologically ordered gate specification.
* `Papers.arxiv_2506_12883.pruneCircuit`: dead-gate elimination keeping any fanin-closed subset of
  gates containing the designated outputs.
* `Papers.arxiv_2506_12883.replaceCut`: constructive replacement of a gate cut `(gate j₀, leaves)`
  by an arbitrary sub-circuit `repl : Circuit σ k 1`.
* `Papers.arxiv_2506_12883.CutCandidate`, `selectBestCut`, `cutBasedOptStep`, `cutBasedOptPass`:
  Algorithm 1 (`alg:cut_opt`, structure of cut-based optimization).

## Main results

* `Papers.arxiv_2506_12883.isCut_singleton`, `isCut_of_isPrimaryInput`,
  `wireRank_le_of_mem_isCut`: structural properties of cuts.
* `Papers.arxiv_2506_12883.trace_eq_cutEval_of_isCut`: cut locality (root value is determined by
  leaf values).
* `Papers.arxiv_2506_12883.eval_pruneCircuit`, `circuitMC_pruneCircuit_le`,
  `circuitMD_pruneCircuit`: dead-gate pruning preserves semantics and `MD` and never increases `MC`.
* `Papers.arxiv_2506_12883.eval_replaceCut`: cut replacement with a semantically equivalent
  sub-circuit preserves global circuit evaluation.
* `Papers.arxiv_2506_12883.eval_cutBasedOptPass`, `exists_converged_iterate`: semantic
  soundness and guaranteed finite convergence of Algorithm 1 under strictly positive gain.
-/

public section

namespace Papers.arxiv_2506_12883

open Cslib.Circuits
open Cslib.Circuits.Boolean

/-! ### Section 2.2: Cuts and `k`-Feasibility -/

/-- A cut `C = (v, L)` of a program `p` consists of a root `v` and a leaf set `L` such that:
(a) every directed fanin path from `v` to a primary input `u ∈ PI` passes through at least one leaf
in `L`, and
(b) every leaf `l ∈ L` lies on at least one directed fanin path from `v` to a primary input
(Section 2.2). -/
def IsCut {σ : Signature} {n g : ℕ} (p : Program σ n g) (v : Wire n g)
    (L : Finset (Wire n g)) : Prop :=
  (∀ u q, IsPrimaryInput p u → (faninDigraph p).IsDipath v u q → ∃ l ∈ L, l ∈ q) ∧
  (∀ l ∈ L, ∃ u q, IsPrimaryInput p u ∧ (faninDigraph p).IsDipath v u q ∧ l ∈ q)

/-- A cut `(v, L)` is `k`-feasible if it has at most `k` leaves (Section 2.2). -/
def IsKFeasibleCut {σ : Signature} {n g : ℕ} (p : Program σ n g) (k : ℕ)
    (v : Wire n g) (L : Finset (Wire n g)) : Prop :=
  IsCut p v L ∧ L.card ≤ k

/-- Characterization of `IsCut`. -/
theorem isCut_iff {σ : Signature} {n g : ℕ} {p : Program σ n g} {v : Wire n g}
    {L : Finset (Wire n g)} :
    IsCut p v L ↔
      (∀ u q, IsPrimaryInput p u → (faninDigraph p).IsDipath v u q → ∃ l ∈ L, l ∈ q) ∧
      (∀ l ∈ L, ∃ u q, IsPrimaryInput p u ∧ (faninDigraph p).IsDipath v u q ∧ l ∈ q) :=
  Iff.rfl

/-- Characterization of `IsKFeasibleCut`. -/
theorem isKFeasibleCut_iff {σ : Signature} {n g : ℕ} {p : Program σ n g} {k : ℕ}
    {v : Wire n g} {L : Finset (Wire n g)} :
    IsKFeasibleCut p k v L ↔ IsCut p v L ∧ L.card ≤ k :=
  Iff.rfl

/-- Along any chain in `faninDigraph p`, every vertex has `wireRank` at most that of the head. -/
private theorem wireRank_le_of_mem_chain {σ : Signature} {n g : ℕ} {p : Program σ n g}
    {q : List (Wire n g)} {a : Wire n g} (hhead : q.head? = some a)
    (hchain : q.IsChain (faninDigraph p).Adj) :
    ∀ w ∈ q, wireRank w ≤ wireRank a := by
  induction q generalizing a with
  | nil => simp at hhead
  | cons x xs ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hwx
    · exact le_rfl
    · cases xs with
      | nil => simp at hwx
      | cons y ys =>
        rw [List.isChain_cons_cons] at hchain
        exact (ih rfl hchain.2 w hwx).trans (le_of_lt (wireRank_lt_of_faninDigraph_adj hchain.1))

/-- Prepending a vertex with a fanin edge to a dipath yields a valid dipath. -/
private theorem isDipath_cons_of_adj {σ : Signature} {n g : ℕ} {p : Program σ n g}
    {v w u : Wire n g} {q : List (Wire n g)}
    (hadj : (faninDigraph p).Adj v w) (hq : (faninDigraph p).IsDipath w u q) :
    (faninDigraph p).IsDipath v u (v :: q) := by
  rcases hq with ⟨hnodup, hhead, hlast, hchain⟩
  have hnotmem : v ∉ q := by
    intro hv
    have hle := wireRank_le_of_mem_chain hhead hchain v hv
    have hlt := wireRank_lt_of_faninDigraph_adj hadj
    omega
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

/-- Every wire in any program has a directed fanin path to a primary input (`IsPrimaryInput`). -/
theorem exists_dipath_to_primaryInput {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (v : Wire n g) :
    ∃ u q, IsPrimaryInput p u ∧ (faninDigraph p).IsDipath v u q := by
  refine p.wire_induction
    (P := fun v => ∃ u q, IsPrimaryInput p u ∧ (faninDigraph p).IsDipath v u q)
    (fun i => ⟨.input i, [.input i], isPrimaryInput_input p i,
      ⟨List.nodup_singleton _, rfl, rfl, List.isChain_singleton _⟩⟩)
    (fun j ih => ?_) v
  cases hzero : σ.Arity (p.lines j).op with
  | zero =>
    have hpi : IsPrimaryInput p (.gate j) := by
      rw [isPrimaryInput_iff]
      intro u hu
      obtain ⟨k, _⟩ := faninDigraph_adj_gate_iff.mp hu
      rw [hzero] at k
      exact k.elim0
    exact ⟨.gate j, [.gate j], hpi, ⟨List.nodup_singleton _, rfl, rfl, List.isChain_singleton _⟩⟩
  | succ r =>
    let k0 : Fin (σ.Arity (p.lines j).op) := ⟨0, by omega⟩
    obtain ⟨u, q, hpi, hdipath⟩ := ih k0
    have hadj : (faninDigraph p).Adj (.gate j) ((p.lines j).wires k0) :=
      faninDigraph_adj_gate_iff.mpr ⟨k0, rfl⟩
    exact ⟨u, .gate j :: q, hpi, isDipath_cons_of_adj hadj hdipath⟩

/-- The trivial cut `(v, {v})` is always a valid cut for every wire `v`. -/
theorem isCut_singleton {σ : Signature} {n g : ℕ} (p : Program σ n g) (v : Wire n g) :
    IsCut p v {v} := by
  constructor
  · intro u q _ hq
    refine ⟨v, Finset.mem_singleton_self v, ?_⟩
    exact List.mem_of_head? hq.2.1
  · intro l hl
    rw [Finset.mem_singleton] at hl
    subst hl
    obtain ⟨u, q, hpi, hq⟩ := exists_dipath_to_primaryInput p l
    exact ⟨u, q, hpi, hq, List.mem_of_head? hq.2.1⟩

/-- The trivial cut `(v, {v})` is `k`-feasible for every `k ≥ 1`. -/
theorem isKFeasibleCut_singleton {σ : Signature} {n g : ℕ} (p : Program σ n g)
    {k : ℕ} (hk : 1 ≤ k) (v : Wire n g) :
    IsKFeasibleCut p k v {v} :=
  ⟨isCut_singleton p v, by simpa using hk⟩

/-- The only cut rooted at a primary input `v` is the trivial cut `{v}`. -/
theorem isCut_of_isPrimaryInput {σ : Signature} {n g : ℕ} {p : Program σ n g} {v : Wire n g}
    (hv : IsPrimaryInput p v) {L : Finset (Wire n g)} :
    IsCut p v L ↔ L = {v} := by
  constructor
  · intro hcut
    ext l
    rw [Finset.mem_singleton]
    constructor
    · intro hl
      obtain ⟨u, q, _, hq, hlq⟩ := hcut.2 l hl
      rcases hq with ⟨_, hhead, _, hchain⟩
      cases q with
      | nil => simp at hhead
      | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        cases hhead
        cases rest with
        | nil => simpa using hlq
        | cons b tail =>
          rw [List.isChain_cons_cons] at hchain
          exact ((isPrimaryInput_iff.mp hv) b hchain.1).elim
    · rintro rfl
      have htriv : (faninDigraph p).IsDipath l l [l] :=
        ⟨List.nodup_singleton _, rfl, rfl, List.isChain_singleton _⟩
      obtain ⟨l', hl'L, hl'mem⟩ := hcut.1 l [l] hv htriv
      rw [List.mem_singleton] at hl'mem
      rwa [← hl'mem]
  · rintro rfl
    exact isCut_singleton p v

/-- Every leaf of a cut `(v, L)` has topological rank at most `wireRank v`. -/
theorem wireRank_le_of_mem_isCut {σ : Signature} {n g : ℕ} {p : Program σ n g}
    {v : Wire n g} {L : Finset (Wire n g)} (hcut : IsCut p v L) {l : Wire n g} (hl : l ∈ L) :
    wireRank l ≤ wireRank v := by
  obtain ⟨u, q, _, hq, hlq⟩ := hcut.2 l hl
  exact wireRank_le_of_mem_chain hq.2.1 hq.2.2.2 l hlq

/-- Every leaf of a non-trivial cut (`l ≠ v`) strictly precedes the root `v` in topological rank. -/
theorem wireRank_lt_of_mem_isCut {σ : Signature} {n g : ℕ} {p : Program σ n g}
    {v : Wire n g} {L : Finset (Wire n g)} (hcut : IsCut p v L) {l : Wire n g}
    (hl : l ∈ L) (hne : l ≠ v) :
    wireRank l < wireRank v := by
  obtain ⟨u, q, _, hq, hlq⟩ := hcut.2 l hl
  rcases hq with ⟨_, hhead, _, hchain⟩
  cases q with
  | nil => simp at hhead
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    cases hhead
    rcases List.mem_cons.mp hlq with rfl | hlrest
    · exact (hne rfl).elim
    · cases rest with
      | nil => simp at hlrest
      | cons b tail =>
        rw [List.isChain_cons_cons] at hchain
        exact (wireRank_le_of_mem_chain rfl hchain.2 l hlrest).trans_lt
          (wireRank_lt_of_faninDigraph_adj hchain.1)

/-! ### Cut Local Evaluation and Cut Locality -/

/-- Local evaluation of a wire `w` relative to a leaf set `L` and a valuation `leafVal` of the
leaves: wires in `L` return `leafVal w`, and gates outside `L` evaluate their operation on the
recursively evaluated fanins. -/
def cutEval {σ : Signature} {n g : ℕ} {U : Type*} (p : Program σ n g)
    (I : Interpretation σ U) (L : Finset (Wire n g)) (leafVal : Wire n g → U)
    (w : Wire n g) : U :=
  if w ∈ L then
    leafVal w
  else
    match w with
    | .input i => leafVal (.input i)
    | .gate j =>
      I (p.lines j).op fun a =>
        have _ : wireRank ((p.lines j).wires a) < wireRank (Wire.gate j : Wire n g) :=
          wireRank_lt_of_faninDigraph_adj (faninDigraph_adj_gate_iff.mpr ⟨a, rfl⟩)
        cutEval p I L leafVal ((p.lines j).wires a)
termination_by wireRank w

/-- Condition (a) of a cut: every fanin path from `v` to `PI` hits `L`. -/
private def CoversPathsToPI {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (v : Wire n g) (L : Finset (Wire n g)) : Prop :=
  ∀ u q, IsPrimaryInput p u → (faninDigraph p).IsDipath v u q → ∃ l ∈ L, l ∈ q

/-- If `v ∉ L` and `CoversPathsToPI p v L`, then every fanin wire of `v` also satisfies
`CoversPathsToPI`. -/
private theorem coversPathsToPI_fanin {σ : Signature} {n g : ℕ} {p : Program σ n g}
    {j : Fin g} {L : Finset (Wire n g)} (hcov : CoversPathsToPI p (.gate j) L)
    (hnot : Wire.gate j ∉ L) (a : Fin (σ.Arity (p.lines j).op)) :
    CoversPathsToPI p ((p.lines j).wires a) L := by
  intro u q hpi hq
  have hadj : (faninDigraph p).Adj (.gate j) ((p.lines j).wires a) :=
    faninDigraph_adj_gate_iff.mpr ⟨a, rfl⟩
  obtain ⟨l, hlL, hlmem⟩ := hcov u (.gate j :: q) hpi (isDipath_cons_of_adj hadj hq)
  rcases List.mem_cons.mp hlmem with rfl | hqmem
  · exact (hnot hlL).elim
  · exact ⟨l, hlL, hqmem⟩

/-- On any cut `(v, L)`, `cutEval` depends only on the values of `leafVal` at leaves `l ∈ L`. -/
theorem cutEval_eq_of_eq_on_leaves {σ : Signature} {n g : ℕ} {U : Type*}
    {p : Program σ n g} {I : Interpretation σ U} {v : Wire n g} {L : Finset (Wire n g)}
    (hcut : IsCut p v L) {f₁ f₂ : Wire n g → U} (hagree : ∀ l ∈ L, f₁ l = f₂ l) :
    cutEval p I L f₁ v = cutEval p I L f₂ v := by
  have hmain : ∀ w, CoversPathsToPI p w L → cutEval p I L f₁ w = cutEval p I L f₂ w := by
    intro w
    refine p.wire_induction (P := fun w => CoversPathsToPI p w L →
        cutEval p I L f₁ w = cutEval p I L f₂ w)
      (fun i hcov => ?_) (fun j ih hcov => ?_) w
    · have hmem : Wire.input i ∈ L := by
        obtain ⟨l, hlL, hlmem⟩ := hcov (.input i) [.input i] (isPrimaryInput_input p i)
          ⟨List.nodup_singleton _, rfl, rfl, List.isChain_singleton _⟩
        rw [List.mem_singleton] at hlmem
        rwa [← hlmem]
      rw [cutEval, cutEval]
      simp only [hmem, ↓reduceIte]
      exact hagree _ hmem
    · by_cases hmem : Wire.gate j ∈ L
      · rw [cutEval, cutEval]
        simp only [hmem, ↓reduceIte]
        exact hagree _ hmem
      · rw [cutEval, cutEval]
        simp only [hmem, ↓reduceIte]
        congr 1
        funext a
        exact ih a (coversPathsToPI_fanin hcov hmem a)
  exact hmain v hcut.1

/-- **Cut Locality Theorem** (Section 2.2): for any cut `(v, L)`, the value computed at root `v`
equals `cutEval` evaluated on the leaf trace values. -/
theorem trace_eq_cutEval_of_isCut {σ : Signature} {n g : ℕ} {U : Type*}
    {p : Program σ n g} {I : Interpretation σ U} {v : Wire n g} {L : Finset (Wire n g)}
    (hcut : IsCut p v L) (x : Fin n → U) :
    p.trace I x v = cutEval p I L (p.trace I x) v := by
  have hmain : ∀ w, CoversPathsToPI p w L → p.trace I x w = cutEval p I L (p.trace I x) w := by
    intro w
    refine p.wire_induction (P := fun w => CoversPathsToPI p w L →
        p.trace I x w = cutEval p I L (p.trace I x) w)
      (fun i _ => by rw [cutEval]; split_ifs <;> rfl)
      (fun j ih hcov => ?_) w
    by_cases hmem : Wire.gate j ∈ L
    · rw [cutEval]
      simp only [hmem, ↓reduceIte]
    · rw [cutEval, p.trace_gate]
      simp only [hmem, ↓reduceIte]
      congr 1
      funext a
      exact ih a (coversPathsToPI_fanin hcov hmem a)
  exact hmain v hcut.1

/-- Two inputs that produce the same values on all leaves of a cut `(v, L)` produce the same value
at root `v`. -/
theorem trace_eq_of_eq_on_cut_leaves {σ : Signature} {n g : ℕ} {U : Type*}
    {p : Program σ n g} {I : Interpretation σ U} {v : Wire n g} {L : Finset (Wire n g)}
    (hcut : IsCut p v L) {x y : Fin n → U}
    (hagree : ∀ l ∈ L, p.trace I x l = p.trace I y l) :
    p.trace I x v = p.trace I y v := by
  rw [trace_eq_cutEval_of_isCut hcut x, trace_eq_cutEval_of_isCut hcut y]
  exact cutEval_eq_of_eq_on_leaves hcut hagree

/-! ### Topological Program Builder, Dead-Gate Pruning, and Cut Replacement -/

/-- Widen a wire from `k` gates to `g` gates given `k ≤ g`. -/
@[expose] def wireCastLE {n k g : ℕ} (h : k ≤ g) : Wire n k → Wire n g
  | .input i => .input i
  | .gate j => .gate (j.castLE h)

/-- Prefix builder for `programOfTopological`. -/
def programOfTopologicalAux {σ : Signature} {n g : ℕ}
    (opOf : Fin g → σ.Op)
    (wiresOf : ∀ j : Fin g, Fin (σ.Arity (opOf j)) → Wire n j.val) :
    (m : ℕ) → (hm : m ≤ g) → Program σ n m
  | 0, _ => .empty
  | m + 1, hm =>
    .gate (programOfTopologicalAux opOf wiresOf m (Nat.le_of_succ_le hm))
      ⟨opOf ⟨m, hm⟩, wiresOf ⟨m, hm⟩⟩

/-- Build a `Program σ n g` directly from a topologically ordered sequence of gate operations and
earlier-wire references. -/
def programOfTopological {σ : Signature} {n g : ℕ}
    (opOf : Fin g → σ.Op)
    (wiresOf : ∀ j : Fin g, Fin (σ.Arity (opOf j)) → Wire n j.val) :
    Program σ n g :=
  programOfTopologicalAux opOf wiresOf g le_rfl

private theorem lines_programOfTopologicalAux {σ : Signature} {n g : ℕ}
    (opOf : Fin g → σ.Op)
    (wiresOf : ∀ j : Fin g, Fin (σ.Arity (opOf j)) → Wire n j.val)
    (m : ℕ) (hm : m ≤ g) (j : Fin m) :
    (programOfTopologicalAux opOf wiresOf m hm).lines j =
      ⟨opOf ⟨j.val, lt_of_lt_of_le j.isLt hm⟩,
        fun a => wireCastLE (Nat.le_of_lt j.isLt)
          (wiresOf ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ a)⟩ := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [programOfTopologicalAux, Program.lines_gate_last, Fin.val_last]
      refine Line.ext rfl ?_
      funext a
      dsimp only
      change Wire.Renaming.castSucc (wiresOf ⟨m, hm⟩ a) = wireCastLE _ (wiresOf ⟨m, hm⟩ a)
      rw [Wire.Renaming.castSucc_apply]
      cases wiresOf ⟨m, hm⟩ a <;> rfl
    · simp only [programOfTopologicalAux, Program.lines_gate_castSucc, Fin.val_castSucc,
        ih (Nat.le_of_succ_le hm) j']
      refine Line.ext rfl ?_
      funext a
      dsimp only
      change Wire.Renaming.castSucc
        (wireCastLE (Nat.le_of_lt j'.isLt)
          (wiresOf ⟨j'.val, lt_of_lt_of_le j'.isLt (Nat.le_of_succ_le hm)⟩ a)) =
        wireCastLE _ (wiresOf ⟨j'.val, lt_of_lt_of_le j'.isLt (Nat.le_of_succ_le hm)⟩ a)
      rw [Wire.Renaming.castSucc_apply]
      cases wiresOf ⟨j'.val, lt_of_lt_of_le j'.isLt (Nat.le_of_succ_le hm)⟩ a <;> rfl

/-- The `j`-th widened line of `programOfTopological opOf wiresOf` has operation `opOf j` and
widened argument wires `wireCastLE _ (wiresOf j a)`. -/
theorem lines_programOfTopological {σ : Signature} {n g : ℕ}
    (opOf : Fin g → σ.Op)
    (wiresOf : ∀ j : Fin g, Fin (σ.Arity (opOf j)) → Wire n j.val)
    (j : Fin g) :
    (programOfTopological opOf wiresOf).lines j =
      ⟨opOf j, fun a => wireCastLE (Nat.le_of_lt j.isLt) (wiresOf j a)⟩ :=
  lines_programOfTopologicalAux opOf wiresOf g le_rfl j

/-- Operation of gate `j` in `programOfTopological`. -/
@[simp] theorem lines_programOfTopological_op {σ : Signature} {n g : ℕ}
    (opOf : Fin g → σ.Op)
    (wiresOf : ∀ j : Fin g, Fin (σ.Arity (opOf j)) → Wire n j.val)
    (j : Fin g) :
    ((programOfTopological opOf wiresOf).lines j).op = opOf j := by
  rw [lines_programOfTopological]

/-- Cost of `programOfTopological` equals the sum of operation costs over all gates. -/
theorem cost_programOfTopological {σ : Signature} {n g : ℕ}
    (opOf : Fin g → σ.Op)
    (wiresOf : ∀ j : Fin g, Fin (σ.Arity (opOf j)) → Wire n j.val)
    (w : σ.Op → ℕ) :
    (programOfTopological opOf wiresOf).cost w = ∑ j : Fin g, w (opOf j) := by
  have haux : ∀ m (hm : m ≤ g),
      (programOfTopologicalAux opOf wiresOf m hm).cost w =
        ∑ j : Fin m, w (opOf ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) := by
    intro m hm
    induction m with
    | zero => simp [programOfTopologicalAux]
    | succ m ih =>
      rw [programOfTopologicalAux, Program.cost_gate, ih (Nat.le_of_succ_le hm),
        Fin.sum_univ_castSucc]
      rfl
  exact haux g le_rfl

/-- A subset of gate indices `S ⊆ Fin g` is fanin-closed if every gate wire read by a gate in `S`
also belongs to `S`. -/
def IsFaninClosed {σ : Signature} {n g : ℕ} (p : Program σ n g) (S : Finset (Fin g)) : Prop :=
  ∀ j ∈ S, ∀ (a : Fin (σ.Arity (p.lines j).op)) (k : Fin g),
    (p.lines j).wires a = .gate k → k ∈ S

/-- Characterization of `IsFaninClosed`. -/
theorem isFaninClosed_iff {σ : Signature} {n g : ℕ} {p : Program σ n g} {S : Finset (Fin g)} :
    IsFaninClosed p S ↔
      ∀ j ∈ S, ∀ (a : Fin (σ.Arity (p.lines j).op)) (k : Fin g),
        (p.lines j).wires a = .gate k → k ∈ S :=
  Iff.rfl

/-- Every program's full gate set `Finset.univ` is fanin-closed. -/
theorem isFaninClosed_univ {σ : Signature} {n g : ℕ} (p : Program σ n g) :
    IsFaninClosed p Finset.univ :=
  fun _ _ _ _ _ => Finset.mem_univ _

/-- Given a fanin-closed subset `S ⊆ Fin g`, find the unique index of a gate `k ∈ S` in the
increasing enumeration `S.orderEmbOfFin rfl`. -/
private def indexInFinset {g : ℕ} (S : Finset (Fin g)) (k : Fin g) (hk : k ∈ S) : Fin S.card :=
  (S.orderIsoOfFin rfl).symm ⟨k, hk⟩

private theorem orderEmbOfFin_indexInFinset {g : ℕ} (S : Finset (Fin g)) (k : Fin g)
    (hk : k ∈ S) :
    S.orderEmbOfFin rfl (indexInFinset S k hk) = k := by
  change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨k, hk⟩)).val = k
  simp

private theorem indexInFinset_lt_of_lt {g : ℕ} (S : Finset (Fin g)) {k : Fin g} (hk : k ∈ S)
    {i : Fin S.card} (hlt : k < S.orderEmbOfFin rfl i) :
    indexInFinset S k hk < i := by
  have hlt' : S.orderEmbOfFin rfl (indexInFinset S k hk) < S.orderEmbOfFin rfl i := by
    rwa [orderEmbOfFin_indexInFinset]
  exact (S.orderEmbOfFin rfl).lt_iff_lt.mp hlt'

/-- Prune a program to a fanin-closed subset `S` of its gates, preserving topological order. -/
def pruneProgram {σ : Signature} {n g : ℕ} (p : Program σ n g) (S : Finset (Fin g))
    (hclosed : IsFaninClosed p S) : Program σ n S.card :=
  let e := S.orderEmbOfFin rfl
  programOfTopological
    (fun i => (p.lines (e i)).op)
    (fun i a =>
      match h : (p.lines (e i)).wires a with
      | .input r => .input r
      | .gate k =>
        have hkS : k ∈ S := hclosed (e i) (S.orderEmbOfFin_mem rfl i) a k h
        have hlt : k < e i := p.lt_of_lines_wires_eq_gate (e i) a k h
        have hi : (indexInFinset S k hkS).val < i.val := indexInFinset_lt_of_lt S hkS hlt
        .gate ⟨(indexInFinset S k hkS).val, hi⟩)

/-- Embed a wire of `pruneProgram p S hclosed` back into `Wire n g`. -/
def embedPrunedWire {n g : ℕ} (S : Finset (Fin g)) : Wire n S.card → Wire n g
  | .input r => .input r
  | .gate i => .gate (S.orderEmbOfFin rfl i)

/-- Embedding an input wire of a pruned program fixes the input wire. -/
@[simp] theorem embedPrunedWire_input {n g : ℕ} (S : Finset (Fin g)) (r : Fin n) :
    embedPrunedWire S (.input r) = .input r := by rfl

/-- When `S = Finset.univ`, embedding a pruned gate wire preserves its numeric index. -/
theorem embedPrunedWire_univ_gate {n g : ℕ}
    (i : Fin (Finset.univ : Finset (Fin g)).card) :
    embedPrunedWire (n := n) (Finset.univ : Finset (Fin g)) (.gate i) =
      .gate ⟨i.val, by simpa using i.isLt⟩ := by
  let e := (Finset.univ : Finset (Fin g)).orderEmbOfFin rfl
  have hge : ∀ k (hk : k < (Finset.univ : Finset (Fin g)).card), k ≤ (e ⟨k, hk⟩).val := by
    intro k; induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hlt : (e ⟨k, Nat.lt_of_succ_lt hk⟩).val < (e ⟨k + 1, hk⟩).val :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have := ih (Nat.lt_of_succ_lt hk); omega
  have hle : ∀ d k (hk : k + d < (Finset.univ : Finset (Fin g)).card),
      (e ⟨k, by omega⟩).val + d ≤ (e ⟨k + d, hk⟩).val := by
    intro d; induction d with
    | zero => intro k _; simp
    | succ d ih =>
      intro k hk
      have hlt : (e ⟨k + d, by omega⟩).val < (e ⟨k + (d + 1), hk⟩).val :=
        e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have := ih k (by omega); omega
  have hcard : (Finset.univ : Finset (Fin g)).card = g := Finset.card_fin g
  have hup := hle (g - 1 - i.val) i.val (by omega)
  have hltg := (e ⟨i.val + (g - 1 - i.val), by omega⟩).isLt
  have hlow := hge i.val i.isLt
  refine congrArg Wire.gate (Fin.ext ?_)
  change (e i).val = i.val
  have heq : (⟨i.val, i.isLt⟩ : Fin (Finset.univ : Finset (Fin g)).card) = i := rfl
  rw [heq] at hup hlow
  omega

/-- Every wire of `pruneProgram` computes the same trace value as its embedded source wire. -/
theorem pruneProgram_trace {σ : Signature} {n g : ℕ} {U : Type*}
    (p : Program σ n g) (S : Finset (Fin g)) (hclosed : IsFaninClosed p S)
    (I : Interpretation σ U) (x : Fin n → U) (w : Wire n S.card) :
    (pruneProgram p S hclosed).trace I x w = p.trace I x (embedPrunedWire S w) := by
  let v : Wire n S.card → U := fun w => p.trace I x (embedPrunedWire S w)
  have hv : v = (pruneProgram p S hclosed).trace I x := by
    refine Program.eq_trace_of_forall_gate (fun _ => rfl) fun i => ?_
    change p.trace I x (.gate (S.orderEmbOfFin rfl i)) = _
    rw [p.trace_gate]
    unfold pruneProgram
    rw [lines_programOfTopological]
    congr 1
    funext a
    dsimp only
    split
    · rename_i r hr
      simp [hr, wireCastLE, v, embedPrunedWire]
    · rename_i k hk
      simp only [hk, wireCastLE, v, embedPrunedWire]
      congr 1
      change Wire.gate k = Wire.gate (S.orderEmbOfFin rfl (indexInFinset S k _))
      rw [orderEmbOfFin_indexInFinset]
  exact (congrFun hv w).symm

/-- Output wires of `pruneCircuit`. -/
def pruneOutputs {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (S : Finset (Fin c.size))
    (houts : ∀ o : Fin m, ∀ j : Fin c.size, c.outputs o = .gate j → j ∈ S) :
    Fin m → Wire n S.card := fun o =>
  match h : c.outputs o with
  | .input r => .input r
  | .gate j => .gate (indexInFinset S j (houts o j h))

/-- Prune a circuit to a fanin-closed subset `S` of gates containing all designated output gates. -/
@[expose] def pruneCircuit {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (S : Finset (Fin c.size))
    (hclosed : IsFaninClosed c.program S)
    (houts : ∀ o : Fin m, ∀ j : Fin c.size, c.outputs o = .gate j → j ∈ S) :
    Circuit σ n m where
  size := S.card
  program := pruneProgram c.program S hclosed
  outputs := pruneOutputs c S houts

/-- Every gate of `pruneProgram` matches the operation and embedded fanin wires of its corresponding
gate in `p`. -/
theorem pruneProgram_lines_spec {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (S : Finset (Fin g)) (hclosed : IsFaninClosed p S) (i : Fin S.card) :
    ∃ j : Fin g, embedPrunedWire S (Wire.gate i : Wire n S.card) = .gate j ∧
      ∃ hop : ((pruneProgram p S hclosed).lines i).op = (p.lines j).op,
        ∀ a, embedPrunedWire S (((pruneProgram p S hclosed).lines i).wires a) =
          (p.lines j).wires (Fin.cast (congrArg σ.Arity hop) a) := by
  refine ⟨S.orderEmbOfFin rfl i, rfl, ?_⟩
  have hline := lines_programOfTopological
    (fun i : Fin S.card => (p.lines (S.orderEmbOfFin rfl i)).op)
    (fun i a =>
      match h : (p.lines (S.orderEmbOfFin rfl i)).wires a with
      | .input r => .input r
      | .gate k =>
        have hkS : k ∈ S := hclosed (S.orderEmbOfFin rfl i) (S.orderEmbOfFin_mem rfl i) a k h
        have hlt : k < S.orderEmbOfFin rfl i :=
          p.lt_of_lines_wires_eq_gate (S.orderEmbOfFin rfl i) a k h
        have hi : (indexInFinset S k hkS).val < i.val := indexInFinset_lt_of_lt S hkS hlt
        .gate ⟨(indexInFinset S k hkS).val, hi⟩) i
  change (pruneProgram p S hclosed).lines i = _ at hline
  rw [hline]
  refine ⟨rfl, fun a => ?_⟩
  change embedPrunedWire S (wireCastLE _ _) = (p.lines (S.orderEmbOfFin rfl i)).wires a
  split
  · rename_i r hr
    exact hr.symm
  · rename_i j hj
    simp only [wireCastLE, embedPrunedWire]
    exact (congrArg Wire.gate (orderEmbOfFin_indexInFinset S j _)).trans hj.symm

/-- Embedding an output wire of `pruneCircuit` recovers the original output wire of `c`. -/
theorem embedPrunedWire_pruneCircuit_outputs {σ : Signature} {n m : ℕ}
    (c : Circuit σ n m) (S : Finset (Fin c.size))
    (hclosed : IsFaninClosed c.program S)
    (houts : ∀ o : Fin m, ∀ j : Fin c.size, c.outputs o = .gate j → j ∈ S) (o : Fin m) :
    embedPrunedWire S ((pruneCircuit c S hclosed houts).outputs o) = c.outputs o := by
  simp only [pruneCircuit, pruneOutputs]
  split
  · rename_i r hr
    simp [embedPrunedWire, hr]
  · rename_i j hj
    simp only [embedPrunedWire, orderEmbOfFin_indexInFinset, ← hj]

/-- Dead-gate pruning preserves exact circuit evaluation. -/
theorem eval_pruneCircuit {σ : Signature} {n m : ℕ} {U : Type*}
    (c : Circuit σ n m) (S : Finset (Fin c.size))
    (hclosed : IsFaninClosed c.program S)
    (houts : ∀ o : Fin m, ∀ j : Fin c.size, c.outputs o = .gate j → j ∈ S)
    (I : Interpretation σ U) (x : Fin n → U) :
    (pruneCircuit c S hclosed houts).eval I x = c.eval I x := by
  funext o
  rw [eval_output_eq_trace, eval_output_eq_trace]; dsimp only [pruneCircuit, pruneOutputs]
  rw [pruneProgram_trace]
  split
  · rename_i r hr
    simp [hr, embedPrunedWire]
  · rename_i j hj
    simp only [hj, embedPrunedWire, orderEmbOfFin_indexInFinset]

/-- Exact multiplicative complexity of `pruneCircuit` as a sum over the retained gates `S`. -/
theorem circuitMC_pruneCircuit_eq_sum {n m : ℕ} (c : XAG n m) (S : Finset (Fin c.size))
    (hclosed : IsFaninClosed c.program S)
    (houts : ∀ o : Fin m, ∀ j : Fin c.size, c.outputs o = .gate j → j ∈ S) :
    circuitMC (pruneCircuit c S hclosed houts) =
      ∑ j ∈ S, Zhegalkin.andCost (c.program.lines j).op := by
  rw [circuitMC_eq_program_cost, pruneCircuit, pruneProgram, cost_programOfTopological]
  exact Finset.sum_nbij (fun i => S.orderEmbOfFin rfl i) (fun i _ => S.orderEmbOfFin_mem rfl i)
    (fun _ _ _ _ h => (S.orderEmbOfFin rfl).injective h)
    (fun x hx => ⟨indexInFinset S x hx, Finset.mem_univ _, orderEmbOfFin_indexInFinset S x hx⟩)
    (fun _ _ => rfl)

private theorem circuitMC_eq_sum_andCost {n m : ℕ} (c : XAG n m) :
    circuitMC c = ∑ j : Fin c.size, Zhegalkin.andCost (c.program.lines j).op := by
  rw [circuitMC_eq_program_cost, program_cost_andCost_eq_card_gates, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases (c.program.lines j).op <;> simp

/-- Dead-gate pruning never increases multiplicative complexity (`MC`). -/
theorem circuitMC_pruneCircuit_le {n m : ℕ} (c : XAG n m) (S : Finset (Fin c.size))
    (hclosed : IsFaninClosed c.program S)
    (houts : ∀ o : Fin m, ∀ j : Fin c.size, c.outputs o = .gate j → j ∈ S) :
    circuitMC (pruneCircuit c S hclosed houts) ≤ circuitMC c := by
  rw [circuitMC_pruneCircuit_eq_sum, circuitMC_eq_sum_andCost]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)

/-- Unpruned (`S = Finset.univ`) dead-gate pruning preserves exact multiplicative complexity. -/
theorem circuitMC_pruneCircuit_univ {n m : ℕ} (c : XAG n m)
    (hclosed : IsFaninClosed c.program Finset.univ)
    (houts : ∀ o : Fin m, ∀ j : Fin c.size, c.outputs o = .gate j → j ∈ Finset.univ) :
    circuitMC (pruneCircuit c Finset.univ hclosed houts) = circuitMC c := by
  rw [circuitMC_pruneCircuit_eq_sum, circuitMC_eq_sum_andCost]

/-- Every wire of `pruneProgram` has the exact same multiplicative depth as its source wire. -/
theorem wireMD_pruneProgram {n g : ℕ} (p : Program Zhegalkin.signature n g)
    (S : Finset (Fin g)) (hclosed : IsFaninClosed p S) (w : Wire n S.card) :
    wireMD (pruneProgram p S hclosed) w = wireMD p (embedPrunedWire S w) := by
  refine (pruneProgram p S hclosed).wire_induction
    (P := fun w => wireMD (pruneProgram p S hclosed) w = wireMD p (embedPrunedWire S w))
    (fun _ => rfl) (fun i ih => ?_) w
  rw [wireMD_gate, embedPrunedWire, wireMD_gate]
  have hline := lines_programOfTopological
    (fun i : Fin S.card => (p.lines (S.orderEmbOfFin rfl i)).op)
    (fun i a =>
      match h : (p.lines (S.orderEmbOfFin rfl i)).wires a with
      | .input r => .input r
      | .gate k =>
        have hkS : k ∈ S := hclosed (S.orderEmbOfFin rfl i) (S.orderEmbOfFin_mem rfl i) a k h
        have hlt : k < S.orderEmbOfFin rfl i :=
          p.lt_of_lines_wires_eq_gate (S.orderEmbOfFin rfl i) a k h
        have hi : (indexInFinset S k hkS).val < i.val := indexInFinset_lt_of_lt S hkS hlt
        .gate ⟨(indexInFinset S k hkS).val, hi⟩) i
  change (pruneProgram p S hclosed).lines i = _ at hline
  rw [hline] at ih ⊢
  dsimp only
  congr 1
  refine Finset.sup_congr rfl fun k _ => ?_
  rw [ih k]
  congr 1
  change embedPrunedWire S (wireCastLE _
    (match h : (p.lines (S.orderEmbOfFin rfl i)).wires k with
    | .input r => .input r
    | .gate j =>
      .gate ⟨(indexInFinset S j (hclosed _ (S.orderEmbOfFin_mem rfl i) k j h)).val, _⟩)) =
    (p.lines (S.orderEmbOfFin rfl i)).wires k
  split
  · rename_i r hr
    rw [hr]; rfl
  · rename_i j hj
    simp only [wireCastLE, embedPrunedWire]
    exact (congrArg Wire.gate (orderEmbOfFin_indexInFinset S j _)).trans hj.symm

/-- Dead-gate pruning preserves exact multiplicative depth (`MD`). -/
theorem circuitMD_pruneCircuit {n m : ℕ} (c : XAG n m) (S : Finset (Fin c.size))
    (hclosed : IsFaninClosed c.program S)
    (houts : ∀ o : Fin m, ∀ j : Fin c.size, c.outputs o = .gate j → j ∈ S) :
    circuitMD (pruneCircuit c S hclosed houts) = circuitMD c := by
  rw [circuitMD_eq_sup_outputs, circuitMD_eq_sup_outputs]
  refine Finset.sup_congr rfl fun o _ => ?_
  simp only [pruneCircuit, pruneOutputs]
  rw [wireMD_pruneProgram]
  split
  · rename_i r hr
    simp [embedPrunedWire, hr]
  · rename_i j hj
    simp only [embedPrunedWire, orderEmbOfFin_indexInFinset, ← hj]

/-! ### Constructive Cut Replacement (`replaceCut`) -/

/-- Wire remapping used by `replaceCut`: replaces gate `j₀` by `replOut` and shifts gates after
`j₀` by `r - 1` (so the new program has `(g - 1) + r` gates). -/
def replaceCutWireMap {n g r : ℕ} (j₀ : Fin g) (replOut : Wire n (j₀.val + r)) :
    Wire n g → Wire n (g - 1 + r)
  | .input i => .input i
  | .gate j =>
    if hlt : j.val < j₀.val then
      .gate ⟨j.val, by omega⟩
    else if heq : j.val = j₀.val then
      wireCastLE (by omega) replOut
    else
      .gate ⟨j.val - 1 + r, by omega⟩

/-- `replaceCutWireMap` fixes input wires. -/
@[simp] theorem replaceCutWireMap_input {n g r : ℕ} (j₀ : Fin g) (replOut : Wire n (j₀.val + r))
    (i : Fin n) : replaceCutWireMap j₀ replOut (.input i) = .input i := by rfl

/-- `replaceCutWireMap` preserves gate indices strictly below `j₀`. -/
theorem replaceCutWireMap_gate_lt {n g r : ℕ} (j₀ : Fin g) (replOut : Wire n (j₀.val + r))
    {j : Fin g} (hlt : j.val < j₀.val) :
    replaceCutWireMap j₀ replOut (.gate j) = .gate ⟨j.val, by omega⟩ := by
  simp only [replaceCutWireMap, hlt, ↓reduceDIte]

/-- `replaceCutWireMap` sends `j₀` to the widened replacement output wire `replOut`. -/
theorem replaceCutWireMap_gate_eq {n g r : ℕ} (j₀ : Fin g) (replOut : Wire n (j₀.val + r)) :
    replaceCutWireMap j₀ replOut (.gate j₀) = wireCastLE (by omega) replOut := by
  have hlt : ¬ (j₀.val < j₀.val) := Nat.lt_irrefl _
  simp only [replaceCutWireMap, hlt, ↓reduceDIte]

/-- `replaceCutWireMap` shifts gate indices strictly above `j₀` by `r - 1`. -/
theorem replaceCutWireMap_gate_gt {n g r : ℕ} (j₀ : Fin g) (replOut : Wire n (j₀.val + r))
    {j : Fin g} (hgt : j₀.val < j.val) :
    replaceCutWireMap j₀ replOut (.gate j) = .gate ⟨j.val - 1 + r, by omega⟩ := by
  have hlt : ¬ (j.val < j₀.val) := by omega
  have heq : ¬ (j.val = j₀.val) := by omega
  simp only [replaceCutWireMap, hlt, ↓reduceDIte]
  simp only [heq, ↓reduceDIte]

/-- The output wire of a replacement sub-circuit `repl : Circuit σ k 1` embedded at position
`j₀.val` inside a program, fed by wires `leaves` strictly preceding `j₀`. -/
def replaceCutOutputWire {σ : Signature} {n g k : ℕ} (j₀ : Fin g)
    (leaves : Fin k → Wire n g)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n g))
    (repl : Circuit σ k 1) : Wire n (j₀.val + repl.size) :=
  match repl.outputs 0 with
  | .input a =>
    match h : leaves a with
    | .input i => .input i
    | .gate j =>
      have hj : j.val < j₀.val := by
        have hlt := hleaves a
        rw [h, wireRank_gate, wireRank_gate] at hlt
        omega
      .gate ⟨j.val, by omega⟩
  | .gate idx => .gate ⟨j₀.val + idx.val, by omega⟩

/-- When `repl.outputs 0 = .input a`, the widened `replaceCutOutputWire` equals
`replaceCutWireMap` applied to `leaves a`. -/
theorem wireCastLE_replaceCutOutputWire_of_input {σ : Signature} {n g k : ℕ} (j₀ : Fin g)
    (leaves : Fin k → Wire n g)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n g))
    (repl : Circuit σ k 1) {a : Fin k} (ha : repl.outputs 0 = .input a) :
    wireCastLE (by omega : j₀.val + repl.size ≤ g - 1 + repl.size)
        (replaceCutOutputWire j₀ leaves hleaves repl) =
      replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl) (leaves a) := by
  simp only [replaceCutOutputWire, ha]
  split
  · rename_i i hi
    rw [hi]; rfl
  · rename_i j hj
    have hjlt : j.val < j₀.val := by
      have hlt := hleaves a; rw [hj, wireRank_gate, wireRank_gate] at hlt; omega
    simp only [wireCastLE]
    exact (replaceCutWireMap_gate_lt j₀ _ hjlt).symm.trans (congrArg _ hj.symm)

/-- When `repl.outputs 0 = .gate idx`, the widened `replaceCutOutputWire` is the shifted gate
`j₀ + idx`. -/
theorem wireCastLE_replaceCutOutputWire_of_gate {σ : Signature} {n g k : ℕ} (j₀ : Fin g)
    (leaves : Fin k → Wire n g)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n g))
    (repl : Circuit σ k 1) {idx : Fin repl.size} (hidx : repl.outputs 0 = .gate idx) :
    wireCastLE (by omega : j₀.val + repl.size ≤ g - 1 + repl.size)
        (replaceCutOutputWire j₀ leaves hleaves repl) =
      .gate ⟨j₀.val + idx.val, by omega⟩ := by
  simp only [replaceCutOutputWire, hidx, wireCastLE]
  rfl

/-- Helper mapping a wire `w : Wire n g` known to have `wireRank w ≤ m` into `Wire n m`. -/
private def wireToPrefix {n g m : ℕ} (w : Wire n g) (h : wireRank w ≤ m) : Wire n m :=
  match w with
  | .input i => .input i
  | .gate j => .gate ⟨j.val, by rw [wireRank_gate] at h; omega⟩

/-- Line at index `idx` of `replaceCut`. -/
private def replaceCutLine {σ : Signature} {n m k : ℕ} (c : Circuit σ n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : Circuit σ k 1) (idx : Fin (c.size - 1 + repl.size)) : Line σ n idx.val :=
  let r := repl.size
  let replOut := replaceCutOutputWire j₀ leaves hleaves repl
  if h1 : idx.val < j₀.val then
    { op := (c.program.lines ⟨idx.val, by omega⟩).op
      wires := fun a =>
        wireToPrefix ((c.program.lines ⟨idx.val, by omega⟩).wires a) (by
          have hlt := wireRank_lt_of_faninDigraph_adj
            (faninDigraph_adj_gate_iff.mpr ⟨a, rfl⟩ :
              (faninDigraph c.program).Adj (.gate ⟨idx.val, by omega⟩) _)
          exact Nat.lt_succ_iff.mp hlt) }
  else if h2 : idx.val < j₀.val + r then
    { op := (repl.program.lines ⟨idx.val - j₀.val, by omega⟩).op
      wires := fun a =>
        match h : (repl.program.lines ⟨idx.val - j₀.val, by omega⟩).wires a with
        | .input b =>
          wireToPrefix (leaves b) (by
            have hlt : wireRank (leaves b) < j₀.val + 1 := hleaves b
            omega)
        | .gate q =>
          have hq : q.val < idx.val - j₀.val :=
            repl.program.lt_of_lines_wires_eq_gate ⟨idx.val - j₀.val, by omega⟩ a q h
          .gate ⟨j₀.val + q.val, by omega⟩ }
  else
    { op := (c.program.lines ⟨idx.val + 1 - r, by omega⟩).op
      wires := fun a =>
        match h : (c.program.lines ⟨idx.val + 1 - r, by omega⟩).wires a with
        | .input i => .input i
        | .gate q =>
          have hq : q.val < idx.val + 1 - r :=
            c.program.lt_of_lines_wires_eq_gate ⟨idx.val + 1 - r, by omega⟩ a q h
          if hq1 : q.val < j₀.val then
            .gate ⟨q.val, by omega⟩
          else if hq2 : q.val = j₀.val then
            wireCastLE (by omega) replOut
          else
            .gate ⟨q.val - 1 + r, by omega⟩ }

/-- Underlying straight-line program constructed by `replaceCut`. -/
def replaceCutProgram {σ : Signature} {n m k : ℕ} (c : Circuit σ n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : Circuit σ k 1) : Program σ n (c.size - 1 + repl.size) :=
  programOfTopological
    (fun idx => (replaceCutLine c j₀ leaves hleaves repl idx).op)
    (fun idx => (replaceCutLine c j₀ leaves hleaves repl idx).wires)

/-- Constructive cut replacement: replaces gate `j₀` of `c` by the sub-circuit `repl` fed by
`leaves` (all strictly preceding `j₀` in topological order). -/
@[expose] def replaceCut {σ : Signature} {n m k : ℕ} (c : Circuit σ n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : Circuit σ k 1) : Circuit σ n m where
  size := c.size - 1 + repl.size
  program := replaceCutProgram c j₀ leaves hleaves repl
  outputs := replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl) ∘ c.outputs

/-- Expected trace valuation of `replaceCut` on input `x`. -/
private def replaceCutVal {σ : Signature} {n m k : ℕ} {U : Type*}
    (c : Circuit σ n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (repl : Circuit σ k 1) (I : Interpretation σ U) (x : Fin n → U) :
    Wire n (c.size - 1 + repl.size) → U
  | .input i => x i
  | .gate idx =>
    if h1 : idx.val < j₀.val then
      c.program.trace I x (.gate ⟨idx.val, by omega⟩)
    else if h2 : idx.val < j₀.val + repl.size then
      repl.program.trace I (fun b => c.program.trace I x (leaves b))
        (.gate ⟨idx.val - j₀.val, by omega⟩)
    else
      c.program.trace I x (.gate ⟨idx.val + 1 - repl.size, by omega⟩)

private theorem replaceCutVal_wireCastLE_replOut {σ : Signature} {n m k : ℕ} {U : Type*}
    (c : Circuit σ n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : Circuit σ k 1) (I : Interpretation σ U) (x : Fin n → U)
    (hbound : j₀.val + repl.size ≤ c.size - 1 + repl.size) :
    replaceCutVal c j₀ leaves repl I x
        (wireCastLE hbound (replaceCutOutputWire j₀ leaves hleaves repl)) =
      repl.eval I (fun b => c.program.trace I x (leaves b)) 0 := by
  rw [eval_output_eq_trace]; simp only [replaceCutOutputWire]
  cases h : repl.outputs 0 with
  | input a =>
    simp only [Program.trace_input]
    split
    · rename_i i hi
      rw [hi]; rfl
    · rename_i j hj_eq
      have hj : j.val < j₀.val := by
        have hlt := hleaves a; rw [hj_eq, wireRank_gate, wireRank_gate] at hlt; omega
      simp only [wireCastLE, replaceCutVal, Fin.val_castLE, hj, ↓reduceDIte, hj_eq]
  | gate idx =>
    have h1 : ¬ (j₀.val + idx.val < j₀.val) := by omega
    have h2 : j₀.val + idx.val < j₀.val + repl.size := by omega
    simp only [wireCastLE, replaceCutVal, Fin.val_castLE, h1, h2, ↓reduceDIte]
    have hidx : (⟨j₀.val + idx.val - j₀.val, by omega⟩ : Fin repl.size) = idx := by
      ext; simp
    rw [hidx]

private theorem replaceCutVal_wireToPrefix {σ : Signature} {n m k p : ℕ} {U : Type*}
    (c : Circuit σ n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (repl : Circuit σ k 1) (I : Interpretation σ U) (x : Fin n → U)
    (w : Wire n c.size) (hw : wireRank w ≤ p) (hwj : wireRank w ≤ j₀.val)
    (hp' : p ≤ c.size - 1 + repl.size) :
    replaceCutVal c j₀ leaves repl I x (wireCastLE hp' (wireToPrefix w hw)) =
      c.program.trace I x w := by
  cases w with
  | input i => rfl
  | gate j =>
    have hj : j.val < j₀.val := by rw [wireRank_gate] at hwj; omega
    simp [wireToPrefix, wireCastLE, replaceCutVal, hj]

private theorem replaceCutLine_lt {σ : Signature} {n m k : ℕ} (c : Circuit σ n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : Circuit σ k 1) (idx : Fin (c.size - 1 + repl.size)) (h1 : idx.val < j₀.val) :
    replaceCutLine c j₀ leaves hleaves repl idx =
      { op := (c.program.lines ⟨idx.val, by omega⟩).op
        wires := fun a =>
          wireToPrefix ((c.program.lines ⟨idx.val, by omega⟩).wires a) (by
            have hlt := wireRank_lt_of_faninDigraph_adj
              (faninDigraph_adj_gate_iff.mpr ⟨a, rfl⟩ :
                (faninDigraph c.program).Adj (.gate ⟨idx.val, by omega⟩) _)
            exact Nat.lt_succ_iff.mp hlt) } := by
  simp only [replaceCutLine, h1, ↓reduceDIte]

private theorem replaceCutLine_mid {σ : Signature} {n m k : ℕ} (c : Circuit σ n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : Circuit σ k 1) (idx : Fin (c.size - 1 + repl.size))
    (h1 : ¬ idx.val < j₀.val) (h2 : idx.val < j₀.val + repl.size) :
    replaceCutLine c j₀ leaves hleaves repl idx =
      { op := (repl.program.lines ⟨idx.val - j₀.val, by omega⟩).op
        wires := fun a =>
          match h : (repl.program.lines ⟨idx.val - j₀.val, by omega⟩).wires a with
          | .input b =>
            wireToPrefix (leaves b) (by
              have hlt : wireRank (leaves b) < j₀.val + 1 := hleaves b
              omega)
          | .gate q =>
            have hq : q.val < idx.val - j₀.val :=
              repl.program.lt_of_lines_wires_eq_gate ⟨idx.val - j₀.val, by omega⟩ a q h
            .gate ⟨j₀.val + q.val, by omega⟩ } := by
  simp only [replaceCutLine, h1, ↓reduceDIte]
  simp only [h2, ↓reduceDIte]

private theorem replaceCutLine_gt {σ : Signature} {n m k : ℕ} (c : Circuit σ n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : Circuit σ k 1) (idx : Fin (c.size - 1 + repl.size))
    (h1 : ¬ idx.val < j₀.val) (h2 : ¬ idx.val < j₀.val + repl.size) :
    replaceCutLine c j₀ leaves hleaves repl idx =
      { op := (c.program.lines ⟨idx.val + 1 - repl.size, by omega⟩).op
        wires := fun a =>
          match h : (c.program.lines ⟨idx.val + 1 - repl.size, by omega⟩).wires a with
          | .input i => .input i
          | .gate q =>
            have hq : q.val < idx.val + 1 - repl.size :=
              c.program.lt_of_lines_wires_eq_gate ⟨idx.val + 1 - repl.size, by omega⟩ a q h
            if hq1 : q.val < j₀.val then
              .gate ⟨q.val, by omega⟩
            else if hq2 : q.val = j₀.val then
              wireCastLE (by omega) (replaceCutOutputWire j₀ leaves hleaves repl)
            else
              .gate ⟨q.val - 1 + repl.size, by omega⟩ } := by
  simp only [replaceCutLine, h1, ↓reduceDIte]
  simp only [h2, ↓reduceDIte]

/-- Exact wire-trace equation for `replaceCut` when `repl` computes the same value over `leaves`
as gate `j₀`. -/
private theorem trace_replaceCut {σ : Signature} {n m k : ℕ} {U : Type*}
    (c : Circuit σ n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : Circuit σ k 1) (I : Interpretation σ U) (x : Fin n → U)
    (hrepl : repl.eval I (fun b => c.program.trace I x (leaves b)) 0 =
      c.program.trace I x (.gate j₀)) :
    (replaceCut c j₀ leaves hleaves repl).program.trace I x =
      replaceCutVal c j₀ leaves repl I x := by
  symm
  refine Program.eq_trace_of_forall_gate (fun _ => rfl) fun idx => ?_
  unfold replaceCut replaceCutProgram; dsimp only; rw [lines_programOfTopological]
  by_cases h1 : idx.val < j₀.val
  · rw [replaceCutLine_lt c j₀ leaves hleaves repl idx h1]
    change (if h1 : idx.val < j₀.val then _ else _) = _; simp only [h1, ↓reduceDIte]
    rw [c.program.trace_gate]; congr 1; funext a
    have hlt := wireRank_lt_of_faninDigraph_adj
      (faninDigraph_adj_gate_iff.mpr ⟨a, rfl⟩ :
        (faninDigraph c.program).Adj (.gate ⟨idx.val, by omega⟩) _)
    exact (replaceCutVal_wireToPrefix c j₀ leaves repl I x _ _
      (by have : wireRank (Wire.gate ⟨idx.val, by omega⟩ : Wire n c.size) = idx.val + 1 := rfl
          omega) _).symm
  · by_cases h2 : idx.val < j₀.val + repl.size
    · rw [replaceCutLine_mid c j₀ leaves hleaves repl idx h1 h2]
      change (if h1 : idx.val < j₀.val then _
        else if h2 : idx.val < j₀.val + repl.size then _ else _) = _
      simp only [h1, h2, ↓reduceDIte]; rw [repl.program.trace_gate]; congr 1; funext a
      split
      · rename_i b hb; rw [hb, Program.trace_input]
        exact (replaceCutVal_wireToPrefix c j₀ leaves repl I x (leaves b) _
          (Nat.lt_succ_iff.mp (hleaves b)) _).symm
      · rename_i q hq_eq
        refine (congrArg (repl.program.trace I _) hq_eq).trans ?_
        have hna : ¬ (j₀.val + q.val < j₀.val) := by omega
        have hnb : j₀.val + q.val < j₀.val + repl.size := by omega
        simp only [wireCastLE, replaceCutVal, Fin.val_castLE, hna, hnb, ↓reduceDIte]
        rw [show (⟨j₀.val + q.val - j₀.val, by omega⟩ : Fin repl.size) = q from Fin.ext (by simp)]
    · rw [replaceCutLine_gt c j₀ leaves hleaves repl idx h1 h2]
      change (if h1 : idx.val < j₀.val then _
        else if h2 : idx.val < j₀.val + repl.size then _ else _) = _
      simp only [h1, h2, ↓reduceDIte]; rw [c.program.trace_gate]; congr 1; funext a
      split
      · rename_i i hi; rw [hi]; rfl
      · rename_i q hq_eq
        refine (congrArg (c.program.trace I x) hq_eq).trans ?_
        by_cases hq1 : q.val < j₀.val
        · simp [wireCastLE, replaceCutVal, hq1]
        · by_cases hq2 : q.val = j₀.val
          · simp only [hq1, ↓reduceDIte]; simp only [hq2, ↓reduceDIte]
            have hcast :
                wireCastLE (Nat.le_of_lt idx.isLt)
                  (wireCastLE (by omega : j₀.val + repl.size ≤ idx.val)
                    (replaceCutOutputWire j₀ leaves hleaves repl)) =
                wireCastLE (by omega : j₀.val + repl.size ≤ c.size - 1 + repl.size)
                  (replaceCutOutputWire j₀ leaves hleaves repl) := by
              cases replaceCutOutputWire j₀ leaves hleaves repl <;> rfl
            rw [hcast, replaceCutVal_wireCastLE_replOut, hrepl, Fin.ext hq2]
          · have hna : ¬ (q.val - 1 + repl.size < j₀.val) := by omega
            have hnb : ¬ (q.val - 1 + repl.size < j₀.val + repl.size) := by omega
            simp only [hq1, ↓reduceDIte]; simp only [hq2, ↓reduceDIte]
            simp only [wireCastLE, replaceCutVal, Fin.val_castLE, hna, hnb, ↓reduceDIte]
            rw [show (⟨q.val - 1 + repl.size + 1 - repl.size, by omega⟩ : Fin c.size) = q from
              Fin.ext (by dsimp only; omega)]

/-- Size of `replaceCut`: one replaced gate removed and `repl.size` replacement gates inserted. -/
@[simp] theorem replaceCut_size {σ : Signature} {n m k : ℕ} (c : Circuit σ n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : Circuit σ k 1) :
    (replaceCut c j₀ leaves hleaves repl).size = c.size - 1 + repl.size := rfl

/-- Outputs of `replaceCut`: each output wire is remapped by `replaceCutWireMap`. -/
theorem replaceCut_outputs {σ : Signature} {n m k : ℕ} (c : Circuit σ n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : Circuit σ k 1) (o : Fin m) :
    (replaceCut c j₀ leaves hleaves repl).outputs o =
      replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl) (c.outputs o) := rfl

private theorem wireCastLE_wireToPrefix_eq_replaceCutWireMap {n g r p : ℕ} (j₀ : Fin g)
    (replOut : Wire n (j₀.val + r)) (w : Wire n g) (hw : wireRank w ≤ p)
    (hwj : wireRank w ≤ j₀.val) (hp : p ≤ g - 1 + r) :
    wireCastLE hp (wireToPrefix w hw) = replaceCutWireMap j₀ replOut w := by
  cases w with
  | input i => rfl
  | gate q =>
    have hqlt : q.val < j₀.val := by rw [wireRank_gate] at hwj; omega
    simp [wireToPrefix, wireCastLE, replaceCutWireMap, hqlt]

/-- Pre-replacement gates (`idx < j₀`) in `replaceCut` keep their original operation and earlier
wires from `c`. -/
theorem replaceCut_lines_lt {σ : Signature} {n m k : ℕ} (c : Circuit σ n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : Circuit σ k 1) (idx : Fin (c.size - 1 + repl.size)) (h1 : idx.val < j₀.val) :
    ∃ hop : ((replaceCut c j₀ leaves hleaves repl).program.lines idx).op =
        (c.program.lines ⟨idx.val, by omega⟩).op,
      ∀ a,
        ((replaceCut c j₀ leaves hleaves repl).program.lines idx).wires a =
          replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl)
            ((c.program.lines ⟨idx.val, by omega⟩).wires (Fin.cast (congrArg σ.Arity hop) a)) := by
  have hline : (replaceCut c j₀ leaves hleaves repl).program.lines idx =
      ⟨(c.program.lines ⟨idx.val, by omega⟩).op, fun a =>
        wireCastLE (Nat.le_of_lt idx.isLt)
          (wireToPrefix ((c.program.lines ⟨idx.val, by omega⟩).wires a) (by
            have hlt := wireRank_lt_of_faninDigraph_adj
              (faninDigraph_adj_gate_iff.mpr ⟨a, rfl⟩ :
                (faninDigraph c.program).Adj (.gate ⟨idx.val, by omega⟩) _)
            exact Nat.lt_succ_iff.mp hlt))⟩ := by
    change (replaceCutProgram c j₀ leaves hleaves repl).lines idx = _
    rw [replaceCutProgram, lines_programOfTopological,
      replaceCutLine_lt c j₀ leaves hleaves repl idx h1]
    rfl
  rw [hline]
  refine ⟨rfl, fun a => ?_⟩
  change wireCastLE _ (wireToPrefix ((c.program.lines ⟨idx.val, by omega⟩).wires a) _) = _
  have hlt := wireRank_lt_of_faninDigraph_adj
    (faninDigraph_adj_gate_iff.mpr ⟨a, rfl⟩ :
      (faninDigraph c.program).Adj (.gate ⟨idx.val, by omega⟩) _)
  exact wireCastLE_wireToPrefix_eq_replaceCutWireMap j₀ _ _ _
    (by have : wireRank (Wire.gate ⟨idx.val, by omega⟩ : Wire n c.size) = idx.val + 1 := rfl
        omega) _

/-- Replacement-region gates (`j₀ ≤ idx < j₀ + repl.size`) in `replaceCut` correspond to the gates
of `repl`, reading `leaves` on inputs and shifted replacement gates on internal wires. -/
theorem replaceCut_lines_mid {σ : Signature} {n m k : ℕ} (c : Circuit σ n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : Circuit σ k 1) (idx : Fin (c.size - 1 + repl.size))
    (h1 : ¬ idx.val < j₀.val) (h2 : idx.val < j₀.val + repl.size) :
    ∃ hop : ((replaceCut c j₀ leaves hleaves repl).program.lines idx).op =
        (repl.program.lines ⟨idx.val - j₀.val, by omega⟩).op,
      ∀ a,
        ((replaceCut c j₀ leaves hleaves repl).program.lines idx).wires a =
          match (repl.program.lines ⟨idx.val - j₀.val, by omega⟩).wires
              (Fin.cast (congrArg σ.Arity hop) a) with
          | .input b =>
            replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl) (leaves b)
          | .gate q => .gate ⟨j₀.val + q.val, by simp only [replaceCut_size]; omega⟩ := by
  have hline : (replaceCut c j₀ leaves hleaves repl).program.lines idx =
      ⟨(repl.program.lines ⟨idx.val - j₀.val, by omega⟩).op, fun a =>
        wireCastLE (Nat.le_of_lt idx.isLt)
          (match h : (repl.program.lines ⟨idx.val - j₀.val, by omega⟩).wires a with
          | .input b =>
            wireToPrefix (leaves b) (by
              have hlt : wireRank (leaves b) < j₀.val + 1 := hleaves b
              omega)
          | .gate q =>
            have hq : q.val < idx.val - j₀.val :=
              repl.program.lt_of_lines_wires_eq_gate ⟨idx.val - j₀.val, by omega⟩ a q h
            .gate ⟨j₀.val + q.val, by omega⟩)⟩ := by
    change (replaceCutProgram c j₀ leaves hleaves repl).lines idx = _
    rw [replaceCutProgram, lines_programOfTopological,
      replaceCutLine_mid c j₀ leaves hleaves repl idx h1 h2]
    rfl
  rw [hline]
  refine ⟨rfl, fun a => ?_⟩
  change wireCastLE _ _ =
    match (repl.program.lines ⟨idx.val - j₀.val, by omega⟩).wires a with
    | .input b => replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl) (leaves b)
    | .gate q => .gate ⟨j₀.val + q.val, by omega⟩
  split
  · rename_i b hb
    refine Eq.trans ?_ (congrArg (fun w => match w with
      | .input b => replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl) (leaves b)
      | .gate q => .gate ⟨j₀.val + q.val, by omega⟩) hb.symm)
    exact wireCastLE_wireToPrefix_eq_replaceCutWireMap j₀ _ (leaves b) _
      (Nat.lt_succ_iff.mp (hleaves b)) _
  · rename_i q hq
    refine Eq.trans ?_ (congrArg (fun w => match w with
      | .input b => replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl) (leaves b)
      | .gate q => .gate ⟨j₀.val + q.val, by omega⟩) hq.symm)
    rfl

/-- Post-replacement gates (`j₀ + repl.size ≤ idx`) in `replaceCut` keep their original operation
from `c` with all fanin wires remapped through `replaceCutWireMap`. -/
theorem replaceCut_lines_gt {σ : Signature} {n m k : ℕ} (c : Circuit σ n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : Circuit σ k 1) (idx : Fin (c.size - 1 + repl.size))
    (h1 : ¬ idx.val < j₀.val) (h2 : ¬ idx.val < j₀.val + repl.size) :
    ∃ hop : ((replaceCut c j₀ leaves hleaves repl).program.lines idx).op =
        (c.program.lines ⟨idx.val + 1 - repl.size, by omega⟩).op,
      ∀ a,
        ((replaceCut c j₀ leaves hleaves repl).program.lines idx).wires a =
          replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl)
            ((c.program.lines ⟨idx.val + 1 - repl.size, by omega⟩).wires
              (Fin.cast (congrArg σ.Arity hop) a)) := by
  have hline : (replaceCut c j₀ leaves hleaves repl).program.lines idx =
      ⟨(c.program.lines ⟨idx.val + 1 - repl.size, by omega⟩).op, fun a =>
        wireCastLE (Nat.le_of_lt idx.isLt)
          (match h : (c.program.lines ⟨idx.val + 1 - repl.size, by omega⟩).wires a with
          | .input i => .input i
          | .gate q =>
            have hq : q.val < idx.val + 1 - repl.size :=
              c.program.lt_of_lines_wires_eq_gate ⟨idx.val + 1 - repl.size, by omega⟩ a q h
            if hq1 : q.val < j₀.val then
              .gate ⟨q.val, by omega⟩
            else if hq2 : q.val = j₀.val then
              wireCastLE (by omega) (replaceCutOutputWire j₀ leaves hleaves repl)
            else
              .gate ⟨q.val - 1 + repl.size, by omega⟩)⟩ := by
    change (replaceCutProgram c j₀ leaves hleaves repl).lines idx = _
    rw [replaceCutProgram, lines_programOfTopological,
      replaceCutLine_gt c j₀ leaves hleaves repl idx h1 h2]
    rfl
  rw [hline]
  refine ⟨rfl, fun a => ?_⟩
  change wireCastLE _ _ =
    replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl)
      ((c.program.lines ⟨idx.val + 1 - repl.size, by omega⟩).wires a)
  split
  · rename_i i hi
    exact (congrArg (replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl)) hi).symm
  · rename_i q hq
    refine Eq.trans ?_
      (congrArg (replaceCutWireMap j₀ (replaceCutOutputWire j₀ leaves hleaves repl)) hq.symm)
    simp only [replaceCutWireMap]
    by_cases hq1 : q.val < j₀.val
    · simp only [hq1, ↓reduceDIte, wireCastLE]
      rfl
    · by_cases hq2 : q.val = j₀.val
      · simp only [hq1, ↓reduceDIte]
        simp only [hq2, ↓reduceDIte]
        cases replaceCutOutputWire j₀ leaves hleaves repl <;> rfl
      · simp only [hq1, ↓reduceDIte]
        simp only [hq2, ↓reduceDIte]
        rfl

/-- Gates strictly preceding the replaced root `j₀` preserve their exact trace values under
`replaceCut` whenever `repl` matches `j₀` on input `x`. -/
theorem trace_replaceCut_lt {σ : Signature} {n m k : ℕ} {U : Type*}
    (c : Circuit σ n m) (j₀ : Fin c.size) (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : Circuit σ k 1) (I : Interpretation σ U) (x : Fin n → U)
    (hrepl : repl.eval I (fun b => c.program.trace I x (leaves b)) 0 =
      c.program.trace I x (.gate j₀))
    (idx : Fin (c.size - 1 + repl.size)) (hlt : idx.val < j₀.val) :
    (replaceCut c j₀ leaves hleaves repl).program.trace I x (.gate idx) =
      c.program.trace I x (.gate ⟨idx.val, by omega⟩) := by
  rw [trace_replaceCut c j₀ leaves hleaves repl I x hrepl]
  simp [replaceCutVal, hlt]

/-- **Cut Replacement Soundness** (Section 2.2): replacing gate `j₀` by any sub-circuit `repl`
computing the same function over `leaves` preserves exact global circuit evaluation. -/
theorem eval_replaceCut {σ : Signature} {n m k : ℕ} {U : Type*}
    (c : Circuit σ n m) (j₀ : Fin c.size)
    (leaves : Fin k → Wire n c.size)
    (hleaves : ∀ i, wireRank (leaves i) < wireRank (Wire.gate j₀ : Wire n c.size))
    (repl : Circuit σ k 1) (I : Interpretation σ U)
    (hrepl : ∀ x, repl.eval I (fun b => c.program.trace I x (leaves b)) 0 =
      c.program.trace I x (.gate j₀)) :
    (replaceCut c j₀ leaves hleaves repl).eval I = c.eval I := by
  funext x o
  rw [eval_output_eq_trace, eval_output_eq_trace]
  rw [trace_replaceCut c j₀ leaves hleaves repl I x (hrepl x)]
  simp only [replaceCut, Function.comp_apply]
  cases ho : c.outputs o with
  | input i => rfl
  | gate j =>
    simp only [replaceCutWireMap]
    by_cases hlt : j.val < j₀.val
    · simp [hlt, replaceCutVal]
    · by_cases heq : j.val = j₀.val
      · simp only [hlt, ↓reduceDIte]
        simp only [heq, ↓reduceDIte]
        rw [replaceCutVal_wireCastLE_replOut, hrepl x]
        have hjfin : j = j₀ := Fin.ext heq
        rw [hjfin]
      · have hna : ¬ (j.val - 1 + repl.size < j₀.val) := by omega
        have hnb : ¬ (j.val - 1 + repl.size < j₀.val + repl.size) := by omega
        simp only [hlt, ↓reduceDIte]
        simp only [heq, ↓reduceDIte]
        simp only [replaceCutVal, hna, hnb, ↓reduceDIte]
        have hjfin : (⟨j.val - 1 + repl.size + 1 - repl.size, by omega⟩ : Fin c.size) = j := by
          ext; simp only; omega
        rw [hjfin]

/-- In particular, if `(gate j₀, L)` is a cut with leaves `leaves` (`∀ i, leaves i ∈ L` and
`gate j₀ ∉ L`) and `repl` implements the local cut function `cutEval` over `leaves`, then
`replaceCut` preserves global circuit evaluation. -/
theorem eval_replaceCut_of_isCut {σ : Signature} {n m k : ℕ} {U : Type*}
    (c : Circuit σ n m) (j₀ : Fin c.size) (L : Finset (Wire n c.size))
    (hcut : IsCut c.program (.gate j₀) L) (hnot : Wire.gate j₀ ∉ L)
    (leaves : Fin k → Wire n c.size) (hleaf_mem : ∀ i, leaves i ∈ L)
    (repl : Circuit σ k 1) (I : Interpretation σ U)
    (hlocal : ∀ val : Wire n c.size → U,
      repl.eval I (fun b => val (leaves b)) 0 = cutEval c.program I L val (.gate j₀)) :
    (replaceCut c j₀ leaves
      (fun i => wireRank_lt_of_mem_isCut hcut (hleaf_mem i) (fun heq => hnot (heq ▸ hleaf_mem i)))
      repl).eval I = c.eval I := by
  refine eval_replaceCut c j₀ leaves _ repl I fun x => ?_
  rw [hlocal (c.program.trace I x), ← trace_eq_cutEval_of_isCut hcut x]

/-! ### Section 2.3: Algorithm 1 (`alg:cut_opt`) — Cut-Based Optimization -/

/-- A candidate cut replacement for a circuit `c : Circuit σ n m`: a target gate `root`, a tuple of
strictly earlier leaves, a replacement sub-circuit `repl`, and an optional post-replacement
fanin-closed gate pruning set (e.g. removing the MFFC of `root`). -/
structure CutCandidate (σ : Signature) {n m : ℕ} (c : Circuit σ n m) where
  /-- Target gate being replaced. -/
  root : Fin c.size
  /-- Number of leaves in the cut. -/
  arity : ℕ
  /-- Leaf wires strictly preceding `root` in topological order. -/
  leaves : Fin arity → Wire n c.size
  /-- Proof that every leaf strictly precedes `root`. -/
  leaves_lt : ∀ i, wireRank (leaves i) < wireRank (Wire.gate root : Wire n c.size)
  /-- Replacement sub-circuit computing the root from the leaves. -/
  repl : Circuit σ arity 1
  /-- Fanin-closed gate subset retained after splicing (e.g. after MFFC dead-gate removal). -/
  keep : Finset (Fin (replaceCut c root leaves leaves_lt repl).size)
  /-- Fanin-closure proof for `keep`. -/
  keep_closed : IsFaninClosed (replaceCut c root leaves leaves_lt repl).program keep
  /-- Output-retention proof for `keep`. -/
  keep_outs : ∀ o j, (replaceCut c root leaves leaves_lt repl).outputs o = .gate j → j ∈ keep

/-- Construct a `CutCandidate` retaining all gates after cut replacement (`keep = Finset.univ`). -/
@[expose] def CutCandidate.ofUnpruned {σ : Signature} {n m k : ℕ} (c : Circuit σ n m)
    (root : Fin c.size) (leaves : Fin k → Wire n c.size)
    (leaves_lt : ∀ i, wireRank (leaves i) < wireRank (Wire.gate root : Wire n c.size))
    (repl : Circuit σ k 1) : CutCandidate σ c where
  root := root
  arity := k
  leaves := leaves
  leaves_lt := leaves_lt
  repl := repl
  keep := Finset.univ
  keep_closed := isFaninClosed_univ _
  keep_outs _ _ _ := Finset.mem_univ _

/-- Apply a `CutCandidate` to a circuit `c` (splicing `repl` at `root` and pruning dead gates). -/
@[expose] def CutCandidate.apply {σ : Signature} {n m : ℕ} {c : Circuit σ n m}
    (cand : CutCandidate σ c) : Circuit σ n m :=
  pruneCircuit (replaceCut c cand.root cand.leaves cand.leaves_lt cand.repl)
    cand.keep cand.keep_closed cand.keep_outs

/-- A `CutCandidate` is semantically valid under `I` if `repl` computes the same value as `root`
on every circuit input `x`. -/
def CutCandidate.IsValid {σ : Signature} {n m : ℕ} {U : Type*} {c : Circuit σ n m}
    (cand : CutCandidate σ c) (I : Interpretation σ U) : Prop :=
  ∀ x, cand.repl.eval I (fun b => c.program.trace I x (cand.leaves b)) 0 =
    c.program.trace I x (.gate cand.root)

/-- Characterization of `CutCandidate.IsValid`. -/
theorem CutCandidate.isValid_iff {σ : Signature} {n m : ℕ} {U : Type*} {c : Circuit σ n m}
    {cand : CutCandidate σ c} {I : Interpretation σ U} :
    cand.IsValid I ↔
      ∀ x, cand.repl.eval I (fun b => c.program.trace I x (cand.leaves b)) 0 =
        c.program.trace I x (.gate cand.root) :=
  Iff.rfl

/-- Applying a semantically valid `CutCandidate` preserves global circuit evaluation. -/
theorem CutCandidate.eval_apply {σ : Signature} {n m : ℕ} {U : Type*} {c : Circuit σ n m}
    {cand : CutCandidate σ c} {I : Interpretation σ U} (hvalid : cand.IsValid I) :
    cand.apply.eval I = c.eval I := by
  funext x
  rw [CutCandidate.apply, eval_pruneCircuit,
    eval_replaceCut c cand.root cand.leaves cand.leaves_lt cand.repl I hvalid]

/-- Inner loop of Algorithm 1 (`alg:cut_opt`, lines 2–8): given a list of optimized candidate cuts
for a node and a gain function `gain`, selects the candidate with strictly positive maximum gain
(or `none` if no candidate has positive gain). -/
def selectBestCut {σ : Signature} {n m : ℕ} {c : Circuit σ n m}
    (candidates : List (CutCandidate σ c)) (gain : CutCandidate σ c → ℕ) :
    ℕ × Option (CutCandidate σ c) :=
  candidates.foldl
    (fun acc cand =>
      let g := gain cand
      if g > acc.1 then (g, some cand) else acc)
    (0, none)

private theorem selectBestCut_foldl_spec {σ : Signature} {n m : ℕ} {c : Circuit σ n m}
    (l : List (CutCandidate σ c)) (gain : CutCandidate σ c → ℕ)
    (init : ℕ × Option (CutCandidate σ c))
    (hinit : init.2 = none ∨ ∃ cand, init.2 = some cand ∧ gain cand = init.1 ∧ 0 < init.1) :
    let res := l.foldl (fun acc cand => if gain cand > acc.1 then (gain cand, some cand) else acc)
      init
    (res.2 = none ∨ ∃ cand, res.2 = some cand ∧ gain cand = res.1 ∧ 0 < res.1 ∧
      (cand ∈ l ∨ init.2 = some cand)) ∧
    init.1 ≤ res.1 ∧
    (∀ cand ∈ l, gain cand ≤ res.1) := by
  induction l generalizing init with
  | nil =>
    refine ⟨?_, le_rfl, fun _ h => (List.not_mem_nil h).elim⟩
    rcases hinit with h | ⟨cand, h2, hg, hpos⟩
    · exact Or.inl h
    · exact Or.inr ⟨cand, h2, hg, hpos, Or.inr h2⟩
  | cons a rest ih =>
    dsimp only [List.foldl_cons]
    by_cases hgt : gain a > init.1
    · have hinit' : (gain a, some a).2 = none ∨
          ∃ cand, (gain a, some a).2 = some cand ∧ gain cand = (gain a, some a).1 ∧
            0 < (gain a, some a).1 :=
        Or.inr ⟨a, rfl, rfl, by omega⟩
      obtain ⟨hopt, hle, hall⟩ := ih (gain a, some a) hinit'
      simp only [hgt, ↓reduceIte]
      refine ⟨?_, by omega, fun cand hcand => ?_⟩
      · rcases hopt with h | ⟨cand, h2, hg, hpos, hmem | hinit2⟩
        · exact Or.inl h
        · exact Or.inr ⟨cand, h2, hg, hpos, Or.inl (List.mem_cons_of_mem a hmem)⟩
        · injection hinit2 with hEq
          subst hEq
          exact Or.inr ⟨a, h2, hg, hpos, Or.inl List.mem_cons_self⟩
      · rcases List.mem_cons.mp hcand with rfl | hrest
        · exact hle
        · exact hall cand hrest
    · obtain ⟨hopt, hle, hall⟩ := ih init hinit
      simp only [hgt, ↓reduceIte]
      refine ⟨?_, hle, fun cand hcand => ?_⟩
      · rcases hopt with h | ⟨cand, h2, hg, hpos, hmem | hinit2⟩
        · exact Or.inl h
        · exact Or.inr ⟨cand, h2, hg, hpos, Or.inl (List.mem_cons_of_mem a hmem)⟩
        · exact Or.inr ⟨cand, h2, hg, hpos, Or.inr hinit2⟩
      · rcases List.mem_cons.mp hcand with rfl | hrest
        · omega
        · exact hall cand hrest

/-- If `selectBestCut` returns `some cand`, then `cand` belongs to `candidates`, achieves the
maximum gain over all candidates, and has strictly positive gain. -/
theorem selectBestCut_some {σ : Signature} {n m : ℕ} {c : Circuit σ n m}
    {candidates : List (CutCandidate σ c)} {gain : CutCandidate σ c → ℕ}
    {gBest : ℕ} {cand : CutCandidate σ c}
    (h : selectBestCut candidates gain = (gBest, some cand)) :
    cand ∈ candidates ∧ gain cand = gBest ∧ 0 < gBest ∧
      ∀ cand' ∈ candidates, gain cand' ≤ gBest := by
  have hspec := selectBestCut_foldl_spec candidates gain (0, none) (Or.inl rfl)
  dsimp only at hspec
  rw [show candidates.foldl (fun acc c' => if gain c' > acc.1 then (gain c', some c') else acc)
    (0, none) = (gBest, some cand) from h] at hspec
  rcases hspec.1 with hnone | ⟨cand', hsome, hg, hpos, hmem | hnone⟩
  · cases hnone
  · injection hsome with hEq; subst hEq; exact ⟨hmem, hg, hpos, hspec.2.2⟩
  · cases hnone

/-- One node step of Algorithm 1 (`alg:cut_opt`, lines 2–10): select the highest-gain cut
candidate and apply it if its gain is strictly positive. -/
def cutBasedOptStep {σ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (candidates : List (CutCandidate σ c)) (gain : CutCandidate σ c → ℕ) : Circuit σ n m :=
  match selectBestCut candidates gain with
  | (_, some cand) => cand.apply
  | (_, none) => c

/-- One full pass of Algorithm 1 (`alg:cut_opt`, lines 1–10), processing `steps` nodes in sequence
using a cut-optimization oracle `propose`. -/
def cutBasedOptPass {σ : Signature} {n m : ℕ}
    (propose : (c : Circuit σ n m) → List (CutCandidate σ c) × (CutCandidate σ c → ℕ)) :
    ℕ → Circuit σ n m → Circuit σ n m
  | 0, c => c
  | steps + 1, c =>
    cutBasedOptPass propose steps (cutBasedOptStep c (propose c).1 (propose c).2)

/-- Semantic soundness of a single node step of Algorithm 1: if every candidate cut is semantically
valid, `cutBasedOptStep` preserves global circuit evaluation. -/
theorem eval_cutBasedOptStep {σ : Signature} {n m : ℕ} {U : Type*}
    {c : Circuit σ n m} {candidates : List (CutCandidate σ c)} {gain : CutCandidate σ c → ℕ}
    {I : Interpretation σ U} (hvalid : ∀ cand ∈ candidates, cand.IsValid I) :
    (cutBasedOptStep c candidates gain).eval I = c.eval I := by
  unfold cutBasedOptStep
  rcases h : selectBestCut candidates gain with ⟨gBest, _ | cand⟩
  · rfl
  · exact cand.eval_apply (hvalid cand (selectBestCut_some h).1)

/-- Semantic soundness of Algorithm 1 (`alg:cut_opt`): if the cut-optimization oracle proposes only
semantically valid cut replacements, the entire optimization pass preserves circuit evaluation. -/
theorem eval_cutBasedOptPass {σ : Signature} {n m : ℕ} {U : Type*}
    (propose : (c : Circuit σ n m) → List (CutCandidate σ c) × (CutCandidate σ c → ℕ))
    {I : Interpretation σ U}
    (hvalid : ∀ c, ∀ cand ∈ (propose c).1, cand.IsValid I)
    (steps : ℕ) (c : Circuit σ n m) :
    (cutBasedOptPass propose steps c).eval I = c.eval I := by
  induction steps generalizing c with
  | zero => rfl
  | succ steps ih => exact (ih _).trans (eval_cutBasedOptStep (hvalid c))

/-- Monotone descent of a single Algorithm 1 step under a sound gain estimator: if every candidate
with positive gain strictly decreases `metric`, then `cutBasedOptStep` never increases `metric`. -/
theorem metric_cutBasedOptStep_le {σ : Signature} {n m : ℕ}
    {c : Circuit σ n m} {candidates : List (CutCandidate σ c)} {gain : CutCandidate σ c → ℕ}
    (metric : Circuit σ n m → ℕ)
    (hsound : ∀ cand ∈ candidates, 0 < gain cand → metric cand.apply < metric c) :
    metric (cutBasedOptStep c candidates gain) ≤ metric c := by
  unfold cutBasedOptStep
  rcases h : selectBestCut candidates gain with ⟨gBest, _ | cand⟩
  · exact le_rfl
  · obtain ⟨hmem, hg, hpos, _⟩ := selectBestCut_some h
    exact le_of_lt (hsound cand hmem (hg.symm ▸ hpos))

/-- Single-candidate specialization of `cutBasedOptStep`: a sole candidate with positive gain is
applied immediately. -/
theorem cutBasedOptStep_singleton {σ : Signature} {n m : ℕ} {c : Circuit σ n m}
    (cand : CutCandidate σ c) (gain : CutCandidate σ c → ℕ) (hpos : 0 < gain cand) :
    cutBasedOptStep c [cand] gain = cand.apply := by
  simp [cutBasedOptStep, selectBestCut, hpos]

/-- Iterating a pass `pass : α → α` until convergence: if `pass x` either leaves `x` unchanged or
strictly decreases `metric x`, then iterating `pass` reaches a fixed point in at most `metric x`
rounds (justifying the "until convergence" loops of Figure 4). -/
theorem exists_converged_iterate {α : Type*} (pass : α → α) (metric : α → ℕ)
    (hdesc : ∀ x, pass x = x ∨ metric (pass x) < metric x) (x : α) :
    ∃ t ≤ metric x, pass (pass^[t] x) = pass^[t] x := by
  suffices h : ∀ k (x : α), metric x ≤ k → ∃ t ≤ k, pass (pass^[t] x) = pass^[t] x from
    h (metric x) x le_rfl
  intro k; induction k with
  | zero => intro x hx; exact (hdesc x).elim (fun h => ⟨0, le_rfl, h⟩) (fun h => by omega)
  | succ k ih =>
    intro x hx; rcases hdesc x with hfix | hlt
    · exact ⟨0, Nat.zero_le _, hfix⟩
    · obtain ⟨t, ht, hfix⟩ := ih (pass x) (by omega)
      exact ⟨t + 1, by omega, by simpa only [Function.iterate_succ_apply] using hfix⟩

end Papers.arxiv_2506_12883
