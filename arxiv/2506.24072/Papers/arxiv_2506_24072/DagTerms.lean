module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Ramanujam, Vaishnavi Sundararajan, S P
   Suresh, "Protocol insecurity with finitely many sessions and XOR", arXiv:2506.24072,
   https://arxiv.org/abs/2506.24072. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_24072.Subterms
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.FunProp

/-!
# Shared DAG Representation of Normalized Terms

This module defines the hash-consed DAG representation of finite sets of normalized terms over
`V = N = K = ℕ` (`zero = 0`, `keyToName = Function.Embedding.refl ℕ`), together with its binary
encoding `encDagNode`, total polynomial-time decoder `decoderDagNode`, semantic evaluation
`evalDag`, polynomial-time well-formedness check `dagWellFormedBool`, and standard-factor indicator
`hasStdFactor`. Subterm-reachability closure `downClosure` and canonical DAG construction
`dagOfTermSet` are provided in `Papers.arxiv_2506_24072.DagClosure`.

## Main definitions

* `Papers.arxiv_2506_24072.DagNode`, `encDagNode`, `decoderDagNode`: binary-encoded DAG nodes.
* `Papers.arxiv_2506_24072.evalDag`: topological evaluation of a DAG to `List (Term ℕ ℕ ℕ)`.
* `Papers.arxiv_2506_24072.DagWellFormed`, `dagWellFormedBool`: canonical hash-consed DAG
  well-formedness invariant and its polynomial-time Boolean decider.
* `Papers.arxiv_2506_24072.hasStdFactor`: indicator for membership in `stdFactors 0 (evalDag[j])`.

## Main results

* `Papers.arxiv_2506_24072.evalDag_nodup`, `isNormalized_evalDag`, `subterms_evalDag_subset`:
  hash-consing injectivity, normalization, and subterm closure of well-formed DAGs.
* `Papers.arxiv_2506_24072.hasStdFactor_eq_true_iff`: exact correspondence with `Term.stdFactors`.
-/

public section

namespace Papers.arxiv_2506_24072

open Turing.MultiTapeTM

/-- Canonical identity key-to-name embedding for concrete complexity encodings over `ℕ`. -/
abbrev idKey : ℕ ↪ ℕ := Function.Embedding.refl ℕ

@[simp] theorem idKey_apply (k : ℕ) : idKey k = k := rfl

/-- A single node in a topologically ordered term DAG over `V = N = K = ℕ`.
Tags encode the constructor:
* `0`: `Term.var arg1` (`arg2 = 0`, `factors = []`);
* `1`: `Term.name arg1` (`arg2 = 0`, `factors = []`);
* `2`: `Term.pk k`, where `arg1` is the DAG index of `Term.name k` (`arg2 = 0`, `factors = []`);
* `3`: `Term.pair (eval arg1) (eval arg2)` (`factors = []`);
* `4`: `Term.senc (eval arg1) (eval arg2)` (`factors = []`);
* `5`: `Term.aenc (eval arg1) k`, where `arg2` is the DAG index of `Term.pk k` (`factors = []`);
* `6`: `Term.nf 0 (.xor (factors.map eval))` (`arg1 = 0`, `arg2 = 0`, `factors` strictly increasing
  with length `≥ 2`, pointing to standard nonzero nodes). -/
@[ext] structure DagNode where
  /-- Constructor tag in `0..6`. -/
  tag : ℕ
  /-- First operand (atom identifier for tags `0,1`; child DAG index for tags `2..5`). -/
  arg1 : ℕ
  /-- Second operand (`0` for tags `0,1,2,6`; child DAG index for tags `3..5`). -/
  arg2 : ℕ
  /-- Strictly increasing list of standard nonzero factor indices (for `tag = 6`). -/
  factors : List ℕ
  deriving DecidableEq

/-- Default fallback node (`Term.name 0`) used for out-of-bounds list lookups. -/
@[expose] def defaultDagNode : DagNode := ⟨1, 0, 0, []⟩

/-- Binary encoding of `DagNode` as a framed 4-tuple of binary naturals and factor indices. -/
enc_structure encDagNode : DagNode where
  tag : encNat, arg1 : encNat, arg2 : encNat, factors : (encList encNat)

/-- Total polynomial-time decoder for `encDagNode`. -/
def decoderDagNode : Decoder encDagNode :=
  (Decoder.pair Decoder.nat
    (Decoder.pair Decoder.nat
      (Decoder.pair Decoder.nat (Decoder.list Decoder.nat)))).map
    (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩)
    (fun nd => (nd.tag, nd.arg1, nd.arg2, nd.factors))
    (fun nd => by cases nd; rfl)
    (fun p => by simp [encDagNode_apply, encDagNodeFields])

/-- Boolean test that a DAG node represents a standard nonzero term (`tag ≤ 5` and not `name 0`). -/
@[expose] def isStdNonZeroNode (nd : DagNode) : Bool :=
  decide (nd.tag ≤ 5) && !(decide (nd.tag = 1) && decide (nd.arg1 = 0))

theorem isStdNonZeroNode_eq_true_iff (nd : DagNode) :
    isStdNonZeroNode nd = true ↔ nd.tag ≤ 5 ∧ ¬ (nd.tag = 1 ∧ nd.arg1 = 0) := by
  simp [isStdNonZeroNode]; tauto

/-- Boolean test that a list of natural numbers is strictly increasing. -/
@[expose] def strictlyIncreasingBool (l : List ℕ) : Bool :=
  (l.zip l.tail).all (fun p => decide (p.1 < p.2))

theorem strictlyIncreasingBool_eq_true_iff (l : List ℕ) :
    strictlyIncreasingBool l = true ↔ l.Pairwise (· < ·) := by
  induction l with
  | nil => simp [strictlyIncreasingBool]
  | cons a as ih =>
    cases as with
    | nil => simp [strictlyIncreasingBool]
    | cons b bs =>
      simp only [strictlyIncreasingBool, List.tail_cons, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
      constructor
      · rintro ⟨hab, hrest⟩
        have hpw : (b :: bs).Pairwise (· < ·) := ih.mp hrest
        refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hpw⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hab
        · exact lt_trans hab ((List.pairwise_cons.mp hpw).1 x hx')
      · intro hpw
        rcases List.pairwise_cons.mp hpw with ⟨ha, hbs⟩
        exact ⟨ha b List.mem_cons_self, ih.mpr hbs⟩

/-- Boolean check that node `i` in `nodes` is structurally well-formed with all children `< i`. -/
@[expose] def nodeWellFormedBool (nodes : List DagNode) (i : ℕ) : Bool :=
  let nd := nodes.getD i defaultDagNode
  if nd.tag == 0 then
    decide (nd.arg2 = 0) && nd.factors.isEmpty
  else if nd.tag == 1 then
    decide (nd.arg2 = 0) && nd.factors.isEmpty
  else if nd.tag == 2 then
    decide (nd.arg1 < i) &&
    decide ((nodes.getD nd.arg1 defaultDagNode).tag = 1) &&
    decide (nd.arg2 = 0) && nd.factors.isEmpty
  else if nd.tag == 3 then
    decide (nd.arg1 < i) && decide (nd.arg2 < i) && nd.factors.isEmpty
  else if nd.tag == 4 then
    decide (nd.arg1 < i) && decide (nd.arg2 < i) && nd.factors.isEmpty
  else if nd.tag == 5 then
    decide (nd.arg1 < i) && decide (nd.arg2 < i) &&
    decide ((nodes.getD nd.arg2 defaultDagNode).tag = 2) && nd.factors.isEmpty
  else if nd.tag == 6 then
    decide (nd.arg1 = 0) && decide (nd.arg2 = 0) &&
    decide (2 ≤ nd.factors.length) &&
    strictlyIncreasingBool nd.factors &&
    nd.factors.all (fun f => decide (f < i) && isStdNonZeroNode (nodes.getD f defaultDagNode))
  else false

/-- Boolean check for a canonical hash-consed, topologically ordered, subterm-closed DAG. -/
@[expose] def dagWellFormedBool (nodes : List DagNode) : Bool :=
  (List.range nodes.length).all (fun i =>
    nodeWellFormedBool nodes i &&
    (List.range i).all (fun j =>
      decide (nodes.getD j defaultDagNode ≠ nodes.getD i defaultDagNode)))

/-- Canonical hash-consed DAG well-formedness predicate. -/
@[expose] def DagWellFormed (nodes : List DagNode) : Prop :=
  dagWellFormedBool nodes = true

theorem dagWellFormed_iff_bool (nodes : List DagNode) :
    DagWellFormed nodes ↔ dagWellFormedBool nodes = true := Iff.rfl

theorem dagWellFormed_iff (nodes : List DagNode) :
    DagWellFormed nodes ↔
      ∀ i < nodes.length,
        nodeWellFormedBool nodes i = true ∧
        ∀ j < i, nodes.getD j defaultDagNode ≠ nodes.getD i defaultDagNode := by
  simp [DagWellFormed, dagWellFormedBool]

theorem nodeWellFormedBool_eq (nodes : List DagNode) (i : ℕ) :
    nodeWellFormedBool nodes i =
      let nd := nodes.getD i defaultDagNode
      if nd.tag == 0 then
        decide (nd.arg2 = 0) && nd.factors.isEmpty
      else if nd.tag == 1 then
        decide (nd.arg2 = 0) && nd.factors.isEmpty
      else if nd.tag == 2 then
        decide (nd.arg1 < i) &&
        decide ((nodes.getD nd.arg1 defaultDagNode).tag = 1) &&
        decide (nd.arg2 = 0) && nd.factors.isEmpty
      else if nd.tag == 3 then
        decide (nd.arg1 < i) && decide (nd.arg2 < i) && nd.factors.isEmpty
      else if nd.tag == 4 then
        decide (nd.arg1 < i) && decide (nd.arg2 < i) && nd.factors.isEmpty
      else if nd.tag == 5 then
        decide (nd.arg1 < i) && decide (nd.arg2 < i) &&
        decide ((nodes.getD nd.arg2 defaultDagNode).tag = 2) && nd.factors.isEmpty
      else if nd.tag == 6 then
        decide (nd.arg1 = 0) && decide (nd.arg2 = 0) &&
        decide (2 ≤ nd.factors.length) &&
        strictlyIncreasingBool nd.factors &&
        nd.factors.all (fun f => decide (f < i) && isStdNonZeroNode (nodes.getD f defaultDagNode))
      else false := rfl

/-! ### Semantic evaluation `evalDag` -/

/-- Evaluate a single DAG node given the evaluated terms for all earlier indices `< i`. -/
def evalNode (prev : List (Term ℕ ℕ ℕ)) (nd : DagNode) : Term ℕ ℕ ℕ :=
  if nd.tag = 0 then .var nd.arg1
  else if nd.tag = 1 then .name nd.arg1
  else if nd.tag = 2 then
    match prev.getD nd.arg1 (.name 0) with
    | .name k => .pk k
    | _ => .name 0
  else if nd.tag = 3 then
    .pair (prev.getD nd.arg1 (.name 0)) (prev.getD nd.arg2 (.name 0))
  else if nd.tag = 4 then
    .senc (prev.getD nd.arg1 (.name 0)) (prev.getD nd.arg2 (.name 0))
  else if nd.tag = 5 then
    match prev.getD nd.arg2 (.name 0) with
    | .pk k => .aenc (prev.getD nd.arg1 (.name 0)) k
    | _ => .name 0
  else if nd.tag = 6 then
    Term.nf 0 (.xor (nd.factors.map (fun i => prev.getD i (.name 0))))
  else .name 0

private def evalDagGo : List (Term ℕ ℕ ℕ) → List DagNode → List (Term ℕ ℕ ℕ)
  | acc, [] => acc
  | acc, nd :: rest => evalDagGo (acc ++ [evalNode acc nd]) rest

/-- Evaluate a topologically ordered DAG to its list of terms `evalDag nodes`. -/
def evalDag (nodes : List DagNode) : List (Term ℕ ℕ ℕ) :=
  evalDagGo [] nodes

private theorem evalDagGo_length (acc : List (Term ℕ ℕ ℕ)) (nodes : List DagNode) :
    (evalDagGo acc nodes).length = acc.length + nodes.length := by
  induction nodes generalizing acc with
  | nil => simp [evalDagGo]
  | cons nd rest ih =>
    simp only [evalDagGo, ih, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem evalDagGo_take_prefix (acc : List (Term ℕ ℕ ℕ)) (nodes : List DagNode) :
    (evalDagGo acc nodes).take acc.length = acc := by
  induction nodes generalizing acc with
  | nil => simp [evalDagGo]
  | cons nd rest ih =>
    simp only [evalDagGo]
    have h1 := ih (acc ++ [evalNode acc nd])
    have hlen : (acc ++ [evalNode acc nd]).length = acc.length + 1 := by simp
    have h2 : (evalDagGo (acc ++ [evalNode acc nd]) rest).take acc.length =
        ((evalDagGo (acc ++ [evalNode acc nd]) rest).take
          (acc ++ [evalNode acc nd]).length).take acc.length := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [h2, h1, List.take_left]

private theorem evalDagGo_getElem_of_lt (acc : List (Term ℕ ℕ ℕ)) (nodes : List DagNode)
    {i : ℕ} (hi : i < acc.length) :
    (evalDagGo acc nodes)[i]'(by rw [evalDagGo_length]; omega) = acc[i] := by
  have htake := evalDagGo_take_prefix acc nodes
  have h1 : ((evalDagGo acc nodes).take acc.length)[i]'(by rw [htake]; exact hi) = acc[i] := by
    simp [htake]
  simpa [List.getElem_take] using h1

private theorem evalDagGo_getElem_add (acc : List (Term ℕ ℕ ℕ)) (nodes : List DagNode)
    {k : ℕ} (hk : k < nodes.length) :
    (evalDagGo acc nodes)[acc.length + k]'(by rw [evalDagGo_length]; omega) =
      evalNode ((evalDagGo acc nodes).take (acc.length + k)) nodes[k] := by
  induction nodes generalizing acc k with
  | nil => cases hk
  | cons nd rest ih =>
    cases k with
    | zero =>
      simp only [evalDagGo, Nat.add_zero, List.getElem_cons_zero]
      have hlen : acc.length < (acc ++ [evalNode acc nd]).length := by simp
      rw [evalDagGo_getElem_of_lt (acc ++ [evalNode acc nd]) rest hlen]
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton]
      have htake : (evalDagGo (acc ++ [evalNode acc nd]) rest).take acc.length = acc := by
        have h1 := evalDagGo_take_prefix (acc ++ [evalNode acc nd]) rest
        have h2 : (evalDagGo (acc ++ [evalNode acc nd]) rest).take acc.length =
            ((evalDagGo (acc ++ [evalNode acc nd]) rest).take
              (acc ++ [evalNode acc nd]).length).take acc.length := by
          rw [List.take_take, Nat.min_eq_left (by simp)]
        rw [h2, h1, List.take_left]
      rw [htake]
    | succ k' =>
      simp only [evalDagGo, List.getElem_cons_succ]
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      have h1 := ih (acc ++ [evalNode acc nd]) hk'
      have heq : (acc ++ [evalNode acc nd]).length + k' = acc.length + (k' + 1) := by
        simp; omega
      simpa only [heq] using h1

@[simp] theorem evalDag_length (nodes : List DagNode) :
    (evalDag nodes).length = nodes.length := by
  simpa [evalDag] using evalDagGo_length [] nodes

theorem evalDag_getElem (nodes : List DagNode) {i : ℕ} (hi : i < nodes.length) :
    (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) =
      evalNode ((evalDag nodes).take i) nodes[i] := by
  simpa [evalDag] using evalDagGo_getElem_add [] nodes hi

theorem evalDag_getD_eq_getElem (nodes : List DagNode) {i : ℕ} (hi : i < nodes.length) :
    (evalDag nodes).getD i (.name 0) = (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [evalDag_length]; exact hi),
    Option.getD_some]

private theorem take_getD_eq_getD {α : Type*} (l : List α) (d : α) {i j : ℕ} (hji : j < i) :
    (l.take i).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hji]

/-! ### Structural properties of `DagWellFormed` -/

theorem dagWellFormed_nodup {nodes : List DagNode} (hwf : DagWellFormed nodes) :
    nodes.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  simp only [Fin.mk.injEq]
  by_contra hne
  have hchk : ∀ a < nodes.length, ∀ b < a,
      nodes.getD b defaultDagNode ≠ nodes.getD a defaultDagNode := by
    intro a ha b hb
    have h1 := (List.all_eq_true.mp hwf) a (List.mem_range.mpr ha)
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    have h2 := h1.2 b (List.mem_range.mpr hb)
    exact of_decide_eq_true h2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h := hchk j hj i hlt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some] at h
    exact h hij
  · have h := hchk i hi j hgt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some] at h
    exact h hij.symm

theorem dagWellFormed_node {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {i : ℕ} (hi : i < nodes.length) : nodeWellFormedBool nodes i = true := by
  have h1 := (List.all_eq_true.mp hwf) i (List.mem_range.mpr hi)
  exact (Bool.and_eq_true _ _).mp h1 |>.1

theorem evalDag_getElem_eq_var {nodes : List DagNode} {i : ℕ} (hi : i < nodes.length)
    (htag : nodes[i].tag = 0) :
    (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) = .var nodes[i].arg1 := by
  rw [evalDag_getElem nodes hi, evalNode]; simp [htag]

theorem evalDag_getElem_eq_name {nodes : List DagNode} {i : ℕ} (hi : i < nodes.length)
    (htag : nodes[i].tag = 1) :
    (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) = .name nodes[i].arg1 := by
  rw [evalDag_getElem nodes hi, evalNode]; simp [htag]

theorem evalDag_getElem_eq_pk {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {i : ℕ} (hi : i < nodes.length) (htag : nodes[i].tag = 2) :
    ∃ h1 : nodes[i].arg1 < i,
      nodes[nodes[i].arg1].tag = 1 ∧
      (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) =
        .pk nodes[nodes[i].arg1].arg1 := by
  have hnw := dagWellFormed_node hwf hi
  simp only [nodeWellFormedBool, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, htag, beq_iff_eq, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff,
    Bool.and_eq_true, decide_eq_true_eq] at hnw
  have hlt : nodes[i].arg1 < i := hnw.1.1.1
  have hlt' : nodes[i].arg1 < nodes.length := lt_trans hlt hi
  have ht1 : nodes[nodes[i].arg1].tag = 1 := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt'] using hnw.1.1.2
  refine ⟨hlt, ht1, ?_⟩
  rw [evalDag_getElem nodes hi, evalNode]
  simp only [htag, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
  rw [take_getD_eq_getD _ _ hlt, evalDag_getD_eq_getElem nodes hlt',
    evalDag_getElem_eq_name hlt' ht1]

theorem evalDag_getElem_eq_pair {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {i : ℕ} (hi : i < nodes.length) (htag : nodes[i].tag = 3) :
    ∃ (h1 : nodes[i].arg1 < i) (h2 : nodes[i].arg2 < i),
      (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) =
        .pair ((evalDag nodes)[nodes[i].arg1]'(by rw [evalDag_length]; omega))
          ((evalDag nodes)[nodes[i].arg2]'(by rw [evalDag_length]; omega)) := by
  have hnw := dagWellFormed_node hwf hi
  simp only [nodeWellFormedBool, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, htag, beq_iff_eq, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff,
    Bool.and_eq_true, decide_eq_true_eq] at hnw
  refine ⟨hnw.1.1, hnw.1.2, ?_⟩
  rw [evalDag_getElem nodes hi, evalNode]
  simp only [htag, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
  rw [take_getD_eq_getD _ _ hnw.1.1, take_getD_eq_getD _ _ hnw.1.2,
    evalDag_getD_eq_getElem nodes (lt_trans hnw.1.1 hi),
    evalDag_getD_eq_getElem nodes (lt_trans hnw.1.2 hi)]

theorem evalDag_getElem_eq_senc {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {i : ℕ} (hi : i < nodes.length) (htag : nodes[i].tag = 4) :
    ∃ (h1 : nodes[i].arg1 < i) (h2 : nodes[i].arg2 < i),
      (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) =
        .senc ((evalDag nodes)[nodes[i].arg1]'(by rw [evalDag_length]; omega))
          ((evalDag nodes)[nodes[i].arg2]'(by rw [evalDag_length]; omega)) := by
  have hnw := dagWellFormed_node hwf hi
  simp only [nodeWellFormedBool, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, htag, beq_iff_eq, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff,
    Bool.and_eq_true, decide_eq_true_eq] at hnw
  refine ⟨hnw.1.1, hnw.1.2, ?_⟩
  rw [evalDag_getElem nodes hi, evalNode]
  simp only [htag, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
  rw [take_getD_eq_getD _ _ hnw.1.1, take_getD_eq_getD _ _ hnw.1.2,
    evalDag_getD_eq_getElem nodes (lt_trans hnw.1.1 hi),
    evalDag_getD_eq_getElem nodes (lt_trans hnw.1.2 hi)]

theorem evalDag_getElem_eq_aenc {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {i : ℕ} (hi : i < nodes.length) (htag : nodes[i].tag = 5) :
    ∃ (h1 : nodes[i].arg1 < i) (h2 : nodes[i].arg2 < i),
      nodes[nodes[i].arg2].tag = 2 ∧
      ∃ hk : nodes[nodes[i].arg2].arg1 < nodes[i].arg2,
        nodes[nodes[nodes[i].arg2].arg1].tag = 1 ∧
        (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) =
          .aenc ((evalDag nodes)[nodes[i].arg1]'(by rw [evalDag_length]; omega))
            nodes[nodes[nodes[i].arg2].arg1].arg1 := by
  have hnw := dagWellFormed_node hwf hi
  simp only [nodeWellFormedBool, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, htag, beq_iff_eq, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff,
    Bool.and_eq_true, decide_eq_true_eq] at hnw
  have h1 : nodes[i].arg1 < i := hnw.1.1.1
  have h2 : nodes[i].arg2 < i := hnw.1.1.2
  have h2len : nodes[i].arg2 < nodes.length := lt_trans h2 hi
  have ht2 : nodes[nodes[i].arg2].tag = 2 := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2len] using hnw.1.2
  rcases evalDag_getElem_eq_pk hwf h2len ht2 with ⟨hk, htk, hpk⟩
  refine ⟨h1, h2, ht2, hk, htk, ?_⟩
  rw [evalDag_getElem nodes hi, evalNode]
  simp only [htag, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
  rw [take_getD_eq_getD _ _ h1, take_getD_eq_getD _ _ h2,
    evalDag_getD_eq_getElem nodes (lt_trans h1 hi),
    evalDag_getD_eq_getElem nodes h2len, hpk]

theorem evalDag_getElem_eq_xor {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {i : ℕ} (hi : i < nodes.length) (htag : nodes[i].tag = 6) :
    2 ≤ nodes[i].factors.length ∧
    nodes[i].factors.Pairwise (· < ·) ∧
    (∀ f ∈ nodes[i].factors, f < i ∧ isStdNonZeroNode (nodes.getD f defaultDagNode) = true) ∧
    (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) =
      Term.nf 0 (.xor (nodes[i].factors.map (fun f => (evalDag nodes).getD f (.name 0)))) := by
  have hnw := dagWellFormed_node hwf hi
  simp only [nodeWellFormedBool, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, htag, beq_iff_eq, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hnw
  have hpw := (strictlyIncreasingBool_eq_true_iff _).mp hnw.1.2
  refine ⟨hnw.1.1.2, hpw, hnw.2, ?_⟩
  rw [evalDag_getElem nodes hi, evalNode]
  simp only [htag, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
  congr 2
  exact List.map_congr_left (fun f hf => take_getD_eq_getD _ _ (hnw.2 f hf).1)

theorem dagWellFormed_tag_le {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {i : ℕ} (hi : i < nodes.length) : nodes[i].tag ≤ 6 := by
  have hnw := dagWellFormed_node hwf hi
  by_contra hgt
  have h : 7 ≤ nodes[i].tag := by omega
  simp only [nodeWellFormedBool, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, beq_iff_eq] at hnw
  split_ifs at hnw <;> omega

/-- Every term in a well-formed DAG is normalized. -/
theorem isNormalized_evalDag {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {i : ℕ} (hi : i < nodes.length) :
    Term.IsNormalized 0 ((evalDag nodes)[i]'(by rw [evalDag_length]; exact hi)) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hle := dagWellFormed_tag_le hwf hi
    have hcases : nodes[i].tag = 0 ∨ nodes[i].tag = 1 ∨ nodes[i].tag = 2 ∨ nodes[i].tag = 3 ∨
        nodes[i].tag = 4 ∨ nodes[i].tag = 5 ∨ nodes[i].tag = 6 := by omega
    rcases hcases with ht | ht | ht | ht | ht | ht | ht
    · rw [evalDag_getElem_eq_var hi ht]; exact Term.isNormalized_var 0 _
    · rw [evalDag_getElem_eq_name hi ht]; exact Term.isNormalized_name 0 _
    · rcases evalDag_getElem_eq_pk hwf hi ht with ⟨_, _, heq⟩
      rw [heq]; exact Term.isNormalized_pk 0 _
    · rcases evalDag_getElem_eq_pair hwf hi ht with ⟨h1, h2, heq⟩
      rw [heq]
      change Term.nf 0 _ = _
      rw [Term.nf_pair, (ih _ h1 (lt_trans h1 hi)).nf_eq, (ih _ h2 (lt_trans h2 hi)).nf_eq]
    · rcases evalDag_getElem_eq_senc hwf hi ht with ⟨h1, h2, heq⟩
      rw [heq]
      change Term.nf 0 _ = _
      rw [Term.nf_senc, (ih _ h1 (lt_trans h1 hi)).nf_eq, (ih _ h2 (lt_trans h2 hi)).nf_eq]
    · rcases evalDag_getElem_eq_aenc hwf hi ht with ⟨h1, _, _, _, _, heq⟩
      rw [heq]
      change Term.nf 0 _ = _
      rw [Term.nf_aenc, (ih _ h1 (lt_trans h1 hi)).nf_eq]
    · rcases evalDag_getElem_eq_xor hwf hi ht with ⟨_, _, _, heq⟩
      rw [heq]; exact Term.isNormalized_nf 0 _

/-- Constructor tag of `evalDag[i]` matches `nodes[i].tag` for tags `0..5`. -/
theorem evalDag_isStandard_of_tag_le {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {i : ℕ} (hi : i < nodes.length) (hle : nodes[i].tag ≤ 5) :
    ((evalDag nodes)[i]'(by rw [evalDag_length]; exact hi)).IsStandard := by
  have hcases : nodes[i].tag = 0 ∨ nodes[i].tag = 1 ∨ nodes[i].tag = 2 ∨ nodes[i].tag = 3 ∨
      nodes[i].tag = 4 ∨ nodes[i].tag = 5 := by omega
  rcases hcases with ht | ht | ht | ht | ht | ht
  · rw [evalDag_getElem_eq_var hi ht]; trivial
  · rw [evalDag_getElem_eq_name hi ht]; trivial
  · rcases evalDag_getElem_eq_pk hwf hi ht with ⟨_, _, heq⟩; rw [heq]; trivial
  · rcases evalDag_getElem_eq_pair hwf hi ht with ⟨_, _, heq⟩; rw [heq]; trivial
  · rcases evalDag_getElem_eq_senc hwf hi ht with ⟨_, _, heq⟩; rw [heq]; trivial
  · rcases evalDag_getElem_eq_aenc hwf hi ht with ⟨_, _, _, _, _, heq⟩; rw [heq]; trivial

theorem evalDag_ne_zero_of_isStdNonZero {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {i : ℕ} (hi : i < nodes.length) (hstd : isStdNonZeroNode nodes[i] = true) :
    ((evalDag nodes)[i]'(by rw [evalDag_length]; exact hi)).IsStandard ∧
      (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) ≠ .name 0 := by
  simp only [isStdNonZeroNode, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at hstd
  refine ⟨evalDag_isStandard_of_tag_le hwf hi hstd.1, ?_⟩
  have hcases : nodes[i].tag = 0 ∨ nodes[i].tag = 1 ∨ nodes[i].tag = 2 ∨ nodes[i].tag = 3 ∨
      nodes[i].tag = 4 ∨ nodes[i].tag = 5 := by omega
  rcases hcases with ht | ht | ht | ht | ht | ht
  · rw [evalDag_getElem_eq_var hi ht]; simp
  · rw [evalDag_getElem_eq_name hi ht]
    rcases hstd.2 with h1 | h2
    · exact absurd ht h1
    · simp [h2]
  · rcases evalDag_getElem_eq_pk hwf hi ht with ⟨_, _, heq⟩; rw [heq]; simp
  · rcases evalDag_getElem_eq_pair hwf hi ht with ⟨_, _, heq⟩; rw [heq]; simp
  · rcases evalDag_getElem_eq_senc hwf hi ht with ⟨_, _, heq⟩; rw [heq]; simp
  · rcases evalDag_getElem_eq_aenc hwf hi ht with ⟨_, _, _, _, _, heq⟩; rw [heq]; simp

private theorem dagNode_zero_fields {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {i : ℕ} (hi : i < nodes.length) :
    (nodes[i].tag = 0 → nodes[i].arg2 = 0 ∧ nodes[i].factors = []) ∧
    (nodes[i].tag = 1 → nodes[i].arg2 = 0 ∧ nodes[i].factors = []) ∧
    (nodes[i].tag = 2 → nodes[i].arg2 = 0 ∧ nodes[i].factors = []) ∧
    (nodes[i].tag = 3 → nodes[i].factors = []) ∧
    (nodes[i].tag = 4 → nodes[i].factors = []) ∧
    (nodes[i].tag = 5 → nodes[i].factors = []) ∧
    (nodes[i].tag = 6 → nodes[i].arg1 = 0 ∧ nodes[i].arg2 = 0) := by
  have hnw := dagWellFormed_node hwf hi
  simp only [nodeWellFormedBool, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, beq_iff_eq] at hnw
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [h, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hnw
    exact hnw
  · simp only [h, Nat.one_ne_zero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.isEmpty_iff] at hnw
    exact hnw
  · simp only [h, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, List.isEmpty_iff] at hnw
    exact ⟨hnw.1.2, hnw.2⟩
  · simp only [h, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true,
      List.isEmpty_iff] at hnw
    exact hnw.2
  · simp only [h, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true,
      List.isEmpty_iff] at hnw
    exact hnw.2
  · simp only [h, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true,
      List.isEmpty_iff] at hnw
    exact hnw.2
  · simp only [h, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at hnw
    exact ⟨hnw.1.1.1.1, hnw.1.1.1.2⟩

private theorem evalDag_xor_of_lt_inj {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {i : ℕ} (hi : i < nodes.length) (ht6 : nodes[i].tag = 6)
    (hinj : ∀ a b (ha : a < nodes.length) (hb : b < nodes.length), a < i → b < i →
      (evalDag nodes)[a]'(by rw [evalDag_length]; exact ha) =
        (evalDag nodes)[b]'(by rw [evalDag_length]; exact hb) → a = b) :
    ¬ ((evalDag nodes)[i]'(by rw [evalDag_length]; exact hi)).IsStandard ∧
    Term.stdFactors 0 ((evalDag nodes)[i]'(by rw [evalDag_length]; exact hi)) =
      (nodes[i].factors.map (fun f => (evalDag nodes).getD f (.name 0))).toFinset := by
  rcases evalDag_getElem_eq_xor hwf hi ht6 with ⟨hlen, hpw, hall, heq⟩
  have hnd_f : nodes[i].factors.Nodup := hpw.imp (fun h => ne_of_lt h)
  have hmap_nd : (nodes[i].factors.map (fun f => (evalDag nodes).getD f (.name 0))).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) hnd_f
    have hal := (hall a ha).1
    have hbl := (hall b hb).1
    rw [evalDag_getD_eq_getElem nodes (lt_trans hal hi),
      evalDag_getD_eq_getElem nodes (lt_trans hbl hi)] at hab
    exact hinj a b (lt_trans hal hi) (lt_trans hbl hi) hal hbl hab
  have hmap_spec : ∀ u ∈ nodes[i].factors.map (fun f => (evalDag nodes).getD f (.name 0)),
      u.IsStandard ∧ u ≠ .name 0 ∧ Term.IsNormalized 0 u := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨f, hf, rfl⟩
    have hfl := (hall f hf).1
    have hflen := lt_trans hfl hi
    rw [evalDag_getD_eq_getElem nodes hflen]
    have hstd_nd : isStdNonZeroNode nodes[f] = true := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hflen] using (hall f hf).2
    have hsn := evalDag_ne_zero_of_isStdNonZero hwf hflen hstd_nd
    exact ⟨hsn.1, hsn.2, isNormalized_evalDag hwf hflen⟩
  have hsf : Term.stdFactors 0 ((evalDag nodes)[i]'(by rw [evalDag_length]; exact hi)) =
      (nodes[i].factors.map (fun f => (evalDag nodes).getD f (.name 0))).toFinset := by
    rw [heq, Term.stdFactors_nf_xor, Term.nfXorSet_of_nodup_standard hmap_nd hmap_spec]
  refine ⟨?_, hsf⟩
  intro hstd
  have hcard : 2 ≤ (Term.stdFactors 0
      ((evalDag nodes)[i]'(by rw [evalDag_length]; exact hi))).card := by
    rw [hsf, List.toFinset_card_of_nodup hmap_nd, List.length_map]; exact hlen
  by_cases hz : (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) = .name 0
  · rw [hz, Term.stdFactors_name_zero] at hcard; simp at hcard
  · rw [Term.stdFactors_of_standard_ne_zero hstd hz] at hcard; simp at hcard

private theorem evalDag_factors_eq_of_sf {nodes : List DagNode}
    {fs₁ fs₂ : List ℕ} (hpw1 : fs₁.Pairwise (· < ·)) (hpw2 : fs₂.Pairwise (· < ·))
    (hb1 : ∀ f ∈ fs₁, f < nodes.length) (hb2 : ∀ f ∈ fs₂, f < nodes.length)
    (hinj : ∀ a, ∀ ha : a ∈ fs₁, ∀ b, ∀ hb : b ∈ fs₂,
      (evalDag nodes)[a]'(by rw [evalDag_length]; exact hb1 a ha) =
        (evalDag nodes)[b]'(by rw [evalDag_length]; exact hb2 b hb) → a = b)
    (hsf : (fs₁.map (fun f => (evalDag nodes).getD f (.name 0))).toFinset =
      (fs₂.map (fun f => (evalDag nodes).getD f (.name 0))).toFinset) :
    fs₁ = fs₂ := by
  have hperm : fs₁.Perm fs₂ := by
    refine (List.perm_ext_iff_of_nodup (hpw1.imp (fun h => ne_of_lt h))
      (hpw2.imp (fun h => ne_of_lt h))).mpr ?_
    intro f
    constructor
    · intro hf1
      have hmem : (evalDag nodes).getD f (.name 0) ∈
          (fs₂.map (fun g => (evalDag nodes).getD g (.name 0))).toFinset := by
        rw [← hsf, List.mem_toFinset]; exact List.mem_map_of_mem hf1
      rw [List.mem_toFinset, List.mem_map] at hmem
      rcases hmem with ⟨g, hg2, hgf⟩
      rw [evalDag_getD_eq_getElem nodes (hb2 g hg2),
        evalDag_getD_eq_getElem nodes (hb1 f hf1)] at hgf
      exact (hinj f hf1 g hg2 hgf.symm) ▸ hg2
    · intro hf2
      have hmem : (evalDag nodes).getD f (.name 0) ∈
          (fs₁.map (fun g => (evalDag nodes).getD g (.name 0))).toFinset := by
        rw [hsf, List.mem_toFinset]; exact List.mem_map_of_mem hf2
      rw [List.mem_toFinset, List.mem_map] at hmem
      rcases hmem with ⟨g, hg1, hgf⟩
      rw [evalDag_getD_eq_getElem nodes (hb1 g hg1),
        evalDag_getD_eq_getElem nodes (hb2 f hf2)] at hgf
      exact (hinj g hg1 f hf2 hgf) ▸ hg1
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (hpw1.imp (fun h => le_of_lt h)) (hpw2.imp (fun h => le_of_lt h))

private theorem evalDag_ctorTag_of_lt_inj {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {k : ℕ} (hk : k < nodes.length)
    (hinj : ∀ a b (ha : a < nodes.length) (hb : b < nodes.length), a < k → b < k →
      (evalDag nodes)[a]'(by rw [evalDag_length]; exact ha) =
        (evalDag nodes)[b]'(by rw [evalDag_length]; exact hb) → a = b) :
    ((evalDag nodes)[k]'(by rw [evalDag_length]; exact hk)).ctorTag = nodes[k].tag := by
  have hle := dagWellFormed_tag_le hwf hk
  have hc : nodes[k].tag = 0 ∨ nodes[k].tag = 1 ∨ nodes[k].tag = 2 ∨ nodes[k].tag = 3 ∨
      nodes[k].tag = 4 ∨ nodes[k].tag = 5 ∨ nodes[k].tag = 6 := by omega
  rcases hc with ht | ht | ht | ht | ht | ht | ht
  · rw [evalDag_getElem_eq_var hk ht, ht]; rfl
  · rw [evalDag_getElem_eq_name hk ht, ht]; rfl
  · rcases evalDag_getElem_eq_pk hwf hk ht with ⟨_, _, h⟩; rw [h, ht]; rfl
  · rcases evalDag_getElem_eq_pair hwf hk ht with ⟨_, _, h⟩; rw [h, ht]; rfl
  · rcases evalDag_getElem_eq_senc hwf hk ht with ⟨_, _, h⟩; rw [h, ht]; rfl
  · rcases evalDag_getElem_eq_aenc hwf hk ht with ⟨_, _, _, _, _, h⟩; rw [h, ht]; rfl
  · have hns := (evalDag_xor_of_lt_inj hwf hk ht hinj).1
    cases hte : (evalDag nodes)[k]'(by rw [evalDag_length]; exact hk) with
    | xor _ => rw [ht]; rfl
    | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
      rw [hte] at hns; exact absurd trivial hns

private theorem evalDag_inj_step {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {m i j : ℕ} (hi : i < nodes.length) (hj : j < nodes.length) (hmax : max i j ≤ m)
    (ih : ∀ a b (ha : a < nodes.length) (hb : b < nodes.length), max a b < m →
      (evalDag nodes)[a]'(by rw [evalDag_length]; exact ha) =
        (evalDag nodes)[b]'(by rw [evalDag_length]; exact hb) → a = b)
    (heq : (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) =
      (evalDag nodes)[j]'(by rw [evalDag_length]; exact hj)) : i = j := by
  have hlt_i : ∀ a b (ha : a < nodes.length) (hb : b < nodes.length), a < i → b < i →
      (evalDag nodes)[a]'(by rw [evalDag_length]; exact ha) =
        (evalDag nodes)[b]'(by rw [evalDag_length]; exact hb) → a = b :=
    fun a b ha hb hai hbi => ih a b ha hb (by have := max_lt hai hbi; omega)
  have hlt_j : ∀ a b (ha : a < nodes.length) (hb : b < nodes.length), a < j → b < j →
      (evalDag nodes)[a]'(by rw [evalDag_length]; exact ha) =
        (evalDag nodes)[b]'(by rw [evalDag_length]; exact hb) → a = b :=
    fun a b ha hb haj hbj => ih a b ha hb (by have := max_lt haj hbj; omega)
  have htag_eq : nodes[i].tag = nodes[j].tag := by
    rw [← evalDag_ctorTag_of_lt_inj hwf hi hlt_i, ← evalDag_ctorTag_of_lt_inj hwf hj hlt_j, heq]
  have hnd := List.nodup_iff_injective_getElem.mp (dagWellFormed_nodup hwf)
  suffices hnode : nodes[i] = nodes[j] by
    simpa using hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hnode
  have hle := dagWellFormed_tag_le hwf hi
  have hcases : nodes[i].tag = 0 ∨ nodes[i].tag = 1 ∨ nodes[i].tag = 2 ∨ nodes[i].tag = 3 ∨
      nodes[i].tag = 4 ∨ nodes[i].tag = 5 ∨ nodes[i].tag = 6 := by omega
  have hzf_i := dagNode_zero_fields hwf hi
  have hzf_j := dagNode_zero_fields hwf hj
  rcases hcases with ht | ht | ht | ht | ht | ht | ht
  · have htj : nodes[j].tag = 0 := htag_eq.symm.trans ht
    rw [evalDag_getElem_eq_var hi ht, evalDag_getElem_eq_var hj htj, Term.var.injEq] at heq
    exact DagNode.ext htag_eq heq ((hzf_i.1 ht).1.trans (hzf_j.1 htj).1.symm)
      ((hzf_i.1 ht).2.trans (hzf_j.1 htj).2.symm)
  · have htj : nodes[j].tag = 1 := htag_eq.symm.trans ht
    rw [evalDag_getElem_eq_name hi ht, evalDag_getElem_eq_name hj htj, Term.name.injEq] at heq
    exact DagNode.ext htag_eq heq ((hzf_i.2.1 ht).1.trans (hzf_j.2.1 htj).1.symm)
      ((hzf_i.2.1 ht).2.trans (hzf_j.2.1 htj).2.symm)
  · have htj : nodes[j].tag = 2 := htag_eq.symm.trans ht
    rcases evalDag_getElem_eq_pk hwf hi ht with ⟨h1i, ht1i, hpi⟩
    rcases evalDag_getElem_eq_pk hwf hj htj with ⟨h1j, ht1j, hpj⟩
    rw [hpi, hpj, Term.pk.injEq] at heq
    have ha1 : nodes[i].arg1 = nodes[j].arg1 := by
      refine ih _ _ (lt_trans h1i hi) (lt_trans h1j hj)
        (by have := max_lt_max h1i h1j; omega) ?_
      rw [evalDag_getElem_eq_name (lt_trans h1i hi) ht1i,
        evalDag_getElem_eq_name (lt_trans h1j hj) ht1j, heq]
    exact DagNode.ext htag_eq ha1 ((hzf_i.2.2.1 ht).1.trans (hzf_j.2.2.1 htj).1.symm)
      ((hzf_i.2.2.1 ht).2.trans (hzf_j.2.2.1 htj).2.symm)
  · have htj : nodes[j].tag = 3 := htag_eq.symm.trans ht
    rcases evalDag_getElem_eq_pair hwf hi ht with ⟨h1i, h2i, hpi⟩
    rcases evalDag_getElem_eq_pair hwf hj htj with ⟨h1j, h2j, hpj⟩
    rw [hpi, hpj, Term.pair.injEq] at heq
    have ha1 := ih _ _ (lt_trans h1i hi) (lt_trans h1j hj)
      (by have := max_lt_max h1i h1j; omega) heq.1
    have ha2 := ih _ _ (lt_trans h2i hi) (lt_trans h2j hj)
      (by have := max_lt_max h2i h2j; omega) heq.2
    exact DagNode.ext htag_eq ha1 ha2 ((hzf_i.2.2.2.1 ht).trans (hzf_j.2.2.2.1 htj).symm)
  · have htj : nodes[j].tag = 4 := htag_eq.symm.trans ht
    rcases evalDag_getElem_eq_senc hwf hi ht with ⟨h1i, h2i, hpi⟩
    rcases evalDag_getElem_eq_senc hwf hj htj with ⟨h1j, h2j, hpj⟩
    rw [hpi, hpj, Term.senc.injEq] at heq
    have ha1 := ih _ _ (lt_trans h1i hi) (lt_trans h1j hj)
      (by have := max_lt_max h1i h1j; omega) heq.1
    have ha2 := ih _ _ (lt_trans h2i hi) (lt_trans h2j hj)
      (by have := max_lt_max h2i h2j; omega) heq.2
    exact DagNode.ext htag_eq ha1 ha2 ((hzf_i.2.2.2.2.1 ht).trans (hzf_j.2.2.2.2.1 htj).symm)
  · have htj : nodes[j].tag = 5 := htag_eq.symm.trans ht
    rcases evalDag_getElem_eq_aenc hwf hi ht with ⟨h1i, h2i, ht2i, _, _, hpi⟩
    rcases evalDag_getElem_eq_aenc hwf hj htj with ⟨h1j, h2j, ht2j, _, _, hpj⟩
    rw [hpi, hpj, Term.aenc.injEq] at heq
    have ha1 := ih _ _ (lt_trans h1i hi) (lt_trans h1j hj)
      (by have := max_lt_max h1i h1j; omega) heq.1
    have ha2 : nodes[i].arg2 = nodes[j].arg2 := by
      refine ih _ _ (lt_trans h2i hi) (lt_trans h2j hj)
        (by have := max_lt_max h2i h2j; omega) ?_
      rcases evalDag_getElem_eq_pk hwf (lt_trans h2i hi) ht2i with ⟨_, _, hpk_i⟩
      rcases evalDag_getElem_eq_pk hwf (lt_trans h2j hj) ht2j with ⟨_, _, hpk_j⟩
      rw [hpk_i, hpk_j, heq.2]
    exact DagNode.ext htag_eq ha1 ha2 ((hzf_i.2.2.2.2.2.1 ht).trans (hzf_j.2.2.2.2.2.1 htj).symm)
  · have htj : nodes[j].tag = 6 := htag_eq.symm.trans ht
    rcases evalDag_getElem_eq_xor hwf hi ht with ⟨_, hpwi, halli, _⟩
    rcases evalDag_getElem_eq_xor hwf hj htj with ⟨_, hpwj, hallj, _⟩
    have hsf_i := (evalDag_xor_of_lt_inj hwf hi ht hlt_i).2
    have hsf_j := (evalDag_xor_of_lt_inj hwf hj htj hlt_j).2
    have hsf_eq :
        (nodes[i].factors.map (fun f => (evalDag nodes).getD f (.name 0))).toFinset =
        (nodes[j].factors.map (fun f => (evalDag nodes).getD f (.name 0))).toFinset := by
      rw [← hsf_i, ← hsf_j, heq]
    have hf_eq := evalDag_factors_eq_of_sf hpwi hpwj
      (fun f hf => lt_trans (halli f hf).1 hi) (fun f hf => lt_trans (hallj f hf).1 hj)
      (fun a ha b hb => ih a b (lt_trans (halli a ha).1 hi) (lt_trans (hallj b hb).1 hj)
        (by have := max_lt_max (halli a ha).1 (hallj b hb).1; omega)) hsf_eq
    exact DagNode.ext htag_eq
      ((hzf_i.2.2.2.2.2.2 ht).1.trans (hzf_j.2.2.2.2.2.2 htj).1.symm)
      ((hzf_i.2.2.2.2.2.2 ht).2.trans (hzf_j.2.2.2.2.2.2 htj).2.symm) hf_eq

/-- **Hash-consing injectivity**: in a well-formed DAG, distinct indices evaluate to distinct
terms, and every `tag = 6` node evaluates to a non-standard XOR term whose `stdFactors` is the
image of its `factors` list. -/
theorem evalDag_injective_and_xor {nodes : List DagNode} (hwf : DagWellFormed nodes) :
    (∀ i j (hi : i < nodes.length) (hj : j < nodes.length),
      (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) =
        (evalDag nodes)[j]'(by rw [evalDag_length]; exact hj) → i = j) ∧
    (∀ i (hi : i < nodes.length), nodes[i].tag = 6 →
      ¬ ((evalDag nodes)[i]'(by rw [evalDag_length]; exact hi)).IsStandard ∧
      Term.stdFactors 0 ((evalDag nodes)[i]'(by rw [evalDag_length]; exact hi)) =
        (nodes[i].factors.map (fun f => (evalDag nodes).getD f (.name 0))).toFinset) := by
  have hinj_all : ∀ m i j (hi : i < nodes.length) (hj : j < nodes.length), max i j ≤ m →
      (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) =
        (evalDag nodes)[j]'(by rw [evalDag_length]; exact hj) → i = j := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i j hi hj hmax heq
      exact evalDag_inj_step hwf hi hj hmax
        (fun a b ha hb hlt => ih (max a b) hlt a b ha hb le_rfl) heq
  exact ⟨fun i j hi hj heq => hinj_all (max i j) i j hi hj le_rfl heq,
    fun i hi ht6 => evalDag_xor_of_lt_inj hwf hi ht6
      (fun a b ha hb _ _ => hinj_all (max a b) a b ha hb le_rfl)⟩

theorem evalDag_nodup {nodes : List DagNode} (hwf : DagWellFormed nodes) :
    (evalDag nodes).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  simp only [Fin.mk.injEq]
  rw [evalDag_length] at hi hj
  exact (evalDag_injective_and_xor hwf).1 i j hi hj hij

theorem evalDag_ctorTag {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {i : ℕ} (hi : i < nodes.length) :
    ((evalDag nodes)[i]'(by rw [evalDag_length]; exact hi)).ctorTag = nodes[i].tag := by
  have hle := dagWellFormed_tag_le hwf hi
  have hc : nodes[i].tag = 0 ∨ nodes[i].tag = 1 ∨ nodes[i].tag = 2 ∨ nodes[i].tag = 3 ∨
      nodes[i].tag = 4 ∨ nodes[i].tag = 5 ∨ nodes[i].tag = 6 := by omega
  rcases hc with ht | ht | ht | ht | ht | ht | ht
  · rw [evalDag_getElem_eq_var hi ht, ht]; rfl
  · rw [evalDag_getElem_eq_name hi ht, ht]; rfl
  · rcases evalDag_getElem_eq_pk hwf hi ht with ⟨_, _, h⟩; rw [h, ht]; rfl
  · rcases evalDag_getElem_eq_pair hwf hi ht with ⟨_, _, h⟩; rw [h, ht]; rfl
  · rcases evalDag_getElem_eq_senc hwf hi ht with ⟨_, _, h⟩; rw [h, ht]; rfl
  · rcases evalDag_getElem_eq_aenc hwf hi ht with ⟨_, _, _, _, _, h⟩; rw [h, ht]; rfl
  · have hns := ((evalDag_injective_and_xor hwf).2 i hi ht).1
    cases hte : (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) with
    | xor _ => rw [ht]; rfl
    | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
      rw [hte] at hns; exact absurd trivial hns

/-- The set of evaluated terms of a well-formed DAG is closed under `Term.subterms idKey`. -/
theorem subterms_evalDag_subset {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {i : ℕ} (hi : i < nodes.length) :
    Term.subterms idKey ((evalDag nodes)[i]'(by rw [evalDag_length]; exact hi)) ⊆
      (evalDag nodes).toFinset := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hself : (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) ∈ (evalDag nodes).toFinset :=
      List.mem_toFinset.mpr (List.getElem_mem _)
    have hle := dagWellFormed_tag_le hwf hi
    have hc : nodes[i].tag = 0 ∨ nodes[i].tag = 1 ∨ nodes[i].tag = 2 ∨ nodes[i].tag = 3 ∨
        nodes[i].tag = 4 ∨ nodes[i].tag = 5 ∨ nodes[i].tag = 6 := by omega
    rcases hc with ht | ht | ht | ht | ht | ht | ht
    · rw [evalDag_getElem_eq_var hi ht, Term.subterms_var]
      exact Finset.singleton_subset_iff.mpr (by simpa [evalDag_getElem_eq_var hi ht] using hself)
    · rw [evalDag_getElem_eq_name hi ht, Term.subterms_name]
      exact Finset.singleton_subset_iff.mpr (by simpa [evalDag_getElem_eq_name hi ht] using hself)
    · rcases evalDag_getElem_eq_pk hwf hi ht with ⟨h1, ht1, heq⟩
      rw [heq, Term.subterms_pk]
      refine Finset.insert_subset (heq ▸ hself) (Finset.singleton_subset_iff.mpr ?_)
      have hmem := evalDag_getElem_eq_name (lt_trans h1 hi) ht1
      simpa [idKey, hmem] using List.mem_toFinset.mpr (List.getElem_mem (l := evalDag nodes)
        (n := nodes[i].arg1) (by rw [evalDag_length]; exact lt_trans h1 hi))
    · rcases evalDag_getElem_eq_pair hwf hi ht with ⟨h1, h2, heq⟩
      rw [heq, Term.subterms_pair]
      exact Finset.insert_subset (heq ▸ hself)
        (Finset.union_subset (ih _ h1 (lt_trans h1 hi)) (ih _ h2 (lt_trans h2 hi)))
    · rcases evalDag_getElem_eq_senc hwf hi ht with ⟨h1, h2, heq⟩
      rw [heq, Term.subterms_senc]
      exact Finset.insert_subset (heq ▸ hself)
        (Finset.union_subset (ih _ h1 (lt_trans h1 hi)) (ih _ h2 (lt_trans h2 hi)))
    · rcases evalDag_getElem_eq_aenc hwf hi ht with ⟨h1, h2, ht2, hk, htk, heq⟩
      rw [heq, Term.subterms_aenc]
      have hpk_sub := ih _ h2 (lt_trans h2 hi)
      rcases evalDag_getElem_eq_pk hwf (lt_trans h2 hi) ht2 with ⟨_, _, hpk_eq⟩
      rw [hpk_eq, Term.subterms_pk] at hpk_sub
      exact Finset.insert_subset (heq ▸ hself)
        (Finset.insert_subset (hpk_sub (Finset.mem_insert_self _ _))
          (Finset.insert_subset (hpk_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            (ih _ h1 (lt_trans h1 hi))))
    · have hnorm := isNormalized_evalDag hwf hi
      have hspec := (evalDag_injective_and_xor hwf).2 i hi ht
      rcases evalDag_getElem_eq_xor hwf hi ht with ⟨_, _, hall, _⟩
      cases hte : (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) with
      | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
        exact absurd (hte ▸ trivial) hspec.1
      | xor ls =>
        rw [Term.subterms_xor_eq]
        refine Finset.insert_subset (hte ▸ hself) ?_
        intro w hw
        rcases Finset.mem_biUnion.mp hw with ⟨u, hu, hwu⟩
        have huf : u ∈ Term.stdFactors 0 (.xor ls) :=
          (Term.mem_factors_iff_mem_stdFactors (hte ▸ hnorm) (by simp)).mp
            (Multiset.mem_toFinset.mp hu)
        rw [← hte, hspec.2, List.mem_toFinset, List.mem_map] at huf
        rcases huf with ⟨f, hf, rfl⟩
        have hfl := (hall f hf).1
        rw [evalDag_getD_eq_getElem nodes (lt_trans hfl hi)] at hwu
        exact ih f hfl (lt_trans hfl hi) hwu

/-! ### Standard-factor membership indicator `hasStdFactor` -/

/-- Indicator returning `true` iff node `r` is a standard factor of node `j` in `nodes`. -/
@[expose] def hasStdFactor (nodes : List DagNode) (j r : ℕ) : Bool :=
  let nd := nodes.getD j defaultDagNode
  if decide (nd.tag = 6) then nd.factors.contains r
  else if decide (nd.tag = 1) && decide (nd.arg1 = 0) then false
  else decide (j = r)

theorem hasStdFactor_eq_true_iff {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {j r : ℕ} (hj : j < nodes.length) (hr : r < nodes.length) :
    hasStdFactor nodes j r = true ↔
      (evalDag nodes)[r]'(by rw [evalDag_length]; exact hr) ∈
        Term.stdFactors 0 ((evalDag nodes)[j]'(by rw [evalDag_length]; exact hj)) := by
  have hle := dagWellFormed_tag_le hwf hj
  simp only [hasStdFactor, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]
  by_cases ht6 : nodes[j].tag = 6
  · simp only [ht6, decide_true, ↓reduceIte, List.contains_iff_mem]
    have hsf := ((evalDag_injective_and_xor hwf).2 j hj ht6).2
    rw [hsf, List.mem_toFinset, List.mem_map]
    constructor
    · intro hrm
      exact ⟨r, hrm, evalDag_getD_eq_getElem nodes hr⟩
    · rintro ⟨f, hf, hfeq⟩
      have hfl := (evalDag_getElem_eq_xor hwf hj ht6).2.2.1 f hf |>.1
      rw [evalDag_getD_eq_getElem nodes (lt_trans hfl hj)] at hfeq
      have hfr := (evalDag_injective_and_xor hwf).1 f r (lt_trans hfl hj) hr hfeq
      exact hfr ▸ hf
  · simp only [ht6, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hle5 : nodes[j].tag ≤ 5 := by omega
    have hstd := evalDag_isStandard_of_tag_le hwf hj hle5
    by_cases hz : nodes[j].tag = 1 ∧ nodes[j].arg1 = 0
    · simp only [hz.1, hz.2, decide_true, Bool.and_self, ↓reduceIte, Bool.false_eq_true, false_iff]
      rw [evalDag_getElem_eq_name hj hz.1, hz.2, Term.stdFactors_name_zero]
      exact Finset.notMem_empty _
    · have hcond : (decide (nodes[j].tag = 1) && decide (nodes[j].arg1 = 0)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      have hnz : (evalDag nodes)[j]'(by rw [evalDag_length]; exact hj) ≠ .name 0 := by
        have hsn : isStdNonZeroNode nodes[j] = true := by
          simp only [isStdNonZeroNode, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨hle5, by tauto⟩
        exact (evalDag_ne_zero_of_isStdNonZero hwf hj hsn).2
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
        Term.stdFactors_of_standard_ne_zero hstd hnz, Finset.mem_singleton]
      constructor
      · rintro rfl; rfl
      · intro heq; exact ((evalDag_injective_and_xor hwf).1 r j hr hj heq).symm

/-! ### Native multi-tape polynomial-time certificates -/

open ComputableInPolyTime

/-- Testing `isStdNonZeroNode` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isStdNonZeroNode :
    ComputableInPolyTime isStdNonZeroNode encDagNode encBool := by
  unfold isStdNonZeroNode
  fun_prop

/-- Testing `strictlyIncreasingBool` on a list of binary naturals is computable in polynomial
time. -/
@[fun_prop]
theorem computableInPolyTime_strictlyIncreasingBool :
    ComputableInPolyTime strictlyIncreasingBool (encList encNat) encBool := by
  unfold strictlyIncreasingBool
  have hzip : ComputableInPolyTime (fun l : List ℕ => l.zip l.tail)
      (encList encNat) (encList (encPair encNat encNat)) := by fun_prop
  have hlt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
      (encPair encNat encNat) encBool := by fun_prop
  exact allWithInput hzip (hlt.comp (snd _ _))

/-- Testing `nodeWellFormedBool` on `(nodes, i)` (with unary index `i`) is computable in
polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nodeWellFormedBool :
    ComputableInPolyTime (fun p : List DagNode × ℕ => nodeWellFormedBool p.1 p.2)
      (encPair (encList encDagNode) encUnary) encBool := by
  have hnd : ComputableInPolyTime
      (fun p : List DagNode × ℕ => p.1.getD p.2 defaultDagNode)
      (encPair (encList encDagNode) encUnary) encDagNode := by fun_prop
  have harg1_node : ComputableInPolyTime
      (fun p : List DagNode × ℕ => p.1.getD (p.1.getD p.2 defaultDagNode).arg1 defaultDagNode)
      (encPair (encList encDagNode) encUnary) encDagNode :=
    listGetD_binary defaultDagNode (fst _ _) (by fun_prop)
  have harg2_node : ComputableInPolyTime
      (fun p : List DagNode × ℕ => p.1.getD (p.1.getD p.2 defaultDagNode).arg2 defaultDagNode)
      (encPair (encList encDagNode) encUnary) encDagNode :=
    listGetD_binary defaultDagNode (fst _ _) (by fun_prop)
  have hf_all : ComputableInPolyTime
      (fun p : List DagNode × ℕ =>
        (p.1.getD p.2 defaultDagNode).factors.all
          (fun f => decide (f < p.2) && isStdNonZeroNode (p.1.getD f defaultDagNode)))
      (encPair (encList encDagNode) encUnary) encBool := by
    refine allWithInput (by fun_prop) ?_
    have hfnode : ComputableInPolyTime
        (fun q : (List DagNode × ℕ) × ℕ => q.1.1.getD q.2 defaultDagNode)
        (encPair (encPair (encList encDagNode) encUnary) encNat) encDagNode :=
      listGetD_binary defaultDagNode (by fun_prop) (snd _ _)
    have hlt : ComputableInPolyTime
        (fun q : (List DagNode × ℕ) × ℕ => decide (q.2 < q.1.2))
        (encPair (encPair (encList encDagNode) encUnary) encNat) encBool :=
      binary_lt' (snd _ _) (unary_to_binary.comp (by fun_prop))
    exact bool_and' hlt (computableInPolyTime_isStdNonZeroNode.comp hfnode)
  have hlt1 : ComputableInPolyTime
      (fun p : List DagNode × ℕ => decide ((p.1.getD p.2 defaultDagNode).arg1 < p.2))
      (encPair (encList encDagNode) encUnary) encBool :=
    binary_lt' (encDagNode_arg1_polyTime hnd) (unary_to_binary.comp (snd _ _))
  have hlt2 : ComputableInPolyTime
      (fun p : List DagNode × ℕ => decide ((p.1.getD p.2 defaultDagNode).arg2 < p.2))
      (encPair (encList encDagNode) encUnary) encBool :=
    binary_lt' (encDagNode_arg2_polyTime hnd) (unary_to_binary.comp (snd _ _))
  have ht1 : ComputableInPolyTime
      (fun p : List DagNode × ℕ => decide ((p.1.getD (p.1.getD p.2 defaultDagNode).arg1
        defaultDagNode).tag = 1))
      (encPair (encList encDagNode) encUnary) encBool :=
    decide_eq' (encDagNode_tag_polyTime harg1_node) (const 1)
  have ht2 : ComputableInPolyTime
      (fun p : List DagNode × ℕ => decide ((p.1.getD (p.1.getD p.2 defaultDagNode).arg2
        defaultDagNode).tag = 2))
      (encPair (encList encDagNode) encUnary) encBool :=
    decide_eq' (encDagNode_tag_polyTime harg2_node) (const 2)
  have htag : ComputableInPolyTime
      (fun p : List DagNode × ℕ => (p.1.getD p.2 defaultDagNode).tag)
      (encPair (encList encDagNode) encUnary) encNat := encDagNode_tag_polyTime hnd
  have ha10 : ComputableInPolyTime
      (fun p : List DagNode × ℕ => decide ((p.1.getD p.2 defaultDagNode).arg1 = 0))
      (encPair (encList encDagNode) encUnary) encBool :=
    decide_eq' (encDagNode_arg1_polyTime hnd) (const 0)
  have ha20 : ComputableInPolyTime
      (fun p : List DagNode × ℕ => decide ((p.1.getD p.2 defaultDagNode).arg2 = 0))
      (encPair (encList encDagNode) encUnary) encBool :=
    decide_eq' (encDagNode_arg2_polyTime hnd) (const 0)
  have hfe : ComputableInPolyTime
      (fun p : List DagNode × ℕ => (p.1.getD p.2 defaultDagNode).factors.isEmpty)
      (encPair (encList encDagNode) encUnary) encBool :=
    (listIsEmpty' encNat).comp (encDagNode_factors_polyTime hnd)
  have hf2 : ComputableInPolyTime
      (fun p : List DagNode × ℕ => decide (2 ≤ (p.1.getD p.2 defaultDagNode).factors.length))
      (encPair (encList encDagNode) encUnary) encBool :=
    unary_le' (const 2) ((length encNat).comp (encDagNode_factors_polyTime hnd))
  have hinc : ComputableInPolyTime
      (fun p : List DagNode × ℕ => strictlyIncreasingBool (p.1.getD p.2 defaultDagNode).factors)
      (encPair (encList encDagNode) encUnary) encBool :=
    computableInPolyTime_strictlyIncreasingBool.comp (encDagNode_factors_polyTime hnd)
  have hteq (k : ℕ) : ComputableInPolyTime
      (fun p : List DagNode × ℕ => (p.1.getD p.2 defaultDagNode).tag == k)
      (encPair (encList encDagNode) encUnary) encBool :=
    ComputableInPolyTime.beq htag (const k)
  unfold nodeWellFormedBool
  exact (hteq 0).ite' (ha20.bool_and' hfe)
    ((hteq 1).ite' (ha20.bool_and' hfe)
      ((hteq 2).ite' (((hlt1.bool_and' ht1).bool_and' ha20).bool_and' hfe)
        ((hteq 3).ite' ((hlt1.bool_and' hlt2).bool_and' hfe)
          ((hteq 4).ite' ((hlt1.bool_and' hlt2).bool_and' hfe)
            ((hteq 5).ite' (((hlt1.bool_and' hlt2).bool_and' ht2).bool_and' hfe)
              ((hteq 6).ite'
                ((((ha10.bool_and' ha20).bool_and' hf2).bool_and' hinc).bool_and' hf_all)
                (const false)))))))

/-- Checking canonical DAG well-formedness `dagWellFormedBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dagWellFormedBool :
    ComputableInPolyTime dagWellFormedBool (encList encDagNode) encBool := by
  unfold dagWellFormedBool
  fun_prop

/-- Computing `hasStdFactor` for unary indices `j, r` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_hasStdFactor :
    ComputableInPolyTime (fun p : (List DagNode × ℕ) × ℕ => hasStdFactor p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encDagNode) encUnary) encUnary) encBool := by
  have hcontains : ComputableInPolyTime
      (fun p : (List DagNode × ℕ) × ℕ =>
        (p.1.1.getD p.1.2 defaultDagNode).factors.contains p.2)
      (encPair (encPair (encList encDagNode) encUnary) encUnary) encBool :=
    contains (by fun_prop) (unary_to_binary.comp (snd _ _))
  unfold hasStdFactor
  fun_prop

end Papers.arxiv_2506_24072
