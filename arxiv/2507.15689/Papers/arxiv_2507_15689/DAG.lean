module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Christoph Jung, Jędrzej Kołodziejski,
   Frank Wolter, "Computation of Interpolants for Description Logic Concepts in Hard Cases",
   arXiv:2507.15689, https://arxiv.org/abs/2507.15689. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15689.Defs

/-!
# DAG Representation of ALC Concepts

This module defines the topologically ordered DAG representation `ConceptDAG` of ALC concepts used
in Theorem 4 (`thm:construction ALCH`, `main.tex:344--348`) and proves its unfolding, acyclicity,
signature, and append-invariance properties.

## Main definitions

* `Papers.arxiv_2507_15689.DAGNode`: constructors of a node in an ALC concept DAG.
* `Papers.arxiv_2507_15689.ConceptDAG`: a topologically ordered node list and root index.
* `Papers.arxiv_2507_15689.ConceptDAG.WellFormed`, `ConceptDAG.InSignature`,
  `ConceptDAG.unfold`, `ConceptDAG.size`: acyclicity, signature, unfolding, and node count.
-/

public section

namespace Papers.arxiv_2507_15689

universe uC uR

/-- A node in an ALC concept DAG, referencing strictly earlier nodes by natural-number index. -/
inductive DAGNode (NC : Type uC) (NR : Type uR) : Type (max uC uR) where
  | top : DAGNode NC NR
  | atom (A : NC) : DAGNode NC NR
  | neg (child : ℕ) : DAGNode NC NR
  | and (lhs rhs : ℕ) : DAGNode NC NR
  | existsRole (r : NR) (child : ℕ) : DAGNode NC NR
  deriving DecidableEq

/-- A DAG representation of an ALC concept as a topologically ordered node list plus root index. -/
@[ext]
structure ConceptDAG (NC : Type uC) (NR : Type uR) : Type (max uC uR) where
  /-- Topologically ordered nodes; node `i` may only reference indices `< i`. -/
  nodes : List (DAGNode NC NR)
  /-- Index of the root concept node. -/
  root : ℕ
  deriving DecidableEq

namespace ConceptDAG

variable {NC : Type uC} {NR : Type uR}

/-- Whether a node references only indices strictly smaller than `i`. -/
def nodeWellFormed (i : ℕ) : DAGNode NC NR → Prop
  | .top => True
  | .atom _ => True
  | .neg c => c < i
  | .and l r => l < i ∧ r < i
  | .existsRole _ c => c < i

@[simp] theorem nodeWellFormed_top (i : ℕ) :
    nodeWellFormed i (DAGNode.top : DAGNode NC NR) := by simp [nodeWellFormed]
@[simp] theorem nodeWellFormed_atom (i : ℕ) (A : NC) :
    nodeWellFormed i (DAGNode.atom A : DAGNode NC NR) := by simp [nodeWellFormed]
@[simp] theorem nodeWellFormed_neg (i c : ℕ) :
    nodeWellFormed i (DAGNode.neg c : DAGNode NC NR) ↔ c < i := by simp [nodeWellFormed]
theorem nodeWellFormed_and_iff (i l r : ℕ) :
    nodeWellFormed i (DAGNode.and l r : DAGNode NC NR) ↔ l < i ∧ r < i := by
  simp [nodeWellFormed]
@[simp] theorem nodeWellFormed_existsRole (i : ℕ) (r : NR) (c : ℕ) :
    nodeWellFormed i (DAGNode.existsRole r c : DAGNode NC NR) ↔ c < i := by
  simp [nodeWellFormed]

/-- Acyclicity and root-in-bounds well-formedness of a `ConceptDAG`. -/
structure WellFormed (dag : ConceptDAG NC NR) : Prop where
  /-- The root index is in bounds of `nodes`. -/
  root_lt : dag.root < dag.nodes.length
  /-- Every node only references strictly earlier indices. -/
  acyclic : ∀ (i : ℕ) (hi : i < dag.nodes.length), nodeWellFormed i dag.nodes[i]

/-- Whether a DAG node uses only symbols from `sig`. -/
def nodeInSignature (sig : Signature NC NR) : DAGNode NC NR → Prop
  | .top => True
  | .atom A => A ∈ sig.concepts
  | .neg _ => True
  | .and _ _ => True
  | .existsRole r _ => r ∈ sig.roles

@[simp] theorem nodeInSignature_top (sig : Signature NC NR) :
    nodeInSignature sig (DAGNode.top : DAGNode NC NR) := by simp [nodeInSignature]
@[simp] theorem nodeInSignature_atom (sig : Signature NC NR) (A : NC) :
    nodeInSignature sig (DAGNode.atom A : DAGNode NC NR) ↔ A ∈ sig.concepts := by
  simp [nodeInSignature]
@[simp] theorem nodeInSignature_neg (sig : Signature NC NR) (c : ℕ) :
    nodeInSignature sig (DAGNode.neg c : DAGNode NC NR) := by simp [nodeInSignature]
@[simp] theorem nodeInSignature_and (sig : Signature NC NR) (l r : ℕ) :
    nodeInSignature sig (DAGNode.and l r : DAGNode NC NR) := by simp [nodeInSignature]
@[simp] theorem nodeInSignature_existsRole (sig : Signature NC NR) (r : NR) (c : ℕ) :
    nodeInSignature sig (DAGNode.existsRole r c : DAGNode NC NR) ↔ r ∈ sig.roles := by
  simp [nodeInSignature]

/-- Whether all nodes in a `ConceptDAG` use only symbols from `sig`. -/
def InSignature (sig : Signature NC NR) (dag : ConceptDAG NC NR) : Prop :=
  ∀ node ∈ dag.nodes, nodeInSignature sig node

theorem inSignature_iff {sig : Signature NC NR} {dag : ConceptDAG NC NR} :
    dag.InSignature sig ↔ ∀ node ∈ dag.nodes, nodeInSignature sig node := by
  unfold InSignature; rfl

theorem wellFormed_iff {dag : ConceptDAG NC NR} :
    dag.WellFormed ↔
      dag.root < dag.nodes.length ∧
        ∀ (i : ℕ) (hi : i < dag.nodes.length), nodeWellFormed i dag.nodes[i] :=
  ⟨fun h => ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- Number of nodes in the DAG representation. -/
def size (dag : ConceptDAG NC NR) : ℕ := dag.nodes.length

theorem size_eq (dag : ConceptDAG NC NR) : dag.size = dag.nodes.length := by
  simp [size]

/-- Unfold node `i` of a node list using explicit recursion fuel `fuel`. -/
def unfoldAux (nodes : List (DAGNode NC NR)) : ℕ → ℕ → Concept NC NR
  | 0, _ => .top
  | fuel + 1, i =>
    match nodes[i]? with
    | none => .top
    | some .top => .top
    | some (.atom A) => .atom A
    | some (.neg c) => .neg (unfoldAux nodes fuel c)
    | some (.and l r) => .and (unfoldAux nodes fuel l) (unfoldAux nodes fuel r)
    | some (.existsRole r c) => .existsRole r (unfoldAux nodes fuel c)

/-- Unfold a `ConceptDAG` at its root into an `ALC` concept. -/
def unfold (dag : ConceptDAG NC NR) : Concept NC NR :=
  unfoldAux dag.nodes (dag.root + 1) dag.root

theorem unfold_eq (dag : ConceptDAG NC NR) :
    dag.unfold = unfoldAux dag.nodes (dag.root + 1) dag.root := by
  unfold unfold; rfl

theorem unfoldAux_isALC (nodes : List (DAGNode NC NR)) (fuel i : ℕ) :
    (unfoldAux nodes fuel i).IsALC := by
  induction fuel generalizing i with
  | zero => simp [unfoldAux]
  | succ fuel ih =>
    simp only [unfoldAux]
    cases h : nodes[i]? with
    | none => simp
    | some nd =>
      cases nd with
      | top => simp
      | atom A => simp
      | neg c => exact Concept.isALC_neg.mpr (ih c)
      | and l r => exact Concept.isALC_and_iff.mpr ⟨ih l, ih r⟩
      | existsRole r c => exact Concept.isALC_existsRole.mpr (ih c)

theorem unfold_isALC (dag : ConceptDAG NC NR) : dag.unfold.IsALC :=
  unfoldAux_isALC dag.nodes (dag.root + 1) dag.root

theorem unfoldAux_inSignature {sig : Signature NC NR} {nodes : List (DAGNode NC NR)}
    (hSig : ∀ nd ∈ nodes, nodeInSignature sig nd) (fuel i : ℕ) :
    (unfoldAux nodes fuel i).InSignature sig := by
  induction fuel generalizing i with
  | zero => simp [unfoldAux]
  | succ fuel ih =>
    simp only [unfoldAux]
    cases h : nodes[i]? with
    | none => simp
    | some nd =>
      have hnd := hSig nd (List.mem_of_getElem? h)
      cases nd with
      | top => simp
      | atom A => exact (Concept.inSignature_atom A).mpr hnd
      | neg c => exact Concept.inSignature_neg.mpr (ih c)
      | and l r => exact Concept.inSignature_and_iff.mpr ⟨ih l, ih r⟩
      | existsRole r c => exact Concept.inSignature_existsRole_iff.mpr ⟨hnd, ih c⟩

theorem unfold_inSignature {sig : Signature NC NR} {dag : ConceptDAG NC NR}
    (hSig : dag.InSignature sig) : dag.unfold.InSignature sig :=
  unfoldAux_inSignature hSig (dag.root + 1) dag.root

theorem unfold_isALCSig {sig : Signature NC NR} {dag : ConceptDAG NC NR}
    (hSig : dag.InSignature sig) : dag.unfold.IsALCSig sig :=
  ⟨unfold_isALC dag, unfold_inSignature hSig⟩

theorem unfoldAux_eq_of_le {nodes : List (DAGNode NC NR)}
    (hwf : ∀ (i : ℕ) (hi : i < nodes.length), nodeWellFormed i nodes[i])
    {i fuel₁ fuel₂ : ℕ} (hi : i < nodes.length) (h₁ : i < fuel₁) (h₂ : i < fuel₂) :
    unfoldAux nodes fuel₁ i = unfoldAux nodes fuel₂ i := by
  induction fuel₁ generalizing fuel₂ i with
  | zero => omega
  | succ f₁ ih =>
    cases fuel₂ with
    | zero => omega
    | succ f₂ =>
      simp only [unfoldAux, List.getElem?_eq_getElem hi]
      have hnd := hwf i hi
      cases hget : nodes[i] with
      | top | atom _ => rfl
      | neg c =>
        rw [hget] at hnd
        dsimp [nodeWellFormed] at hnd
        exact congrArg Concept.neg (ih (hnd.trans hi) (by omega) (by omega))
      | and l r =>
        rw [hget] at hnd
        dsimp [nodeWellFormed] at hnd
        exact congrArg₂ Concept.and (ih (hnd.1.trans hi) (by omega) (by omega))
          (ih (hnd.2.trans hi) (by omega) (by omega))
      | existsRole r c =>
        rw [hget] at hnd
        dsimp [nodeWellFormed] at hnd
        exact congrArg (Concept.existsRole r) (ih (hnd.trans hi) (by omega) (by omega))

theorem unfoldAux_append {nodes extra : List (DAGNode NC NR)}
    (hwf : ∀ (i : ℕ) (hi : i < nodes.length), nodeWellFormed i nodes[i])
    {i fuel : ℕ} (hi : i < nodes.length) (hf : i < fuel) :
    unfoldAux (nodes ++ extra) fuel i = unfoldAux nodes fuel i := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    have hi' : i < (nodes ++ extra).length := by simp; omega
    simp only [unfoldAux, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      List.getElem_append_left hi]
    have hnd := hwf i hi
    cases hget : nodes[i] with
    | top | atom _ => rfl
    | neg c =>
      rw [hget] at hnd
      dsimp [nodeWellFormed] at hnd
      exact congrArg Concept.neg (ih (hnd.trans hi) (by omega))
    | and l r =>
      rw [hget] at hnd
      dsimp [nodeWellFormed] at hnd
      exact congrArg₂ Concept.and (ih (hnd.1.trans hi) (by omega))
        (ih (hnd.2.trans hi) (by omega))
    | existsRole r c =>
      rw [hget] at hnd
      dsimp [nodeWellFormed] at hnd
      exact congrArg (Concept.existsRole r) (ih (hnd.trans hi) (by omega))

/-- Unfolding the freshly appended node at index `nodes.length` after appending a single node. -/
theorem unfoldAux_concat_last {nodes : List (DAGNode NC NR)}
    (hwf : ∀ (i : ℕ) (hi : i < nodes.length), nodeWellFormed i nodes[i])
    (nd : DAGNode NC NR) (hnd : nodeWellFormed nodes.length nd) :
    unfoldAux (nodes ++ [nd]) (nodes.length + 1) nodes.length =
      match nd with
      | .top => .top
      | .atom A => .atom A
      | .neg c => .neg (unfoldAux nodes (c + 1) c)
      | .and l r => .and (unfoldAux nodes (l + 1) l) (unfoldAux nodes (r + 1) r)
      | .existsRole r c => .existsRole r (unfoldAux nodes (c + 1) c) := by
  have hi : nodes.length < (nodes ++ [nd]).length := by simp
  cases nd with
  | top =>
    rw [unfoldAux]
    simp only [List.getElem?_eq_getElem hi, List.getElem_append_right le_rfl,
      Nat.sub_self, List.getElem_singleton]
  | atom A =>
    rw [unfoldAux]
    simp only [List.getElem?_eq_getElem hi, List.getElem_append_right le_rfl,
      Nat.sub_self, List.getElem_singleton]
  | neg c =>
    have hc : c < nodes.length := hnd
    rw [unfoldAux]
    simp only [List.getElem?_eq_getElem hi, List.getElem_append_right le_rfl,
      Nat.sub_self, List.getElem_singleton]
    rw [unfoldAux_append hwf hc hc, unfoldAux_eq_of_le hwf hc hc (Nat.lt_succ_self c)]
  | and l r =>
    have hlr : l < nodes.length ∧ r < nodes.length := hnd
    rw [unfoldAux]
    simp only [List.getElem?_eq_getElem hi, List.getElem_append_right le_rfl,
      Nat.sub_self, List.getElem_singleton]
    rw [unfoldAux_append hwf hlr.1 hlr.1, unfoldAux_eq_of_le hwf hlr.1 hlr.1 (Nat.lt_succ_self l),
      unfoldAux_append hwf hlr.2 hlr.2, unfoldAux_eq_of_le hwf hlr.2 hlr.2 (Nat.lt_succ_self r)]
  | existsRole r c =>
    have hc : c < nodes.length := hnd
    rw [unfoldAux]
    simp only [List.getElem?_eq_getElem hi, List.getElem_append_right le_rfl,
      Nat.sub_self, List.getElem_singleton]
    rw [unfoldAux_append hwf hc hc, unfoldAux_eq_of_le hwf hc hc (Nat.lt_succ_self c)]

end ConceptDAG

end Papers.arxiv_2507_15689
