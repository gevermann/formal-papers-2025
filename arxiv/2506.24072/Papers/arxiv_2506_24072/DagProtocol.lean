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

public import Papers.arxiv_2506_24072.DerivabilityP
public import Papers.arxiv_2506_24072.BoundedAttack
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import Mathlib.Tactic.FunProp

/-!
# DAG Representation of Protocols and Polynomial-Time Well-Formedness

This module defines the hash-consed DAG representation of finite-session security protocols
(`DagRole`, `DagProtocol`) over `V = N = K = ℕ` (`zero = 0`, `idKey = Function.Embedding.refl ℕ`,
`secret = 1`), matching Section 3.4 of R Ramanujam, Vaishnavi Sundararajan, and S P Suresh,
*Protocol insecurity with finitely many sessions and XOR* (`arXiv:2506.24072`, `main.tex:755–764`).

## Main definitions

* `Papers.arxiv_2506_24072.DagRole`, `encDagRole`: DAG-encoded protocol role.
* `Papers.arxiv_2506_24072.DagProtocol`, `encDagProtocol`: DAG-encoded protocol with shared node
  table, initial intruder knowledge, and role list.
* `Papers.arxiv_2506_24072.DagProtocol.WellFormed`: semantic and structural well-formedness.
* `Papers.arxiv_2506_24072.dagKBoundedInsecurity`: the `K`-bounded protocol insecurity decision
  problem on DAG-represented protocols.
* `Papers.arxiv_2506_24072.isAgVarNode`, `isStepVarNode`, `protWellFormedBool`: polynomial-time
  variable-classification and protocol well-formedness deciders.
* `Papers.arxiv_2506_24072.maxAtomDag`: upper bound on all variable, name, and key identifiers
  occurring in a DAG.

## Main results

* `Papers.arxiv_2506_24072.isAgVarNode_eq_true_iff`, `isStepVarNode_eq_true_iff`: exact
  correspondence with `Role.agVars` and `Term.varsSet (stepTerms _)`.
* `Papers.arxiv_2506_24072.protWellFormedBool_eq_true_iff`: soundness and completeness of
  `protWellFormedBool`.
* `Papers.arxiv_2506_24072.computableInPolyTime_protWellFormedBool`: native multi-tape
  polynomial-time certificate for protocol well-formedness.
* `Papers.arxiv_2506_24072.exists_dagProtocol_of_wellFormed`: every well-formed protocol admits
  a canonical DAG representation of size `|(protSubterms prot)|`.
* `Papers.arxiv_2506_24072.length_encNat_of_lt_atomBound`: polynomial bit-length bound for
  compressed attack atom identifiers in terms of `(encDagProtocol dp).length`.
-/

public section

namespace Papers.arxiv_2506_24072

open Turing.MultiTapeTM
open Cslib.Complexity

/-! ### DAG protocol structures and encodings -/

/-- A protocol role represented by indices into a shared DAG of normalized terms. -/
@[ext] structure DagRole where
  /-- DAG indices of the honest agent's initial terms `X`. -/
  initTerms : List ℕ
  /-- DAG index pairs `(rᵢ, sᵢ)` of the role's step sequence `ρ`. -/
  steps : List (ℕ × ℕ)
  deriving DecidableEq

/-- Default fallback `DagRole` for total list indexing. -/
def defaultDagRole : DagRole := ⟨[], []⟩

/-- Canonical binary encoding of `DagRole`. -/
enc_structure encDagRole : DagRole where
  initTerms : (encList encNat), steps : (encList (encPair encNat encNat))

/-- A security protocol represented over a shared topologically ordered hash-consed DAG. -/
@[ext] structure DagProtocol where
  /-- Shared topologically ordered hash-consed DAG containing all protocol subterms. -/
  nodes : List DagNode
  /-- DAG indices of the intruder's initial knowledge `X₀`. -/
  initKnowledge : List ℕ
  /-- Protocol roles referencing `nodes`. -/
  roles : List DagRole
  deriving DecidableEq

/-- Canonical binary encoding of `DagProtocol`. -/
enc_structure encDagProtocol : DagProtocol where
  nodes : (encList encDagNode), initKnowledge : (encList encNat), roles : (encList encDagRole)

/-- Semantic `Role` denoted by a `DagRole` relative to `nodes`. -/
def DagRole.toRole (nodes : List DagNode) (r : DagRole) : Role ℕ ℕ ℕ where
  initTerms := (r.initTerms.map (fun i => (evalDag nodes).getD i (.name 0))).toFinset
  steps := r.steps.map (fun p =>
    ((evalDag nodes).getD p.1 (.name 0), (evalDag nodes).getD p.2 (.name 0)))

@[simp] theorem DagRole.toRole_initTerms (nodes : List DagNode) (r : DagRole) :
    (r.toRole nodes).initTerms =
      (r.initTerms.map (fun i => (evalDag nodes).getD i (.name 0))).toFinset := by
  simp [toRole]

@[simp] theorem DagRole.toRole_steps (nodes : List DagNode) (r : DagRole) :
    (r.toRole nodes).steps =
      r.steps.map (fun p =>
        ((evalDag nodes).getD p.1 (.name 0), (evalDag nodes).getD p.2 (.name 0))) := by
  simp [toRole]

/-- Semantic `Protocol` denoted by a `DagProtocol`. -/
def DagProtocol.toProtocol (dp : DagProtocol) : Protocol ℕ ℕ ℕ where
  initKnowledge :=
    (dp.initKnowledge.map (fun i => (evalDag dp.nodes).getD i (.name 0))).toFinset
  roles := dp.roles.map (fun r => r.toRole dp.nodes)

@[simp] theorem DagProtocol.toProtocol_initKnowledge (dp : DagProtocol) :
    dp.toProtocol.initKnowledge =
      (dp.initKnowledge.map (fun i => (evalDag dp.nodes).getD i (.name 0))).toFinset := by
  simp [toProtocol]

@[simp] theorem DagProtocol.toProtocol_roles (dp : DagProtocol) :
    dp.toProtocol.roles = dp.roles.map (fun r => r.toRole dp.nodes) := by
  simp [toProtocol]

/-- Index validity for a `DagRole` against a DAG of length `n`. -/
@[expose] def DagRole.IndicesValid (n : ℕ) (r : DagRole) : Prop :=
  (∀ i ∈ r.initTerms, i < n) ∧ (∀ p ∈ r.steps, p.1 < n ∧ p.2 < n)

/-- Structural and semantic well-formedness of a `DagProtocol`. -/
@[expose] def DagProtocol.WellFormed (dp : DagProtocol) : Prop :=
  DagWellFormed dp.nodes ∧
  (∀ i ∈ dp.initKnowledge, i < dp.nodes.length) ∧
  (∀ r ∈ dp.roles, r.IndicesValid dp.nodes.length) ∧
  Protocol.WellFormed 0 idKey dp.toProtocol

/-- The `K`-bounded protocol insecurity decision problem (`main.tex:755–764`): well-formed DAG
protocols admitting an attack with at most `K` sessions revealing secret `Term.name 1`. -/
@[expose] def dagKBoundedInsecurity (K : ℕ) : Set DagProtocol :=
  {dp | dp.WellFormed ∧ KBoundedInsecurity K 0 idKey 1 dp.toProtocol}

/-! ### Mask and reachability helpers -/

private theorem list_getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Singleton bitmask of length `n` with only index `u` set to `true`. -/
def singleMask (n u : ℕ) : List Bool :=
  (List.range n).map (fun j => decide (j = u))

@[simp] theorem singleMask_length (n u : ℕ) : (singleMask n u).length = n := by
  simp [singleMask]

theorem singleMask_getD (n u : ℕ) {j : ℕ} (hj : j < n) :
    (singleMask n u).getD j false = decide (j = u) := by
  simp [singleMask, List.getD_eq_getElem?_getD, List.getElem?_range hj]

/-- Downward subterm closure from `initMaskOfIndices` matches `Term.subtermsSet` on the indexed
terms. -/
theorem downClosure_initMask_getD_iff {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {idxs : List ℕ} (hidxs : ∀ i ∈ idxs, i < nodes.length) {j : ℕ} (hj : j < nodes.length) :
    (downClosure nodes (initMaskOfIndices nodes.length idxs)).getD j false = true ↔
      (evalDag nodes)[j]'(by rw [evalDag_length]; exact hj) ∈
        Term.subtermsSet idKey
          (idxs.map (fun i => (evalDag nodes).getD i (.name 0))).toFinset := by
  rw [downClosure_getD_iff hwf (initMaskOfIndices nodes.length idxs) hj]
  have hset :
      (((List.range nodes.length).filter
          (fun p => (initMaskOfIndices nodes.length idxs).getD p false)).map
        (fun p => (evalDag nodes).getD p (.name 0))).toFinset =
      (idxs.map (fun i => (evalDag nodes).getD i (.name 0))).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨p, ⟨hpl, hp⟩, rfl⟩
      rw [initMaskOfIndices_getD _ _ hpl, List.contains_iff_mem] at hp
      exact ⟨p, hp, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have hil := hidxs i hi
      refine ⟨i, ⟨hil, ?_⟩, rfl⟩
      rw [initMaskOfIndices_getD _ _ hil, List.contains_iff_mem]
      exact hi
  rw [hset]

/-- Downward subterm closure from `singleMask` matches `Term.subterms` of node `u`. -/
theorem downClosure_singleMask_getD_iff {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {u j : ℕ} (hu : u < nodes.length) (hj : j < nodes.length) :
    (downClosure nodes (singleMask nodes.length u)).getD j false = true ↔
      (evalDag nodes)[j]'(by rw [evalDag_length]; exact hj) ∈
        Term.subterms idKey ((evalDag nodes)[u]'(by rw [evalDag_length]; exact hu)) := by
  rw [downClosure_getD_iff hwf (singleMask nodes.length u) hj]
  have hset :
      (((List.range nodes.length).filter
          (fun p => (singleMask nodes.length u).getD p false)).map
        (fun p => (evalDag nodes).getD p (.name 0))).toFinset =
      {(evalDag nodes)[u]'(by rw [evalDag_length]; exact hu)} := by
    ext w
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
      Finset.mem_singleton]
    constructor
    · rintro ⟨p, ⟨hpl, hp⟩, rfl⟩
      rw [singleMask_getD _ _ hpl, decide_eq_true_eq] at hp
      subst hp
      exact evalDag_getD_eq_getElem nodes hpl
    · rintro rfl
      refine ⟨u, ⟨hu, ?_⟩, evalDag_getD_eq_getElem nodes hu⟩
      rw [singleMask_getD _ _ hu, decide_eq_true_eq]
  rw [hset]
  simp only [Term.mem_subtermsSet, Finset.mem_singleton, exists_eq_left]

/-- Receive DAG indices `{r₁, …, r_{i+1}}` for step `i` of a DAG role. -/
def recvPrefixIndices (steps : List (ℕ × ℕ)) (i : ℕ) : List ℕ :=
  (List.range (i + 1)).map (fun j => (steps.getD j (0, 0)).1)

/-- All step DAG indices (both receives and sends) of a DAG role. -/
def roleStepIndices (steps : List (ℕ × ℕ)) : List ℕ :=
  steps.map Prod.fst ++ steps.map Prod.snd

theorem roleStepIndices_eq (steps : List (ℕ × ℕ)) :
    roleStepIndices steps = steps.map Prod.fst ++ steps.map Prod.snd := by
  simp [roleStepIndices]

theorem recvPrefixIndices_subset {steps : List (ℕ × ℕ)} {n i : ℕ}
    (hsteps : ∀ p ∈ steps, p.1 < n ∧ p.2 < n) (hi : i < steps.length) :
    ∀ k ∈ recvPrefixIndices steps i, k < n := by
  intro k hk
  rcases List.mem_map.mp hk with ⟨j, hj, rfl⟩
  have hjl : j < steps.length := by have := List.mem_range.mp hj; omega
  rw [list_getD_eq _ _ hjl]
  exact (hsteps steps[j] (List.getElem_mem hjl)).1

theorem recvPrefixIndices_eval (nodes : List DagNode) (steps : List (ℕ × ℕ)) {i : ℕ}
    (hi : i < steps.length) :
    ((recvPrefixIndices steps i).map (fun k => (evalDag nodes).getD k (.name 0))).toFinset =
      receivesUpTo
        (steps.map (fun p =>
          ((evalDag nodes).getD p.1 (.name 0), (evalDag nodes).getD p.2 (.name 0)))) i := by
  ext w
  rw [List.mem_toFinset, List.mem_map, mem_receivesUpTo]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases List.mem_map.mp hk with ⟨j, hj, rfl⟩
    have hjle : j ≤ i := by have := List.mem_range.mp hj; omega
    have hjl : j < steps.length := by omega
    refine ⟨j, hjle, by simpa using hjl, ?_⟩
    rw [list_getD_eq _ _ hjl]; simp
  · rintro ⟨j, hjle, hjlt, rfl⟩
    have hjl : j < steps.length := by simpa using hjlt
    refine ⟨(steps.getD j (0, 0)).1,
      List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
    rw [list_getD_eq _ _ hjl]; simp

theorem roleStepIndices_subset {steps : List (ℕ × ℕ)} {n : ℕ}
    (hsteps : ∀ p ∈ steps, p.1 < n ∧ p.2 < n) :
    ∀ k ∈ roleStepIndices steps, k < n := by
  intro k hk
  rcases List.mem_append.mp hk with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨p, hp, rfl⟩
    exact (hsteps p hp).1
  · rcases List.mem_map.mp h2 with ⟨p, hp, rfl⟩
    exact (hsteps p hp).2

theorem roleStepIndices_eval (nodes : List DagNode) (steps : List (ℕ × ℕ)) :
    ((roleStepIndices steps).map (fun k => (evalDag nodes).getD k (.name 0))).toFinset =
      stepTerms
        (steps.map (fun p =>
          ((evalDag nodes).getD p.1 (.name 0), (evalDag nodes).getD p.2 (.name 0)))) := by
  ext w
  rw [List.mem_toFinset, List.mem_map, mem_stepTerms]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases List.mem_append.mp hk with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨p, hp, rfl⟩
      exact ⟨((evalDag nodes).getD p.1 (.name 0), (evalDag nodes).getD p.2 (.name 0)),
        List.mem_map_of_mem hp, Or.inl rfl⟩
    · rcases List.mem_map.mp h2 with ⟨p, hp, rfl⟩
      exact ⟨((evalDag nodes).getD p.1 (.name 0), (evalDag nodes).getD p.2 (.name 0)),
        List.mem_map_of_mem hp, Or.inr rfl⟩
  · rintro ⟨q, hq, hqw⟩
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    rcases hqw with rfl | rfl
    · exact ⟨p.1, List.mem_append_left _ (List.mem_map_of_mem hp), rfl⟩
    · exact ⟨p.2, List.mem_append_right _ (List.mem_map_of_mem hp), rfl⟩

/-- Check whether variable node `v` belongs to `agVars` of a role with step list `steps`. -/
def isAgVarNode (nodes : List DagNode) (steps : List (ℕ × ℕ)) (v : ℕ) : Bool :=
  (List.range steps.length).any (fun i =>
    let s_i := (steps.getD i (0, 0)).2
    let sendCl := downClosure nodes (singleMask nodes.length s_i)
    let recvCl := downClosure nodes (initMaskOfIndices nodes.length (recvPrefixIndices steps i))
    sendCl.getD v false && decide (recvCl.getD v false = false))

/-- Check whether variable node `v` occurs in the steps of a role. -/
def isStepVarNode (nodes : List DagNode) (steps : List (ℕ × ℕ)) (v : ℕ) : Bool :=
  (downClosure nodes (initMaskOfIndices nodes.length (roleStepIndices steps))).getD v false

/-- Exact characterization of `isAgVarNode`: matches `Role.agVars` on variable nodes. -/
theorem isAgVarNode_eq_true_iff {nodes : List DagNode} (hwf : DagWellFormed nodes)
    (initT : List ℕ) {steps : List (ℕ × ℕ)}
    (hsteps : ∀ p ∈ steps, p.1 < nodes.length ∧ p.2 < nodes.length)
    {v : ℕ} (hv : v < nodes.length) (htag : nodes[v].tag = 0) :
    isAgVarNode nodes steps v = true ↔
      nodes[v].arg1 ∈ (DagRole.toRole nodes ⟨initT, steps⟩).agVars := by
  have hv_eval := evalDag_getElem_eq_var hv htag
  rw [isAgVarNode, List.any_eq_true, Role.mem_agVars_iff]
  constructor
  · rintro ⟨i, hi, hcond⟩
    have hil : i < steps.length := List.mem_range.mp hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hs_lt : (steps.getD i (0, 0)).2 < nodes.length := by
      rw [list_getD_eq _ _ hil]
      exact (hsteps steps[i] (List.getElem_mem hil)).2
    have hsend := (downClosure_singleMask_getD_iff hwf hs_lt hv).mp hcond.1
    rw [hv_eval] at hsend
    have hrecv_not : ¬ ((evalDag nodes)[v]'(by rw [evalDag_length]; exact hv) ∈
        Term.subtermsSet idKey
          ((recvPrefixIndices steps i).map (fun k => (evalDag nodes).getD k (.name 0))).toFinset) :=
      fun hmem => by
        have ht := (downClosure_initMask_getD_iff hwf
          (recvPrefixIndices_subset hsteps hil) hv).mpr hmem
        rw [hcond.2] at ht; cases ht
    rw [hv_eval, recvPrefixIndices_eval nodes steps hil] at hrecv_not
    refine ⟨i, by simpa [DagRole.toRole] using hil, ?_, ?_⟩
    · have hvars := Term.vars_subset_of_mem_subterms hsend
        (by rw [Term.vars_var]; exact Finset.mem_singleton_self _)
      have hEq : (evalDag nodes)[(steps.getD i (0, 0)).2]'(by rw [evalDag_length]; exact hs_lt) =
          ((DagRole.toRole nodes ⟨initT, steps⟩).steps[i]'(by
            simpa [DagRole.toRole] using hil)).2 :=
        by rw [← evalDag_getD_eq_getElem nodes hs_lt, list_getD_eq _ _ hil]; simp [DagRole.toRole]
      rwa [hEq] at hvars
    · intro hmem
      rcases Term.mem_varsSet.mp hmem with ⟨u, hu, hxu⟩
      exact hrecv_not (Term.mem_subtermsSet.mpr ⟨u, hu, Term.var_mem_subterms_of_mem_vars hxu⟩)
  · rintro ⟨i, hi, hxs, hxnot⟩
    have hil : i < steps.length := by simpa [DagRole.toRole] using hi
    have hs_lt : (steps.getD i (0, 0)).2 < nodes.length := by
      rw [list_getD_eq _ _ hil]
      exact (hsteps steps[i] (List.getElem_mem hil)).2
    refine ⟨i, List.mem_range.mpr hil, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · refine (downClosure_singleMask_getD_iff hwf hs_lt hv).mpr ?_
      rw [hv_eval]
      have hEq : (evalDag nodes)[(steps.getD i (0, 0)).2]'(by rw [evalDag_length]; exact hs_lt) =
          ((DagRole.toRole nodes ⟨initT, steps⟩).steps[i]'hi).2 := by
        rw [← evalDag_getD_eq_getElem nodes hs_lt, list_getD_eq _ _ hil]; simp [DagRole.toRole]
      rw [hEq]
      exact Term.var_mem_subterms_of_mem_vars hxs
    · cases hrc : (downClosure nodes
        (initMaskOfIndices nodes.length (recvPrefixIndices steps i))).getD v false with
      | false => rfl
      | true =>
        exfalso
        have hmem := (downClosure_initMask_getD_iff hwf
          (recvPrefixIndices_subset hsteps hil) hv).mp hrc
        rw [hv_eval, recvPrefixIndices_eval nodes steps hil] at hmem
        rcases Term.mem_subtermsSet.mp hmem with ⟨u, hu, hvu⟩
        have hxu := Term.vars_subset_of_mem_subterms hvu
          (by rw [Term.vars_var]; exact Finset.mem_singleton_self _)
        exact hxnot (Term.mem_varsSet.mpr ⟨u, hu, hxu⟩)

/-- Exact characterization of `isStepVarNode`: matches `Term.varsSet (stepTerms _)`. -/
theorem isStepVarNode_eq_true_iff {nodes : List DagNode} (hwf : DagWellFormed nodes)
    (initT : List ℕ) {steps : List (ℕ × ℕ)}
    (hsteps : ∀ p ∈ steps, p.1 < nodes.length ∧ p.2 < nodes.length)
    {v : ℕ} (hv : v < nodes.length) (htag : nodes[v].tag = 0) :
    isStepVarNode nodes steps v = true ↔
      nodes[v].arg1 ∈ Term.varsSet (stepTerms (DagRole.toRole nodes ⟨initT, steps⟩).steps) := by
  have hv_eval := evalDag_getElem_eq_var hv htag
  rw [isStepVarNode, downClosure_initMask_getD_iff hwf (roleStepIndices_subset hsteps) hv,
    hv_eval, roleStepIndices_eval]
  constructor
  · intro hmem
    rcases Term.mem_subtermsSet.mp hmem with ⟨u, hu, hvu⟩
    exact Term.mem_varsSet.mpr ⟨u, hu, Term.vars_subset_of_mem_subterms hvu
      (by rw [Term.vars_var]; exact Finset.mem_singleton_self _)⟩
  · intro hmem
    rcases Term.mem_varsSet.mp hmem with ⟨u, hu, hxu⟩
    exact Term.mem_subtermsSet.mpr ⟨u, hu, Term.var_mem_subterms_of_mem_vars hxu⟩

/-! ### Polynomial-time protocol well-formedness decider -/

/-- Check whether every term indexed by `initK` in `nodes` is ground (contains no variable
subterms). -/
def initGroundBool (nodes : List DagNode) (initK : List ℕ) : Bool :=
  let cl := downClosure nodes (initMaskOfIndices nodes.length initK)
  (List.range nodes.length).all (fun j =>
    decide (cl.getD j false = false) || decide ((nodes.getD j defaultDagNode).tag ≠ 0))

theorem initGroundBool_eq_true_iff {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {initK : List ℕ} (hinit : ∀ i ∈ initK, i < nodes.length) :
    initGroundBool nodes initK = true ↔
      ∀ t ∈ (initK.map (fun i => (evalDag nodes).getD i (.name 0))).toFinset, t.IsGround := by
  simp only [initGroundBool, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · intro hall t ht
    rw [Term.isGround_iff_vars_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hsub : Term.var x ∈ Term.subtermsSet idKey
        (initK.map (fun i => (evalDag nodes).getD i (.name 0))).toFinset :=
      Term.mem_subtermsSet.mpr ⟨t, ht, Term.var_mem_subterms_of_mem_vars hx⟩
    have hmem_dag : Term.var x ∈ (evalDag nodes).toFinset := by
      rcases List.mem_map.mp (List.mem_toFinset.mp ht) with ⟨i, hi, rfl⟩
      have hil := hinit i hi
      rw [evalDag_getD_eq_getElem nodes hil] at hx
      exact subterms_evalDag_subset hwf hil (Term.var_mem_subterms_of_mem_vars hx)
    rw [List.mem_toFinset, List.mem_iff_getElem] at hmem_dag
    rcases hmem_dag with ⟨j, hj, hjeq⟩
    have hjl : j < nodes.length := by simpa [evalDag_length] using hj
    have hcl : (downClosure nodes (initMaskOfIndices nodes.length initK)).getD j false = true :=
      (downClosure_initMask_getD_iff hwf hinit hjl).mpr (by simpa [hjeq] using hsub)
    have htag0 : nodes[j].tag = 0 := by
      have hct := evalDag_ctorTag hwf hjl
      rw [hjeq] at hct
      simpa using hct.symm
    rcases hall j hjl with hfalse | hne
    · rw [hcl] at hfalse; cases hfalse
    · rw [list_getD_eq _ _ hjl] at hne; exact hne htag0
  · intro hgr j hjl
    by_cases htag : nodes[j].tag = 0
    · left
      cases hcl : (downClosure nodes (initMaskOfIndices nodes.length initK)).getD j false with
      | false => rfl
      | true =>
        exfalso
        have hmem := (downClosure_initMask_getD_iff hwf hinit hjl).mp hcl
        rw [evalDag_getElem_eq_var hjl htag] at hmem
        rcases Term.mem_subtermsSet.mp hmem with ⟨t, ht, hvt⟩
        have hxv := Term.vars_subset_of_mem_subterms hvt
          (by rw [Term.vars_var]; exact Finset.mem_singleton_self _)
        have htg := hgr t ht
        rw [Term.isGround_iff_vars_eq_empty] at htg
        rw [htg] at hxv
        exact Finset.notMem_empty _ hxv
    · right
      rw [list_getD_eq _ _ hjl]
      exact htag

/-- Tuple-level Boolean decider for well-formedness of a `DagRole` relative to `nodes`. -/
def roleWellFormedCore (p : List DagNode × DagRole) : Bool :=
  let nodes := p.1
  let r := p.2
  r.initTerms.all (fun i => decide (i < nodes.length)) &&
  r.steps.all (fun q => decide (q.1 < nodes.length) && decide (q.2 < nodes.length)) &&
  r.initTerms.all (fun i => decide ((nodes.getD i defaultDagNode).tag ≠ 6)) &&
  (let initCl := downClosure nodes (initMaskOfIndices nodes.length r.initTerms)
   (List.range nodes.length).all (fun v =>
     decide (initCl.getD v false = false) ||
     decide ((nodes.getD v defaultDagNode).tag ≠ 0) ||
     isAgVarNode nodes r.steps v)) &&
  (List.range r.steps.length).all (fun i =>
    derivCheckCore ((nodes, r.initTerms ++ recvPrefixIndices r.steps i),
      (r.steps.getD i (0, 0)).2))

theorem roleWellFormedCore_eq_true_iff {nodes : List DagNode} (hwf : DagWellFormed nodes)
    (r : DagRole) :
    roleWellFormedCore (nodes, r) = true ↔
      r.IndicesValid nodes.length ∧ (r.toRole nodes).WellFormed 0 idKey := by
  simp only [roleWellFormedCore, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨hinit_lt, hsteps_lt⟩, hstd⟩, hag⟩, hder⟩
    have hidx : r.IndicesValid nodes.length := ⟨hinit_lt, hsteps_lt⟩
    refine ⟨hidx, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_map.mp (List.mem_toFinset.mp ht) with ⟨i, hi, rfl⟩
      have hil := hinit_lt i hi
      rw [evalDag_getD_eq_getElem nodes hil]
      have hnorm := isNormalized_evalDag hwf hil
      have hne6 : nodes[i].tag ≠ 6 := by
        have := hstd i hi; rwa [list_getD_eq _ _ hil] at this
      have htag := evalDag_ctorTag hwf hil
      have hs : ((evalDag nodes)[i]'(by rw [evalDag_length]; exact hil)).IsStandard := by
        cases he : (evalDag nodes)[i]'(by rw [evalDag_length]; exact hil) with
        | xor _ =>
          rw [he, Term.ctorTag_xor] at htag
          exact absurd htag.symm hne6
        | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
          simp
      exact ⟨hs, hnorm⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      have hql := hsteps_lt q hq
      rw [evalDag_getD_eq_getElem nodes hql.1, evalDag_getD_eq_getElem nodes hql.2]
      exact ⟨isNormalized_evalDag hwf hql.1, isNormalized_evalDag hwf hql.2⟩
    · intro x hx
      rcases Term.mem_varsSet.mp hx with ⟨t, ht, hxt⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp ht) with ⟨i, hi, rfl⟩
      have hil := hinit_lt i hi
      rw [evalDag_getD_eq_getElem nodes hil] at hxt
      have hvar_dag : Term.var x ∈ (evalDag nodes).toFinset :=
        subterms_evalDag_subset hwf hil (Term.var_mem_subterms_of_mem_vars hxt)
      rw [List.mem_toFinset, List.mem_iff_getElem] at hvar_dag
      rcases hvar_dag with ⟨v, hv, hveq⟩
      have hvl : v < nodes.length := by simpa [evalDag_length] using hv
      have htag0 : nodes[v].tag = 0 := by
        have hct := evalDag_ctorTag hwf hvl
        rw [hveq] at hct
        simpa using hct.symm
      have harg : nodes[v].arg1 = x := by
        have hve := evalDag_getElem_eq_var hvl htag0
        rw [hve] at hveq; exact Term.var.inj hveq
      have hcl : (downClosure nodes (initMaskOfIndices nodes.length r.initTerms)).getD v false =
          true := by
        refine (downClosure_initMask_getD_iff hwf hinit_lt hvl).mpr ?_
        rw [hveq]
        exact Term.mem_subtermsSet.mpr ⟨(evalDag nodes).getD i (.name 0), ht, by
          rw [evalDag_getD_eq_getElem nodes hil]; exact Term.var_mem_subterms_of_mem_vars hxt⟩
      rcases hag v hvl with (hfalse | hne0) | hisag
      · rw [hcl] at hfalse; cases hfalse
      · rw [list_getD_eq _ _ hvl] at hne0; exact absurd htag0 hne0
      · rw [← harg]
        exact (isAgVarNode_eq_true_iff hwf r.initTerms hsteps_lt hvl htag0).mp hisag
    · intro i hi
      have hil : i < r.steps.length := by simpa [DagRole.toRole] using hi
      have hd := (derivCheckCore_eq_true_iff nodes (r.initTerms ++ recvPrefixIndices r.steps i)
        (r.steps.getD i (0, 0)).2).mp (hder i hil)
      have hprem_eq :
          ((r.initTerms ++ recvPrefixIndices r.steps i).map
            (fun k => (evalDag nodes).getD k (.name 0))).toFinset =
          (r.toRole nodes).initTerms ∪ receivesUpTo (r.toRole nodes).steps i := by
        rw [List.map_append, List.toFinset_append, DagRole.toRole,
          recvPrefixIndices_eval nodes r.steps hil]
      have htarg_eq : (evalDag nodes).getD (r.steps.getD i (0, 0)).2 (.name 0) =
          ((r.toRole nodes).steps[i]).2 := by
        rw [list_getD_eq _ _ hil]; simp [DagRole.toRole]
      rw [← hprem_eq, ← htarg_eq]
      exact hd.2.2.2
  · rintro ⟨⟨hinit_lt, hsteps_lt⟩, hinit_wf, _, hvars_sub, hder_wf⟩
    refine ⟨⟨⟨⟨hinit_lt, hsteps_lt⟩, ?_⟩, ?_⟩, ?_⟩
    · intro i hi
      have hil := hinit_lt i hi
      rw [list_getD_eq _ _ hil]
      have hstd := (hinit_wf ((evalDag nodes).getD i (.name 0))
        (List.mem_toFinset.mpr (List.mem_map_of_mem hi))).1
      rw [evalDag_getD_eq_getElem nodes hil] at hstd
      have hct := evalDag_ctorTag hwf hil
      cases he : (evalDag nodes)[i]'(by rw [evalDag_length]; exact hil) with
      | xor _ => rw [he] at hstd; simp at hstd
      | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
        rw [he] at hct; simp at hct; omega
    · intro v hvl
      by_cases htag0 : nodes[v].tag = 0
      · cases hcl : (downClosure nodes (initMaskOfIndices nodes.length r.initTerms)).getD v false
        with
        | false => exact Or.inl (Or.inl rfl)
        | true =>
          right
          have hmem := (downClosure_initMask_getD_iff hwf hinit_lt hvl).mp hcl
          rw [evalDag_getElem_eq_var hvl htag0] at hmem
          rcases Term.mem_subtermsSet.mp hmem with ⟨t, ht, hvt⟩
          have hx_init : nodes[v].arg1 ∈ Term.varsSet (r.toRole nodes).initTerms :=
            Term.mem_varsSet.mpr ⟨t, ht, Term.vars_subset_of_mem_subterms hvt
              (by rw [Term.vars_var]; exact Finset.mem_singleton_self _)⟩
          exact (isAgVarNode_eq_true_iff hwf r.initTerms hsteps_lt hvl htag0).mpr
            (hvars_sub hx_init)
      · exact Or.inl (Or.inr (by rw [list_getD_eq _ _ hvl]; exact htag0))
    · intro i hil
      refine (derivCheckCore_eq_true_iff nodes (r.initTerms ++ recvPrefixIndices r.steps i)
        (r.steps.getD i (0, 0)).2).mpr ⟨hwf, ?_, ?_, ?_⟩
      · intro k hk
        rcases List.mem_append.mp hk with h1 | h2
        · exact hinit_lt k h1
        · exact recvPrefixIndices_subset hsteps_lt hil k h2
      · rw [list_getD_eq _ _ hil]
        exact (hsteps_lt r.steps[i] (List.getElem_mem hil)).2
      · have hprem_eq :
            ((r.initTerms ++ recvPrefixIndices r.steps i).map
              (fun k => (evalDag nodes).getD k (.name 0))).toFinset =
            (r.toRole nodes).initTerms ∪ receivesUpTo (r.toRole nodes).steps i := by
          rw [List.map_append, List.toFinset_append, DagRole.toRole,
            recvPrefixIndices_eval nodes r.steps hil]
        have htarg_eq : (evalDag nodes).getD (r.steps.getD i (0, 0)).2 (.name 0) =
            ((r.toRole nodes).steps[i]'(by simpa [DagRole.toRole] using hil)).2 := by
          rw [list_getD_eq _ _ hil]; simp [DagRole.toRole]
        rw [hprem_eq, htarg_eq]
        exact hder_wf i (by simpa [DagRole.toRole] using hil)

/-- Tuple-level core of `protWellFormedBool` on `((nodes, initKnowledge), roles)`. -/
def protWellFormedCore (p : (List DagNode × List ℕ) × List DagRole) : Bool :=
  dagWellFormedBool p.1.1 &&
  p.1.2.all (fun i => decide (i < p.1.1.length)) &&
  initGroundBool p.1.1 p.1.2 &&
  p.2.all (fun r => roleWellFormedCore (p.1.1, r))

/-- Complete polynomial-time Boolean decider for `DagProtocol.WellFormed`. -/
def protWellFormedBool (dp : DagProtocol) : Bool :=
  protWellFormedCore ((dp.nodes, dp.initKnowledge), dp.roles)

/-- Soundness and completeness of `protWellFormedBool`. -/
theorem protWellFormedBool_eq_true_iff (dp : DagProtocol) :
    protWellFormedBool dp = true ↔ dp.WellFormed := by
  simp only [protWellFormedBool, protWellFormedCore, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, DagProtocol.WellFormed, dagWellFormed_iff_bool, Protocol.wellFormed_iff]
  constructor
  · rintro ⟨⟨⟨hwf, hinit_lt⟩, hgr⟩, hroles⟩
    have hgr' := (initGroundBool_eq_true_iff hwf hinit_lt).mp hgr
    refine ⟨hwf, hinit_lt, fun r hr => ((roleWellFormedCore_eq_true_iff hwf r).mp (hroles r hr)).1,
      ?_, ?_⟩
    · intro t ht
      refine ⟨hgr' t ht, ?_⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp ht) with ⟨i, hi, rfl⟩
      have hil := hinit_lt i hi
      rw [evalDag_getD_eq_getElem dp.nodes hil]
      exact isNormalized_evalDag hwf hil
    · intro role hrole
      rcases List.mem_map.mp hrole with ⟨r, hr, rfl⟩
      exact ((roleWellFormedCore_eq_true_iff hwf r).mp (hroles r hr)).2
  · rintro ⟨hwf, hinit_lt, hroles_idx, hinit_wf, hroles_wf⟩
    refine ⟨⟨⟨hwf, hinit_lt⟩, ?_⟩, ?_⟩
    · exact (initGroundBool_eq_true_iff hwf hinit_lt).mpr (fun t ht => (hinit_wf t ht).1)
    · intro r hr
      exact (roleWellFormedCore_eq_true_iff hwf r).mpr
        ⟨hroles_idx r hr, hroles_wf (r.toRole dp.nodes) (List.mem_map_of_mem hr)⟩

/-! ### Native multi-tape polynomial-time certificates -/

open ComputableInPolyTime

/-- Computing `singleMask` is computable in polynomial time. -/
theorem computableInPolyTime_singleMask :
    ComputableInPolyTime (fun p : ℕ × ℕ => singleMask p.1 p.2)
      (encPair encUnary encNat) encBits := by
  unfold singleMask
  refine mapToBitsWithInput (by fun_prop) ?_
  exact decide_eq' (unary_to_binary.comp (snd _ _)) ((snd _ _).comp (fst _ _))

/-- Computing `recvPrefixIndices` is computable in polynomial time. -/
theorem computableInPolyTime_recvPrefixIndices :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => recvPrefixIndices p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encUnary) (encList encNat) := by
  let encIn := encPair (encList (encPair encNat encNat)) encUnary
  have hrange : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => List.range (p.2 + 1)) encIn (encList encUnary) :=
    range.comp (unary_succ.comp (snd _ _))
  have hmap : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => (List.range (p.2 + 1)).map (fun j => (p.1.getD j (0, 0)).1))
      encIn (encList encNat) := by
    refine mapWithInput hrange ?_
    have hstepsQ : ComputableInPolyTime
        (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.1.1) (encPair encIn encUnary)
        (encList (encPair encNat encNat)) := (fst _ _).comp (fst _ _)
    have hjQ : ComputableInPolyTime
        (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.2) (encPair encIn encUnary) encUnary := snd _ _
    have hpair := listGetDWithInput hstepsQ hjQ (0, 0)
    have hfst := (fst _ _).comp hpair
    convert hfst using 1
    funext q
    simp only [Function.comp_apply]
  convert hmap using 1
  funext p
  simp only [recvPrefixIndices]

/-- Computing `roleStepIndices` is computable in polynomial time. -/
theorem computableInPolyTime_roleStepIndices :
    ComputableInPolyTime roleStepIndices
      (encList (encPair encNat encNat)) (encList encNat) := by
  let encS := encList (encPair encNat encNat)
  have hfsts : ComputableInPolyTime (fun s : List (ℕ × ℕ) => s.map Prod.fst)
      encS (encList encNat) :=
    mapWithInput (id' (encIn := encS)) ((fst _ _).comp (snd _ _))
  have hsnds : ComputableInPolyTime (fun s : List (ℕ × ℕ) => s.map Prod.snd)
      encS (encList encNat) :=
    mapWithInput (id' (encIn := encS)) ((snd _ _).comp (snd _ _))
  have hall := listAppend' hfsts hsnds
  convert hall using 1
  funext s
  simp only [roleStepIndices]

/-- Computing `isAgVarNode` is computable in polynomial time. -/
theorem computableInPolyTime_isAgVarNode :
    ComputableInPolyTime
      (fun p : (List DagNode × List (ℕ × ℕ)) × ℕ => isAgVarNode p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encDagNode) (encList (encPair encNat encNat))) encUnary)
      encBool := by
  let encIn := encPair (encPair (encList encDagNode) (encList (encPair encNat encNat))) encUnary
  have hsteps : ComputableInPolyTime
      (fun p : (List DagNode × List (ℕ × ℕ)) × ℕ => p.1.2)
      encIn (encList (encPair encNat encNat)) := (snd _ _).comp (fst _ _)
  have hrange : ComputableInPolyTime
      (fun p : (List DagNode × List (ℕ × ℕ)) × ℕ => List.range p.1.2.length)
      encIn (encList encUnary) :=
    range.comp ((length_list (encPair encNat encNat)).comp hsteps)
  have hany : ComputableInPolyTime
      (fun p : (List DagNode × List (ℕ × ℕ)) × ℕ =>
        (List.range p.1.2.length).any (fun i =>
          (downClosure p.1.1 (singleMask p.1.1.length (p.1.2.getD i (0, 0)).2)).getD p.2 false &&
          decide ((downClosure p.1.1
            (initMaskOfIndices p.1.1.length (recvPrefixIndices p.1.2 i))).getD p.2 false =
            false)))
      encIn encBool := by
    refine anyWithInput hrange ?_
    let encQ := encPair encIn encUnary
    have hnodes : ComputableInPolyTime
        (fun q : ((List DagNode × List (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.1)
        encQ (encList encDagNode) := ((fst _ _).comp (fst _ _)).comp (fst _ _)
    have hlen : ComputableInPolyTime
        (fun q : ((List DagNode × List (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.1.length)
        encQ encUnary := (length_list encDagNode).comp hnodes
    have hst : ComputableInPolyTime
        (fun q : ((List DagNode × List (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.2)
        encQ (encList (encPair encNat encNat)) := ((snd _ _).comp (fst _ _)).comp (fst _ _)
    have hv : ComputableInPolyTime
        (fun q : ((List DagNode × List (ℕ × ℕ)) × ℕ) × ℕ => q.1.2)
        encQ encUnary := (snd _ _).comp (fst _ _)
    have hi : ComputableInPolyTime
        (fun q : ((List DagNode × List (ℕ × ℕ)) × ℕ) × ℕ => q.2)
        encQ encUnary := snd _ _
    have hsi := (snd _ _).comp (listGetDWithInput hst hi (0, 0))
    have hsm := computableInPolyTime_singleMask.comp (hlen.prod hsi)
    have hsendCl := computableInPolyTime_downClosure.comp (hnodes.prod hsm)
    have hsendBit := (listGetD (encA := encBool) (encL := encBits) false).comp (hsendCl.prod hv)
    have hpref := computableInPolyTime_recvPrefixIndices.comp (hst.prod hi)
    have hrm := computableInPolyTime_initMaskOfIndices.comp (hlen.prod hpref)
    have hrecvCl := computableInPolyTime_downClosure.comp (hnodes.prod hrm)
    have hrecvBit := (listGetD (encA := encBool) (encL := encBits) false).comp (hrecvCl.prod hv)
    have hnot := decide_eq' hrecvBit (const false)
    have hbody := hsendBit.bool_and' hnot
    convert hbody using 1
    funext q
    simp only [Function.comp_apply]
  convert hany using 1
  funext p
  simp only [isAgVarNode]

/-- Computing `isStepVarNode` is computable in polynomial time. -/
theorem computableInPolyTime_isStepVarNode :
    ComputableInPolyTime
      (fun p : (List DagNode × List (ℕ × ℕ)) × ℕ => isStepVarNode p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encDagNode) (encList (encPair encNat encNat))) encUnary)
      encBool := by
  let encIn := encPair (encPair (encList encDagNode) (encList (encPair encNat encNat))) encUnary
  have hnodes : ComputableInPolyTime
      (fun p : (List DagNode × List (ℕ × ℕ)) × ℕ => p.1.1) encIn (encList encDagNode) :=
    (fst _ _).comp (fst _ _)
  have hsteps : ComputableInPolyTime
      (fun p : (List DagNode × List (ℕ × ℕ)) × ℕ => p.1.2)
      encIn (encList (encPair encNat encNat)) := (snd _ _).comp (fst _ _)
  have hv : ComputableInPolyTime
      (fun p : (List DagNode × List (ℕ × ℕ)) × ℕ => p.2) encIn encUnary := snd _ _
  have hlen := (length_list encDagNode).comp hnodes
  have hidxs := computableInPolyTime_roleStepIndices.comp hsteps
  have hmask := computableInPolyTime_initMaskOfIndices.comp (hlen.prod hidxs)
  have hcl := computableInPolyTime_downClosure.comp (hnodes.prod hmask)
  have hbit := (listGetD (encA := encBool) (encL := encBits) false).comp (hcl.prod hv)
  convert hbit using 1
  funext p
  simp only [isStepVarNode, Function.comp_apply]

/-- Computing `initGroundBool` is computable in polynomial time. -/
theorem computableInPolyTime_initGroundBool :
    ComputableInPolyTime (fun p : List DagNode × List ℕ => initGroundBool p.1 p.2)
      (encPair (encList encDagNode) (encList encNat)) encBool := by
  let encIn := encPair (encList encDagNode) (encList encNat)
  have hnodes : ComputableInPolyTime
      (fun p : List DagNode × List ℕ => p.1) encIn (encList encDagNode) := fst _ _
  have hinit : ComputableInPolyTime
      (fun p : List DagNode × List ℕ => p.2) encIn (encList encNat) := snd _ _
  have hlen := (length_list encDagNode).comp hnodes
  have hrange : ComputableInPolyTime
      (fun p : List DagNode × List ℕ => List.range p.1.length) encIn (encList encUnary) :=
    range.comp hlen
  have hcl := computableInPolyTime_downClosure.comp
    (hnodes.prod (computableInPolyTime_initMaskOfIndices.comp (hlen.prod hinit)))
  have hall : ComputableInPolyTime
      (fun p : List DagNode × List ℕ =>
        (List.range p.1.length).all (fun j =>
          decide ((downClosure p.1 (initMaskOfIndices p.1.length p.2)).getD j false = false) ||
          decide ((p.1.getD j defaultDagNode).tag ≠ 0)))
      encIn encBool := by
    refine allWithInput hrange ?_
    let encQ := encPair encIn encUnary
    have hclq := hcl.comp (fst encIn encUnary)
    have hj : ComputableInPolyTime
        (fun q : (List DagNode × List ℕ) × ℕ => q.2) encQ encUnary := snd encIn encUnary
    have hbit := (listGetD (encA := encBool) (encL := encBits) false).comp (hclq.prod hj)
    have hnd := listGetDWithInput (hnodes.comp (fst encIn encUnary)) hj defaultDagNode
    have htag := encDagNode_tag_polyTime hnd
    have hbody := (decide_eq' hbit (const false)).bool_or' (decide_ne htag (const 0))
    convert hbody using 1
    funext q
    simp only [Function.comp_apply]
  convert hall using 1
  funext p
  simp only [initGroundBool]

/-- Computing `roleWellFormedCore` is computable in polynomial time. -/
theorem computableInPolyTime_roleWellFormedCore :
    ComputableInPolyTime roleWellFormedCore
      (encPair (encList encDagNode) encDagRole) encBool := by
  let encIn := encPair (encList encDagNode) encDagRole
  have hnodes : ComputableInPolyTime
      (fun p : List DagNode × DagRole => p.1) encIn (encList encDagNode) := fst _ _
  have hr : ComputableInPolyTime
      (fun p : List DagNode × DagRole => p.2) encIn encDagRole := snd _ _
  have hinitT := encDagRole_initTerms_polyTime hr
  have hsteps := encDagRole_steps_polyTime hr
  have hlen : ComputableInPolyTime
      (fun p : List DagNode × DagRole => p.1.length) encIn encUnary :=
    (length_list encDagNode).comp hnodes
  have h1 : ComputableInPolyTime
      (fun p : List DagNode × DagRole =>
        p.2.initTerms.all (fun i => decide (i < p.1.length))) encIn encBool := by
    refine allWithInput hinitT ?_
    exact binary_lt' (snd _ _) (unary_to_binary.comp (hlen.comp (fst _ _)))
  have h2 : ComputableInPolyTime
      (fun p : List DagNode × DagRole =>
        p.2.steps.all (fun q => decide (q.1 < p.1.length) && decide (q.2 < p.1.length)))
      encIn encBool := by
    refine allWithInput hsteps ?_
    have hlenQ : ComputableInPolyTime
        (fun q : (List DagNode × DagRole) × (ℕ × ℕ) => q.1.1.length)
        (encPair encIn (encPair encNat encNat)) encUnary :=
      hlen.comp (fst encIn (encPair encNat encNat))
    have hl := unary_to_binary.comp hlenQ
    exact (binary_lt' ((fst _ _).comp (snd _ _)) hl).bool_and'
      (binary_lt' ((snd _ _).comp (snd _ _)) hl)
  have h3 : ComputableInPolyTime
      (fun p : List DagNode × DagRole =>
        p.2.initTerms.all (fun i => decide ((p.1.getD i defaultDagNode).tag ≠ 6)))
      encIn encBool := by
    refine allWithInput hinitT ?_
    have hnd := listGetD_binary (encA := encDagNode) defaultDagNode
      (hnodes.comp (fst _ _)) (snd _ _)
    exact decide_ne (encDagNode_tag_polyTime hnd) (const 6)
  have h4 : ComputableInPolyTime
      (fun p : List DagNode × DagRole =>
        (List.range p.1.length).all (fun v =>
          decide ((downClosure p.1 (initMaskOfIndices p.1.length p.2.initTerms)).getD v false =
            false) ||
          decide ((p.1.getD v defaultDagNode).tag ≠ 0) ||
          isAgVarNode p.1 p.2.steps v))
      encIn encBool := by
    have hcl := computableInPolyTime_downClosure.comp
      (hnodes.prod (computableInPolyTime_initMaskOfIndices.comp (hlen.prod hinitT)))
    refine allWithInput (range.comp hlen) ?_
    have hv : ComputableInPolyTime
        (fun q : (List DagNode × DagRole) × ℕ => q.2) (encPair encIn encUnary) encUnary :=
      snd encIn encUnary
    have hbit := (listGetD (encA := encBool) (encL := encBits) false).comp
      ((hcl.comp (fst encIn encUnary)).prod hv)
    have hnd := listGetDWithInput (hnodes.comp (fst encIn encUnary)) hv defaultDagNode
    have htag := encDagNode_tag_polyTime hnd
    have hag := computableInPolyTime_isAgVarNode.comp
      (((hnodes.comp (fst encIn encUnary)).prod (hsteps.comp (fst encIn encUnary))).prod hv)
    have hbody := ((decide_eq' hbit (const false)).bool_or' (decide_ne htag (const 0))).bool_or' hag
    convert hbody using 1
    funext q
    simp only [Function.comp_apply]
  have h5 : ComputableInPolyTime
      (fun p : List DagNode × DagRole =>
        (List.range p.2.steps.length).all (fun i =>
          derivCheckCore ((p.1, p.2.initTerms ++ recvPrefixIndices p.2.steps i),
            (p.2.steps.getD i (0, 0)).2)))
      encIn encBool := by
    refine allWithInput (range.comp ((length_list (encPair encNat encNat)).comp hsteps)) ?_
    have hi : ComputableInPolyTime
        (fun q : (List DagNode × DagRole) × ℕ => q.2) (encPair encIn encUnary) encUnary :=
      snd encIn encUnary
    have hstq := hsteps.comp (fst encIn encUnary)
    have hpref := computableInPolyTime_recvPrefixIndices.comp (hstq.prod hi)
    have hprem := listAppend' (hinitT.comp (fst encIn encUnary)) hpref
    have htarg := (snd _ _).comp (listGetDWithInput hstq hi (0, 0))
    have hbody := computableInPolyTime_derivCheckCore.comp
      (((hnodes.comp (fst encIn encUnary)).prod hprem).prod htarg)
    convert hbody using 1
    funext q
    simp only [Function.comp_apply]
  have hall := (((h1.bool_and' h2).bool_and' h3).bool_and' h4).bool_and' h5
  convert hall using 1
  funext p
  simp only [roleWellFormedCore]

/-- Computing `protWellFormedCore` is computable in polynomial time. -/
theorem computableInPolyTime_protWellFormedCore :
    ComputableInPolyTime protWellFormedCore
      (encPair (encPair (encList encDagNode) (encList encNat)) (encList encDagRole)) encBool := by
  let encIn := encPair (encPair (encList encDagNode) (encList encNat)) (encList encDagRole)
  have hnodes : ComputableInPolyTime
      (fun p : (List DagNode × List ℕ) × List DagRole => p.1.1) encIn (encList encDagNode) :=
    (fst _ _).comp (fst _ _)
  have hinit : ComputableInPolyTime
      (fun p : (List DagNode × List ℕ) × List DagRole => p.1.2) encIn (encList encNat) :=
    (snd _ _).comp (fst _ _)
  have hroles : ComputableInPolyTime
      (fun p : (List DagNode × List ℕ) × List DagRole => p.2) encIn (encList encDagRole) :=
    snd _ _
  have hlen := (length_list encDagNode).comp hnodes
  have h1 := computableInPolyTime_dagWellFormedBool.comp hnodes
  have h2 : ComputableInPolyTime
      (fun p : (List DagNode × List ℕ) × List DagRole =>
        p.1.2.all (fun i => decide (i < p.1.1.length))) encIn encBool := by
    refine allWithInput hinit ?_
    exact binary_lt' (snd _ _) (unary_to_binary.comp (hlen.comp (fst _ _)))
  have h3 := computableInPolyTime_initGroundBool.comp (hnodes.prod hinit)
  have h4 : ComputableInPolyTime
      (fun p : (List DagNode × List ℕ) × List DagRole =>
        p.2.all (fun r => roleWellFormedCore (p.1.1, r))) encIn encBool := by
    refine allWithInput hroles ?_
    have hbody := computableInPolyTime_roleWellFormedCore.comp
      ((hnodes.comp (fst _ _)).prod (snd _ _))
    convert hbody using 1
    funext q
    simp only [Function.comp_apply]
  have hall := ((h1.bool_and' h2).bool_and' h3).bool_and' h4
  convert hall using 1
  funext p
  simp only [protWellFormedCore, Function.comp_apply]

/-- Computing `protWellFormedBool` is computable in polynomial time. -/
theorem computableInPolyTime_protWellFormedBool :
    ComputableInPolyTime protWellFormedBool encDagProtocol encBool := by
  have hnodes := encDagProtocol_nodes_polyTime (id' (encIn := encDagProtocol))
  have hinit := encDagProtocol_initKnowledge_polyTime (id' (encIn := encDagProtocol))
  have hroles := encDagProtocol_roles_polyTime (id' (encIn := encDagProtocol))
  have hcomp := computableInPolyTime_protWellFormedCore.comp ((hnodes.prod hinit).prod hroles)
  convert hcomp using 1
  funext a
  simp only [protWellFormedBool, Function.comp_apply]

/-! ### Representation completeness -/

/-- Every well-formed protocol admits a canonical DAG representation whose node count equals
`|(protSubterms prot)|`. -/
theorem exists_dagProtocol_of_wellFormed (prot : Protocol ℕ ℕ ℕ)
    (hprot : prot.WellFormed 0 idKey) :
    ∃ dp : DagProtocol,
      dp.WellFormed ∧
      dp.toProtocol = prot ∧
      dp.nodes.length = (protSubterms prot).card := by
  let S := protSubterms prot
  have hS_norm : ∀ u ∈ S, Term.IsNormalized 0 u := by
    intro u hu
    rcases mem_protSubterms.mp hu with ⟨t, ht, hut⟩
    have ht_norm : Term.IsNormalized 0 t := by
      rcases ht with h1 | ⟨r, hr, htr⟩
      · exact (hprot.1 t h1).2
      · have hrf := hprot.2 r hr
        rcases Finset.mem_union.mp htr with hri | hrs
        · exact (hrf.1 t hri).2
        · rcases mem_stepTerms.mp hrs with ⟨p, hp, rfl | rfl⟩
          · exact (hrf.2.1 p hp).1
          · exact (hrf.2.1 p hp).2
    exact Term.isNormalized_of_mem_subterms ht_norm hut
  rcases dagOfTermSet_spec hS_norm with ⟨hwf, hlen, htoFinset, _⟩
  have hS_closed : Term.subtermsSet idKey S = S := by
    ext w
    constructor
    · intro hw
      rcases Term.mem_subtermsSet.mp hw with ⟨u, hu, hwu⟩
      exact mem_protSubterms_trans hu hwu
    · intro hw; exact Term.subset_subtermsSet _ _ hw
  let nodes := dagOfTermSet S
  have hmem_eval : ∀ u ∈ S, u ∈ evalDag nodes := fun u hu => by
    rw [← List.mem_toFinset, htoFinset, hS_closed]; exact hu
  have hidx_lt : ∀ u ∈ S, (evalDag nodes).idxOf u < nodes.length := fun u hu => by
    have := List.idxOf_lt_length_of_mem (hmem_eval u hu)
    simpa [evalDag_length] using this
  have heval_idx : ∀ u ∈ S, (evalDag nodes).getD ((evalDag nodes).idxOf u) (.name 0) = u := by
    intro u hu
    have hlt := List.idxOf_lt_length_of_mem (hmem_eval u hu)
    rw [list_getD_eq _ _ hlt, List.getElem_idxOf]
  let mkRole : Role ℕ ℕ ℕ → DagRole := fun r =>
    ⟨r.initTerms.toList.map (fun u => (evalDag nodes).idxOf u),
     r.steps.map (fun p => ((evalDag nodes).idxOf p.1, (evalDag nodes).idxOf p.2))⟩
  let dp : DagProtocol :=
    ⟨nodes, prot.initKnowledge.toList.map (fun u => (evalDag nodes).idxOf u),
     prot.roles.map mkRole⟩
  have htoProt : dp.toProtocol = prot := by
    refine Protocol.ext ?_ ?_
    · ext w
      simp only [DagProtocol.toProtocol, dp, List.mem_toFinset, List.mem_map, Finset.mem_toList]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        rw [heval_idx u (initKnowledge_subset_protSubterms prot hu)]; exact hu
      · intro hw
        exact ⟨(evalDag nodes).idxOf w, ⟨w, hw, rfl⟩,
          heval_idx w (initKnowledge_subset_protSubterms prot hw)⟩
    · simp only [DagProtocol.toProtocol, dp, List.map_map]
      rw [List.map_congr_left (g := id) (fun r hr => ?_), List.map_id]
      refine Role.ext ?_ ?_
      · ext w
        simp only [Function.comp_apply, DagRole.toRole, mkRole, List.mem_toFinset, List.mem_map,
          Finset.mem_toList]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          rw [heval_idx u (role_terms_subset_protSubterms hr (Finset.mem_union_left _ hu))]
          exact hu
        · intro hw
          exact ⟨(evalDag nodes).idxOf w, ⟨w, hw, rfl⟩,
            heval_idx w (role_terms_subset_protSubterms hr (Finset.mem_union_left _ hw))⟩
      · simp only [Function.comp_apply, DagRole.toRole, mkRole, List.map_map]
        have hstep_congr :
            List.map ((fun p : ℕ × ℕ =>
              ((evalDag nodes).getD p.1 (.name 0), (evalDag nodes).getD p.2 (.name 0))) ∘
              fun p : Term ℕ ℕ ℕ × Term ℕ ℕ ℕ =>
                ((evalDag nodes).idxOf p.1, (evalDag nodes).idxOf p.2)) r.steps =
            List.map id r.steps := by
          refine List.map_congr_left (fun p hp => ?_)
          have hp1 := role_terms_subset_protSubterms hr
            (Finset.mem_union_right _ (mem_stepTerms.mpr ⟨p, hp, Or.inl rfl⟩))
          have hp2 := role_terms_subset_protSubterms hr
            (Finset.mem_union_right _ (mem_stepTerms.mpr ⟨p, hp, Or.inr rfl⟩))
          exact Prod.ext (heval_idx p.1 hp1) (heval_idx p.2 hp2)
        rw [hstep_congr, List.map_id]
        rfl
  refine ⟨dp, ⟨hwf, ?_, ?_, by rw [htoProt]; exact hprot⟩, htoProt, ?_⟩
  · intro i hi
    rcases List.mem_map.mp hi with ⟨u, hu, rfl⟩
    exact hidx_lt u (initKnowledge_subset_protSubterms prot (Finset.mem_toList.mp hu))
  · intro dr hdr
    rcases List.mem_map.mp hdr with ⟨r, hr, rfl⟩
    constructor
    · intro i hi
      rcases List.mem_map.mp hi with ⟨u, hu, rfl⟩
      exact hidx_lt u (role_terms_subset_protSubterms hr
        (Finset.mem_union_left _ (Finset.mem_toList.mp hu)))
    · intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact ⟨hidx_lt p.1 (role_terms_subset_protSubterms hr
          (Finset.mem_union_right _ (mem_stepTerms.mpr ⟨p, hp, Or.inl rfl⟩))),
        hidx_lt p.2 (role_terms_subset_protSubterms hr
          (Finset.mem_union_right _ (mem_stepTerms.mpr ⟨p, hp, Or.inr rfl⟩)))⟩
  · simpa [dp, nodes, hS_closed] using hlen

/-! ### Subterm containment and polynomial atom/size bounds -/

/-- Every protocol subterm of a well-formed `DagProtocol` appears in `evalDag dp.nodes`. -/
theorem protSubterms_toProtocol_subset_evalDag {dp : DagProtocol} (hwf : dp.WellFormed) :
    protSubterms dp.toProtocol ⊆ (evalDag dp.nodes).toFinset := by
  intro w hw
  rcases mem_protSubterms.mp hw with ⟨t, ht, hwt⟩
  rcases ht with hinit | ⟨role, hrole, htr⟩
  · rcases List.mem_map.mp (List.mem_toFinset.mp hinit) with ⟨i, hi, rfl⟩
    have hil := hwf.2.1 i hi
    rw [evalDag_getD_eq_getElem dp.nodes hil] at hwt
    exact subterms_evalDag_subset hwf.1 hil hwt
  · rcases List.mem_map.mp hrole with ⟨r, hr, rfl⟩
    have hidx := hwf.2.2.1 r hr
    rcases Finset.mem_union.mp htr with hri | hrs
    · rcases List.mem_map.mp (List.mem_toFinset.mp hri) with ⟨i, hi, rfl⟩
      have hil := hidx.1 i hi
      rw [evalDag_getD_eq_getElem dp.nodes hil] at hwt
      exact subterms_evalDag_subset hwf.1 hil hwt
    · rcases mem_stepTerms.mp hrs with ⟨q, hq, rfl | rfl⟩
      · rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        have hpl := (hidx.2 p hp).1
        rw [evalDag_getD_eq_getElem dp.nodes hpl] at hwt
        exact subterms_evalDag_subset hwf.1 hpl hwt
      · rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        have hpl := (hidx.2 p hp).2
        rw [evalDag_getD_eq_getElem dp.nodes hpl] at hwt
        exact subterms_evalDag_subset hwf.1 hpl hwt

/-- Cardinality of `protSubterms dp.toProtocol` is bounded by `dp.nodes.length`. -/
theorem card_protSubterms_toProtocol_le {dp : DagProtocol} (hwf : dp.WellFormed) :
    (protSubterms dp.toProtocol).card ≤ dp.nodes.length := by
  calc (protSubterms dp.toProtocol).card
      ≤ (evalDag dp.nodes).toFinset.card := Finset.card_le_card
          (protSubterms_toProtocol_subset_evalDag hwf)
    _ ≤ (evalDag dp.nodes).length := List.toFinset_card_le _
    _ = dp.nodes.length := evalDag_length dp.nodes

/-- Maximum `arg1` identifier appearing among all nodes of a DAG (upper-bounds every variable,
name, and key occurring in `evalDag nodes`). -/
def maxAtomDag (nodes : List DagNode) : ℕ :=
  (nodes.map DagNode.arg1).foldr max 0

theorem arg1_le_maxAtomDag {nodes : List DagNode} {nd : DagNode} (h : nd ∈ nodes) :
    nd.arg1 ≤ maxAtomDag nodes := by
  induction nodes with
  | nil => cases h
  | cons a as ih =>
    simp only [maxAtomDag, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | has
    · exact le_max_left _ _
    · exact le_trans (ih has) (le_max_right _ _)

/-- Every variable, name, and key appearing in `evalDag nodes` is strictly less than
`maxAtomDag nodes + 2`. -/
theorem evalDag_atomsIn_maxAtomDag {nodes : List DagNode} (hwf : DagWellFormed nodes)
    {i : ℕ} (hi : i < nodes.length) :
    Term.AtomsIn (Finset.range (maxAtomDag nodes + 2)) (Finset.range (maxAtomDag nodes + 2))
      ((evalDag nodes)[i]'(by rw [evalDag_length]; exact hi)) := by
  rw [Term.atomsIn_iff_subterms]
  constructor
  · intro x hx
    have hmem := subterms_evalDag_subset hwf hi hx
    rw [List.mem_toFinset, List.mem_iff_getElem] at hmem
    rcases hmem with ⟨j, hj, hjeq⟩
    have hjl : j < nodes.length := by simpa [evalDag_length] using hj
    have htag0 : nodes[j].tag = 0 := by
      have hct := evalDag_ctorTag hwf hjl
      rw [hjeq] at hct
      simpa using hct.symm
    have hve := evalDag_getElem_eq_var hjl htag0
    rw [hve] at hjeq
    have hxeq : nodes[j].arg1 = x := Term.var.inj hjeq
    have hle := arg1_le_maxAtomDag (List.getElem_mem hjl)
    exact Finset.mem_range.mpr (by omega)
  · intro a ha
    have hmem := subterms_evalDag_subset hwf hi ha
    rw [List.mem_toFinset, List.mem_iff_getElem] at hmem
    rcases hmem with ⟨j, hj, hjeq⟩
    have hjl : j < nodes.length := by simpa [evalDag_length] using hj
    have htag1 : nodes[j].tag = 1 := by
      have hct := evalDag_ctorTag hwf hjl
      rw [hjeq] at hct
      simpa using hct.symm
    have hne := evalDag_getElem_eq_name hjl htag1
    rw [hne] at hjeq
    have haeq : nodes[j].arg1 = a := Term.name.inj hjeq
    have hle := arg1_le_maxAtomDag (List.getElem_mem hjl)
    exact Finset.mem_range.mpr (by omega)

/-- Every term in `protSubterms dp.toProtocol` has all atoms below `maxAtomDag dp.nodes + 2`. -/
theorem protSubterms_toProtocol_atomsIn_maxAtomDag {dp : DagProtocol} (hwf : dp.WellFormed) :
    ∀ t ∈ protSubterms dp.toProtocol,
      Term.AtomsIn (Finset.range (maxAtomDag dp.nodes + 2))
        (Finset.range (maxAtomDag dp.nodes + 2)) t := by
  intro t ht
  have hmem := protSubterms_toProtocol_subset_evalDag hwf ht
  rw [List.mem_toFinset, List.mem_iff_getElem] at hmem
  rcases hmem with ⟨i, hi, rfl⟩
  exact evalDag_atomsIn_maxAtomDag hwf.1 (by simpa [evalDag_length] using hi)

/-- Every `arg1` in `nodes` is strictly bounded by `2 ^ (encList encDagNode nodes).length`. -/
theorem maxAtomDag_lt_two_pow_encList (nodes : List DagNode) :
    maxAtomDag nodes < 2 ^ (encList encDagNode nodes).length := by
  induction nodes with
  | nil => simp [maxAtomDag]
  | cons nd rest ih =>
    simp only [maxAtomDag, List.map_cons, List.foldr_cons]
    have hlen_cons : (encList encDagNode (nd :: rest)).length =
        2 * (encDagNode nd).length + 1 + (encList encDagNode rest).length := by
      simp [length_encList]
    have h1 : nd.arg1 < 2 ^ (encList encDagNode (nd :: rest)).length := by
      have hsz : nd.arg1 < 2 ^ nd.arg1.size := Nat.lt_size_self nd.arg1
      have hle1 : nd.arg1.size = (encNat nd.arg1).length := (length_encNat_eq_size nd.arg1).symm
      have hle2 : (encNat nd.arg1).length ≤ (encDagNode nd).length := encDagNode_arg1_length_le nd
      have hle3 : (encDagNode nd).length ≤ (encList encDagNode (nd :: rest)).length := by omega
      exact lt_of_lt_of_le (hle1 ▸ hsz) (Nat.pow_le_pow_right (by omega) (le_trans hle2 hle3))
    have h2 : maxAtomDag rest < 2 ^ (encList encDagNode (nd :: rest)).length :=
      lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (by omega))
    exact max_lt h1 h2

/-- Number of DAG nodes is bounded by the bit-length of `encDagProtocol dp`. -/
theorem nodes_length_le_encDagProtocol (dp : DagProtocol) :
    dp.nodes.length ≤ (encDagProtocol dp).length :=
  le_trans (length_le_length_encList encDagNode dp.nodes) (encDagProtocol_nodes_length_le dp)

/-- Number of roles is bounded by the bit-length of `encDagProtocol dp`. -/
theorem roles_length_le_encDagProtocol (dp : DagProtocol) :
    dp.roles.length ≤ (encDagProtocol dp).length :=
  le_trans (length_le_length_encList encDagRole dp.roles) (encDagProtocol_roles_length_le dp)

/-- Total number of steps across all roles is bounded by the bit-length of `encDagProtocol dp`. -/
theorem sum_role_steps_le_encDagProtocol (dp : DagProtocol) :
    (dp.roles.map (fun r => r.steps.length)).sum ≤ (encDagProtocol dp).length := by
  have hle : (dp.roles.map (fun r => r.steps.length)).sum ≤
      (dp.roles.map (fun r => (encDagRole r).length)).sum := by
    have haux : ∀ l : List DagRole,
        (l.map (fun r => r.steps.length)).sum ≤ (l.map (fun r => (encDagRole r).length)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hr : r.steps.length ≤ (encDagRole r).length :=
          le_trans (length_le_length_encList (encPair encNat encNat) r.steps)
            (encDagRole_steps_length_le r)
        omega
    exact haux dp.roles
  exact le_trans hle (le_trans (sum_length_le_length_encList (enc := encDagRole) dp.roles)
    (encDagProtocol_roles_length_le dp))

/-- Every single role has at most `(encDagProtocol dp).length` steps. -/
theorem role_steps_length_le_encDagProtocol {dp : DagProtocol} {r : DagRole} (hr : r ∈ dp.roles) :
    r.steps.length ≤ (encDagProtocol dp).length := by
  exact le_trans
    (List.le_sum_of_mem (List.mem_map_of_mem (f := fun r : DagRole => r.steps.length) hr))
    (sum_role_steps_le_encDagProtocol dp)

/-- Linear bit-length bound for any atom identifier below `(maxAtomDag dp.nodes + 2) +
K * |(protSubterms dp.toProtocol)|`. -/
theorem length_encNat_of_lt_atomBound (K : ℕ) {dp : DagProtocol} (hwf : dp.WellFormed)
    {a : ℕ} (ha : a < (maxAtomDag dp.nodes + 2) + K * (protSubterms dp.toProtocol).card) :
    (encNat a).length ≤ (encDagProtocol dp).length + K + 3 := by
  let L := (encDagProtocol dp).length
  have hM : maxAtomDag dp.nodes < 2 ^ L :=
    lt_of_lt_of_le (maxAtomDag_lt_two_pow_encList dp.nodes)
      (Nat.pow_le_pow_right (by omega) (encDagProtocol_nodes_length_le dp))
  have hP : (protSubterms dp.toProtocol).card ≤ L :=
    le_trans (card_protSubterms_toProtocol_le hwf) (nodes_length_le_encDagProtocol dp)
  have hL : L < 2 ^ L := Nat.lt_two_pow_self
  have hK : K < 2 ^ K := Nat.lt_two_pow_self
  have hKL : K * (protSubterms dp.toProtocol).card ≤ 2 ^ K * 2 ^ L :=
    Nat.mul_le_mul (le_of_lt hK) (le_trans hP (le_of_lt hL))
  have hpow : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hpowK : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have halt : a < 2 ^ (L + K + 3) := by
    have h3 : (2 ^ K + 3) * 2 ^ L ≤ 2 ^ (L + K + 3) := by
      have hadd : 2 ^ (L + K + 3) = 8 * 2 ^ K * 2 ^ L := by
        rw [Nat.pow_add, Nat.pow_add]; ring
      rw [hadd]
      nlinarith
    have hsum : (maxAtomDag dp.nodes + 2) + K * (protSubterms dp.toProtocol).card ≤
        (2 ^ K + 3) * 2 ^ L := by
      nlinarith
    omega
  exact length_encNat_le_of_lt_two_pow halt

end Papers.arxiv_2506_24072
