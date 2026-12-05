module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Augusto Rizzi Salvadori, "$Δ$-Nets:
   Interaction-Based System for Optimal Parallel $λ$-Reduction", arXiv:2505.20314,
   https://arxiv.org/abs/2505.20314. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20314.CoreNet

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Inductive Translation $\phi_S : \Lambda_S \to \Delta_S^c$ (`arXiv:2505.20314`)

This module formalizes the Figure 4 inductive translation $\phi_S$ from $\lambda S$-terms to
canonical $\Delta S$-nets (Section 3, `main.tex:452-604`), including level assignment, level
deltas $d_i = l_i - (l + 1)$, omission of 1-port delta-0 replicators, eraser placement in
$\lambda A, \lambda K$, and root-node invariance under core interactions.

## Main definitions

- `AgentKind.isRoot`, `DeltaNet.rootNodes`, `emptyNet`.
- `FragResult`, `splitBVars`, `repAuxWires`, `buildFrag`, `FragInv`.
- `translateTerm`, `phiQ`: Figure 4 translation $\phi_S$.

## Main results

- `rootNodes_card_of_netIso`, `rootNodes_applySpec`, `rootNodes_of_coreStep`.
- `buildFrag_inv`, `translateTerm_invariants`.
- `inSystem_translateTerm`, `rootNodes_translateTerm`.
-/

public section

namespace Papers.arxiv_2505_20314

open Cslib
open Cslib.LambdaCalculus.LocallyNameless.Untyped

universe u


/-- Decidable check for whether a node kind is `.root`. -/
@[expose] def AgentKind.isRoot {Var : Type u} : AgentKind Var → Bool
  | .root => true
  | _ => false

/-- The finset of root nodes of a `DeltaNet`. -/
@[expose] def DeltaNet.rootNodes {Var : Type u} (N : DeltaNet Var) : Finset ℕ :=
  N.nodes.filter fun v ↦ (N.kind v).isRoot

/-- Net isomorphism preserves the number of root nodes. -/
theorem rootNodes_card_of_netIso {Var : Type u} {N₁ N₂ : DeltaNet Var} (e : NetIso N₁ N₂) :
    N₁.rootNodes.card = N₂.rootNodes.card := by
  refine Finset.card_bij (fun v _ ↦ e.toFun v) ?_ ?_ ?_
  · intro v hv
    simp only [DeltaNet.rootNodes, Finset.mem_filter] at hv ⊢
    exact ⟨e.map_mem v hv.1, by rw [e.map_kind v hv.1]; exact hv.2⟩
  · intro u hu v hv h
    exact e.injOn (Finset.mem_filter.1 hu).1 (Finset.mem_filter.1 hv).1 h
  · intro w hw
    simp only [DeltaNet.rootNodes, Finset.mem_filter] at hw
    refine ⟨e.invFun w, Finset.mem_filter.2 ⟨e.inv_mem w hw.1, ?_⟩, e.right_inv w hw.1⟩
    have hk := e.map_kind (e.invFun w) (e.inv_mem w hw.1)
    rw [e.right_inv w hw.1] at hk
    rw [← hk]; exact hw.2

/-- Every `applySpec` that removes and adds only non-root nodes preserves `rootNodes` exactly. -/
theorem rootNodes_applySpec {Var : Type u} {N : DeltaNet Var} {sp : LocalSpec Var}
    (hv : ValidSpec N sp)
    (hrem : ∀ v ∈ sp.removed, (N.kind v).isRoot = false)
    (hadd : ∀ p ∈ sp.addedNodes, p.2.isRoot = false) :
    (applySpec N sp hv).rootNodes = N.rootNodes := by
  ext v
  simp only [DeltaNet.rootNodes, Finset.mem_filter]
  rw [applySpec_nodes, applySpec_kind]
  simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨hvN, hvnr⟩ | ⟨⟨w, kw⟩, hwk, rfl⟩, hroot⟩
    · have hnot : v ∉ sp.addedNodes.map Prod.fst := by
        intro hm; rcases List.mem_map.1 hm with ⟨⟨a, ka⟩, ha, rfl⟩
        exact hv.added_fresh (a, ka) ha hvN
      rw [find?_eq_none_of_not_mem hnot] at hroot
      exact ⟨hvN, hroot⟩
    · rw [find?_eq_some_of_mem_nodup hv.added_nodup hwk] at hroot
      rw [hadd (w, kw) hwk] at hroot
      cases hroot
  · rintro ⟨hvN, hroot⟩
    have hvnr : v ∉ sp.removed := fun hr ↦ by rw [hrem v hr] at hroot; cases hroot
    have hnot : v ∉ sp.addedNodes.map Prod.fst := by
      intro hm; rcases List.mem_map.1 hm with ⟨⟨a, ka⟩, ha, rfl⟩
      exact hv.added_fresh (a, ka) ha hvN
    refine ⟨Or.inl ⟨hvN, hvnr⟩, ?_⟩
    rw [find?_eq_none_of_not_mem hnot]
    exact hroot

/-- Core interaction steps preserve the root node set exactly. -/
theorem rootNodes_of_coreStep {Var : Type u} {S : Calculus} {N N' : DeltaNet Var}
    (hstep : CoreStep S N N') : N'.rootNodes = N.rootNodes := by
  obtain ⟨_, a, b, base, rk, sp, hap, hfresh, hspec, rfl⟩ := hstep
  have hka_nr : (N.kind a).isRoot = false := by
    have ha := hap.2.2.2.1
    cases h : N.kind a <;> simp_all [AgentKind.isRoot]
  have hkb_nr : (N.kind b).isRoot = false := by
    have hb := hap.2.2.2.2.1
    cases h : N.kind b <;> simp_all [AgentKind.isRoot]
  refine rootNodes_applySpec _ ?_ ?_
  · intro v hv
    rcases coreSpec_eq_some_cases hspec with
      ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl⟩ <;>
    · simp only [annSpec_removed, bipartiteCommSpec_removed, Finset.mem_insert,
        Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
  · intro p hp
    rcases coreSpec_eq_some_cases hspec with
      ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    · cases hp
    · cases hp
    · simp only [bipartiteCommSpec_addedNodes, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨_, _, rfl⟩ | ⟨_, h, _⟩ <;> [rfl; omega]
    · simp only [bipartiteCommSpec_addedNodes, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨_, _, rfl⟩ | ⟨_, h, _⟩ <;> [rfl; omega]
    · simp only [bipartiteCommSpec_addedNodes, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    · cases hp
    · simp only [bipartiteCommSpec_addedNodes, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- The empty net (no nodes, no loops) belongs to every subsystem $\Delta_S$. -/
@[expose] def emptyNet (Var : Type u) : DeltaNet Var where
  nodes := ∅
  kind := fun _ ↦ .fan
  mate := id
  loops := 0
  mate_involutive := fun _ ↦ rfl
  mate_ne_self := fun _ h _ ↦ by simp at h
  mate_live := fun _ h _ ↦ by simp at h
  mate_dead := fun _ _ ↦ rfl

theorem inSystem_emptyNet {Var : Type u} (S : Calculus) : InSystem S (emptyNet Var) := by
  intro v hv; simp [emptyNet] at hv

/-! ### Inductive Translation $\phi_S$ (Figure 4, `main.tex:486-604`) -/

/-- Output of translating an open $\lambda$-term fragment into a $\Delta$-net fragment:
next fresh node ID, allocated `(id, kind)` pairs, internal/top wires, and unresolved bound-variable
occurrences `(deBruijnIdx, consumerPort, termLevel)` leaving the bottom interface. -/
structure FragResult (Var : Type u) where
  /-- Next unused node identifier strictly above all allocated nodes. -/
  next : ℕ
  /-- Newly allocated `(nodeId, kind)` pairs inside `[start, next)`. -/
  nodes : List (ℕ × AgentKind Var)
  /-- Undirected port wires created inside the fragment (including the wire to `topPort`). -/
  wires : List (Port × Port)
  /-- Unresolved bound-variable occurrences `(deBruijnIdx, consumerPort, level)` in left-to-right
  order. -/
  bvars : List (ℕ × Port × ℕ)

/-- Partition unresolved bound-variable occurrences under a $\lambda$-binder into those bound at
index `0` (returned as `(consumerPort, level)`) and outer bound variables (index decremented by
`1`). -/
@[expose] def splitBVars :
    List (ℕ × Port × ℕ) → List (Port × ℕ) × List (ℕ × Port × ℕ)
  | [] => ([], [])
  | (0, p, l) :: rest =>
    let (b0, outer) := splitBVars rest
    ((p, l) :: b0, outer)
  | (k + 1, p, l) :: rest =>
    let (b0, outer) := splitBVars rest
    (b0, (k, p, l) :: outer)

/-- Build auxiliary wires `((r, i + 1), p)` from a replicator `r` to a list of consumer ports. -/
@[expose] def repAuxWires (r : ℕ) : List (Port × ℕ) → ℕ → List (Port × Port)
  | [], _ => []
  | (p, _) :: rest, idx => ((r, idx + 1), p) :: repAuxWires r rest (idx + 1)

/-- Inductive Figure 4 fragment translation `[t]_l` connected upward to `topPort` with fresh node
IDs starting at `next` (`main.tex:486-604`). -/
@[expose] def buildFrag {Var : Type u} (S : Calculus) :
    Term Var → ℕ → Port → ℕ → FragResult Var
  | .bvar i, l, topPort, next =>
    ⟨next, [], [], [(i, topPort, l)]⟩
  | .fvar x, _, topPort, next =>
    ⟨next + 1, [(next, .fvar x)], [(topPort, (next, 0))], []⟩
  | .app M N, l, topPort, next =>
    let a := next
    let rM := buildFrag S M l (a, 0) (next + 1)
    let rN := buildFrag S N (l + 1) (a, 2) rM.next
    ⟨rN.next,
      (a, .fan) :: (rM.nodes ++ rN.nodes),
      (topPort, (a, 1)) :: (rM.wires ++ rN.wires),
      rM.bvars ++ rN.bvars⟩
  | .abs body, l, topPort, next =>
    let a := next
    let rB := buildFrag S body l (a, 1) (next + 1)
    let (b0, outer) := splitBVars rB.bvars
    match b0 with
    | [] =>
      let e := rB.next
      ⟨e + 1,
        (a, .fan) :: (e, .eraser) :: rB.nodes,
        (topPort, (a, 0)) :: ((a, 2), (e, 0)) :: rB.wires,
        outer⟩
    | [(p, l₀)] =>
      if S = .L ∨ S = .A ∨ l₀ = l + 1 then
        ⟨rB.next,
          (a, .fan) :: rB.nodes,
          (topPort, (a, 0)) :: ((a, 2), p) :: rB.wires,
          outer⟩
      else
        let r := rB.next
        let ds : List ℤ := [(l₀ : ℤ) - ((l + 1 : ℕ) : ℤ)]
        ⟨r + 1,
          (a, .fan) :: (r, .replicator (l + 1) ds) :: rB.nodes,
          (topPort, (a, 0)) :: ((a, 2), (r, 0)) :: ((r, 1), p) :: rB.wires,
          outer⟩
    | x :: y :: rest =>
      let bs := x :: y :: rest
      let r := rB.next
      let ds : List ℤ := bs.map fun (_, li) ↦ (li : ℤ) - ((l + 1 : ℕ) : ℤ)
      ⟨r + 1,
        (a, .fan) :: (r, .replicator (l + 1) ds) :: rB.nodes,
        (topPort, (a, 0)) :: ((a, 2), (r, 0)) :: (repAuxWires r bs 0 ++ rB.wires),
        outer⟩

/-- Structural invariants of `buildFrag` proved by induction on `t`. -/
structure FragInv {Var : Type u} (S : Calculus) (t : Term Var) (l : ℕ)
    (topPort : Port) (next : ℕ) (res : FragResult Var) : Prop where
  /-- Monotonicity of the fresh-ID counter. -/
  next_le : next ≤ res.next
  /-- Every allocated node lies in `[next, res.next)`. -/
  nodes_range : ∀ p ∈ res.nodes, next ≤ p.1 ∧ p.1 < res.next
  /-- Allocated node IDs are pairwise distinct. -/
  nodes_nodup : (res.nodes.map Prod.fst).Nodup
  /-- Every bound-variable occurrence has consumer port `topPort` or a port of an allocated node,
  and level `≥ l`. -/
  bvars_range : ∀ e ∈ res.bvars,
    (e.2.1 = topPort ∨ ∃ k, (e.2.1.1, k) ∈ res.nodes ∧ e.2.1.2 < k.numPorts) ∧ l ≤ e.2.2
  /-- Number of occurrences of index `k` in `res.bvars` equals `countBVar k t`. -/
  bvars_count : ∀ k, (res.bvars.filter fun e ↦ e.1 = k).length = countBVar k t
  /-- Every `bvars` entry has index `< d` whenever `Term.LcAt d t`. -/
  bvars_lc : ∀ d, Term.LcAt d t = true → ∀ e ∈ res.bvars, e.1 < d
  /-- All port endpoints in `wires` and `bvars` are pairwise distinct. -/
  ports_nodup : (pairPorts res.wires ++ res.bvars.map (fun e ↦ e.2.1)).Nodup
  /-- The union of `pairPorts res.wires` and `bvars` consumer ports is exact: `topPort` plus all
  live ports of `res.nodes`. -/
  ports_cover : ∀ p : Port,
    (p ∈ pairPorts res.wires ∨ p ∈ res.bvars.map (fun e ↦ e.2.1)) ↔
      (p = topPort ∨ ∃ k, (p.1, k) ∈ res.nodes ∧ p.2 < k.numPorts)
  /-- Subsystem membership whenever `IsCalculusTerm S t`. -/
  in_system : IsCalculusTerm S t → ∀ p ∈ res.nodes, InSystemKind S p.2
  /-- Canonical replicator discipline: every replicator has nonempty deltas `≥ -1`, and is never
  a 1-port delta-0 replicator (`main.tex:596`). -/
  rep_canon : ∀ v lv ds, (v, .replicator lv ds) ∈ res.nodes →
    ds ≠ [] ∧ ds ≠ [0] ∧ ∀ d ∈ ds, (-1 : ℤ) ≤ d

theorem splitBVars_mem_fst {xs : List (ℕ × Port × ℕ)} {p : Port} {l : ℕ} :
    (p, l) ∈ (splitBVars xs).1 ↔ (0, p, l) ∈ xs := by
  induction xs with
  | nil => simp [splitBVars]
  | cons hd tl ih =>
    rcases hd with ⟨i, q, lq⟩
    cases i with
    | zero =>
      simp only [splitBVars, List.mem_cons, Prod.mk.injEq, ih]
      tauto
    | succ k =>
      simp only [splitBVars, List.mem_cons, Prod.mk.injEq, ih]
      simp

theorem splitBVars_mem_snd {xs : List (ℕ × Port × ℕ)} {k : ℕ} {p : Port} {l : ℕ} :
    (k, p, l) ∈ (splitBVars xs).2 ↔ (k + 1, p, l) ∈ xs := by
  induction xs with
  | nil => simp [splitBVars]
  | cons hd tl ih =>
    rcases hd with ⟨i, q, lq⟩
    cases i with
    | zero =>
      simp only [splitBVars, List.mem_cons, Prod.mk.injEq, ih]
      simp
    | succ m =>
      simp only [splitBVars, List.mem_cons, Prod.mk.injEq, Nat.succ.injEq, ih]

private theorem splitBVars_length_fst (xs : List (ℕ × Port × ℕ)) :
    (splitBVars xs).1.length = (xs.filter fun e ↦ e.1 = 0).length := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, p, l⟩
    cases i with
    | zero => simp [splitBVars, List.filter, ih]
    | succ k => simp [splitBVars, List.filter, ih]

private theorem splitBVars_filter_snd (xs : List (ℕ × Port × ℕ)) (k : ℕ) :
    ((splitBVars xs).2.filter fun e ↦ e.1 = k).length =
      (xs.filter fun e ↦ e.1 = k + 1).length := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, p, l⟩
    cases i with
    | zero => simp [splitBVars, List.filter, ih]
    | succ m =>
      by_cases hmk : m = k
      · subst hmk; simp [splitBVars, List.filter, ih]
      · simp [splitBVars, List.filter, hmk, ih]

private theorem splitBVars_ports_perm (xs : List (ℕ × Port × ℕ)) :
    ((splitBVars xs).1.map Prod.fst ++ (splitBVars xs).2.map (fun e ↦ e.2.1)).Perm
      (xs.map fun e ↦ e.2.1) := by
  induction xs with
  | nil => simp [splitBVars]
  | cons hd tl ih =>
    rcases hd with ⟨i, p, l⟩
    cases i with
    | zero =>
      simp only [splitBVars, List.map_cons, List.cons_append]
      exact ih.cons p
    | succ k =>
      simp only [splitBVars, List.map_cons]
      exact (List.perm_middle (l₁ := (splitBVars tl).1.map Prod.fst)).trans (ih.cons p)

private theorem pairPorts_repAuxWires (r : ℕ) (bs : List (Port × ℕ)) (start : ℕ) :
    ∀ x, x ∈ pairPorts (repAuxWires r bs start) ↔
      (∃ i, i < bs.length ∧ x = (r, start + i + 1)) ∨ x ∈ bs.map Prod.fst := by
  induction bs generalizing start with
  | nil => intro x; simp [repAuxWires]
  | cons hd tl ih =>
    rcases hd with ⟨p, l⟩
    intro x
    simp only [repAuxWires, pairPorts_cons, List.mem_cons, List.map_cons, List.length_cons, ih]
    constructor
    · rintro (rfl | rfl | ⟨i, hi, rfl⟩ | hmem)
      · exact Or.inl ⟨0, Nat.zero_lt_succ _, by simp⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨i + 1, Nat.succ_lt_succ hi, Prod.ext rfl (by omega)⟩
      · exact Or.inr (Or.inr hmem)
    · rintro (⟨i, hi, rfl⟩ | rfl | hmem)
      · cases i with
        | zero => exact Or.inl (by simp)
        | succ j => exact Or.inr (Or.inr (Or.inl ⟨j, Nat.lt_of_succ_lt_succ hi,
            Prod.ext rfl (by omega)⟩))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr hmem))

private theorem nodup_pairPorts_repAuxWires {r : ℕ} {bs : List (Port × ℕ)} {start : ℕ}
    (hnd : (bs.map Prod.fst).Nodup)
    (hne : ∀ e ∈ bs, e.1.1 ≠ r) :
    (pairPorts (repAuxWires r bs start)).Nodup := by
  induction bs generalizing start with
  | nil => simp [repAuxWires]
  | cons hd tl ih =>
    rcases hd with ⟨p, l⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hp_ne : p.1 ≠ r := hne (p, l) List.mem_cons_self
    have htl_ne : ∀ e ∈ tl, e.1.1 ≠ r := fun e he ↦ hne e (List.mem_cons_of_mem _ he)
    simp only [repAuxWires, pairPorts_cons, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨fun h ↦ hp_ne (congrArg Prod.fst h).symm, ?_⟩, ?_, ih hnd.2 htl_ne⟩
    · intro hmem
      rcases (pairPorts_repAuxWires r tl (start + 1) (r, start + 1)).1 hmem with
        ⟨i, _, hi⟩ | hpm
      · have := congrArg Prod.snd hi; dsimp at this; omega
      · rcases List.mem_map.1 hpm with ⟨⟨q, lq⟩, hq, hqr⟩
        exact htl_ne (q, lq) hq (congrArg Prod.fst hqr)
    · intro hmem
      rcases (pairPorts_repAuxWires r tl (start + 1) p).1 hmem with ⟨i, _, hi⟩ | hpm
      · exact hp_ne (congrArg Prod.fst hi)
      · exact hnd.1 hpm

theorem buildFrag_inv {Var : Type u} (S : Calculus) :
    ∀ (t : Term Var) (l : ℕ) (topPort : Port) (next : ℕ),
      topPort.1 < next → FragInv S t l topPort next (buildFrag S t l topPort next)
  | .bvar i, l, topPort, next, _ =>
    { next_le := le_refl next
      nodes_range := fun _ h ↦ by cases h
      nodes_nodup := List.nodup_nil
      bvars_range := by
        intro e he
        simp only [buildFrag, List.mem_singleton] at he
        subst he
        exact ⟨Or.inl rfl, le_refl l⟩
      bvars_count := by
        intro k
        by_cases hik : i = k <;> simp [buildFrag, hik, List.filter]
      bvars_lc := by
        intro d hlc e he
        simp only [buildFrag, List.mem_singleton] at he
        subst he
        simpa [term_lcAt_bvar] using hlc
      ports_nodup := by simp [buildFrag]
      ports_cover := by
        intro p
        simp [buildFrag]
      in_system := fun _ _ h ↦ by cases h
      rep_canon := fun _ _ _ h ↦ by cases h }
  | .fvar x, _, topPort, next, htop =>
    { next_le := Nat.le_succ next
      nodes_range := by
        intro p hp
        simp only [buildFrag, List.mem_singleton] at hp
        subst hp
        exact ⟨le_refl next, Nat.lt_succ_self next⟩
      nodes_nodup := by simp [buildFrag]
      bvars_range := fun _ h ↦ by cases h
      bvars_count := fun _ ↦ by simp [buildFrag]
      bvars_lc := fun _ _ _ h ↦ by cases h
      ports_nodup := by
        simp only [buildFrag, pairPorts_cons, pairPorts_nil, List.map_nil, List.append_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
        exact ⟨fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega, not_false⟩
      ports_cover := by
        intro p
        simp only [buildFrag, pairPorts_cons, pairPorts_nil, List.mem_cons, List.not_mem_nil,
          or_false, List.map_nil, Prod.mk.injEq]
        constructor
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨.fvar x, ⟨rfl, rfl⟩, Nat.zero_lt_one⟩
        · rintro (rfl | ⟨k, ⟨hp1, rfl⟩, hp2⟩)
          · exact Or.inl rfl
          · have hp2' : p.2 = 0 := by simp at hp2; omega
            exact Or.inr (Prod.ext hp1 hp2')
      in_system := by
        intro _ p hp
        simp only [buildFrag, List.mem_singleton] at hp
        subst hp; trivial
      rep_canon := by
        intro v lv ds h
        simp [buildFrag] at h }
  | .app M N, l, topPort, next, htop => by
    have hM := buildFrag_inv S M l (next, 0) (next + 1) (by dsimp; omega)
    have hN := buildFrag_inv S N (l + 1) (next, 2) (buildFrag S M l (next, 0) (next + 1)).next
      (by have := hM.next_le; dsimp; omega)
    set rM := buildFrag S M l (next, 0) (next + 1)
    set rN := buildFrag S N (l + 1) (next, 2) rM.next
    have hleM : next + 1 ≤ rM.next := hM.next_le
    have hleN : rM.next ≤ rN.next := hN.next_le
    have hdisj_MN : ∀ p : Port,
        (p ∈ pairPorts rM.wires ∨ p ∈ rM.bvars.map (fun e ↦ e.2.1)) →
        (p ∈ pairPorts rN.wires ∨ p ∈ rN.bvars.map (fun e ↦ e.2.1)) → False := by
      intro p hpM hpN
      rw [hM.ports_cover] at hpM
      rw [hN.ports_cover] at hpN
      rcases hpM with rfl | ⟨k1, hk1, _⟩ <;> rcases hpN with h2 | ⟨k2, hk2, _⟩
      · cases h2
      · have := hN.nodes_range _ hk2; dsimp at this; omega
      · have := hM.nodes_range _ hk1; rw [h2] at this; dsimp at this; omega
      · have h1 := hM.nodes_range _ hk1
        have h2 := hN.nodes_range _ hk2
        omega
    have htop_not_M : ¬ (topPort ∈ pairPorts rM.wires ∨
      topPort ∈ rM.bvars.map (fun e ↦ e.2.1)) := by
      intro h; rw [hM.ports_cover] at h
      rcases h with h1 | ⟨k, hk, _⟩
      · have := congrArg Prod.fst h1; dsimp at this; omega
      · have := hM.nodes_range _ hk; omega
    have htop_not_N : ¬ (topPort ∈ pairPorts rN.wires ∨
      topPort ∈ rN.bvars.map (fun e ↦ e.2.1)) := by
      intro h; rw [hN.ports_cover] at h
      rcases h with h1 | ⟨k, hk, _⟩
      · have := congrArg Prod.fst h1; dsimp at this; omega
      · have := hN.nodes_range _ hk; omega
    have ha1_not_M : ¬ ((next, 1) ∈ pairPorts rM.wires ∨
      (next, 1) ∈ rM.bvars.map (fun e ↦ e.2.1)) := by
      intro h; rw [hM.ports_cover] at h
      rcases h with h1 | ⟨k, hk, _⟩
      · cases h1
      · have := hM.nodes_range _ hk; dsimp at this; omega
    have ha1_not_N : ¬ ((next, 1) ∈ pairPorts rN.wires ∨
      (next, 1) ∈ rN.bvars.map (fun e ↦ e.2.1)) := by
      intro h; rw [hN.ports_cover] at h
      rcases h with h1 | ⟨k, hk, _⟩
      · cases h1
      · have := hN.nodes_range _ hk; dsimp at this; omega
    refine {
      next_le := by change next ≤ rN.next; omega
      nodes_range := by
        intro p hp
        change p ∈ (next, .fan) :: (rM.nodes ++ rN.nodes) at hp
        change next ≤ p.1 ∧ p.1 < rN.next
        simp only [List.mem_cons, List.mem_append] at hp
        rcases hp with rfl | hpM | hpN
        · exact ⟨le_refl next, by omega⟩
        · have := hM.nodes_range p hpM; omega
        · have := hN.nodes_range p hpN; omega
      nodes_nodup := by
        change ((next, .fan) :: (rM.nodes ++ rN.nodes)).map Prod.fst |>.Nodup
        simp only [List.map_cons, List.map_append, List.nodup_cons, List.mem_append, List.mem_map,
          List.nodup_append]
        refine ⟨?_, hM.nodes_nodup, hN.nodes_nodup, ?_⟩
        · rintro (⟨p, hp, hpeq⟩ | ⟨p, hp, hpeq⟩)
          · have := hM.nodes_range p hp; omega
          · have := hN.nodes_range p hp; omega
        · intro x hx y hy rfl
          obtain ⟨p, hp, rfl⟩ := hx
          obtain ⟨q, hq, hqp⟩ := hy
          have := hM.nodes_range p hp; have := hN.nodes_range q hq; omega
      bvars_range := by
        intro e he
        change e ∈ rM.bvars ++ rN.bvars at he
        rcases List.mem_append.1 he with h1 | h2
        · obtain ⟨h1p, h1l⟩ := hM.bvars_range e h1
          refine ⟨?_, h1l⟩
          rcases h1p with h1p | ⟨k, hk, hi⟩
          · rw [h1p]; exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
          · exact Or.inr ⟨k, List.mem_cons_of_mem _ (List.mem_append_left _ hk), hi⟩
        · obtain ⟨h2p, h2l⟩ := hN.bvars_range e h2
          refine ⟨?_, by omega⟩
          rcases h2p with h2p | ⟨k, hk, hi⟩
          · rw [h2p]; exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
          · exact Or.inr ⟨k, List.mem_cons_of_mem _ (List.mem_append_right _ hk), hi⟩
      bvars_count := by
        intro k
        change ((rM.bvars ++ rN.bvars).filter fun e ↦ e.1 = k).length =
          countBVar k M + countBVar k N
        rw [List.filter_append, List.length_append, hM.bvars_count k, hN.bvars_count k]
      bvars_lc := by
        intro d hlc e he
        simp only [term_lcAt_app, Bool.and_eq_true] at hlc
        change e ∈ rM.bvars ++ rN.bvars at he
        rcases List.mem_append.1 he with h1 | h2
        · exact hM.bvars_lc d hlc.1 e h1
        · exact hN.bvars_lc d hlc.2 e h2
      ports_nodup := by
        change (pairPorts ((topPort, (next, 1)) :: (rM.wires ++ rN.wires)) ++
          (rM.bvars ++ rN.bvars).map (fun e ↦ e.2.1)).Nodup
        simp only [pairPorts_cons, pairPorts_append, List.map_append, List.cons_append]
        have hperm :
            (topPort :: (next, 1) :: ((pairPorts rM.wires ++ pairPorts rN.wires) ++
              (rM.bvars.map (fun e ↦ e.2.1) ++ rN.bvars.map (fun e ↦ e.2.1)))).Perm
            (topPort :: (next, 1) :: ((pairPorts rM.wires ++ rM.bvars.map (fun e ↦ e.2.1)) ++
              (pairPorts rN.wires ++ rN.bvars.map (fun e ↦ e.2.1)))) := by
          apply List.Perm.cons
          apply List.Perm.cons
          rw [List.append_assoc, List.append_assoc]
          apply List.Perm.append_left
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm
        rw [hperm.nodup_iff, List.nodup_cons, List.nodup_cons, List.nodup_append]
        refine ⟨?_, ?_, hM.ports_nodup, hN.ports_nodup, ?_⟩
        · simp only [List.mem_cons, List.mem_append, not_or]
          exact ⟨fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega,
            ⟨fun h ↦ htop_not_M (Or.inl h), fun h ↦ htop_not_M (Or.inr h)⟩,
            ⟨fun h ↦ htop_not_N (Or.inl h), fun h ↦ htop_not_N (Or.inr h)⟩⟩
        · simp only [List.mem_append, not_or]
          exact ⟨⟨fun h ↦ ha1_not_M (Or.inl h), fun h ↦ ha1_not_M (Or.inr h)⟩,
            ⟨fun h ↦ ha1_not_N (Or.inl h), fun h ↦ ha1_not_N (Or.inr h)⟩⟩
        · intro x hx y hy rfl
          exact hdisj_MN x (List.mem_append.1 hx) (List.mem_append.1 hy)
      ports_cover := by
        intro p
        change (p ∈ pairPorts ((topPort, (next, 1)) :: (rM.wires ++ rN.wires)) ∨
          p ∈ (rM.bvars ++ rN.bvars).map (fun e ↦ e.2.1)) ↔
          (p = topPort ∨ ∃ k, (p.1, k) ∈ (next, .fan) :: (rM.nodes ++ rN.nodes) ∧ p.2 < k.numPorts)
        simp only [pairPorts_cons, pairPorts_append, List.mem_cons, List.mem_append,
          List.map_append]
        have hMc := hM.ports_cover p
        have hNc := hN.ports_cover p
        constructor
        · rintro ((rfl | rfl | h1 | h2) | (h1 | h2))
          · exact Or.inl rfl
          · exact Or.inr ⟨.fan, Or.inl rfl, by simp⟩
          · rcases hMc.1 (Or.inl h1) with rfl | ⟨k, hk, hi⟩
            · exact Or.inr ⟨.fan, Or.inl rfl, by simp⟩
            · exact Or.inr ⟨k, Or.inr (Or.inl hk), hi⟩
          · rcases hNc.1 (Or.inl h2) with rfl | ⟨k, hk, hi⟩
            · exact Or.inr ⟨.fan, Or.inl rfl, by simp⟩
            · exact Or.inr ⟨k, Or.inr (Or.inr hk), hi⟩
          · rcases hMc.1 (Or.inr h1) with rfl | ⟨k, hk, hi⟩
            · exact Or.inr ⟨.fan, Or.inl rfl, by simp⟩
            · exact Or.inr ⟨k, Or.inr (Or.inl hk), hi⟩
          · rcases hNc.1 (Or.inr h2) with rfl | ⟨k, hk, hi⟩
            · exact Or.inr ⟨.fan, Or.inl rfl, by simp⟩
            · exact Or.inr ⟨k, Or.inr (Or.inr hk), hi⟩
        · rintro (rfl | ⟨k, hmem, hi⟩)
          · exact Or.inl (Or.inl rfl)
          · rcases hmem with hhead | hMmem | hNmem
            · simp only [Prod.mk.injEq] at hhead
              rcases hhead with ⟨hp1, rfl⟩
              have hi' : p.2 < 3 := hi
              have hcases : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 := by omega
              rcases hcases with h0 | h1 | h2
              · have hp : p = (next, 0) := Prod.ext hp1 h0
                rcases hMc.2 (Or.inl hp) with h | h
                · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
                · exact Or.inr (Or.inl h)
              · exact Or.inl (Or.inr (Or.inl (Prod.ext hp1 h1)))
              · have hp : p = (next, 2) := Prod.ext hp1 h2
                rcases hNc.2 (Or.inl hp) with h | h
                · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
                · exact Or.inr (Or.inr h)
            · rcases hMc.2 (Or.inr ⟨k, hMmem, hi⟩) with h | h
              · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inl h)
            · rcases hNc.2 (Or.inr ⟨k, hNmem, hi⟩) with h | h
              · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
              · exact Or.inr (Or.inr h)
      in_system := by
        intro hS p hp
        change p ∈ (next, .fan) :: (rM.nodes ++ rN.nodes) at hp
        simp only [List.mem_cons, List.mem_append] at hp
        rcases hp with rfl | h1 | h2
        · trivial
        · exact hM.in_system hS.1 p h1
        · exact hN.in_system hS.2 p h2
      rep_canon := by
        intro v lv ds hp
        change (v, .replicator lv ds) ∈ (next, .fan) :: (rM.nodes ++ rN.nodes) at hp
        simp only [List.mem_cons, List.mem_append, Prod.mk.injEq, reduceCtorEq, and_false,
          false_or] at hp
        rcases hp with h1 | h2
        · exact hM.rep_canon v lv ds h1
        · exact hN.rep_canon v lv ds h2 }
  | .abs body, l, topPort, next, htop => by
    have hB := buildFrag_inv S body l (next, 1) (next + 1) (by dsimp; omega)
    set rB := buildFrag S body l (next, 1) (next + 1)
    set b0 := (splitBVars rB.bvars).1
    set outer := (splitBVars rB.bvars).2
    have hleB : next + 1 ≤ rB.next := hB.next_le
    have hperm_bv : (b0.map Prod.fst ++ outer.map (fun e ↦ e.2.1)).Perm
        (rB.bvars.map fun e ↦ e.2.1) := splitBVars_ports_perm rB.bvars
    have hnd_split : (pairPorts rB.wires ++ (b0.map Prod.fst ++ outer.map (fun e ↦ e.2.1))).Nodup :=
      (List.Perm.append_left _ hperm_bv).nodup_iff.2 hB.ports_nodup
    have hnot_in_rB : ∀ p : Port, (p.1 < next + 1 ∧ p ≠ (next, 1)) ∨ rB.next ≤ p.1 →
        p ∉ pairPorts rB.wires ∧ p ∉ b0.map Prod.fst ∧ p ∉ outer.map (fun e ↦ e.2.1) := by
      intro p hp
      have hnc : ¬ (p ∈ pairPorts rB.wires ∨ p ∈ rB.bvars.map (fun e ↦ e.2.1)) := by
        intro hc
        rw [hB.ports_cover] at hc
        rcases hc with rfl | ⟨k, hk, _⟩
        · rcases hp with ⟨_, hne⟩ | hge
          · exact hne rfl
          · dsimp at hge; omega
        · have hr := hB.nodes_range _ hk
          rcases hp with ⟨hlt, _⟩ | hge <;> omega
      refine ⟨fun h ↦ hnc (Or.inl h),
        fun h ↦ hnc (Or.inr (hperm_bv.subset (List.mem_append_left _ h))),
        fun h ↦ hnc (Or.inr (hperm_bv.subset (List.mem_append_right _ h)))⟩
    have htop_out := hnot_in_rB topPort (Or.inl ⟨by omega, fun h ↦ by
      have := congrArg Prod.fst h; dsimp at this; omega⟩)
    have ha0_out := hnot_in_rB (next, 0) (Or.inl ⟨by dsimp; omega, by simp⟩)
    have ha2_out := hnot_in_rB (next, 2) (Or.inl ⟨by dsimp; omega, by simp⟩)
    have htop_ne_a0 : topPort ≠ (next, 0) := fun h ↦ by
      have := congrArg Prod.fst h; dsimp at this; omega
    have htop_ne_a2 : topPort ≠ (next, 2) := fun h ↦ by
      have := congrArg Prod.fst h; dsimp at this; omega
    have houter_range : ∀ e ∈ outer,
        (e.2.1 = topPort ∨ ∃ k, (e.2.1.1, k) ∈ (next, .fan) :: rB.nodes ∧ e.2.1.2 < k.numPorts) ∧
        l ≤ e.2.2 := by
      intro e he
      rcases e with ⟨k, p, le⟩
      have hm : (k + 1, p, le) ∈ rB.bvars := splitBVars_mem_snd.1 he
      obtain ⟨hr, hll⟩ := hB.bvars_range _ hm
      refine ⟨?_, hll⟩
      rcases hr with hr | ⟨kd, hkd, hi⟩
      · rw [hr]; exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
      · exact Or.inr ⟨kd, List.mem_cons_of_mem _ hkd, hi⟩
    have houter_count : ∀ k, (outer.filter fun e ↦ e.1 = k).length = countBVar (k + 1) body := by
      intro k
      rw [splitBVars_filter_snd, hB.bvars_count (k + 1)]
    have houter_lc : ∀ d, Term.LcAt (d + 1) body = true → ∀ e ∈ outer, e.1 < d := by
      intro d hlc ⟨k, p, le⟩ he
      have hm := hB.bvars_lc (d + 1) hlc _ (splitBVars_mem_snd.1 he)
      dsimp at hm; omega
    have hb0_len : b0.length = countBVar 0 body := by
      rw [splitBVars_length_fst, hB.bvars_count 0]
    have hcover_base : ∀ p : Port,
        (p ∈ pairPorts rB.wires ∨ p ∈ b0.map Prod.fst ∨ p ∈ outer.map (fun e ↦ e.2.1)) ↔
          (p = (next, 1) ∨ ∃ k, (p.1, k) ∈ rB.nodes ∧ p.2 < k.numPorts) := by
      intro p
      have hc := hB.ports_cover p
      have hmp : p ∈ rB.bvars.map (fun e ↦ e.2.1) ↔
          p ∈ b0.map Prod.fst ∨ p ∈ outer.map (fun e ↦ e.2.1) := by
        rw [← hperm_bv.mem_iff, List.mem_append]
      rw [← hc, hmp]
    -- Split on the exact match cases in `buildFrag S (.abs body)`
    unfold buildFrag
    dsimp only
    change FragInv S (.abs body) l topPort next (match b0 with
      | [] => ⟨rB.next + 1, (next, .fan) :: (rB.next, .eraser) :: rB.nodes,
          (topPort, (next, 0)) :: ((next, 2), (rB.next, 0)) :: rB.wires, outer⟩
      | [(p, l₀)] =>
        if S = .L ∨ S = .A ∨ l₀ = l + 1 then
          ⟨rB.next, (next, .fan) :: rB.nodes,
            (topPort, (next, 0)) :: ((next, 2), p) :: rB.wires, outer⟩
        else
          ⟨rB.next + 1,
            (next, .fan) :: (rB.next, .replicator (l + 1) [(l₀ : ℤ) - ((l +
              1 : ℕ) : ℤ)]) :: rB.nodes,
            (topPort, (next, 0)) :: ((next, 2), (rB.next, 0)) :: ((rB.next, 1), p) :: rB.wires,
            outer⟩
      | x :: y :: rest =>
        let bs := x :: y :: rest
        ⟨rB.next + 1,
          (next, .fan) ::
            (rB.next, .replicator (l + 1) (bs.map fun (_, li) ↦ (li : ℤ) - ((l + 1 : ℕ) : ℤ))) ::
            rB.nodes,
          (topPort, (next, 0)) :: ((next, 2), (rB.next,
            0)) :: (repAuxWires rB.next bs 0 ++ rB.wires),
          outer⟩)
    cases hb0 : b0 with
    | nil =>
      dsimp only
      have he_out := hnot_in_rB (rB.next, 0) (Or.inr (by dsimp; omega))
      refine {
        next_le := by dsimp only; omega
        nodes_range := by
          intro p hp
          dsimp only at hp ⊢
          simp only [List.mem_cons] at hp
          rcases hp with rfl | rfl | hpB
          · exact ⟨le_refl next, by omega⟩
          · exact ⟨by omega, Nat.lt_succ_self _⟩
          · have := hB.nodes_range p hpB; omega
        nodes_nodup := by
          dsimp only
          simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or]
          refine ⟨⟨by omega, fun ⟨p, hp, hpe⟩ ↦ by have := hB.nodes_range p hp; omega⟩,
            fun ⟨p, hp, hpe⟩ ↦ by have := hB.nodes_range p hp; omega, hB.nodes_nodup⟩
        bvars_range := fun e he ↦ by
          obtain ⟨h1, h2⟩ := houter_range e he
          refine ⟨?_, h2⟩
          rcases h1 with h1 | ⟨k, hk, hi⟩
          · exact Or.inl h1
          · simp only [List.mem_cons] at hk
            rcases hk with hk | hk
            · exact Or.inr ⟨k, List.mem_cons.2 (Or.inl hk), hi⟩
            · exact Or.inr ⟨k, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk), hi⟩
        bvars_count := houter_count
        bvars_lc := fun d hlc e he ↦ houter_lc d (by simpa [term_lcAt_abs] using hlc) e he
        ports_nodup := by
          simp only [pairPorts_cons, List.cons_append, List.nodup_cons, List.mem_cons,
            List.mem_append, not_or]
          have hnd' : (pairPorts rB.wires ++ outer.map (fun e ↦ e.2.1)).Nodup := by
            simpa [hb0] using hnd_split
          refine ⟨⟨htop_ne_a0, htop_ne_a2, fun h ↦ by
              have := congrArg Prod.fst h; dsimp at this; omega,
            htop_out.1, htop_out.2.2⟩,
            ⟨by simp, fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega,
              ha0_out.1, ha0_out.2.2⟩,
            ⟨fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega,
              ha2_out.1, ha2_out.2.2⟩,
            ⟨he_out.1, he_out.2.2⟩, hnd'⟩
        ports_cover := by
          intro p
          have hcb := hcover_base p
          rw [hb0] at hcb
          simp only [List.map_nil, List.not_mem_nil, false_or] at hcb
          constructor
          · intro hp
            simp only [pairPorts_cons, List.mem_cons] at hp
            rcases hp with (rfl | rfl | rfl | rfl | h) | h
            · exact Or.inl rfl
            · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
            · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
            · exact Or.inr ⟨.eraser, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
            · rcases hcb.1 (Or.inl h) with rfl | ⟨k, hk, hi⟩
              · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
              · exact Or.inr ⟨k, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk), hi⟩
            · rcases hcb.1 (Or.inr h) with rfl | ⟨k, hk, hi⟩
              · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
              · exact Or.inr ⟨k, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk), hi⟩
          · rintro (rfl | ⟨k, hmem, hi⟩)
            · exact Or.inl (by simp)
            · simp only [pairPorts_cons, List.mem_cons]
              simp only [List.mem_cons, Prod.mk.injEq] at hmem
              rcases hmem with ⟨hp1, rfl⟩ | ⟨hp1, rfl⟩ | hkB
              · have hi' : p.2 < 3 := hi
                have hc : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 := by omega
                rcases hc with h0 | h1 | h2
                · exact Or.inl (Or.inr (Or.inl (Prod.ext hp1 h0)))
                · rcases hcb.2 (Or.inl (Prod.ext hp1 h1)) with h | h
                  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
                  · exact Or.inr h
                · exact Or.inl (Or.inr (Or.inr (Or.inl (Prod.ext hp1 h2))))
              · have h0 : p.2 = 0 := by simp at hi; omega
                exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext hp1 h0)))))
              · rcases hcb.2 (Or.inr ⟨k, hkB, hi⟩) with h | h
                · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
                · exact Or.inr h
        in_system := by
          intro hS p hp
          have hcnt : countBVar 0 body = 0 := by rw [← hb0_len, hb0]; rfl
          have hkind0 : SatisfiesKind S 0 := hcnt ▸ hS.1
          simp only [List.mem_cons] at hp
          rcases hp with rfl | rfl | hpB
          · trivial
          · cases S <;> simp [inSystemKind_eraser_iff] at hkind0 ⊢
          · exact hB.in_system hS.2 p hpB
        rep_canon := by
          intro v lv ds hp
          simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at hp
          exact hB.rep_canon v lv ds hp }
    | cons hd tl =>
      cases tl with
      | nil =>
        dsimp only
        rcases hd with ⟨p₀, l₀⟩
        have hp₀_mem : (0, p₀, l₀) ∈ rB.bvars := splitBVars_mem_fst.1 (by
          change (p₀, l₀) ∈ b0; rw [hb0]; simp)
        have hp₀_rng := hB.bvars_range _ hp₀_mem
        have hp₀_l : l ≤ l₀ := hp₀_rng.2
        have hnd_p₀ : p₀ ∉ pairPorts rB.wires ∧ p₀ ∉ outer.map (fun e ↦ e.2.1) ∧
            (pairPorts rB.wires ++ outer.map (fun e ↦ e.2.1)).Nodup := by
          rw [hb0] at hnd_split
          simp only [List.map_cons, List.map_nil, List.singleton_append] at hnd_split
          have hperm' : (pairPorts rB.wires ++ (p₀ :: outer.map (fun e ↦ e.2.1))).Perm
              (p₀ :: (pairPorts rB.wires ++ outer.map (fun e ↦ e.2.1))) := List.perm_middle
          rw [hperm'.nodup_iff, List.nodup_cons, List.mem_append, not_or] at hnd_split
          exact ⟨hnd_split.1.1, hnd_split.1.2, hnd_split.2⟩
        have hp₀_ne_top : topPort ≠ p₀ := fun h ↦ htop_out.2.1 (by rw [hb0, h]; simp)
        have hp₀_ne_a0 : (next, 0) ≠ p₀ := fun h ↦ ha0_out.2.1 (by rw [hb0, h]; simp)
        have hp₀_ne_a2 : (next, 2) ≠ p₀ := fun h ↦ ha2_out.2.1 (by rw [hb0, h]; simp)
        split_ifs with hwire
        · refine {
            next_le := by dsimp only; omega
            nodes_range := by
              intro p hp
              dsimp only at hp ⊢
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hpB
              · exact ⟨le_refl next, by omega⟩
              · have := hB.nodes_range p hpB; omega
            nodes_nodup := by
              dsimp only
              simp only [List.map_cons, List.nodup_cons, List.mem_map]
              exact ⟨fun ⟨p, hp, hpe⟩ ↦ by have := hB.nodes_range p hp; omega, hB.nodes_nodup⟩
            bvars_range := houter_range
            bvars_count := houter_count
            bvars_lc := fun d hlc e he ↦ houter_lc d (by simpa [term_lcAt_abs] using hlc) e he
            ports_nodup := by
              simp only [pairPorts_cons, List.cons_append, List.nodup_cons, List.mem_cons,
                List.mem_append, not_or]
              exact ⟨⟨htop_ne_a0, htop_ne_a2, hp₀_ne_top, htop_out.1, htop_out.2.2⟩,
                ⟨by simp, hp₀_ne_a0, ha0_out.1, ha0_out.2.2⟩,
                ⟨hp₀_ne_a2, ha2_out.1, ha2_out.2.2⟩,
                ⟨hnd_p₀.1, hnd_p₀.2.1⟩, hnd_p₀.2.2⟩
            ports_cover := by
              intro p
              have hcb := hcover_base p
              rw [hb0] at hcb
              simp only [List.map_cons, List.map_nil, List.mem_singleton] at hcb
              constructor
              · intro hp
                simp only [pairPorts_cons, List.mem_cons] at hp
                rcases hp with (rfl | rfl | rfl | rfl | h) | h
                · exact Or.inl rfl
                · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
                · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
                · rcases hcb.1 (Or.inr (Or.inl rfl)) with rfl | ⟨k, hk, hi⟩
                  · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
                  · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hi⟩
                · rcases hcb.1 (Or.inl h) with rfl | ⟨k, hk, hi⟩
                  · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
                  · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hi⟩
                · rcases hcb.1 (Or.inr (Or.inr h)) with rfl | ⟨k, hk, hi⟩
                  · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
                  · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hi⟩
              · rintro (rfl | ⟨k, hmem, hi⟩)
                · exact Or.inl (by simp)
                · simp only [pairPorts_cons, List.mem_cons]
                  simp only [List.mem_cons, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨hp1, rfl⟩ | hkB
                  · have hi' : p.2 < 3 := hi
                    have hc : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 := by omega
                    rcases hc with h0 | h1 | h2
                    · exact Or.inl (Or.inr (Or.inl (Prod.ext hp1 h0)))
                    · rcases hcb.2 (Or.inl (Prod.ext hp1 h1)) with h | rfl | h
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                      · exact Or.inr h
                    · exact Or.inl (Or.inr (Or.inr (Or.inl (Prod.ext hp1 h2))))
                  · rcases hcb.2 (Or.inr ⟨k, hkB, hi⟩) with h | rfl | h
                    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
                    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                    · exact Or.inr h
            in_system := by
              intro hS p hp
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hpB
              · trivial
              · exact hB.in_system hS.2 p hpB
            rep_canon := by
              intro v lv ds hp
              simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at hp
              exact hB.rep_canon v lv ds hp }
        · push Not at hwire
          obtain ⟨hnotL, hnotA, hnotD0⟩ := hwire
          have hr0_out := hnot_in_rB (rB.next, 0) (Or.inr (by dsimp; omega))
          have hr1_out := hnot_in_rB (rB.next, 1) (Or.inr (by dsimp; omega))
          have hp₀_ne_r0 : p₀ ≠ (rB.next, 0) := fun h ↦ hr0_out.2.1 (by rw [hb0, ← h]; simp)
          have hp₀_ne_r1 : p₀ ≠ (rB.next, 1) := fun h ↦ hr1_out.2.1 (by rw [hb0, ← h]; simp)
          refine {
            next_le := by dsimp only; omega
            nodes_range := by
              intro p hp
              dsimp only at hp ⊢
              simp only [List.mem_cons] at hp
              rcases hp with rfl | rfl | hpB
              · exact ⟨le_refl next, by omega⟩
              · exact ⟨by omega, Nat.lt_succ_self _⟩
              · have := hB.nodes_range p hpB; omega
            nodes_nodup := by
              dsimp only
              simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or]
              refine ⟨⟨by omega, fun ⟨p, hp, hpe⟩ ↦ by have := hB.nodes_range p hp; omega⟩,
                fun ⟨p, hp, hpe⟩ ↦ by have := hB.nodes_range p hp; omega, hB.nodes_nodup⟩
            bvars_range := fun e he ↦ by
              obtain ⟨h1, h2⟩ := houter_range e he
              refine ⟨?_, h2⟩
              rcases h1 with h1 | ⟨k, hk, hi⟩
              · exact Or.inl h1
              · simp only [List.mem_cons] at hk
                rcases hk with hk | hk
                · exact Or.inr ⟨k, List.mem_cons.2 (Or.inl hk), hi⟩
                · exact Or.inr ⟨k, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk), hi⟩
            bvars_count := houter_count
            bvars_lc := fun d hlc e he ↦ houter_lc d (by simpa [term_lcAt_abs] using hlc) e he
            ports_nodup := by
              simp only [pairPorts_cons, List.cons_append, List.nodup_cons, List.mem_cons,
                List.mem_append, not_or]
              refine ⟨⟨htop_ne_a0, htop_ne_a2, fun h ↦ by
                  have := congrArg Prod.fst h; dsimp at this; omega,
                fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega,
                hp₀_ne_top, htop_out.1, htop_out.2.2⟩,
                ⟨by simp, fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega,
                  fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega,
                  hp₀_ne_a0, ha0_out.1, ha0_out.2.2⟩,
                ⟨fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega,
                  fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega,
                  hp₀_ne_a2, ha2_out.1, ha2_out.2.2⟩,
                ⟨by simp, hp₀_ne_r0.symm, hr0_out.1, hr0_out.2.2⟩,
                ⟨hp₀_ne_r1.symm, hr1_out.1, hr1_out.2.2⟩,
                ⟨hnd_p₀.1, hnd_p₀.2.1⟩, hnd_p₀.2.2⟩
            ports_cover := by
              intro p
              have hcb := hcover_base p
              rw [hb0] at hcb
              simp only [List.map_cons, List.map_nil, List.mem_singleton] at hcb
              constructor
              · intro hp
                simp only [pairPorts_cons, List.mem_cons] at hp
                rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | h) | h
                · exact Or.inl rfl
                · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
                · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
                · exact Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
                · exact Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
                · rcases hcb.1 (Or.inr (Or.inl rfl)) with rfl | ⟨k, hk, hi⟩
                  · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
                  · exact Or.inr ⟨k, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk), hi⟩
                · rcases hcb.1 (Or.inl h) with rfl | ⟨k, hk, hi⟩
                  · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
                  · exact Or.inr ⟨k, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk), hi⟩
                · rcases hcb.1 (Or.inr (Or.inr h)) with rfl | ⟨k, hk, hi⟩
                  · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
                  · exact Or.inr ⟨k, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk), hi⟩
              · rintro (rfl | ⟨k, hmem, hi⟩)
                · exact Or.inl (by simp)
                · simp only [pairPorts_cons, List.mem_cons]
                  simp only [List.mem_cons, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨hp1, rfl⟩ | ⟨hp1, rfl⟩ | hkB
                  · have hi' : p.2 < 3 := hi
                    have hc : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 := by omega
                    rcases hc with h0 | h1 | h2
                    · exact Or.inl (Or.inr (Or.inl (Prod.ext hp1 h0)))
                    · rcases hcb.2 (Or.inl (Prod.ext hp1 h1)) with h | rfl | h
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
                      · exact Or.inr h
                    · exact Or.inl (Or.inr (Or.inr (Or.inl (Prod.ext hp1 h2))))
                  · have hi' : p.2 < 2 := by simpa using hi
                    have hc : p.2 = 0 ∨ p.2 = 1 := by omega
                    rcases hc with h0 | h1
                    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext hp1 h0)))))
                    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext hp1 h1))))))
                  · rcases hcb.2 (Or.inr ⟨k, hkB, hi⟩) with h | rfl | h
                    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
                    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
                    · exact Or.inr h
            in_system := by
              intro hS p hp
              simp only [List.mem_cons] at hp
              rcases hp with rfl | rfl | hpB
              · trivial
              · cases S <;> simp_all [inSystemKind_replicator_iff]
              · exact hB.in_system hS.2 p hpB
            rep_canon := by
              intro v lv ds hp
              simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at hp
              rcases hp with ⟨_, hreq⟩ | hpB
              · injection hreq with _ hds
                subst hds
                refine ⟨by simp, ?_, ?_⟩
                · intro h0; simp only [List.cons.injEq, and_true] at h0; omega
                · intro d hd; simp only [List.mem_singleton] at hd; subst hd; omega
              · exact hB.rep_canon v lv ds hpB }
      | cons hd₂ tl₂ =>
        dsimp only
        set bs := hd :: hd₂ :: tl₂
        have hbs_ne_r : ∀ e ∈ bs, e.1.1 ≠ rB.next := by
          intro e he h
          have hm : (0, e.1, e.2) ∈ rB.bvars := splitBVars_mem_fst.1 (by
            change e ∈ b0; rw [hb0]; exact he)
          rcases (hB.bvars_range _ hm).1 with h1 | ⟨k, hk, _⟩
          · rw [h1] at h; dsimp at h; omega
          · have := hB.nodes_range _ hk; dsimp only at this; omega
        have hnd_bs : (bs.map Prod.fst).Nodup := by
          rw [hb0] at hnd_split
          exact (List.nodup_append.1 (List.nodup_append.1 hnd_split).2.1).1
        have hnd_rep : (pairPorts (repAuxWires rB.next bs 0)).Nodup :=
          nodup_pairPorts_repAuxWires hnd_bs hbs_ne_r
        have hnd_rest : (pairPorts rB.wires ++ outer.map (fun e ↦ e.2.1)).Nodup := by
          rw [hb0] at hnd_split
          have h1 := List.nodup_append.1 hnd_split
          have h2 := List.nodup_append.1 h1.2.1
          rw [List.nodup_append]
          refine ⟨h1.1, h2.2.1, fun x hx y hy ↦ h1.2.2 x hx y (List.mem_append_right _ hy)⟩
        have hdisj_rep_rest : ∀ x ∈ pairPorts (repAuxWires rB.next bs 0),
            ∀ y ∈ pairPorts rB.wires ++ outer.map (fun e ↦ e.2.1), x ≠ y := by
          intro x hx y hy rfl
          rcases (pairPorts_repAuxWires rB.next bs 0 x).1 hx with ⟨i, _, rfl⟩ | hxbs
          · have hout := hnot_in_rB (rB.next, 0 + i + 1) (Or.inr (by dsimp; omega))
            rcases List.mem_append.1 hy with h1 | h2
            · exact hout.1 h1
            · exact hout.2.2 h2
          · rw [hb0] at hnd_split
            have h1 := List.nodup_append.1 hnd_split
            have h2 := List.nodup_append.1 h1.2.1
            rcases List.mem_append.1 hy with hw | ho
            · exact h1.2.2 x hw x (List.mem_append_left _ hxbs) rfl
            · exact h2.2.2 x hxbs x ho rfl
        have hr0_out := hnot_in_rB (rB.next, 0) (Or.inr (by dsimp; omega))
        have hnot_rep : ∀ p : Port,
            (p ∉ bs.map Prod.fst ∧ (p.1 ≠ rB.next ∨ p.2 = 0)) →
            p ∉ pairPorts (repAuxWires rB.next bs 0) := by
          intro p ⟨hnb, hne⟩ hmem
          rcases (pairPorts_repAuxWires rB.next bs 0 p).1 hmem with ⟨i, _, hi⟩ | hpm
          · rcases hne with h1 | h2
            · exact h1 (congrArg Prod.fst hi)
            · have := congrArg Prod.snd hi; dsimp at this; omega
          · exact hnb hpm
        refine {
          next_le := by dsimp only; omega
          nodes_range := by
            intro p hp
            dsimp only at hp ⊢
            simp only [List.mem_cons] at hp
            rcases hp with rfl | rfl | hpB
            · exact ⟨le_refl next, by omega⟩
            · exact ⟨by omega, Nat.lt_succ_self _⟩
            · have := hB.nodes_range p hpB; omega
          nodes_nodup := by
            dsimp only
            simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or]
            refine ⟨⟨by omega, fun ⟨p, hp, hpe⟩ ↦ by have := hB.nodes_range p hp; omega⟩,
              fun ⟨p, hp, hpe⟩ ↦ by have := hB.nodes_range p hp; omega, hB.nodes_nodup⟩
          bvars_range := fun e he ↦ by
            obtain ⟨h1, h2⟩ := houter_range e he
            refine ⟨?_, h2⟩
            rcases h1 with h1 | ⟨k, hk, hi⟩
            · exact Or.inl h1
            · simp only [List.mem_cons] at hk
              rcases hk with hk | hk
              · exact Or.inr ⟨k, List.mem_cons.2 (Or.inl hk), hi⟩
              · exact Or.inr ⟨k, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk), hi⟩
          bvars_count := houter_count
          bvars_lc := fun d hlc e he ↦ houter_lc d (by simpa [term_lcAt_abs] using hlc) e he
          ports_nodup := by
            simp only [pairPorts_cons, pairPorts_append, List.cons_append, List.append_assoc,
              List.nodup_cons, List.mem_cons, List.mem_append, not_or]
            refine ⟨⟨htop_ne_a0, htop_ne_a2, fun h ↦ by
                have := congrArg Prod.fst h; dsimp at this; omega,
              hnot_rep topPort ⟨by simpa [hb0] using htop_out.2.1, Or.inl (by omega)⟩,
              htop_out.1, htop_out.2.2⟩,
              ⟨by simp, fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega,
                hnot_rep (next, 0) ⟨by simpa [hb0] using ha0_out.2.1, Or.inl (by dsimp; omega)⟩,
                ha0_out.1, ha0_out.2.2⟩,
              ⟨fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega,
                hnot_rep (next, 2) ⟨by simpa [hb0] using ha2_out.2.1, Or.inl (by dsimp; omega)⟩,
                ha2_out.1, ha2_out.2.2⟩,
              ⟨hnot_rep (rB.next, 0) ⟨by simpa [hb0] using hr0_out.2.1, Or.inr rfl⟩,
                hr0_out.1, hr0_out.2.2⟩,
              List.nodup_append.2 ⟨hnd_rep, hnd_rest, hdisj_rep_rest⟩⟩
          ports_cover := by
            intro p
            have hcb := hcover_base p
            rw [hb0] at hcb
            have hrc := pairPorts_repAuxWires rB.next bs 0 p
            constructor
            · intro hp
              dsimp only at hp
              simp only [pairPorts_cons, pairPorts_append, List.mem_cons, List.mem_append,
                hrc] at hp
              rcases hp with (rfl | rfl | rfl | rfl | (⟨i, hi, rfl⟩ | hpm) | h) | h
              · exact Or.inl rfl
              · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
              · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
              · exact Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
              · exact Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp; omega⟩
              · rcases hcb.1 (Or.inr (Or.inl hpm)) with rfl | ⟨k, hk, hi⟩
                · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
                · exact Or.inr ⟨k, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk), hi⟩
              · rcases hcb.1 (Or.inl h) with rfl | ⟨k, hk, hi⟩
                · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
                · exact Or.inr ⟨k, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk), hi⟩
              · rcases hcb.1 (Or.inr (Or.inr h)) with rfl | ⟨k, hk, hi⟩
                · exact Or.inr ⟨.fan, List.mem_cons_self, by simp⟩
                · exact Or.inr ⟨k, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk), hi⟩
            · rintro (rfl | ⟨k, hmem, hi⟩)
              · exact Or.inl (by simp)
              · simp only [pairPorts_cons, pairPorts_append, List.mem_cons, List.mem_append, hrc]
                simp only [List.mem_cons, Prod.mk.injEq] at hmem
                rcases hmem with ⟨hp1, rfl⟩ | ⟨hp1, rfl⟩ | hkB
                · have hi' : p.2 < 3 := hi
                  have hc : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 := by omega
                  rcases hc with h0 | h1 | h2
                  · exact Or.inl (Or.inr (Or.inl (Prod.ext hp1 h0)))
                  · rcases hcb.2 (Or.inl (Prod.ext hp1 h1)) with h | h | h
                    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
                    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h))))))
                    · exact Or.inr h
                  · exact Or.inl (Or.inr (Or.inr (Or.inl (Prod.ext hp1 h2))))
                · simp only [AgentKind.numPorts_replicator, List.length_map] at hi
                  cases hidx : p.2 with
                  | zero => exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext hp1 hidx)))))
                  | succ j =>
                    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl
                      ⟨j, by omega, Prod.ext hp1 (by simp [hidx])⟩))))))
                · rcases hcb.2 (Or.inr ⟨k, hkB, hi⟩) with h | h | h
                  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
                  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h))))))
                  · exact Or.inr h
          in_system := by
            intro hS p hp
            have hcnt : 2 ≤ countBVar 0 body := by
              rw [← hb0_len, hb0]; simp [bs]
            have hkind : SatisfiesKind S (countBVar 0 body) := hS.1
            simp only [List.mem_cons] at hp
            rcases hp with rfl | rfl | hpB
            · trivial
            · cases S <;> simp [inSystemKind_replicator_iff] at hkind ⊢ <;> omega
            · exact hB.in_system hS.2 p hpB
          rep_canon := by
            intro v lv ds hp
            simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at hp
            rcases hp with ⟨_, hreq⟩ | hpB
            · injection hreq with _ hds
              subst hds
              refine ⟨by simp [bs], by simp [bs], ?_⟩
              intro d hd
              rcases List.mem_map.1 hd with ⟨⟨q, lq⟩, hq, rfl⟩
              have hm : (0, q, lq) ∈ rB.bvars := splitBVars_mem_fst.1 (by
                change (q, lq) ∈ b0; rw [hb0]; exact hq)
              have hlq : l ≤ lq := (hB.bvars_range _ hm).2
              omega
            · exact hB.rep_canon v lv ds hpB }

theorem translateTerm_invariants {Var : Type u} [HasFresh Var] (S : Calculus)
    (t : LambdaTerm S Var) :
    let res := buildFrag S t.term 0 (0, 0) 1
    res.bvars = [] ∧
    (pairPorts res.wires).Nodup ∧
    (∀ p : Port, p ∈ pairPorts res.wires ↔
      p.1 ∈ ((0, AgentKind.root) :: res.nodes).map Prod.fst ∧
      p.2 < (match ((0, AgentKind.root) :: res.nodes).find?
          (fun q : ℕ × AgentKind Var ↦ q.1 = p.1) with
        | some (_, k) => k | none => .root).numPorts) ∧
    (((0, AgentKind.root) :: res.nodes).map Prod.fst).Nodup := by
  intro res
  have hinv := buildFrag_inv S t.term 0 (0, 0) 1 (by dsimp; omega)
  have hlc0 : Term.LcAt 0 t.term = true := (Term.lcAt_iff_LC t.term).2 t.lc
  have hbv : res.bvars = [] := by
    cases h : res.bvars with
    | nil => rfl
    | cons e _ =>
      have := hinv.bvars_lc 0 hlc0 e (by rw [h]; simp)
      omega
  have hnd_nodes : (((0, AgentKind.root) :: res.nodes).map Prod.fst).Nodup := by
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, hinv.nodes_nodup⟩
    rintro ⟨p, hp, h0⟩
    have := hinv.nodes_range p hp; omega
  have hnd_wires : (pairPorts res.wires).Nodup := by
    have h := hinv.ports_nodup
    rw [hbv] at h
    simpa using h
  refine ⟨hbv, hnd_wires, ?_, hnd_nodes⟩
  intro p
  have hc := hinv.ports_cover p
  rw [hbv] at hc
  simp only [List.map_nil, List.not_mem_nil, or_false] at hc
  rw [hc]
  constructor
  · rintro (rfl | ⟨k, hk, hi⟩)
    · refine ⟨List.mem_cons_self, ?_⟩
      simp [List.find?]
    · have hmem : (p.1, k) ∈ (0, AgentKind.root) :: res.nodes := List.mem_cons_of_mem _ hk
      refine ⟨List.mem_map.2 ⟨(p.1, k), hmem, rfl⟩, ?_⟩
      rw [find?_eq_some_of_mem_nodup hnd_nodes hmem]
      exact hi
  · rintro ⟨hmem, hi⟩
    rcases List.mem_map.1 hmem with ⟨⟨w, k⟩, hwk, hweq⟩
    dsimp at hweq; subst hweq
    rw [find?_eq_some_of_mem_nodup hnd_nodes hwk] at hi
    simp only [List.mem_cons, Prod.mk.injEq] at hwk
    rcases hwk with ⟨hp1, rfl⟩ | hwk'
    · have h0 : p.2 = 0 := by simp at hi; omega
      exact Or.inl (Prod.ext hp1 h0)
    · exact Or.inr ⟨k, hwk', hi⟩

/-- Inductive Figure 4 translation $\phi_S(t)$ of a $\lambda S$-term to a concrete canonical
$\Delta S$-net (`main.tex:486-604`). -/
@[expose] def translateTerm {Var : Type u} [HasFresh Var] (S : Calculus) (t : LambdaTerm S Var) :
    DeltaNet Var :=
  let res := buildFrag S t.term 0 (0, 0) 1
  let allNodes := (0, AgentKind.root) :: res.nodes
  let h := translateTerm_invariants S t
  let hw := isWiring_listWiring res.wires h.2.1
  { nodes := (allNodes.map Prod.fst).toFinset
    kind := fun v ↦ match allNodes.find? (fun q ↦ q.1 = v) with
      | some (_, k) => k | none => .root
    mate := listWiring res.wires
    loops := 0
    mate_involutive := hw.1
    mate_ne_self := fun p h1 h2 ↦
      (hw.2.1 p (List.mem_toFinset.2 ((h.2.2.1 p).2 ⟨List.mem_toFinset.1 h1, h2⟩))).1
    mate_live := fun p h1 h2 ↦ by
      have hm := (hw.2.1 p (List.mem_toFinset.2 ((h.2.2.1 p).2 ⟨List.mem_toFinset.1 h1, h2⟩))).2
      have hcov := (h.2.2.1 _).1 (List.mem_toFinset.1 hm)
      exact ⟨List.mem_toFinset.2 hcov.1, hcov.2⟩
    mate_dead := fun p hdead ↦
      hw.2.2 p (fun hmem ↦ hdead (by
        have hcov := (h.2.2.1 p).1 (List.mem_toFinset.1 hmem)
        exact ⟨List.mem_toFinset.2 hcov.1, hcov.2⟩)) }

/-- Quotient translation $\phi_S : \Lambda_S \to \Delta_S^c \subseteq \Delta_S$ modulo net
isomorphism (Definition 1, `main.tex:461`). -/
@[expose] def phiQ {Var : Type u} [HasFresh Var] (S : Calculus) (t : LambdaTerm S Var) :
    DeltaNetQ Var :=
  toNetQ (translateTerm S t)

/-- Every translated term lies in subsystem $\Delta_S$ (`main.tex:461`). -/
theorem inSystem_translateTerm {Var : Type u} [HasFresh Var] (S : Calculus)
    (t : LambdaTerm S Var) :
    InSystem S (translateTerm S t) := by
  intro v hv
  have hinv := buildFrag_inv S t.term 0 (0, 0) 1 (by dsimp; omega)
  have hti := translateTerm_invariants S t
  simp only [translateTerm, List.mem_toFinset, List.mem_map] at hv
  obtain ⟨⟨w, k⟩, hwk, rfl⟩ := hv
  change InSystemKind S (match ((0, AgentKind.root) :: (buildFrag S t.term 0 (0, 0) 1).nodes).find?
    (fun q ↦ q.1 = w) with | some (_, k') => k' | none => .root)
  rw [find?_eq_some_of_mem_nodup hti.2.2.2 hwk]
  simp only [List.mem_cons] at hwk
  rcases hwk with h0 | hnode
  · cases h0; trivial
  · exact hinv.in_system t.kind (w, k) hnode

/-- Every translated net has unique root node `0` (`main.tex:602`). -/
theorem rootNodes_translateTerm {Var : Type u} [HasFresh Var] (S : Calculus)
    (t : LambdaTerm S Var) :
    (translateTerm S t).rootNodes = {0} := by
  have hinv := buildFrag_inv S t.term 0 (0, 0) 1 (by dsimp; omega)
  have hti := translateTerm_invariants S t
  have hno_root : ∀ (u : Term Var) (l : ℕ) (tp : Port) (nxt : ℕ),
      ∀ p ∈ (buildFrag S u l tp nxt).nodes, p.2.isRoot = false := by
    intro u
    induction u with
    | bvar _ => intro _ _ _ _ h; cases h
    | fvar _ => intro _ _ _ p hp; simp only [buildFrag, List.mem_singleton] at hp; subst hp; rfl
    | app M N ihM ihN =>
      intro l tp nxt p hp
      simp only [buildFrag, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | h1 | h2
      · rfl
      · exact ihM _ _ _ p h1
      · exact ihN _ _ _ p h2
    | abs body ihB =>
      intro l tp nxt p hp
      unfold buildFrag at hp
      dsimp only at hp
      cases hsplit : (splitBVars (buildFrag S body l (nxt, 1) (nxt + 1)).bvars).1 with
      | nil =>
        rw [hsplit] at hp
        dsimp only at hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hB
        · rfl
        · rfl
        · exact ihB _ _ _ p hB
      | cons hd tl =>
        cases tl with
        | nil =>
          rw [hsplit] at hp
          dsimp only at hp
          rcases hd with ⟨p₀, l₀⟩
          split_ifs at hp <;> simp only [List.mem_cons] at hp
          · rcases hp with rfl | hB
            · rfl
            · exact ihB _ _ _ p hB
          · rcases hp with rfl | rfl | hB
            · rfl
            · rfl
            · exact ihB _ _ _ p hB
        | cons hd₂ tl₂ =>
          rw [hsplit] at hp
          dsimp only at hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | rfl | hB
          · rfl
          · rfl
          · exact ihB _ _ _ p hB
  ext v
  simp only [DeltaNet.rootNodes, Finset.mem_filter, Finset.mem_singleton]
  dsimp only [translateTerm]
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨⟨w, k⟩, hwk, rfl⟩, hroot⟩
    rw [find?_eq_some_of_mem_nodup hti.2.2.2 hwk] at hroot
    simp only [List.mem_cons, Prod.mk.injEq] at hwk
    rcases hwk with ⟨rfl, rfl⟩ | hnode
    · rfl
    · rw [hno_root t.term 0 (0, 0) 1 (w, k) hnode] at hroot; cases hroot
  · rintro rfl
    refine ⟨⟨(0, .root), List.mem_cons_self, rfl⟩, ?_⟩
    simp [List.find?, AgentKind.isRoot]

section TranslationAPI

variable {Var : Type u}

/-- `.root` is a root node. -/
@[simp] theorem AgentKind.isRoot_root : (AgentKind.root : AgentKind Var).isRoot = true := rfl

/-- `.fvar x` is not a root node. -/
@[simp] theorem AgentKind.isRoot_fvar (x : Var) : (AgentKind.fvar x).isRoot = false := rfl

/-- `.fan` is not a root node. -/
@[simp] theorem AgentKind.isRoot_fan : (AgentKind.fan : AgentKind Var).isRoot = false := rfl

/-- `.eraser` is not a root node. -/
@[simp] theorem AgentKind.isRoot_eraser : (AgentKind.eraser : AgentKind Var).isRoot = false := rfl

/-- `.replicator l ds` is not a root node. -/
@[simp] theorem AgentKind.isRoot_replicator (l : ℕ) (ds : List ℤ) :
    (AgentKind.replicator l ds : AgentKind Var).isRoot = false := rfl

/-- Membership characterization for `DeltaNet.rootNodes`. -/
theorem DeltaNet.mem_rootNodes (N : DeltaNet Var) (v : ℕ) :
    v ∈ N.rootNodes ↔ v ∈ N.nodes ∧ (N.kind v).isRoot = true := by
  simp [DeltaNet.rootNodes]

/-- `splitBVars` on the empty list. -/
@[simp] theorem splitBVars_nil : splitBVars [] = ([], []) := rfl

/-- `splitBVars` on a de Bruijn index `0` entry. -/
@[simp] theorem splitBVars_cons_zero (p : Port) (l : ℕ) (rest : List (ℕ × Port × ℕ)) :
    splitBVars ((0, p, l) :: rest) = ((p, l) :: (splitBVars rest).1, (splitBVars rest).2) := rfl

/-- `splitBVars` on a nonzero de Bruijn index entry. -/
@[simp] theorem splitBVars_cons_succ (k : ℕ) (p : Port) (l : ℕ) (rest : List (ℕ × Port × ℕ)) :
    splitBVars ((k + 1, p, l) :: rest) =
      ((splitBVars rest).1, (k, p, l) :: (splitBVars rest).2) := rfl

/-- `repAuxWires` on the empty list. -/
@[simp] theorem repAuxWires_nil (r idx : ℕ) : repAuxWires r [] idx = [] := rfl

/-- `repAuxWires` on a cons entry. -/
@[simp] theorem repAuxWires_cons (r : ℕ) (p : Port) (l : ℕ) (rest : List (Port × ℕ)) (idx : ℕ) :
    repAuxWires r ((p, l) :: rest) idx = ((r, idx + 1), p) :: repAuxWires r rest (idx + 1) := rfl

/-- Fragment translation of a bound variable. -/
theorem buildFrag_bvar (S : Calculus) (i l : ℕ) (topPort : Port) (next : ℕ) :
    buildFrag (Var := Var) S (.bvar i) l topPort next = ⟨next, [], [], [(i, topPort, l)]⟩ := rfl

/-- Fragment translation of a free variable. -/
theorem buildFrag_fvar (S : Calculus) (x : Var) (l : ℕ) (topPort : Port) (next : ℕ) :
    buildFrag S (.fvar x) l topPort next =
      ⟨next + 1, [(next, .fvar x)], [(topPort, (next, 0))], []⟩ := rfl

/-- Fragment translation of an application. -/
theorem buildFrag_app (S : Calculus) (M N : Term Var) (l : ℕ) (topPort : Port) (next : ℕ) :
    buildFrag S (.app M N) l topPort next =
      let rM := buildFrag S M l (next, 0) (next + 1)
      let rN := buildFrag S N (l + 1) (next, 2) rM.next
      ⟨rN.next, (next, .fan) :: (rM.nodes ++ rN.nodes),
        (topPort, (next, 1)) :: (rM.wires ++ rN.wires), rM.bvars ++ rN.bvars⟩ := rfl

/-- Fragment translation of an abstraction. -/
theorem buildFrag_abs (S : Calculus) (body : Term Var) (l : ℕ) (topPort : Port) (next : ℕ) :
    buildFrag S (.abs body) l topPort next =
      let rB := buildFrag S body l (next, 1) (next + 1)
      let (b0, outer) := splitBVars rB.bvars
      match b0 with
      | [] =>
        ⟨rB.next + 1, (next, .fan) :: (rB.next, .eraser) :: rB.nodes,
          (topPort, (next, 0)) :: ((next, 2), (rB.next, 0)) :: rB.wires, outer⟩
      | [(p, l₀)] =>
        if S = .L ∨ S = .A ∨ l₀ = l + 1 then
          ⟨rB.next, (next, .fan) :: rB.nodes,
            (topPort, (next, 0)) :: ((next, 2), p) :: rB.wires, outer⟩
        else
          ⟨rB.next + 1,
            (next, .fan) ::
              (rB.next, .replicator (l + 1) [(l₀ : ℤ) - ((l + 1 : ℕ) : ℤ)]) :: rB.nodes,
            (topPort, (next, 0)) :: ((next, 2), (rB.next, 0)) :: ((rB.next, 1), p) :: rB.wires,
            outer⟩
      | x :: y :: rest =>
        let bs := x :: y :: rest
        ⟨rB.next + 1,
          (next, .fan) ::
            (rB.next, .replicator (l + 1)
              (bs.map fun (_, li) ↦ (li : ℤ) - ((l + 1 : ℕ) : ℤ))) :: rB.nodes,
          (topPort, (next, 0)) :: ((next, 2), (rB.next, 0)) ::
            (repAuxWires rB.next bs 0 ++ rB.wires),
          outer⟩ := rfl

/-- Node set of `translateTerm S t`. -/
theorem translateTerm_nodes [HasFresh Var] (S : Calculus) (t : LambdaTerm S Var) :
    (translateTerm S t).nodes =
      (((0, AgentKind.root) :: (buildFrag S t.term 0 (0, 0) 1).nodes).map Prod.fst).toFinset := rfl

/-- Node-kind function of `translateTerm S t`. -/
theorem translateTerm_kind [HasFresh Var] (S : Calculus) (t : LambdaTerm S Var) (v : ℕ) :
    (translateTerm S t).kind v =
      match ((0, AgentKind.root) :: (buildFrag S t.term 0 (0, 0) 1).nodes).find?
          (fun q ↦ q.1 = v) with
      | some (_, k) => k
      | none => .root := rfl

/-- Wiring map of `translateTerm S t`. -/
theorem translateTerm_mate [HasFresh Var] (S : Calculus) (t : LambdaTerm S Var) :
    (translateTerm S t).mate = listWiring (buildFrag S t.term 0 (0, 0) 1).wires := rfl

/-- Loop count of `translateTerm S t`. -/
@[simp] theorem translateTerm_loops [HasFresh Var] (S : Calculus) (t : LambdaTerm S Var) :
    (translateTerm S t).loops = 0 := rfl

end TranslationAPI

end Papers.arxiv_2505_20314
