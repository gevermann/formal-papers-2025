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


public import Papers.arxiv_2505_20314.Wiring

import Mathlib.Data.List.Nodup

/-!
# Local Graph Rewriting and Disjoint Commutation (`arXiv:2505.20314`)

This module formalizes local interaction-net rewrite specifications (`LocalSpec`, `ValidSpec`,
`applySpec`), the unified annihilation (`annSpec`) and bipartite commutation
(`bipartiteCommSpec`) constructors, subsystem preservation (`inSystem_applySpec`), and strict
commutation of disjoint local rewrites (`applySpec_comm`).

## Main definitions

- `LocalSpec`, `applySpecRaw`, `ValidSpec`, `applySpec`.
- `IsActivePair`, `annSpec`, `bipartiteCommSpec`.

## Main results

- `inSystem_applySpec`: subsystem preservation under local rewrites.
- `validSpec_annSpec`, `validSpec_bipartiteCommSpec`: validity of annihilation and bipartite
  commutation gadgets.
- `applySpec_comm`: strict on-the-nose commutation of disjoint local rewrites.
-/

public section

namespace Papers.arxiv_2505_20314

universe u

/-! ### Local Rewrite Specifications (`LocalSpec`, `ValidSpec`, `applySpec`) -/

/-- A local graph-rewriting specification replacing `removed` nodes by `addedNodes`, unwiring
`unwireEdges`, gluing `gluePairs`, redirecting `boundaryMap`, and adding `internalWires`. -/
structure LocalSpec (Var : Type u) where
  /-- Removed node identifiers. -/
  removed : Finset ℕ
  /-- Internal edges among `removed` to unwire first. -/
  unwireEdges : List (Port × Port)
  /-- Auxiliary port pairs of `removed` to glue directly. -/
  gluePairs : List (Port × Port)
  /-- Fresh nodes `(id, kind)` added by the rule. -/
  addedNodes : List (ℕ × AgentKind Var)
  /-- Boundary port redirections `(oldExternalPort, freshBoundaryPort)`. -/
  boundaryMap : List (Port × Port)
  /-- Internal wires `(p, q)` among fresh internal ports of `addedNodes`. -/
  internalWires : List (Port × Port)

/-- Raw tuple computed by applying a `LocalSpec` to a `DeltaNet`. -/
@[expose] def applySpecRaw {Var : Type u} (N : DeltaNet Var) (sp : LocalSpec Var) :
    Finset ℕ × (ℕ → AgentKind Var) × (Port → Port) × ℕ :=
  let nodes' := (N.nodes \ sp.removed) ∪ (sp.addedNodes.map Prod.fst).toFinset
  let kind' : ℕ → AgentKind Var := fun v ↦
    match sp.addedNodes.find? (fun p ↦ p.1 = v) with
    | some (_, k) => k
    | none => N.kind v
  let m0 := sp.unwireEdges.foldl (fun m e ↦ unwireOne e.1 e.2 m) N.mate
  let (m1, l1) := glueList sp.gluePairs (m0, N.loops)
  let τ := swapList sp.boundaryMap
  let (m2, l2) := conjWiring τ (m1, l1)
  let internalS := (pairPorts sp.internalWires).toFinset
  let m3 := unionWiring internalS (listWiring sp.internalWires) m2
  (nodes', kind', m3, l2)

/-- Structural preconditions guaranteeing `applySpecRaw N sp` produces a valid `DeltaNet`. -/
structure ValidSpec {Var : Type u} (N : DeltaNet Var) (sp : LocalSpec Var) : Prop where
  /-- All removed nodes lie in `N.nodes`. -/
  removed_sub : sp.removed ⊆ N.nodes
  /-- All added node IDs are fresh (outside `N.nodes`). -/
  added_fresh : ∀ p ∈ sp.addedNodes, p.1 ∉ N.nodes
  /-- Added node IDs are pairwise distinct. -/
  added_nodup : (sp.addedNodes.map Prod.fst).Nodup
  /-- `unwireEdges` is a single live edge `(u, v)` inside `removed` with `N.mate u = v`. -/
  unwire_single : ∃ u v, sp.unwireEdges = [(u, v)] ∧
    u.1 ∈ sp.removed ∧ v.1 ∈ sp.removed ∧ N.livePort u ∧ N.mate u = v
  /-- Glued port endpoints are pairwise distinct. -/
  glue_nodup : (pairPorts sp.gluePairs).Nodup
  /-- Boundary map endpoints are pairwise distinct. -/
  bmap_nodup : (pairPorts sp.boundaryMap).Nodup
  /-- Internal wire endpoints are pairwise distinct. -/
  int_nodup : (pairPorts sp.internalWires).Nodup
  /-- Glued ports and boundary ports are disjoint. -/
  glue_disj_bmap : ∀ x ∈ pairPorts sp.gluePairs, x ∉ pairPorts sp.boundaryMap
  /-- Glued ports are live non-unwired ports of `removed`. -/
  glue_live : ∀ x ∈ pairPorts sp.gluePairs,
    x.1 ∈ sp.removed ∧ N.livePort x ∧ ∀ e ∈ sp.unwireEdges, x ≠ e.1 ∧ x ≠ e.2
  /-- Boundary pairs map live non-unwired ports of `removed` to live ports of `addedNodes`. -/
  bmap_sides : ∀ p ∈ sp.boundaryMap,
    p.1.1 ∈ sp.removed ∧ N.livePort p.1 ∧ (∀ e ∈ sp.unwireEdges, p.1 ≠ e.1 ∧ p.1 ≠ e.2) ∧
    (∃ k, (p.2.1, k) ∈ sp.addedNodes ∧ p.2.2 < k.numPorts)
  /-- Internal wire ports belong to `addedNodes` and are disjoint from `boundaryMap`. -/
  int_sides : ∀ x ∈ pairPorts sp.internalWires,
    (∃ k, (x.1, k) ∈ sp.addedNodes ∧ x.2 < k.numPorts) ∧ x ∉ pairPorts sp.boundaryMap
  /-- Every live port of `removed` is unwired, glued, or boundary-mapped. -/
  removed_covered : ∀ p, p.1 ∈ sp.removed → N.livePort p →
    (∃ e ∈ sp.unwireEdges, p = e.1 ∨ p = e.2) ∨
    p ∈ pairPorts sp.gluePairs ∨
    (∃ q, (p, q) ∈ sp.boundaryMap)
  /-- Every live port of `addedNodes` is boundary-mapped or internally wired. -/
  added_covered : ∀ v k i, (v, k) ∈ sp.addedNodes → i < k.numPorts →
    (∃ p, (p, (v, i)) ∈ sp.boundaryMap) ∨ (v, i) ∈ pairPorts sp.internalWires

/-- Lookup of a member in an association list with distinct keys. -/
theorem find?_eq_some_of_mem_nodup {Var : Type u}
    {xs : List (ℕ × AgentKind Var)} (hnd : (xs.map Prod.fst).Nodup)
    {v : ℕ} {k : AgentKind Var} (hmem : (v, k) ∈ xs) :
    xs.find? (fun p ↦ p.1 = v) = some (v, k) := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨w, kw⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem'
    · simp [List.find?]
    · have hne : w ≠ v := fun h ↦ hnd.1 ⟨(v, k), hmem', h.symm⟩
      simp only [List.find?, decide_eq_false hne]
      exact ih hnd.2 hmem'

/-- Lookup of an absent key in an association list returns `none`. -/
theorem find?_eq_none_of_not_mem {Var : Type u}
    {xs : List (ℕ × AgentKind Var)} {v : ℕ} (hnot : v ∉ xs.map Prod.fst) :
    xs.find? (fun p ↦ p.1 = v) = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : hd.1 ≠ v := fun h ↦ hnot.1 h.symm
    simp only [List.find?, decide_eq_false hne]
    exact ih hnot.2

/-- Wiring invariants satisfied by `applySpecRaw N sp` under `ValidSpec N sp`. -/
theorem applySpecRaw_invariants {Var : Type u} (N : DeltaNet Var) (sp : LocalSpec Var)
    (hv : ValidSpec N sp) :
    let raw := applySpecRaw N sp
    (∀ p, raw.2.2.1 (raw.2.2.1 p) = p) ∧
    (∀ p, p.1 ∈ raw.1 → p.2 < (raw.2.1 p.1).numPorts → raw.2.2.1 p ≠ p) ∧
    (∀ p, p.1 ∈ raw.1 → p.2 < (raw.2.1 p.1).numPorts →
      (raw.2.2.1 p).1 ∈ raw.1 ∧ (raw.2.2.1 p).2 < (raw.2.1 (raw.2.2.1 p).1).numPorts) ∧
    (∀ p, ¬ (p.1 ∈ raw.1 ∧ p.2 < (raw.2.1 p.1).numPorts) → raw.2.2.1 p = p) := by
  intro raw
  have hwN : IsWiring N.portSet N.mate := by
    refine ⟨N.mate_involutive, ?_, ?_⟩
    · intro p hp
      rw [N.mem_portSet_iff] at hp
      exact ⟨N.mate_ne_self p hp.1 hp.2, (N.mem_portSet_iff _).2 (N.mate_live p hp.1 hp.2)⟩
    · intro p hp
      rw [N.mem_portSet_iff] at hp
      exact N.mate_dead p hp
  obtain ⟨u, v, hunw, huR, hvR, huL, hmu⟩ := hv.unwire_single
  have hw0 : IsWiring ((N.portSet.erase u).erase v)
      (sp.unwireEdges.foldl (fun m e ↦ unwireOne e.1 e.2 m) N.mate) := by
    rw [hunw]
    exact isWiring_unwireOne hwN ((N.mem_portSet_iff u).2 huL) hmu
  have hglue_mem : ∀ x ∈ pairPorts sp.gluePairs, x ∈ (N.portSet.erase u).erase v := by
    intro x hx
    obtain ⟨_, hxL, hxne⟩ := hv.glue_live x hx
    have hne := hxne (u, v) (by rw [hunw]; simp)
    exact Finset.mem_erase.2 ⟨hne.2, Finset.mem_erase.2 ⟨hne.1, (N.mem_portSet_iff x).2 hxL⟩⟩
  have hw1 := isWiring_glueList sp.gluePairs (l := N.loops) hw0 hv.glue_nodup hglue_mem
  have hw2 := isWiring_conjWiring (l := (glueList sp.gluePairs
    (sp.unwireEdges.foldl (fun m e ↦ unwireOne e.1 e.2 m) N.mate, N.loops)).2)
    (swapList sp.boundaryMap) hw1
  have hwInt := isWiring_listWiring sp.internalWires hv.int_nodup
  have hdisj : Disjoint (pairPorts sp.internalWires).toFinset
      ((((N.portSet.erase u).erase v) \ (pairPorts sp.gluePairs).toFinset).map
        (swapList sp.boundaryMap).toEmbedding) := by
    rw [Finset.disjoint_left]
    intro x hxInt hxMap
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_sdiff, Finset.mem_erase] at hxMap
    obtain ⟨y, ⟨⟨_, _, hyN⟩, _⟩, hyx⟩ := hxMap
    rw [N.mem_portSet_iff] at hyN
    obtain ⟨⟨k, hxk, _⟩, hxnb⟩ := hv.int_sides x (List.mem_toFinset.1 hxInt)
    have hfx : swapList sp.boundaryMap x = x := swapList_apply_of_not_mem sp.boundaryMap hxnb
    have hyeq : y = x := by
      have h := congrArg (swapList sp.boundaryMap).symm hyx
      rw [Equiv.symm_apply_apply] at h
      rw [h, swapList_symm_of_not_mem hxnb]
    subst hyeq
    exact hv.added_fresh (y.1, k) hxk hyN.1
  have hw3 := isWiring_unionWiring hwInt hw2 hdisj
  let nodes' := raw.1
  let kind' := raw.2.1
  have hsupp : ∀ p : Port,
      p ∈ (pairPorts sp.internalWires).toFinset ∪
        ((((N.portSet.erase u).erase v) \ (pairPorts sp.gluePairs).toFinset).map
          (swapList sp.boundaryMap).toEmbedding) ↔
      (p.1 ∈ nodes' ∧ p.2 < (kind' p.1).numPorts) := by
    intro p
    have hkind_old : ∀ w ∈ N.nodes \ sp.removed, kind' w = N.kind w := by
      intro w hw
      have hwN' : w ∈ N.nodes := (Finset.mem_sdiff.1 hw).1
      have hnot : w ∉ sp.addedNodes.map Prod.fst := by
        intro hm
        rcases List.mem_map.1 hm with ⟨⟨a, ka⟩, ha, rfl⟩
        exact hv.added_fresh (a, ka) ha hwN'
      change (match sp.addedNodes.find? (fun p ↦ p.1 = w) with
        | some (_, k) => k | none => N.kind w) = N.kind w
      rw [find?_eq_none_of_not_mem hnot]
    have hkind_new : ∀ w k, (w, k) ∈ sp.addedNodes → kind' w = k := by
      intro w k hwk
      change (match sp.addedNodes.find? (fun p ↦ p.1 = w) with
        | some (_, k') => k' | none => N.kind w) = k
      rw [find?_eq_some_of_mem_nodup hv.added_nodup hwk]
    constructor
    · intro hp
      simp only [Finset.mem_union] at hp
      rcases hp with hpInt | hpMap
      · obtain ⟨⟨k, hpk, hpi⟩, _⟩ := hv.int_sides p (List.mem_toFinset.1 hpInt)
        refine ⟨Finset.mem_union_right _
          (List.mem_toFinset.2 (List.mem_map.2 ⟨(p.1, k), hpk, rfl⟩)), ?_⟩
        rw [hkind_new p.1 k hpk]; exact hpi
      · simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_sdiff, Finset.mem_erase]
          at hpMap
        obtain ⟨q, ⟨⟨hqv, hqu, hqN⟩, hqng⟩, rfl⟩ := hpMap
        rw [N.mem_portSet_iff] at hqN
        by_cases hqb : q ∈ pairPorts sp.boundaryMap
        · rcases mem_pairPorts_iff.1 hqb with ⟨r, hqr⟩ | ⟨r, hrq⟩
          · rw [swapList_left sp.boundaryMap hv.bmap_nodup hqr]
            obtain ⟨_, _, _, k, hrk, hri⟩ := hv.bmap_sides (q, r) hqr
            refine ⟨Finset.mem_union_right _
              (List.mem_toFinset.2 (List.mem_map.2 ⟨(r.1, k), hrk, rfl⟩)), ?_⟩
            rw [hkind_new r.1 k hrk]; exact hri
          · obtain ⟨_, _, _, k, hqk, _⟩ := hv.bmap_sides (r, q) hrq
            exact absurd hqN.1 (hv.added_fresh (q.1, k) hqk)
        · rw [swapList_apply_of_not_mem sp.boundaryMap hqb]
          have hqnr : q.1 ∉ sp.removed := by
            intro hqr
            rcases hv.removed_covered q hqr hqN with ⟨e, he, hqe⟩ | hqg | ⟨r, hqrb⟩
            · rw [hunw] at he
              simp only [List.mem_singleton] at he
              subst he
              rcases hqe with rfl | rfl <;> contradiction
            · exact hqng (List.mem_toFinset.2 hqg)
            · exact hqb (mem_pairPorts_iff.2 (Or.inl ⟨r, hqrb⟩))
          have hqdiff : q.1 ∈ N.nodes \ sp.removed := Finset.mem_sdiff.2 ⟨hqN.1, hqnr⟩
          refine ⟨Finset.mem_union_left _ hqdiff, ?_⟩
          rw [hkind_old q.1 hqdiff]; exact hqN.2
    · rintro ⟨hpMem, hpIdx⟩
      simp only [nodes', raw, applySpecRaw, Finset.mem_union] at hpMem
      rcases hpMem with hpOld | hpNew
      · rw [hkind_old p.1 hpOld] at hpIdx
        have hpN : N.livePort p := ⟨(Finset.mem_sdiff.1 hpOld).1, hpIdx⟩
        have hpnr : p.1 ∉ sp.removed := (Finset.mem_sdiff.1 hpOld).2
        have hpu : p ≠ u := fun h ↦ hpnr (h ▸ huR)
        have hpv : p ≠ v := fun h ↦ hpnr (h ▸ hvR)
        have hpng : p ∉ pairPorts sp.gluePairs := fun h ↦ hpnr (hv.glue_live p h).1
        have hpnb : p ∉ pairPorts sp.boundaryMap := by
          intro h
          rcases mem_pairPorts_iff.1 h with ⟨r, hpr⟩ | ⟨r, hrp⟩
          · exact hpnr (hv.bmap_sides (p, r) hpr).1
          · obtain ⟨_, _, _, k, hpk, _⟩ := hv.bmap_sides (r, p) hrp
            exact hv.added_fresh (p.1, k) hpk hpN.1
        refine Finset.mem_union_right _ (Finset.mem_map.2 ⟨p, ?_, ?_⟩)
        · exact Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hpv, Finset.mem_erase.2
            ⟨hpu, (N.mem_portSet_iff p).2 hpN⟩⟩, by simpa using hpng⟩
        · exact swapList_apply_of_not_mem sp.boundaryMap hpnb
      · simp only [List.mem_toFinset, List.mem_map] at hpNew
        obtain ⟨⟨w, k⟩, hwk, hweq⟩ := hpNew
        dsimp only at hweq
        subst hweq
        rw [hkind_new p.1 k hwk] at hpIdx
        rcases hv.added_covered p.1 k p.2 hwk hpIdx with ⟨q, hqp⟩ | hpInt
        · refine Finset.mem_union_right _ (Finset.mem_map.2 ⟨q, ?_, ?_⟩)
          · obtain ⟨_, hqL, hqne, _⟩ := hv.bmap_sides (q, p) hqp
            have hne := hqne (u, v) (by rw [hunw]; simp)
            have hqng : q ∉ pairPorts sp.gluePairs := fun h ↦
              hv.glue_disj_bmap q h (mem_pairPorts_iff.2 (Or.inl ⟨p, hqp⟩))
            exact Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hne.2, Finset.mem_erase.2
              ⟨hne.1, (N.mem_portSet_iff q).2 hqL⟩⟩, by simpa using hqng⟩
          · exact swapList_left sp.boundaryMap hv.bmap_nodup hqp
        · exact Finset.mem_union_left _ (List.mem_toFinset.2 hpInt)
  exact ⟨hw3.1,
    fun p h1 h2 ↦ (hw3.2.1 p ((hsupp p).2 ⟨h1, h2⟩)).1,
    fun p h1 h2 ↦ (hsupp _).1 (hw3.2.1 p ((hsupp p).2 ⟨h1, h2⟩)).2,
    fun p h ↦ hw3.2.2 p (fun hc ↦ h ((hsupp p).1 hc))⟩

/-- Construct a valid `DeltaNet` from a `ValidSpec`. -/
@[expose] def applySpec {Var : Type u} (N : DeltaNet Var) (sp : LocalSpec Var)
    (hv : ValidSpec N sp) : DeltaNet Var where
  nodes := (applySpecRaw N sp).1
  kind := (applySpecRaw N sp).2.1
  mate := (applySpecRaw N sp).2.2.1
  loops := (applySpecRaw N sp).2.2.2
  mate_involutive := (applySpecRaw_invariants N sp hv).1
  mate_ne_self := (applySpecRaw_invariants N sp hv).2.1
  mate_live := (applySpecRaw_invariants N sp hv).2.2.1
  mate_dead := (applySpecRaw_invariants N sp hv).2.2.2

/-- `InSystem S` is preserved by `applySpec` whenever every added node satisfies
`InSystemKind S`. -/
theorem inSystem_applySpec {Var : Type u} {S : Calculus} {N : DeltaNet Var} {sp : LocalSpec Var}
    (hv : ValidSpec N sp) (hN : InSystem S N)
    (hadd : ∀ p ∈ sp.addedNodes, InSystemKind S p.2) :
    InSystem S (applySpec N sp hv) := by
  intro v hvMem
  change v ∈ (N.nodes \ sp.removed) ∪ (sp.addedNodes.map Prod.fst).toFinset at hvMem
  rcases Finset.mem_union.1 hvMem with hvOld | hvNew
  · have hvN : v ∈ N.nodes := (Finset.mem_sdiff.1 hvOld).1
    have hnot : v ∉ sp.addedNodes.map Prod.fst := by
      intro hm
      rcases List.mem_map.1 hm with ⟨⟨w, k⟩, hw, rfl⟩
      exact hv.added_fresh (w, k) hw hvN
    change InSystemKind S (match sp.addedNodes.find? (fun p ↦ p.1 = v) with
      | some (_, k) => k | none => N.kind v)
    rw [find?_eq_none_of_not_mem hnot]
    exact hN v hvN
  · simp only [List.mem_toFinset, List.mem_map] at hvNew
    obtain ⟨⟨w, k⟩, hwk, rfl⟩ := hvNew
    change InSystemKind S (match sp.addedNodes.find? (fun p ↦ p.1 = w) with
      | some (_, k') => k' | none => N.kind w)
    rw [find?_eq_some_of_mem_nodup hv.added_nodup hwk]
    exact hadd (w, k) hwk

/-! ### Unified Annihilation & Bipartite Commutation Specs -/

/-- Generic annihilation spec for two agents `a, b` of equal arity `n` (ports `1 .. n` glued
pairwise, active edge `(a, 0) — (b, 0)` unwired). -/
@[expose] def annSpec {Var : Type u} (a b n : ℕ) : LocalSpec Var where
  removed := {a, b}
  unwireEdges := [((a, 0), (b, 0))]
  gluePairs := (List.range n).map fun i ↦ ((a, i + 1), (b, i + 1))
  addedNodes := []
  boundaryMap := []
  internalWires := []

/-- Generic bipartite commutation spec replacing active pair `(a, b)` (arities `n₁, n₂`) by
`n₁` nodes of kinds `kB i` (arity `n₂`) at `base + i` and `n₂` nodes of kinds `kA j` (arity `n₁`)
at `base + n₁ + j`, cross-wired on their auxiliary ports. -/
@[expose] def bipartiteCommSpec {Var : Type u} (a b base n₁ n₂ : ℕ)
    (kB kA : ℕ → AgentKind Var) : LocalSpec Var where
  removed := {a, b}
  unwireEdges := [((a, 0), (b, 0))]
  gluePairs := []
  addedNodes :=
    ((List.range n₁).map fun i ↦ (base + i, kB i)) ++
    ((List.range n₂).map fun j ↦ (base + n₁ + j, kA j))
  boundaryMap :=
    ((List.range n₁).map fun i ↦ ((a, i + 1), (base + i, 0))) ++
    ((List.range n₂).map fun j ↦ ((b, j + 1), (base + n₁ + j, 0)))
  internalWires :=
    (List.range n₁).flatMap fun i ↦
      (List.range n₂).map fun j ↦ ((base + i, j + 1), (base + n₁ + j, i + 1))

/-- An active pair in `N`: two distinct agents `a, b ∈ N.nodes` connected via principal ports
`(a, 0)` and `(b, 0)`. -/
@[expose] def IsActivePair {Var : Type u} (N : DeltaNet Var) (a b : ℕ) : Prop :=
  a ∈ N.nodes ∧ b ∈ N.nodes ∧ a ≠ b ∧
  (N.kind a).isAgent = true ∧ (N.kind b).isAgent = true ∧
  N.mate (a, 0) = (b, 0)

theorem validSpec_annSpec {Var : Type u} {N : DeltaNet Var} {a b n : ℕ}
    (hap : IsActivePair N a b)
    (ha_p : (N.kind a).numPorts = n + 1) (hb_p : (N.kind b).numPorts = n + 1) :
    ValidSpec N (annSpec a b n) := by
  obtain ⟨haN, hbN, hab, _, _, hmate⟩ := hap
  have hnodup_aux : ∀ m,
      (pairPorts ((List.range m).map fun i ↦ ((a, i + 1), (b, i + 1)))).Nodup := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, pairPorts_append, List.nodup_append]
      refine ⟨ih, by simp [hab], ?_⟩
      intro x hx1 y hx2 hxy
      subst hxy
      rw [mem_pairPorts_iff] at hx1
      simp only [pairPorts_cons, pairPorts_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx1 with ⟨y, h⟩ | ⟨y, h⟩ <;>
        simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h <;>
        obtain ⟨i, hi, h1, h2⟩ := h <;>
        rcases hx2 with rfl | rfl
      · have := congrArg Prod.snd h1; dsimp at this; omega
      · have := congrArg Prod.fst h1; dsimp at this; exact hab this
      · have := congrArg Prod.fst h2; dsimp at this; exact hab this.symm
      · have := congrArg Prod.snd h2; dsimp at this; omega
  refine {
    removed_sub := by
      intro x hx; simp only [annSpec, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    added_fresh := by intro _ h; cases h
    added_nodup := List.nodup_nil
    unwire_single := ⟨(a, 0), (b, 0), rfl, by simp [annSpec], by simp [annSpec],
      ⟨haN, by simp [ha_p]⟩, hmate⟩
    glue_nodup := hnodup_aux n
    bmap_nodup := List.nodup_nil
    int_nodup := List.nodup_nil
    glue_disj_bmap := by intro _ _ h; cases h
    glue_live := by
      intro x hx
      rw [mem_pairPorts_iff] at hx
      rcases hx with ⟨y, h⟩ | ⟨y, h⟩ <;>
        simp only [annSpec, List.mem_map, List.mem_range, Prod.mk.injEq] at h <;>
        obtain ⟨i, hi, h1, h2⟩ := h
      · subst h1
        refine ⟨by simp [annSpec], ⟨haN, by simp [ha_p]; omega⟩, ?_⟩
        intro e he; simp only [annSpec, List.mem_singleton] at he; subst he
        exact ⟨by simp, by simp [hab]⟩
      · subst h2
        refine ⟨by simp [annSpec], ⟨hbN, by simp [hb_p]; omega⟩, ?_⟩
        intro e he; simp only [annSpec, List.mem_singleton] at he; subst he
        exact ⟨by simp [hab.symm], by simp⟩
    bmap_sides := by intro _ h; cases h
    int_sides := by intro _ h; cases h
    removed_covered := by
      intro p hpr hpL
      simp only [annSpec, Finset.mem_insert, Finset.mem_singleton] at hpr
      rcases p with ⟨w, i⟩
      rcases hpr with rfl | rfl
      · have hi : i < n + 1 := by simpa [ha_p] using hpL.2
        cases i with
        | zero => exact Or.inl ⟨((w, 0), (b, 0)), by simp [annSpec], Or.inl rfl⟩
        | succ k =>
          exact Or.inr (Or.inl (mem_pairPorts_iff.2 (Or.inl ⟨(b, k + 1),
            List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩⟩)))
      · have hi : i < n + 1 := by simpa [hb_p] using hpL.2
        cases i with
        | zero => exact Or.inl ⟨((a, 0), (w, 0)), by simp [annSpec], Or.inr rfl⟩
        | succ k =>
          exact Or.inr (Or.inl (mem_pairPorts_iff.2 (Or.inr ⟨(a, k + 1),
            List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩⟩)))
    added_covered := by intro _ _ _ h; cases h
  }

theorem validSpec_bipartiteCommSpec {Var : Type u} {N : DeltaNet Var}
    {a b base n₁ n₂ : ℕ} {kB kA : ℕ → AgentKind Var}
    (hap : IsActivePair N a b)
    (hfresh : ∀ k, k < n₁ + n₂ → base + k ∉ N.nodes)
    (ha_p : (N.kind a).numPorts = n₁ + 1) (hb_p : (N.kind b).numPorts = n₂ + 1)
    (hkB : ∀ i < n₁, (kB i).numPorts = n₂ + 1) (hkA : ∀ j < n₂, (kA j).numPorts = n₁ + 1) :
    ValidSpec N (bipartiteCommSpec a b base n₁ n₂ kB kA) := by
  obtain ⟨haN, hbN, hab, _, _, hmate⟩ := hap
  have hneA : ∀ k, k < n₁ + n₂ → a ≠ base + k := fun k hk h ↦ hfresh k hk (h ▸ haN)
  have hneB : ∀ k, k < n₁ + n₂ → b ≠ base + k := fun k hk h ↦ hfresh k hk (h ▸ hbN)
  have hnodup_range : ∀ c m, ((List.range m).map (fun i ↦ c + i)).Nodup := fun c m ↦
    (List.nodup_range (n := m)).map (fun _ _ h ↦ Nat.add_left_cancel h)
  have hnodup_bmap_side : ∀ (v c m : ℕ), (∀ i < m, v ≠ c + i) →
      (pairPorts ((List.range m).map fun i ↦ ((v, i + 1), (c + i, 0)))).Nodup := by
    intro v c m hne
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, pairPorts_append, List.nodup_append]
      refine ⟨ih (fun i hi ↦ hne i (Nat.lt_succ_of_lt hi)),
        by simp [hne k (Nat.lt_succ_self k)], ?_⟩
      intro x hx1 y hx2 hxy
      subst hxy
      rw [mem_pairPorts_iff] at hx1
      simp only [pairPorts_cons, pairPorts_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx1 with ⟨y, h⟩ | ⟨y, h⟩ <;>
        simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h <;>
        obtain ⟨i, hi, h1, h2⟩ := h <;>
        rcases hx2 with rfl | rfl
      · have := congrArg Prod.snd h1; dsimp at this; omega
      · have h := congrArg Prod.fst h1; dsimp at h; exact hne k (Nat.lt_succ_self k) h
      · have h := congrArg Prod.fst h2; dsimp at h; exact hne i (Nat.lt_succ_of_lt hi) h.symm
      · have := congrArg Prod.fst h2; dsimp at this; omega
  have hnodup_bmap : (pairPorts (bipartiteCommSpec a b base n₁ n₂ kB kA).boundaryMap).Nodup := by
    simp only [bipartiteCommSpec, pairPorts_append, List.nodup_append]
    refine ⟨hnodup_bmap_side a base n₁ (fun i hi ↦ hneA i (by omega)),
      hnodup_bmap_side b (base + n₁) n₂ (fun j hj ↦ by
        rw [Nat.add_assoc]; exact hneB (n₁ + j) (by omega)), ?_⟩
    intro x hx1 y hx2 hxy
    subst hxy
    rw [mem_pairPorts_iff] at hx1 hx2
    rcases hx1 with ⟨y1, h1⟩ | ⟨y1, h1⟩ <;> rcases hx2 with ⟨y2, h2⟩ | ⟨y2, h2⟩ <;>
      simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h1 h2 <;>
      obtain ⟨i, hi, h1a, h1b⟩ := h1 <;> obtain ⟨j, hj, h2a, h2b⟩ := h2
    · have ha' := congrArg Prod.fst h1a; have hb' := congrArg Prod.fst h2a
      dsimp at ha' hb'; exact hab (ha'.trans hb'.symm)
    · have ha' := congrArg Prod.fst h1a; have hb' := congrArg Prod.fst h2b
      dsimp at ha' hb'
      exact hneA (n₁ + j) (by omega) (by omega)
    · have ha' := congrArg Prod.fst h1b; have hb' := congrArg Prod.fst h2a
      dsimp at ha' hb'
      exact hneB i (by omega) (by omega)
    · have ha' := congrArg Prod.fst h1b; have hb' := congrArg Prod.fst h2b
      dsimp at ha' hb'; omega
  have hnodup_int : (pairPorts (bipartiteCommSpec a b base n₁ n₂ kB kA).internalWires).Nodup := by
    have hrow : ∀ i, i < n₁ → ∀ m, (pairPorts ((List.range m).map fun j ↦
        ((base + i, j + 1), (base + n₁ + j, i + 1)))).Nodup := by
      intro i hi m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, pairPorts_append,
          List.nodup_append]
        refine ⟨ih, by
          simp only [pairPorts_cons, pairPorts_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, Prod.mk.injEq, List.nodup_nil, and_true]
          exact ⟨fun h ↦ by omega, not_false⟩, ?_⟩
        intro x hx1 y hx2 hxy
        subst hxy
        rw [mem_pairPorts_iff] at hx1
        simp only [pairPorts_cons, pairPorts_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
        rcases hx1 with ⟨y, h⟩ | ⟨y, h⟩ <;>
          simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h <;>
          obtain ⟨j, hj, h1, h2⟩ := h <;>
          rcases hx2 with rfl | rfl
        · have := congrArg Prod.snd h1; dsimp at this; omega
        · have := congrArg Prod.fst h1; dsimp at this; omega
        · have := congrArg Prod.fst h2; dsimp at this; omega
        · have := congrArg Prod.fst h2; dsimp at this; omega
    have hgen : ∀ m, m ≤ n₁ →
        (pairPorts ((List.range m).flatMap fun i ↦
          (List.range n₂).map fun j ↦ ((base + i, j + 1), (base + n₁ + j, i + 1)))).Nodup := by
      intro m hm
      induction m with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, pairPorts_append,
          List.nodup_append]
        refine ⟨ih (by omega), hrow k (by omega) n₂, ?_⟩
        intro x hx1 y hx2 hxy
        subst hxy
        rw [mem_pairPorts_iff] at hx1 hx2
        rcases hx1 with ⟨y1, h1⟩ | ⟨y1, h1⟩ <;> rcases hx2 with ⟨y2, h2⟩ | ⟨y2, h2⟩ <;>
          simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at h1 h2 <;>
          obtain ⟨i, hi, j1, hj1, h1a, h1b⟩ := h1 <;> obtain ⟨j2, hj2, h2a, h2b⟩ := h2
        · have := congrArg Prod.fst h1a; have := congrArg Prod.fst h2a; dsimp at *; omega
        · have := congrArg Prod.fst h1a; have := congrArg Prod.fst h2b; dsimp at *; omega
        · have := congrArg Prod.fst h1b; have := congrArg Prod.fst h2a; dsimp at *; omega
        · have := congrArg Prod.snd h1b; have := congrArg Prod.snd h2b; dsimp at *; omega
    exact hgen n₁ (le_refl n₁)
  refine {
    removed_sub := by
      intro x hx; simp only [bipartiteCommSpec, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    added_fresh := by
      intro p hp
      simp only [bipartiteCommSpec, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · exact hfresh i (by omega)
      · rw [Nat.add_assoc]; exact hfresh (n₁ + j) (by omega)
    added_nodup := by
      simp only [bipartiteCommSpec, List.map_append, List.map_map, Function.comp_def,
        List.nodup_append]
      refine ⟨hnodup_range base n₁, hnodup_range (base + n₁) n₂, ?_⟩
      intro x hx1 y hx2 hxy
      subst hxy
      simp only [List.mem_map, List.mem_range] at hx1 hx2
      obtain ⟨i, hi, rfl⟩ := hx1; obtain ⟨j, hj, h⟩ := hx2; omega
    unwire_single := ⟨(a, 0), (b, 0), rfl, by simp [bipartiteCommSpec],
      by simp [bipartiteCommSpec], ⟨haN, by simp [ha_p]⟩, hmate⟩
    glue_nodup := List.nodup_nil
    bmap_nodup := hnodup_bmap
    int_nodup := hnodup_int
    glue_disj_bmap := by intro _ h; cases h
    glue_live := by intro _ h; cases h
    bmap_sides := by
      intro p hp
      simp only [bipartiteCommSpec, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · refine ⟨by simp [bipartiteCommSpec], ⟨haN, by simp [ha_p]; omega⟩, ?_, kB i,
          List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩),
          by simp [hkB i hi]⟩
        intro e he; simp only [bipartiteCommSpec, List.mem_singleton] at he; subst he
        exact ⟨by simp, by simp [hab]⟩
      · refine ⟨by simp [bipartiteCommSpec], ⟨hbN, by simp [hb_p]; omega⟩, ?_, kA j,
          List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩),
          by simp [hkA j hj]⟩
        intro e he; simp only [bipartiteCommSpec, List.mem_singleton] at he; subst he
        exact ⟨by simp [hab.symm], by simp⟩
    int_sides := by
      intro x hx
      rw [mem_pairPorts_iff] at hx
      have hnot_bmap : x.1 ∉ ({a, b} : Finset ℕ) → x.2 ≠ 0 →
          x ∉ pairPorts (bipartiteCommSpec a b base n₁ n₂ kB kA).boundaryMap := by
        intro hnab hx0 hxb
        rw [mem_pairPorts_iff] at hxb
        rcases hxb with ⟨y, h⟩ | ⟨y, h⟩ <;>
          simp only [bipartiteCommSpec, List.mem_append, List.mem_map, List.mem_range,
            Prod.mk.injEq] at h
        · rcases h with ⟨i, _, h1, _⟩ | ⟨j, _, h1, _⟩
          · exact hnab (by simp [← congrArg Prod.fst h1])
          · exact hnab (by simp [← congrArg Prod.fst h1])
        · rcases h with ⟨i, _, _, h2⟩ | ⟨j, _, _, h2⟩
          · exact hx0 (congrArg Prod.snd h2).symm
          · exact hx0 (congrArg Prod.snd h2).symm
      rcases hx with ⟨y, h⟩ | ⟨y, h⟩ <;>
        simp only [bipartiteCommSpec, List.mem_flatMap, List.mem_map, List.mem_range,
          Prod.mk.injEq] at h <;>
        obtain ⟨i, hi, j, hj, h1, h2⟩ := h
      · subst h1
        refine ⟨⟨kB i, List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩),
          by rw [hkB i hi]; omega⟩, hnot_bmap ?_ (by simp)⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(hneA i (by omega)).symm, (hneB i (by omega)).symm⟩
      · subst h2
        refine ⟨⟨kA j, List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩),
          by rw [hkA j hj]; omega⟩, hnot_bmap ?_ (by simp)⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        rw [Nat.add_assoc]
        exact ⟨(hneA (n₁ + j) (by omega)).symm, (hneB (n₁ + j) (by omega)).symm⟩
    removed_covered := by
      intro p hpr hpL
      simp only [bipartiteCommSpec, Finset.mem_insert, Finset.mem_singleton] at hpr
      rcases p with ⟨w, i⟩
      rcases hpr with rfl | rfl
      · have hi : i < n₁ + 1 := by simpa [ha_p] using hpL.2
        cases i with
        | zero => exact Or.inl ⟨((w, 0), (b, 0)), by simp [bipartiteCommSpec], Or.inl rfl⟩
        | succ k =>
          exact Or.inr (Or.inr ⟨(base + k, 0),
            List.mem_append_left _ (List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩)⟩)
      · have hi : i < n₂ + 1 := by simpa [hb_p] using hpL.2
        cases i with
        | zero => exact Or.inl ⟨((a, 0), (w, 0)), by simp [bipartiteCommSpec], Or.inr rfl⟩
        | succ k =>
          exact Or.inr (Or.inr ⟨(base + n₁ + k, 0),
            List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩)⟩)
    added_covered := by
      intro v k p hvk hp
      simp only [bipartiteCommSpec, List.mem_append, List.mem_map, List.mem_range,
        Prod.mk.injEq] at hvk
      rcases hvk with ⟨i, hi, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
      · rw [hkB i hi] at hp
        cases p with
        | zero =>
          exact Or.inl ⟨(a, i + 1),
            List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)⟩
        | succ j =>
          exact Or.inr (mem_pairPorts_iff.2 (Or.inl ⟨(base + n₁ + j, i + 1),
            List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
              List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩⟩⟩))
      · rw [hkA j hj] at hp
        cases p with
        | zero =>
          exact Or.inl ⟨(b, j + 1),
            List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)⟩
        | succ i =>
          exact Or.inr (mem_pairPorts_iff.2 (Or.inr ⟨(base + i, j + 1),
            List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega),
              List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩⟩))
  }


/-- Strict commutation of two disjoint `ValidSpec` applications on the nose when their removed
node sets and fresh added node sets are pairwise disjoint! -/
theorem applySpec_comm {Var : Type u} {N : DeltaNet Var} {sp₁ sp₂ : LocalSpec Var}
    (hv₁ : ValidSpec N sp₁) (hv₂ : ValidSpec N sp₂)
    (hrem_disj : Disjoint sp₁.removed sp₂.removed)
    (hadd_disj : ∀ p ∈ sp₁.addedNodes, ∀ q ∈ sp₂.addedNodes, p.1 ≠ q.1)
    (hv₂' : ValidSpec (applySpec N sp₁ hv₁) sp₂)
    (hv₁' : ValidSpec (applySpec N sp₂ hv₂) sp₁) :
    applySpec (applySpec N sp₁ hv₁) sp₂ hv₂' =
      applySpec (applySpec N sp₂ hv₂) sp₁ hv₁' := by
  -- Both sides agree on `nodes`, `kind`, `mate`, and `loops`!
  -- First collect port-disjointness facts from `hrem_disj`, `hadd_disj`, and `added_fresh`.
  obtain ⟨u₁, v₁, hunw₁, hu₁R, hv₁R, hu₁L, hmu₁⟩ := hv₁.unwire_single
  obtain ⟨u₂, v₂, hunw₂, hu₂R, hv₂R, hu₂L, hmu₂⟩ := hv₂.unwire_single
  have hdisj_node_add1 : ∀ v ∈ sp₂.removed, ∀ p ∈ sp₁.addedNodes, v ≠ p.1 := fun v hv p hp h ↦
    hv₁.added_fresh p hp (hv₂.removed_sub (h ▸ hv))
  have hdisj_node_add2 : ∀ v ∈ sp₁.removed, ∀ p ∈ sp₂.addedNodes, v ≠ p.1 := fun v hv p hp h ↦
    hv₂.added_fresh p hp (hv₁.removed_sub (h ▸ hv))
  have hport_disj_rem : ∀ p q : Port, p.1 ∈ sp₁.removed → q.1 ∈ sp₂.removed → p ≠ q :=
    fun p q hp hq h ↦ Finset.disjoint_left.1 hrem_disj hp (h ▸ hq)
  -- Helper: every port touched by sp₁ has node in `sp₁.removed ∪ sp₁.addedNodes`; similarly sp₂.
  have hnode_g1 : ∀ x ∈ pairPorts sp₁.gluePairs, x.1 ∈ sp₁.removed :=
    fun x hx ↦ (hv₁.glue_live x hx).1
  have hnode_g2 : ∀ x ∈ pairPorts sp₂.gluePairs, x.1 ∈ sp₂.removed :=
    fun x hx ↦ (hv₂.glue_live x hx).1
  have hnode_b1 : ∀ x ∈ pairPorts sp₁.boundaryMap,
      x.1 ∈ sp₁.removed ∨ ∃ k, (x.1, k) ∈ sp₁.addedNodes := by
    intro x hx
    rcases mem_pairPorts_iff.1 hx with ⟨y, hxy⟩ | ⟨y, hyx⟩
    · exact Or.inl (hv₁.bmap_sides (x, y) hxy).1
    · obtain ⟨_, _, _, k, hxk, _⟩ := hv₁.bmap_sides (y, x) hyx
      exact Or.inr ⟨k, hxk⟩
  have hnode_b2 : ∀ x ∈ pairPorts sp₂.boundaryMap,
      x.1 ∈ sp₂.removed ∨ ∃ k, (x.1, k) ∈ sp₂.addedNodes := by
    intro x hx
    rcases mem_pairPorts_iff.1 hx with ⟨y, hxy⟩ | ⟨y, hyx⟩
    · exact Or.inl (hv₂.bmap_sides (x, y) hxy).1
    · obtain ⟨_, _, _, k, hxk, _⟩ := hv₂.bmap_sides (y, x) hyx
      exact Or.inr ⟨k, hxk⟩
  have hnode_i1 : ∀ x ∈ pairPorts sp₁.internalWires, ∃ k, (x.1, k) ∈ sp₁.addedNodes :=
    fun x hx ↦ let ⟨⟨k, hk, _⟩, _⟩ := hv₁.int_sides x hx; ⟨k, hk⟩
  have hnode_i2 : ∀ x ∈ pairPorts sp₂.internalWires, ∃ k, (x.1, k) ∈ sp₂.addedNodes :=
    fun x hx ↦ let ⟨⟨k, hk, _⟩, _⟩ := hv₂.int_sides x hx; ⟨k, hk⟩
  have hdisj_sets : ∀ x y : Port,
      (x.1 ∈ sp₁.removed ∨ ∃ k, (x.1, k) ∈ sp₁.addedNodes) →
      (y.1 ∈ sp₂.removed ∨ ∃ k, (y.1, k) ∈ sp₂.addedNodes) → x ≠ y := by
    rintro x y (hx | ⟨kx, hkx⟩) (hy | ⟨ky, hky⟩) hxy
    · exact hport_disj_rem x y hx hy hxy
    · exact hdisj_node_add2 x.1 hx (y.1, ky) hky (congrArg Prod.fst hxy)
    · exact hdisj_node_add1 y.1 hy (x.1, kx) hkx (congrArg Prod.fst hxy).symm
    · exact hadd_disj (x.1, kx) hkx (y.1, ky) hky (congrArg (Prod.fst : Port → ℕ) hxy)
  -- 1. Equality of `nodes`
  have hnodes : (applySpec (applySpec N sp₁ hv₁) sp₂ hv₂').nodes =
      (applySpec (applySpec N sp₂ hv₂) sp₁ hv₁').nodes := by
    change (((N.nodes \ sp₁.removed) ∪ (sp₁.addedNodes.map Prod.fst).toFinset) \ sp₂.removed) ∪
        (sp₂.addedNodes.map Prod.fst).toFinset =
      (((N.nodes \ sp₂.removed) ∪ (sp₂.addedNodes.map Prod.fst).toFinset) \ sp₁.removed) ∪
        (sp₁.addedNodes.map Prod.fst).toFinset
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, List.mem_map]
    constructor
    · rintro (⟨⟨hvN, hnr1⟩ | ⟨⟨w, kw⟩, hwk, rfl⟩, hnr2⟩ | ⟨⟨w, kw⟩, hwk, rfl⟩)
      · exact Or.inl ⟨Or.inl ⟨hvN, hnr2⟩, hnr1⟩
      · exact Or.inr ⟨(w, kw), hwk, rfl⟩
      · refine Or.inl ⟨Or.inr ⟨(w, kw), hwk, rfl⟩, fun hr1 ↦ hdisj_node_add2 w hr1 (w, kw) hwk rfl⟩
    · rintro (⟨⟨hvN, hnr2⟩ | ⟨⟨w, kw⟩, hwk, rfl⟩, hnr1⟩ | ⟨⟨w, kw⟩, hwk, rfl⟩)
      · exact Or.inl ⟨Or.inl ⟨hvN, hnr1⟩, hnr2⟩
      · exact Or.inr ⟨(w, kw), hwk, rfl⟩
      · refine Or.inl ⟨Or.inr ⟨(w, kw), hwk, rfl⟩, fun hr2 ↦ hdisj_node_add1 w hr2 (w, kw) hwk rfl⟩
  -- 2. Equality of `kind`
  have hkind : (applySpec (applySpec N sp₁ hv₁) sp₂ hv₂').kind =
      (applySpec (applySpec N sp₂ hv₂) sp₁ hv₁').kind := by
    funext v
    change (match sp₂.addedNodes.find? (fun p : ℕ × AgentKind Var ↦ p.1 = v) with
      | some (_, k) => k
      | none => match sp₁.addedNodes.find? (fun p : ℕ × AgentKind Var ↦ p.1 = v) with
        | some (_, k) => k | none => N.kind v) =
      (match sp₁.addedNodes.find? (fun p : ℕ × AgentKind Var ↦ p.1 = v) with
      | some (_, k) => k
      | none => match sp₂.addedNodes.find? (fun p : ℕ × AgentKind Var ↦ p.1 = v) with
        | some (_, k) => k | none => N.kind v)
    cases h1 : sp₁.addedNodes.find? (fun p ↦ p.1 = v) with
    | none => cases sp₂.addedNodes.find? (fun p ↦ p.1 = v) <;> rfl
    | some p1 =>
      cases h2 : sp₂.addedNodes.find? (fun p ↦ p.1 = v) with
      | none => rfl
      | some p2 =>
        have hp1 := List.mem_of_find?_eq_some h1
        have hp2 := List.mem_of_find?_eq_some h2
        have he1 : p1.1 = v := by simpa using List.find?_some h1
        have he2 : p2.1 = v := by simpa using List.find?_some h2
        exact absurd (he1.trans he2.symm) (hadd_disj p1 hp1 p2 hp2)
  -- 3. Equality of `(mate, loops)` by commuting the 4 wiring stages!
  have hmate_loops :
      ((applySpec (applySpec N sp₁ hv₁) sp₂ hv₂').mate,
        (applySpec (applySpec N sp₁ hv₁) sp₂ hv₂').loops) =
      ((applySpec (applySpec N sp₂ hv₂) sp₁ hv₁').mate,
        (applySpec (applySpec N sp₂ hv₂) sp₁ hv₁').loops) := by
    have hwN : IsWiring N.portSet N.mate :=
      ⟨N.mate_involutive,
        fun p hp ↦
          let h := (N.mem_portSet_iff p).1 hp
          ⟨N.mate_ne_self p h.1 h.2, (N.mem_portSet_iff _).2 (N.mate_live p h.1 h.2)⟩,
        fun p hp ↦ N.mate_dead p (fun h ↦ hp ((N.mem_portSet_iff p).2 h))⟩
    let S₁I := (pairPorts sp₁.internalWires).toFinset
    let S₂I := (pairPorts sp₂.internalWires).toFinset
    let τ₁ := swapList sp₁.boundaryMap
    let τ₂ := swapList sp₂.boundaryMap
    let w₁I := listWiring sp₁.internalWires
    let w₂I := listWiring sp₂.internalWires
    have hw₁I : IsWiring S₁I w₁I := isWiring_listWiring sp₁.internalWires hv₁.int_nodup
    have hw₂I : IsWiring S₂I w₂I := isWiring_listWiring sp₂.internalWires hv₂.int_nodup
    have hI1_disj_I2 : Disjoint S₁I S₂I := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hdisj_sets x x (Or.inr (hnode_i1 x (List.mem_toFinset.1 hx1)))
        (Or.inr (hnode_i2 x (List.mem_toFinset.1 hx2))) rfl
    have hI1_disj_N : Disjoint S₁I N.portSet := by
      rw [Finset.disjoint_left]
      intro x hx1 hxN
      obtain ⟨k, hk⟩ := hnode_i1 x (List.mem_toFinset.1 hx1)
      exact hv₁.added_fresh (x.1, k) hk ((N.mem_portSet_iff x).1 hxN).1
    have hI2_disj_N : Disjoint S₂I N.portSet := by
      rw [Finset.disjoint_left]
      intro x hx2 hxN
      obtain ⟨k, hk⟩ := hnode_i2 x (List.mem_toFinset.1 hx2)
      exact hv₂.added_fresh (x.1, k) hk ((N.mem_portSet_iff x).1 hxN).1
    have hτ₁_fix2 : ∀ x, (x.1 ∈ sp₂.removed ∨ ∃ k, (x.1, k) ∈ sp₂.addedNodes) → τ₁ x = x :=
      fun x hx ↦ swapList_apply_of_not_mem _ (fun hb ↦ hdisj_sets x x (hnode_b1 x hb) hx rfl)
    have hτ₂_fix1 : ∀ x, (x.1 ∈ sp₁.removed ∨ ∃ k, (x.1, k) ∈ sp₁.addedNodes) → τ₂ x = x :=
      fun x hx ↦ swapList_apply_of_not_mem _ (fun hb ↦ hdisj_sets x x hx (hnode_b2 x hb) rfl)
    -- Step-by-step push `sp₂`'s stages past `sp₁`'s stages on the LHS, and symmetrically on the
    -- RHS!
    -- Show BOTH sides equal the canonical symmetric expression:
    -- `unionWiring S₁I w₁I (unionWiring S₂I w₂I (conjWiring (τ₁.trans τ₂) (glueList (sp₁.gluePairs
    -- ++ sp₂.gluePairs) (unwireOne u₂ v₂ (unwireOne u₁ v₁ N.mate), N.loops))).1)`
    -- with loops = `(glueList (sp₁.gluePairs ++ sp₂.gluePairs) (unwireOne u₂ v₂ (unwireOne u₁ v₁
    -- N.mate), N.loops)).2`!
    have hcanon :
        ∀ (spA spB : LocalSpec Var) (hvA : ValidSpec N spA) (hvB : ValidSpec N spB)
          (uA vA uB vB : Port),
          spA.unwireEdges = [(uA, vA)] → uA.1 ∈ spA.removed → vA.1 ∈ spA.removed →
            N.livePort uA → N.mate uA = vA →
          spB.unwireEdges = [(uB, vB)] → uB.1 ∈ spB.removed → vB.1 ∈ spB.removed →
            N.livePort uB → N.mate uB = vB →
          (∀ x y : Port,
            (x.1 ∈ spA.removed ∨ ∃ k, (x.1, k) ∈ spA.addedNodes) →
            (y.1 ∈ spB.removed ∨ ∃ k, (y.1, k) ∈ spB.addedNodes) → x ≠ y) →
          (let rA := applySpecRaw N spA
           let mB0 := unwireOne uB vB rA.2.2.1
           let sB1 := glueList spB.gluePairs (mB0, rA.2.2.2)
           let sB2 := conjWiring (swapList spB.boundaryMap) sB1
           let mB3 := unionWiring (pairPorts spB.internalWires).toFinset
             (listWiring spB.internalWires) sB2.1
           (mB3, sB2.2)) =
          (let m0 := unwireOne uB vB (unwireOne uA vA N.mate)
           let s1 := glueList spB.gluePairs (glueList spA.gluePairs (m0, N.loops))
           let s2 := conjWiring (swapList spB.boundaryMap)
             (conjWiring (swapList spA.boundaryMap) s1)
           let m3 := unionWiring (pairPorts spB.internalWires).toFinset
             (listWiring spB.internalWires)
             (unionWiring (pairPorts spA.internalWires).toFinset
               (listWiring spA.internalWires) s2.1)
           (m3, s2.2)) := by
      intro spA spB hvA hvB uA vA uB vB hunwA huAR hvAR huAL hmuA hunwB huBR hvBR huBL hmuB hdisjAB
      let SAI := (pairPorts spA.internalWires).toFinset
      let wAI := listWiring spA.internalWires
      have hwAI : IsWiring SAI wAI := isWiring_listWiring spA.internalWires hvA.int_nodup
      have hAI_node : ∀ x ∈ SAI, ∃ k, (x.1, k) ∈ spA.addedNodes := fun x hx ↦
        let ⟨⟨k, hk, _⟩, _⟩ := hvA.int_sides x (List.mem_toFinset.1 hx); ⟨k, hk⟩
      have huB_not_AI : uB ∉ SAI := fun hc ↦
        hdisjAB uB uB (Or.inr (hAI_node uB hc)) (Or.inl huBR) rfl
      have hvB_not_AI : vB ∉ SAI := fun hc ↦
        hdisjAB vB vB (Or.inr (hAI_node vB hc)) (Or.inl hvBR) rfl
      -- Compute `applySpecRaw N spA` wiring support after `conjWiring τA`
      have hwA0 : IsWiring ((N.portSet.erase uA).erase vA) (unwireOne uA vA N.mate) :=
        isWiring_unwireOne hwN ((N.mem_portSet_iff uA).2 huAL) hmuA
      have hgA_mem : ∀ x ∈ pairPorts spA.gluePairs, x ∈ (N.portSet.erase uA).erase vA := by
        intro x hx
        obtain ⟨_, hxL, hxne⟩ := hvA.glue_live x hx
        have hne := hxne (uA, vA) (by rw [hunwA]; simp)
        exact Finset.mem_erase.2 ⟨hne.2, Finset.mem_erase.2 ⟨hne.1, (N.mem_portSet_iff x).2 hxL⟩⟩
      have hwA1 := isWiring_glueList spA.gluePairs (l := N.loops) hwA0 hvA.glue_nodup hgA_mem
      have hτA_fix : ∀ x : Port, (x.1 ∈ spB.removed ∨ ∃ k, (x.1, k) ∈ spB.addedNodes) →
          swapList spA.boundaryMap x = x := by
        intro x hx
        apply swapList_apply_of_not_mem
        intro hb
        rcases mem_pairPorts_iff.1 hb with ⟨y, hxy⟩ | ⟨y, hyx⟩
        · exact hdisjAB x x (Or.inl (hvA.bmap_sides (x, y) hxy).1) hx rfl
        · obtain ⟨_, _, _, k, hxk, _⟩ := hvA.bmap_sides (y, x) hyx
          exact hdisjAB x x (Or.inr ⟨k, hxk⟩) hx rfl
      have hτB_fixA : ∀ x ∈ SAI, swapList spB.boundaryMap x = x := by
        intro x hx
        apply swapList_apply_of_not_mem
        intro hb
        rcases mem_pairPorts_iff.1 hb with ⟨y, hxy⟩ | ⟨y, hyx⟩
        · exact hdisjAB x x (Or.inr (hAI_node x hx)) (Or.inl (hvB.bmap_sides (x, y) hxy).1) rfl
        · obtain ⟨_, _, _, k, hxk, _⟩ := hvB.bmap_sides (y, x) hyx
          exact hdisjAB x x (Or.inr (hAI_node x hx)) (Or.inr ⟨k, hxk⟩) rfl
      have hdisj_AI_A2 : Disjoint SAI
          ((((N.portSet.erase uA).erase vA) \ (pairPorts spA.gluePairs).toFinset).map
            (swapList spA.boundaryMap).toEmbedding) := by
        rw [Finset.disjoint_left]
        intro x hxI hxM
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_sdiff, Finset.mem_erase] at hxM
        obtain ⟨y, ⟨⟨_, _, hyN⟩, _⟩, hyx⟩ := hxM
        obtain ⟨⟨k, hxk, _⟩, hxnb⟩ := hvA.int_sides x (List.mem_toFinset.1 hxI)
        have hyeq : y = x := by
          have h := congrArg (swapList spA.boundaryMap).symm hyx
          rw [Equiv.symm_apply_apply, swapList_symm_of_not_mem hxnb] at h
          exact h
        subst hyeq
        exact hvA.added_fresh (y.1, k) hxk ((N.mem_portSet_iff y).1 hyN).1
      -- Step 1: push `unwireOne uB vB` past `unionWiring SAI`, `conjWiring τA`, `glueList spA`,
      -- `unwireOne uA vA`
      have hstep_unw :
          unwireOne uB vB (applySpecRaw N spA).2.2.1 =
          unionWiring SAI wAI
            (conjWiring (swapList spA.boundaryMap)
              (glueList spA.gluePairs (unwireOne uB vB (unwireOne uA vA N.mate), N.loops))).1 := by
        simp only [applySpecRaw, hunwA, List.foldl_cons, List.foldl_nil]
        rw [unwireOne_unionWiring huB_not_AI hvB_not_AI]
        congr 1
        have hτuB : swapList spA.boundaryMap uB = uB := hτA_fix uB (Or.inl huBR)
        have hτvB : swapList spA.boundaryMap vB = vB := hτA_fix vB (Or.inl hvBR)
        have hc := conjWiring_unwireOne (swapList spA.boundaryMap) uB vB
          (glueList spA.gluePairs (unwireOne uA vA N.mate, N.loops)).1
        rw [hτuB, hτvB] at hc
        change unwireOne uB vB (fun x ↦ swapList spA.boundaryMap
            ((glueList spA.gluePairs (unwireOne uA vA N.mate, N.loops)).1
              ((swapList spA.boundaryMap).symm x))) = _
        rw [← hc]
        have huB_not_gA : uB ∉ pairPorts spA.gluePairs := fun h ↦
          hdisjAB uB uB (Or.inl (hvA.glue_live uB h).1) (Or.inl huBR) rfl
        have hvB_not_gA : vB ∉ pairPorts spA.gluePairs := fun h ↦
          hdisjAB vB vB (Or.inl (hvA.glue_live vB h).1) (Or.inl hvBR) rfl
        have hmuB0 : unwireOne uA vA N.mate uB = vB := by
          have h1 : uB ≠ uA := (hdisjAB uA uB (Or.inl huAR) (Or.inl huBR)).symm
          have h2 : uB ≠ vA := (hdisjAB vA uB (Or.inl hvAR) (Or.inl huBR)).symm
          simp [unwireOne_eval, h1, h2, hmuB]
        have hcg := unwireOne_glueList_comm spA.gluePairs hwA0 hvA.glue_nodup hgA_mem hmuB0
          huB_not_gA hvB_not_gA (l := N.loops)
        have hcg1 := congrArg Prod.fst hcg
        dsimp only at hcg1
        change (fun x ↦ swapList spA.boundaryMap
            (unwireOne uB vB (glueList spA.gluePairs (unwireOne uA vA N.mate, N.loops)).1
              ((swapList spA.boundaryMap).symm x))) = _
        rw [hcg1]
        rfl
      -- Step 2: push `glueList spB` past `unionWiring SAI` and `conjWiring τA`
      have hloops_eq : (applySpecRaw N spA).2.2.2 =
          (glueList spA.gluePairs (unwireOne uB vB (unwireOne uA vA N.mate), N.loops)).2 := by
        simp only [applySpecRaw, hunwA, List.foldl_cons, List.foldl_nil, conjWiring_snd]
        have huB_not_gA : uB ∉ pairPorts spA.gluePairs := fun h ↦
          hdisjAB uB uB (Or.inl (hvA.glue_live uB h).1) (Or.inl huBR) rfl
        have hvB_not_gA : vB ∉ pairPorts spA.gluePairs := fun h ↦
          hdisjAB vB vB (Or.inl (hvA.glue_live vB h).1) (Or.inl hvBR) rfl
        have hmuB0 : unwireOne uA vA N.mate uB = vB := by
          have h1 : uB ≠ uA := (hdisjAB uA uB (Or.inl huAR) (Or.inl huBR)).symm
          have h2 : uB ≠ vA := (hdisjAB vA uB (Or.inl hvAR) (Or.inl huBR)).symm
          simp [unwireOne_eval, h1, h2, hmuB]
        have h := unwireOne_glueList_comm spA.gluePairs hwA0 hvA.glue_nodup hgA_mem hmuB0
          huB_not_gA hvB_not_gA (l := N.loops)
        have h2 := congrArg Prod.snd h
        exact h2
      -- Wiring support of `m0' = unwireOne uB vB (unwireOne uA vA N.mate)`
      have hmuB0 : unwireOne uA vA N.mate uB = vB := by
        have h1 : uB ≠ uA := (hdisjAB uA uB (Or.inl huAR) (Or.inl huBR)).symm
        have h2 : uB ≠ vA := (hdisjAB vA uB (Or.inl hvAR) (Or.inl huBR)).symm
        simp [unwireOne_eval, h1, h2, hmuB]
      have huB_in : uB ∈ (N.portSet.erase uA).erase vA :=
        Finset.mem_erase.2 ⟨(hdisjAB vA uB (Or.inl hvAR) (Or.inl huBR)).symm,
          Finset.mem_erase.2 ⟨(hdisjAB uA uB (Or.inl huAR) (Or.inl huBR)).symm,
            (N.mem_portSet_iff uB).2 huBL⟩⟩
      have hw00 := isWiring_unwireOne hwA0 huB_in hmuB0
      have hgA_mem0 : ∀ x ∈ pairPorts spA.gluePairs,
          x ∈ (((N.portSet.erase uA).erase vA).erase uB).erase vB := by
        intro x hx
        refine Finset.mem_erase.2 ⟨hdisjAB x vB (Or.inl (hvA.glue_live x hx).1) (Or.inl hvBR),
          Finset.mem_erase.2 ⟨hdisjAB x uB (Or.inl (hvA.glue_live x hx).1) (Or.inl huBR),
            hgA_mem x hx⟩⟩
      have hwA10 := isWiring_glueList spA.gluePairs (l := N.loops) hw00 hvA.glue_nodup hgA_mem0
      have hwA20 := isWiring_conjWiring
        (l := (glueList spA.gluePairs (unwireOne uB vB (unwireOne uA vA N.mate), N.loops)).2)
        (swapList spA.boundaryMap) hwA10
      have hdisj_AI_A20 : Disjoint SAI
          (((((N.portSet.erase uA).erase vA).erase uB).erase vB \
            (pairPorts spA.gluePairs).toFinset).map (swapList spA.boundaryMap).toEmbedding) := by
        refine Disjoint.mono_right ?_ hdisj_AI_A2
        intro x hx
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_sdiff,
          Finset.mem_erase] at hx ⊢
        obtain ⟨y, ⟨⟨_, _, hy⟩, hng⟩, rfl⟩ := hx
        exact ⟨y, ⟨hy, hng⟩, rfl⟩
      have hgB_mem0 : ∀ x ∈ pairPorts spB.gluePairs,
          x ∈ (((((N.portSet.erase uA).erase vA).erase uB).erase vB \
            (pairPorts spA.gluePairs).toFinset).map (swapList spA.boundaryMap).toEmbedding) := by
        intro x hx
        obtain ⟨hxR, hxL, hxne⟩ := hvB.glue_live x hx
        have hneB := hxne (uB, vB) (by rw [hunwB]; simp)
        refine Finset.mem_map.2 ⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hneB.2,
          Finset.mem_erase.2 ⟨hneB.1, Finset.mem_erase.2
            ⟨(hdisjAB vA x (Or.inl hvAR) (Or.inl hxR)).symm, Finset.mem_erase.2
              ⟨(hdisjAB uA x (Or.inl huAR) (Or.inl hxR)).symm, (N.mem_portSet_iff x).2 hxL⟩⟩⟩⟩,
          fun h ↦ hdisjAB x x (Or.inl (hvA.glue_live x (List.mem_toFinset.1 h)).1)
            (Or.inl hxR) rfl⟩, hτA_fix x (Or.inl hxR)⟩
      let s0 := glueList spA.gluePairs (unwireOne uB vB (unwireOne uA vA N.mate), N.loops)
      let τA := swapList spA.boundaryMap
      let τB := swapList spB.boundaryMap
      have hgl_map : spB.gluePairs.map (fun (p, q) ↦ (τA p, τA q)) = spB.gluePairs := by
        have haux : ∀ xs : List (Port × Port),
            (∀ e ∈ xs, e.1.1 ∈ spB.removed ∧ e.2.1 ∈ spB.removed) →
            xs.map (fun (p, q) ↦ (τA p, τA q)) = xs := by
          intro xs hxs
          induction xs with
          | nil => rfl
          | cons hd tl ih =>
            rcases hd with ⟨p, q⟩
            have hhd := hxs (p, q) (List.mem_cons_self)
            simp only [List.map_cons]
            rw [hτA_fix p (Or.inl hhd.1), hτA_fix q (Or.inl hhd.2),
              ih (fun e he ↦ hxs e (List.mem_cons_of_mem _ he))]
        exact haux spB.gluePairs fun ⟨p, q⟩ hpq ↦
          ⟨(hvB.glue_live p (mem_pairPorts_iff.2 (Or.inl ⟨q, hpq⟩))).1,
            (hvB.glue_live q (mem_pairPorts_iff.2 (Or.inr ⟨p, hpq⟩))).1⟩
      dsimp only
      rw [hstep_unw, hloops_eq]
      have hpush_glue : glueList spB.gluePairs
          (unionWiring SAI wAI (conjWiring τA s0).1, s0.2) =
          (unionWiring SAI wAI (glueList spB.gluePairs (conjWiring τA s0)).1,
            (glueList spB.gluePairs (conjWiring τA s0)).2) :=
        glueList_unionWiring spB.gluePairs hwA20 hdisj_AI_A20 hvB.glue_nodup hgB_mem0
          (m₁ := wAI) (l := s0.2)
      have hcgB : conjWiring τA (glueList spB.gluePairs s0) =
          glueList spB.gluePairs (conjWiring τA s0) := by
        have h := conjWiring_glueList τA spB.gluePairs s0
        rwa [hgl_map] at h
      have hcj_u := conjWiring_unionWiring_of_fix hwAI hτB_fixA
        (m₂ := (conjWiring τA (glueList spB.gluePairs s0)).1)
        (l := (conjWiring τA (glueList spB.gluePairs s0)).2)
      change (unionWiring (pairPorts spB.internalWires).toFinset (listWiring spB.internalWires)
        (conjWiring τB (glueList spB.gluePairs
          (unionWiring SAI wAI (conjWiring τA s0).1, s0.2))).1,
        (conjWiring τB (glueList spB.gluePairs
          (unionWiring SAI wAI (conjWiring τA s0).1, s0.2))).2) = _
      rw [hpush_glue, ← hcgB, hcj_u]
      rfl
    -- Now apply `hcanon` to `(sp₁, sp₂)` and `(sp₂, sp₁)` and show the two canonical RHSs are
    -- equal!
    have hL := hcanon sp₁ sp₂ hv₁ hv₂ u₁ v₁ u₂ v₂ hunw₁ hu₁R hv₁R hu₁L hmu₁
      hunw₂ hu₂R hv₂R hu₂L hmu₂ hdisj_sets
    have hR := hcanon sp₂ sp₁ hv₂ hv₁ u₂ v₂ u₁ v₁ hunw₂ hu₂R hv₂R hu₂L hmu₂
      hunw₁ hu₁R hv₁R hu₁L hmu₁ (fun x y hx hy ↦ (hdisj_sets y x hy hx).symm)
    -- Match the goal to LHS of hL and RHS of hR
    have hgoalL : ((applySpec (applySpec N sp₁ hv₁) sp₂ hv₂').mate,
        (applySpec (applySpec N sp₁ hv₁) sp₂ hv₂').loops) =
        (let rA := applySpecRaw N sp₁
         let mB0 := unwireOne u₂ v₂ rA.2.2.1
         let sB1 := glueList sp₂.gluePairs (mB0, rA.2.2.2)
         let sB2 := conjWiring (swapList sp₂.boundaryMap) sB1
         let mB3 := unionWiring (pairPorts sp₂.internalWires).toFinset
           (listWiring sp₂.internalWires) sB2.1
         (mB3, sB2.2)) := by
      simp [applySpec, applySpecRaw, hunw₂]
    have hgoalR : ((applySpec (applySpec N sp₂ hv₂) sp₁ hv₁').mate,
        (applySpec (applySpec N sp₂ hv₂) sp₁ hv₁').loops) =
        (let rA := applySpecRaw N sp₂
         let mB0 := unwireOne u₁ v₁ rA.2.2.1
         let sB1 := glueList sp₁.gluePairs (mB0, rA.2.2.2)
         let sB2 := conjWiring (swapList sp₁.boundaryMap) sB1
         let mB3 := unionWiring (pairPorts sp₁.internalWires).toFinset
           (listWiring sp₁.internalWires) sB2.1
         (mB3, sB2.2)) := by
      simp [applySpec, applySpecRaw, hunw₁]
    rw [hgoalL, hgoalR, hL, hR]
    -- Now compare the two canonical RHSs:
    -- 1. `unwireOne u₂ v₂ (unwireOne u₁ v₁ N.mate) = unwireOne u₁ v₁ (unwireOne u₂ v₂ N.mate)`
    have hunw_eq := unwireOne_comm u₁ v₁ u₂ v₂ N.mate
    -- 2. `glueList sp₂ (glueList sp₁ (m0, l)) = glueList sp₁ (glueList sp₂ (m0, l))`
    have hw01 := isWiring_unwireOne hwN ((N.mem_portSet_iff u₁).2 hu₁L) hmu₁
    have hmu₂0 : unwireOne u₁ v₁ N.mate u₂ = v₂ := by
      have h1 : u₂ ≠ u₁ := (hdisj_sets u₁ u₂ (Or.inl hu₁R) (Or.inl hu₂R)).symm
      have h2 : u₂ ≠ v₁ := (hdisj_sets v₁ u₂ (Or.inl hv₁R) (Or.inl hu₂R)).symm
      simp [unwireOne_eval, h1, h2, hmu₂]
    have hu₂_in : u₂ ∈ (N.portSet.erase u₁).erase v₁ :=
      Finset.mem_erase.2 ⟨(hdisj_sets v₁ u₂ (Or.inl hv₁R) (Or.inl hu₂R)).symm,
        Finset.mem_erase.2 ⟨(hdisj_sets u₁ u₂ (Or.inl hu₁R) (Or.inl hu₂R)).symm,
          (N.mem_portSet_iff u₂).2 hu₂L⟩⟩
    have hw00 := isWiring_unwireOne hw01 hu₂_in hmu₂0
    have hnd_both : (pairPorts sp₁.gluePairs ++ pairPorts sp₂.gluePairs).Nodup := by
      rw [List.nodup_append]
      exact ⟨hv₁.glue_nodup, hv₂.glue_nodup,
        fun x hx1 y hy2 ↦ hdisj_sets x y (Or.inl (hnode_g1 x hx1)) (Or.inl (hnode_g2 y hy2))⟩
    have hmem_both : ∀ x ∈ pairPorts sp₁.gluePairs ++ pairPorts sp₂.gluePairs,
        x ∈ (((N.portSet.erase u₁).erase v₁).erase u₂).erase v₂ := by
      intro x hx
      rcases List.mem_append.1 hx with h1 | h2
      · obtain ⟨hxR, hxL, hxne⟩ := hv₁.glue_live x h1
        have hne1 := hxne (u₁, v₁) (by rw [hunw₁]; simp)
        exact Finset.mem_erase.2 ⟨hdisj_sets x v₂ (Or.inl hxR) (Or.inl hv₂R),
          Finset.mem_erase.2 ⟨hdisj_sets x u₂ (Or.inl hxR) (Or.inl hu₂R),
            Finset.mem_erase.2 ⟨hne1.2, Finset.mem_erase.2 ⟨hne1.1,
              (N.mem_portSet_iff x).2 hxL⟩⟩⟩⟩
      · obtain ⟨hxR, hxL, hxne⟩ := hv₂.glue_live x h2
        have hne2 := hxne (u₂, v₂) (by rw [hunw₂]; simp)
        exact Finset.mem_erase.2 ⟨hne2.2, Finset.mem_erase.2 ⟨hne2.1,
          Finset.mem_erase.2 ⟨(hdisj_sets v₁ x (Or.inl hv₁R) (Or.inl hxR)).symm,
            Finset.mem_erase.2 ⟨(hdisj_sets u₁ x (Or.inl hu₁R) (Or.inl hxR)).symm,
              (N.mem_portSet_iff x).2 hxL⟩⟩⟩⟩
    have hgl_eq := glueList_comm sp₁.gluePairs sp₂.gluePairs hw00 hnd_both hmem_both (l := N.loops)
    -- 3. `conjWiring τ₂ (conjWiring τ₁ s) = conjWiring τ₁ (conjWiring τ₂ s)`
    have hτ_comm : ∀ x, τ₁ (τ₂ x) = τ₂ (τ₁ x) :=
      swapList_comm hv₁.bmap_nodup hv₂.bmap_nodup
        (fun x hx1 hx2 ↦ hdisj_sets x x (hnode_b1 x hx1) (hnode_b2 x hx2) rfl)
    have hconj_eq : ∀ s : (Port → Port) × ℕ,
        conjWiring τ₂ (conjWiring τ₁ s) = conjWiring τ₁ (conjWiring τ₂ s) := by
      intro s
      refine Prod.ext (funext fun x ↦ ?_) (by simp)
      simp only [conjWiring_fst]
      rw [swapList_symm_eq hv₁.bmap_nodup, swapList_symm_eq hv₂.bmap_nodup,
        hτ_comm, hτ_comm]
    -- 4. `unionWiring S₂I w₂I (unionWiring S₁I w₁I m) = unionWiring S₁I w₁I (unionWiring S₂I w₂I
    -- m)`
    dsimp only
    rw [hunw_eq]
    rw [← hunw_eq, hgl_eq, hconj_eq, unionWiring_comm hI1_disj_I2.symm]
  exact DeltaNet.ext hnodes hkind (congrArg Prod.fst hmate_loops) (congrArg Prod.snd hmate_loops)

section LocalRewriteAPI

variable {Var : Type u}

/-- Node set of `applySpec N sp hv`. -/
theorem applySpec_nodes (N : DeltaNet Var) (sp : LocalSpec Var) (hv : ValidSpec N sp) :
    (applySpec N sp hv).nodes =
      (N.nodes \ sp.removed) ∪ (sp.addedNodes.map Prod.fst).toFinset := rfl

/-- Node-kind function of `applySpec N sp hv`. -/
theorem applySpec_kind (N : DeltaNet Var) (sp : LocalSpec Var) (hv : ValidSpec N sp) (v : ℕ) :
    (applySpec N sp hv).kind v =
      match sp.addedNodes.find? (fun p ↦ p.1 = v) with
      | some (_, k) => k
      | none => N.kind v := rfl

/-- Node kind of a freshly added node in `applySpec N sp hv`. -/
theorem applySpec_kind_of_mem {N : DeltaNet Var} {sp : LocalSpec Var} {hv : ValidSpec N sp}
    {v : ℕ} {k : AgentKind Var} (hmem : (v, k) ∈ sp.addedNodes) :
    (applySpec N sp hv).kind v = k := by
  rw [applySpec_kind, find?_eq_some_of_mem_nodup hv.added_nodup hmem]

/-- Node kind of a node not in `sp.addedNodes` under `applySpec N sp hv`. -/
theorem applySpec_kind_of_not_mem {N : DeltaNet Var} {sp : LocalSpec Var} {hv : ValidSpec N sp}
    {v : ℕ} (hnot : v ∉ sp.addedNodes.map Prod.fst) :
    (applySpec N sp hv).kind v = N.kind v := by
  rw [applySpec_kind, find?_eq_none_of_not_mem hnot]

/-- Wiring map of `applySpec N sp hv`. -/
theorem applySpec_mate (N : DeltaNet Var) (sp : LocalSpec Var) (hv : ValidSpec N sp) :
    (applySpec N sp hv).mate =
      unionWiring (pairPorts sp.internalWires).toFinset (listWiring sp.internalWires)
        (conjWiring (swapList sp.boundaryMap)
          (glueList sp.gluePairs
            (sp.unwireEdges.foldl (fun m e ↦ unwireOne e.1 e.2 m) N.mate, N.loops))).1 := rfl

/-- Loop count of `applySpec N sp hv`. -/
theorem applySpec_loops (N : DeltaNet Var) (sp : LocalSpec Var) (hv : ValidSpec N sp) :
    (applySpec N sp hv).loops =
      (glueList sp.gluePairs
        (sp.unwireEdges.foldl (fun m e ↦ unwireOne e.1 e.2 m) N.mate, N.loops)).2 := rfl

/-- Removed nodes of `annSpec`. -/
@[simp] theorem annSpec_removed (a b n : ℕ) :
    (annSpec (Var := Var) a b n).removed = {a, b} := rfl

/-- Unwired edges of `annSpec`. -/
@[simp] theorem annSpec_unwireEdges (a b n : ℕ) :
    (annSpec (Var := Var) a b n).unwireEdges = [((a, 0), (b, 0))] := rfl

/-- Glued pairs of `annSpec`. -/
@[simp] theorem annSpec_gluePairs (a b n : ℕ) :
    (annSpec (Var := Var) a b n).gluePairs =
      (List.range n).map fun i ↦ ((a, i + 1), (b, i + 1)) := rfl

/-- Added nodes of `annSpec`. -/
@[simp] theorem annSpec_addedNodes (a b n : ℕ) :
    (annSpec (Var := Var) a b n).addedNodes = [] := rfl

/-- Boundary map of `annSpec`. -/
@[simp] theorem annSpec_boundaryMap (a b n : ℕ) :
    (annSpec (Var := Var) a b n).boundaryMap = [] := rfl

/-- Internal wires of `annSpec`. -/
@[simp] theorem annSpec_internalWires (a b n : ℕ) :
    (annSpec (Var := Var) a b n).internalWires = [] := rfl

/-- Removed nodes of `bipartiteCommSpec`. -/
@[simp] theorem bipartiteCommSpec_removed (a b base n₁ n₂ : ℕ) (kB kA : ℕ → AgentKind Var) :
    (bipartiteCommSpec a b base n₁ n₂ kB kA).removed = {a, b} := rfl

/-- Unwired edges of `bipartiteCommSpec`. -/
@[simp] theorem bipartiteCommSpec_unwireEdges (a b base n₁ n₂ : ℕ) (kB kA : ℕ → AgentKind Var) :
    (bipartiteCommSpec a b base n₁ n₂ kB kA).unwireEdges = [((a, 0), (b, 0))] := rfl

/-- Glued pairs of `bipartiteCommSpec`. -/
@[simp] theorem bipartiteCommSpec_gluePairs (a b base n₁ n₂ : ℕ) (kB kA : ℕ → AgentKind Var) :
    (bipartiteCommSpec a b base n₁ n₂ kB kA).gluePairs = [] := rfl

/-- Added nodes of `bipartiteCommSpec`. -/
@[simp] theorem bipartiteCommSpec_addedNodes (a b base n₁ n₂ : ℕ) (kB kA : ℕ → AgentKind Var) :
    (bipartiteCommSpec a b base n₁ n₂ kB kA).addedNodes =
      ((List.range n₁).map fun i ↦ (base + i, kB i)) ++
      ((List.range n₂).map fun j ↦ (base + n₁ + j, kA j)) := rfl

/-- Boundary map of `bipartiteCommSpec`. -/
@[simp] theorem bipartiteCommSpec_boundaryMap (a b base n₁ n₂ : ℕ) (kB kA : ℕ → AgentKind Var) :
    (bipartiteCommSpec a b base n₁ n₂ kB kA).boundaryMap =
      ((List.range n₁).map fun i ↦ ((a, i + 1), (base + i, 0))) ++
      ((List.range n₂).map fun j ↦ ((b, j + 1), (base + n₁ + j, 0))) := rfl

/-- Internal wires of `bipartiteCommSpec`. -/
@[simp] theorem bipartiteCommSpec_internalWires (a b base n₁ n₂ : ℕ) (kB kA : ℕ → AgentKind Var) :
    (bipartiteCommSpec a b base n₁ n₂ kB kA).internalWires =
      (List.range n₁).flatMap fun i ↦
        (List.range n₂).map fun j ↦ ((base + i, j + 1), (base + n₁ + j, i + 1)) := rfl

/-- Characterization of `IsActivePair`. -/
theorem isActivePair_iff (N : DeltaNet Var) (a b : ℕ) :
    IsActivePair N a b ↔
      a ∈ N.nodes ∧ b ∈ N.nodes ∧ a ≠ b ∧
      (N.kind a).isAgent = true ∧ (N.kind b).isAgent = true ∧
      N.mate (a, 0) = (b, 0) := Iff.rfl

end LocalRewriteAPI

end Papers.arxiv_2505_20314
