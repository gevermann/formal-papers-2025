module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingwen Li, "Applying Hurlbert's Linear
   Optimization Technique to Establish Bounds on Pebbling Numbers", arXiv:2509.11024v1,
   https://arxiv.org/abs/2509.11024v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphPebbling.TreeFormula
public import Papers.arxiv_2509_11024.Preliminaries
public import Papers.arxiv_2509_11024.WeightFunctionLemma

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Applications of Hurlbert's Linear Optimization Technique (Section 4.3)

This module formalizes Section 4.3 of the paper under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Decidable strategy verifier**: builds finite rooted subtrees `rootedEdgeSubgraph` from
   ordered parent-child edge lists and verifies `SimpleGraph.IsNatTreeStrategy` via
   `isNatTreeStrategy_of_checkTreeEdges`.
2. **Petersen graph (`petersen`)**: constructs the three Figure 19 strategies (`κ = 4`, `χ = 36`,
   `36 / 4 + 1 = 10`) and proves `petersen_pebbling_le_ten_lp` and `petersen_pebbling_eq_ten_lp`
   using `linear_combination_pebbling_bound` and `petersen_vertexTransitive`.
3. **Fourth weak Bruhat graph (`weakBruhatFour`)**: constructs the `7` strategies `S_1..S_7`
   (with `S_3` taken with multiplicity `2`, giving `κ = 8`, `χ = 522`, `522 / 8 + 1 = 66`) and
   proves `bruhat4_pebbling_le_66`, together with `fig21_bruhat_weight_sum_eq_396` documenting the
   Figure 21 weight-sum (`396` vs. `395`, `396 / 6 + 1 = 67`) and `T_3` edge discrepancy.
4. **Rooted tree pebbling formula**: proves `tree_root_pebbling_number` (and its subtraction form
   `tree_root_pebbling_number_sub`) for `SimpleGraph.IsGreedyRootedPathPartition` along with
   `tree_graph_pebbling_number` and `tree_pebbling_arbitrary_partition_counterexample` on
   `SimpleGraph.broomTree`.
-/

public section

namespace Papers.arxiv_2509_11024

open SimpleGraph

/-! ## Section 1: Decidable Subtree-Strategy Checker -/

section TreeStrategyChecker

/-- Rooted subgraph of `G` with vertex set `r :: edges.map Prod.snd` and undirected edges from
`edges` whose endpoints are adjacent in `G`. -/
def rootedEdgeSubgraph {V : Type*} (G : SimpleGraph V) (r : V) (edges : List (V × V)) :
    G.Subgraph where
  verts := {v : V | v ∈ r :: edges.map Prod.snd}
  Adj u v :=
    u ∈ r :: edges.map Prod.snd ∧ v ∈ r :: edges.map Prod.snd ∧
      G.Adj u v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)
  adj_sub h := h.2.2.1
  edge_vert h := h.1
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩⟩

/-- Definitional characterization of vertices of `rootedEdgeSubgraph`. -/
@[simp]
theorem mem_rootedEdgeSubgraph_verts {V : Type*} {G : SimpleGraph V} {r : V}
    {edges : List (V × V)} {v : V} :
    v ∈ (rootedEdgeSubgraph G r edges).verts ↔ v ∈ r :: edges.map Prod.snd := by
  rfl

/-- Characterization of adjacency in `rootedEdgeSubgraph`. -/
@[simp]
theorem rootedEdgeSubgraph_adj {V : Type*} {G : SimpleGraph V} {r : V}
    {edges : List (V × V)} {u v : V} :
    (rootedEdgeSubgraph G r edges).Adj u v ↔
      u ∈ r :: edges.map Prod.snd ∧ v ∈ r :: edges.map Prod.snd ∧
        G.Adj u v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges) := by
  rfl

private def checkTreeEdges {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (seen : List V) : List (V × V) → Bool
  | [] => true
  | (p, c) :: es => (p ∈ seen) && !(c ∈ seen) && adj p c && checkTreeEdges adj (c :: seen) es

private lemma treeEdges_induction {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {adj : V → V → Bool} (hadj : ∀ u v, adj u v = true → G.Adj u v)
    {r : V} {edges : List (V × V)} :
    ∀ (es : List (V × V)) (seen : List V),
      seen.Nodup → r ∈ seen →
      (∀ x ∈ seen, x ∈ (rootedEdgeSubgraph G r edges).verts) →
      (∀ x ∈ seen, ∃ (hx : x ∈ (rootedEdgeSubgraph G r edges).verts)
        (q : (rootedEdgeSubgraph G r edges).coe.Walk ⟨r, List.mem_cons_self⟩ ⟨x, hx⟩),
          q.IsPath ∧ ∀ y ∈ q.support, y.1 ∈ seen) →
      (∀ e ∈ es, e ∈ edges) →
      checkTreeEdges adj seen es = true →
      ∃ seen_final : List V,
        seen_final.Nodup ∧
        seen_final.length = seen.length + es.length ∧
        (∀ x, x ∈ seen_final ↔ x ∈ seen ∨ x ∈ es.map Prod.snd) ∧
        (∀ p c : V, (p, c) ∈ es →
          ∃ (hp : p ∈ (rootedEdgeSubgraph G r edges).verts)
            (hc : c ∈ (rootedEdgeSubgraph G r edges).verts)
            (q : (rootedEdgeSubgraph G r edges).coe.Walk ⟨r, List.mem_cons_self⟩ ⟨p, hp⟩),
              q.IsPath ∧ ⟨c, hc⟩ ∉ q.support ∧
              (rootedEdgeSubgraph G r edges).coe.Adj ⟨p, hp⟩ ⟨c, hc⟩) := by
  intro es
  induction es with
  | nil =>
    intro seen hnd _ _ _ _ _
    exact ⟨seen, hnd, rfl, fun x ↦ by simp, fun _ _ h ↦ by simp at h⟩
  | cons hd tl ih =>
    rcases hd with ⟨p, c⟩
    intro seen hnd hr_seen hseen_sub hreach_seen hes_sub hchk
    simp only [checkTreeEdges, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hchk
    rcases hchk with ⟨⟨⟨hp_seen, hc_not_seen⟩, hadj_bool⟩, hchk_tl⟩
    have hadj_G : G.Adj p c := hadj p c hadj_bool
    have hpc_mem : (p, c) ∈ edges := hes_sub (p, c) List.mem_cons_self
    have hc_vert : c ∈ (rootedEdgeSubgraph G r edges).verts := by
      rw [mem_rootedEdgeSubgraph_verts]
      exact List.mem_cons_of_mem r (List.mem_map.mpr ⟨(p, c), hpc_mem, rfl⟩)
    obtain ⟨hp_v, q_p, hqp_path, hqp_supp⟩ := hreach_seen p hp_seen
    have hc_not_supp : ⟨c, hc_vert⟩ ∉ q_p.support := fun hmem ↦
      hc_not_seen (hqp_supp ⟨c, hc_vert⟩ hmem)
    have hadj_T : (rootedEdgeSubgraph G r edges).coe.Adj ⟨p, hp_v⟩ ⟨c, hc_vert⟩ := by
      refine ⟨hp_v, hc_vert, hadj_G, Or.inl hpc_mem⟩
    let q_c : (rootedEdgeSubgraph G r edges).coe.Walk ⟨r, List.mem_cons_self⟩ ⟨c, hc_vert⟩ :=
      q_p.concat hadj_T
    have hqc_path : q_c.IsPath := hqp_path.concat hc_not_supp hadj_T
    have hqc_supp : ∀ y ∈ q_c.support, y.1 ∈ c :: seen := by
      intro y hy
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy_p | rfl
      · exact List.mem_cons_of_mem c (hqp_supp y hy_p)
      · exact List.mem_cons_self
    have hc_nd : (c :: seen).Nodup := List.nodup_cons.mpr ⟨hc_not_seen, hnd⟩
    have hr_cseen : r ∈ c :: seen := List.mem_cons_of_mem c hr_seen
    have hsub' : ∀ x ∈ c :: seen, x ∈ (rootedEdgeSubgraph G r edges).verts := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx_s
      · exact hc_vert
      · exact hseen_sub x hx_s
    have hreach' : ∀ x ∈ c :: seen, ∃ (hx : x ∈ (rootedEdgeSubgraph G r edges).verts)
        (q : (rootedEdgeSubgraph G r edges).coe.Walk ⟨r, List.mem_cons_self⟩ ⟨x, hx⟩),
          q.IsPath ∧ ∀ y ∈ q.support, y.1 ∈ c :: seen := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx_s
      · exact ⟨hc_vert, q_c, hqc_path, hqc_supp⟩
      · obtain ⟨hx_v, q, hq_path, hq_supp⟩ := hreach_seen x hx_s
        exact ⟨hx_v, q, hq_path, fun y hy ↦ List.mem_cons_of_mem c (hq_supp y hy)⟩
    have hes_tl : ∀ e ∈ tl, e ∈ edges := fun e he ↦ hes_sub e (List.mem_cons_of_mem _ he)
    obtain ⟨sf, hsf_nd, hsf_len, hsf_mem, hsf_edges⟩ :=
      ih (c :: seen) hc_nd hr_cseen hsub' hreach' hes_tl hchk_tl
    refine ⟨sf, hsf_nd, ?_, ?_, ?_⟩
    · simp only [List.length_cons] at hsf_len ⊢
      omega
    · intro x
      rw [hsf_mem x, List.mem_cons, List.map_cons, List.mem_cons]
      tauto
    · intro p' c' hmem'
      rcases List.mem_cons.mp hmem' with heq | hmem_tl
      · cases heq
        exact ⟨hp_v, hc_vert, q_p, hqp_path, hc_not_supp, hadj_T⟩
      · exact hsf_edges p' c' hmem_tl

private lemma tree_data_of_checkTreeEdges {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {adj : V → V → Bool} (hadj : ∀ u v, adj u v = true → G.Adj u v)
    {r : V} {edges : List (V × V)}
    (hchk : checkTreeEdges adj [r] edges = true) :
    (rootedEdgeSubgraph G r edges).coe.IsTree ∧
      ∀ {p c : V}, (p, c) ∈ edges →
        ∀ (hT : (rootedEdgeSubgraph G r edges).coe.IsTree),
          ∃ (hp : p ∈ (rootedEdgeSubgraph G r edges).verts)
            (hc : c ∈ (rootedEdgeSubgraph G r edges).verts),
            hT.treeParent ⟨r, List.mem_cons_self⟩ ⟨c, hc⟩ = ⟨p, hp⟩ := by
  classical
  let T := rootedEdgeSubgraph G r edges
  let hr : r ∈ T.verts := List.mem_cons_self
  have hr_nd : ([r] : List V).Nodup := List.nodup_singleton r
  have hseen_sub : ∀ x ∈ ([r] : List V), x ∈ T.verts := fun x hx ↦ by
    rw [List.mem_singleton.mp hx]; exact hr
  have hreach_seen : ∀ x ∈ ([r] : List V), ∃ (hx : x ∈ T.verts)
      (q : T.coe.Walk ⟨r, hr⟩ ⟨x, hx⟩), q.IsPath ∧ ∀ y ∈ q.support, y.1 ∈ ([r] : List V) := by
    intro x hx
    rcases List.mem_singleton.mp hx with rfl
    refine ⟨hr, Walk.nil, Walk.IsPath.nil, fun y hy ↦ ?_⟩
    rw [Walk.support_nil, List.mem_singleton] at hy
    rw [hy]
    exact List.mem_singleton_self x
  obtain ⟨sf, hsf_nd, hsf_len, hsf_mem, hsf_edges⟩ :=
    treeEdges_induction hadj edges [r] hr_nd (List.mem_singleton_self r) hseen_sub hreach_seen
      (fun _ h ↦ h) hchk
  have hreach_all : ∀ u : T.verts, T.coe.Reachable ⟨r, hr⟩ u := by
    intro u
    have hmem : u.1 = r ∨ u.1 ∈ edges.map Prod.snd := List.mem_cons.mp u.2
    rcases hmem with hur | hchild
    · have hu_eq : u = ⟨r, hr⟩ := Subtype.ext hur
      rw [hu_eq]
    · obtain ⟨e, he_mem, he_snd⟩ := List.mem_map.mp hchild
      rcases e with ⟨p, c⟩
      dsimp only at he_snd
      subst he_snd
      obtain ⟨hp, hc, q, _, _, hadj_T⟩ := hsf_edges p u.1 he_mem
      have hu_eq : u = ⟨u.1, hc⟩ := Subtype.ext rfl
      rw [hu_eq]
      exact (q.concat hadj_T).reachable
  have _ : Nonempty T.verts := ⟨⟨r, hr⟩⟩
  have hconn : T.coe.Connected := ⟨fun u v ↦ (hreach_all u).symm.trans (hreach_all v)⟩
  have hset : (sf.toFinset : Set V) = T.verts := by
    ext x
    rw [Finset.mem_coe, List.mem_toFinset, hsf_mem x]
    simp [T]
  have hT_fin : Finite T.verts := by
    rw [← hset]
    exact sf.toFinset.finite_toSet.to_subtype
  let _ : Fintype T.verts := Fintype.ofFinite T.verts
  let _ : Fintype T.coe.edgeSet := Fintype.ofFinite T.coe.edgeSet
  have hcard_verts : Nat.card T.verts = edges.length + 1 := by
    have hbij : Nat.card T.verts = sf.toFinset.card := by
      rw [← hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hbij, List.toFinset_card_of_nodup hsf_nd, hsf_len, List.length_singleton]
    omega
  have hcard_edges_le : Nat.card T.coe.edgeSet ≤ edges.length := by
    let mkE : {e : V × V // e ∈ edges} → Sym2 T.verts := fun ⟨(p, c), hmem⟩ ↦
      let h := hsf_edges p c hmem
      s(⟨p, h.1⟩, ⟨c, h.2.1⟩)
    let edgeImage : Finset (Sym2 T.verts) := Finset.univ.image mkE
    have hsub : T.coe.edgeFinset ⊆ edgeImage := by
      intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet, Subgraph.coe_adj, rootedEdgeSubgraph_adj] at he
      rcases he.2.2.2 with huv | hvu
      · exact Finset.mem_image.mpr ⟨⟨(u.1, v.1), huv⟩, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨⟨(v.1, u.1), hvu⟩, Finset.mem_univ _, Sym2.eq_swap⟩
    have hcard_img : edgeImage.card ≤ edges.length := by
      calc
        edgeImage.card ≤ Fintype.card {e : V × V // e ∈ edges} := Finset.card_image_le
        _ = (edges.attach.toFinset : Finset {e : V × V // e ∈ edges}).card := by
          rw [← Finset.card_univ]
          exact congrArg Finset.card (Finset.ext fun x ↦ by simp)
        _ ≤ edges.attach.length := List.toFinset_card_le _
        _ = edges.length := List.length_attach
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    simpa [edgeFinset] using (Finset.card_le_card hsub).trans hcard_img
  have hle_vert := hconn.card_vert_le_card_edgeSet_add_one
  have htree : T.coe.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    omega
  refine ⟨htree, ?_⟩
  intro p c hpc hT
  obtain ⟨hp, hc, q, hqp, hc_nsupp, hadj_T⟩ := hsf_edges p c hpc
  refine ⟨hp, hc, ?_⟩
  have hpath_c : (q.concat hadj_T).IsPath := hqp.concat hc_nsupp hadj_T
  have huniq : hT.uniquePath ⟨r, hr⟩ ⟨c, hc⟩ = q.concat hadj_T :=
    (hT.uniquePath_eq_of_isPath hpath_c).symm
  have hp_mem_supp : ⟨p, hp⟩ ∈ (hT.uniquePath ⟨r, hr⟩ ⟨c, hc⟩).support := by
    rw [huniq, Walk.support_concat, List.mem_append]
    exact Or.inl q.end_mem_support
  exact hT.isAncestor_treeParent_of_isChild ⟨hadj_T, hp_mem_supp⟩

private lemma isNatTreeStrategy_of_checkTreeEdges {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {adj : V → V → Bool} (hadj : ∀ u v, adj u v = true → G.Adj u v)
    {r : V} {edges : List (V × V)} {w : V → ℕ}
    (hchk : checkTreeEdges adj [r] edges = true)
    (hroot : w r = 0)
    (hout : ∀ v : V, v ∈ r :: edges.map Prod.snd ∨ w v = 0)
    (hpar : edges.all (fun e ↦ e.1 == r || w e.1 == 2 * w e.2) = true) :
    G.IsNatTreeStrategy (rootedEdgeSubgraph G r edges) r w := by
  obtain ⟨hT, hparent⟩ := tree_data_of_checkTreeEdges hadj hchk
  refine isNatTreeStrategy_iff.mpr ⟨List.mem_cons_self, hT, hroot, ?_, ?_⟩
  · intro v hv
    rw [mem_rootedEdgeSubgraph_verts] at hv
    rcases hout v with hmem | h0
    · exact absurd hmem hv
    · exact h0
  · intro u hu hpu
    have hu_mem : u.1 ∈ r :: edges.map Prod.snd := u.2
    rcases List.mem_cons.mp hu_mem with hur | hchild
    · exact absurd hur hu
    · obtain ⟨e, he_mem, he_snd⟩ := List.mem_map.mp hchild
      rcases e with ⟨p, c⟩
      dsimp only at he_snd
      obtain ⟨hp, hc, hpar_eq⟩ := hparent he_mem hT
      have huc : u = ⟨c, hc⟩ := Subtype.ext he_snd.symm
      rw [huc, hpar_eq] at hpu ⊢
      dsimp only at hpu ⊢
      simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.forall] at hpar
      rcases hpar p c he_mem with rfl | hw_eq
      · exact absurd rfl hpu
      · exact hw_eq

end TreeStrategyChecker

/-! ## Section 2: Application to the Petersen Graph -/

section PetersenApplication

private def petersenAdjBool (x y : Fin 5 × Bool) : Bool :=
  match x.2, y.2 with
  | false, false => y.1 == x.1 + 1 || x.1 == y.1 + 1
  | true, true => y.1 == x.1 + 2 || x.1 == y.1 + 2
  | false, true => x.1 == y.1
  | true, false => x.1 == y.1

private lemma petersen_adj_of_bool (x y : Fin 5 × Bool) (h : petersenAdjBool x y = true) :
    petersen.Adj x y := by
  rw [petersen_adj]
  rcases x with ⟨i, b₁⟩
  rcases y with ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> simpa [petersenAdjBool] using h

/-- Directed parent-child edge list of Petersen strategy `T_1` (`main.tex:1201-1255`). -/
def petersenStrategy1Edges : List ((Fin 5 × Bool) × (Fin 5 × Bool)) :=
  [ ((0, false), (1, false)), ((1, false), (2, false)), ((1, false), (1, true)),
    ((2, false), (3, false)), ((2, false), (2, true)),
    ((1, true), (3, true)), ((1, true), (4, true)) ]

/-- Directed parent-child edge list of Petersen strategy `T_2` (`main.tex:1217-1271`). -/
def petersenStrategy2Edges : List ((Fin 5 × Bool) × (Fin 5 × Bool)) :=
  [ ((0, false), (0, true)), ((0, true), (2, true)), ((0, true), (3, true)),
    ((2, true), (4, true)), ((2, true), (2, false)),
    ((3, true), (1, true)), ((3, true), (3, false)) ]

/-- Directed parent-child edge list of Petersen strategy `T_3` (`main.tex:1229-1288`). -/
def petersenStrategy3Edges : List ((Fin 5 × Bool) × (Fin 5 × Bool)) :=
  [ ((0, false), (4, false)), ((4, false), (3, false)), ((4, false), (4, true)),
    ((3, false), (2, false)), ((3, false), (3, true)),
    ((4, true), (2, true)), ((4, true), (1, true)) ]

/-- Rooted subtree `T_1` of the Petersen graph from Figure 19. -/
def petersenTree1 : petersen.Subgraph :=
  rootedEdgeSubgraph petersen (0, false) petersenStrategy1Edges

/-- Rooted subtree `T_2` of the Petersen graph from Figure 19. -/
def petersenTree2 : petersen.Subgraph :=
  rootedEdgeSubgraph petersen (0, false) petersenStrategy2Edges

/-- Rooted subtree `T_3` of the Petersen graph from Figure 19. -/
def petersenTree3 : petersen.Subgraph :=
  rootedEdgeSubgraph petersen (0, false) petersenStrategy3Edges

/-- Weight function `ω_1` of Petersen strategy `T_1` from Figure 19 (sum = `12`). -/
def petersenStrategy1 (v : Fin 5 × Bool) : ℕ :=
  match v with
  | (1, false) => 4
  | (2, false) => 2 | (1, true) => 2
  | (3, false) => 1 | (2, true) => 1 | (3, true) => 1 | (4, true) => 1
  | _ => 0

/-- Weight function `ω_2` of Petersen strategy `T_2` from Figure 19 (sum = `12`). -/
def petersenStrategy2 (v : Fin 5 × Bool) : ℕ :=
  match v with
  | (0, true) => 4
  | (2, true) => 2 | (3, true) => 2
  | (2, false) => 1 | (4, true) => 1 | (3, false) => 1 | (1, true) => 1
  | _ => 0

/-- Weight function `ω_3` of Petersen strategy `T_3` from Figure 19 (sum = `12`). -/
def petersenStrategy3 (v : Fin 5 × Bool) : ℕ :=
  match v with
  | (4, false) => 4
  | (3, false) => 2 | (4, true) => 2
  | (2, false) => 1 | (3, true) => 1 | (2, true) => 1 | (1, true) => 1
  | _ => 0

/-- Definitional expansion of `petersenStrategy1`. -/
theorem petersenStrategy1_def :
    petersenStrategy1 = fun v ↦
      match v with
      | (1, false) => 4
      | (2, false) => 2 | (1, true) => 2
      | (3, false) => 1 | (2, true) => 1 | (3, true) => 1 | (4, true) => 1
      | _ => 0 := by
  rfl

/-- Definitional expansion of `petersenStrategy2`. -/
theorem petersenStrategy2_def :
    petersenStrategy2 = fun v ↦
      match v with
      | (0, true) => 4
      | (2, true) => 2 | (3, true) => 2
      | (2, false) => 1 | (4, true) => 1 | (3, false) => 1 | (1, true) => 1
      | _ => 0 := by
  rfl

/-- Definitional expansion of `petersenStrategy3`. -/
theorem petersenStrategy3_def :
    petersenStrategy3 = fun v ↦
      match v with
      | (4, false) => 4
      | (3, false) => 2 | (4, true) => 2
      | (2, false) => 1 | (3, true) => 1 | (2, true) => 1 | (1, true) => 1
      | _ => 0 := by
  rfl

/-- Applied evaluation lemma for `petersenStrategy1`. -/
@[simp]
theorem petersenStrategy1_apply (v : Fin 5 × Bool) :
    petersenStrategy1 v =
      match v with
      | (1, false) => 4
      | (2, false) => 2 | (1, true) => 2
      | (3, false) => 1 | (2, true) => 1 | (3, true) => 1 | (4, true) => 1
      | _ => 0 := by
  rfl

/-- Applied evaluation lemma for `petersenStrategy2`. -/
@[simp]
theorem petersenStrategy2_apply (v : Fin 5 × Bool) :
    petersenStrategy2 v =
      match v with
      | (0, true) => 4
      | (2, true) => 2 | (3, true) => 2
      | (2, false) => 1 | (4, true) => 1 | (3, false) => 1 | (1, true) => 1
      | _ => 0 := by
  rfl

/-- Applied evaluation lemma for `petersenStrategy3`. -/
@[simp]
theorem petersenStrategy3_apply (v : Fin 5 × Bool) :
    petersenStrategy3 v =
      match v with
      | (4, false) => 4
      | (3, false) => 2 | (4, true) => 2
      | (2, false) => 1 | (3, true) => 1 | (2, true) => 1 | (1, true) => 1
      | _ => 0 := by
  rfl

/-- Family of the three Petersen strategy subtrees from Figure 19. -/
def petersenTreeFam (i : Fin 3) : petersen.Subgraph :=
  match i with
  | 0 => petersenTree1
  | 1 => petersenTree2
  | 2 => petersenTree3

/-- Family of the three Petersen strategy weight functions from Figure 19. -/
def petersenWeightFam (i : Fin 3) (v : Fin 5 × Bool) : ℕ :=
  match i with
  | 0 => petersenStrategy1 v
  | 1 => petersenStrategy2 v
  | 2 => petersenStrategy3 v

/-- Definitional expansion of `petersenWeightFam`. -/
theorem petersenWeightFam_def :
    petersenWeightFam = fun (i : Fin 3) (v : Fin 5 × Bool) ↦
      match i with
      | 0 => petersenStrategy1 v
      | 1 => petersenStrategy2 v
      | 2 => petersenStrategy3 v := by
  rfl

/-- Applied evaluation lemma for `petersenWeightFam`. -/
@[simp]
theorem petersenWeightFam_apply (i : Fin 3) (v : Fin 5 × Bool) :
    petersenWeightFam i v =
      match i with
      | 0 => petersenStrategy1 v
      | 1 => petersenStrategy2 v
      | 2 => petersenStrategy3 v := by
  rfl

/-- `petersenStrategy1` is a valid `ℕ`-valued tree strategy on `petersenTree1`. -/
theorem petersenStrategy1_isNatTreeStrategy :
    petersen.IsNatTreeStrategy petersenTree1 (0, false) petersenStrategy1 :=
  isNatTreeStrategy_of_checkTreeEdges petersen_adj_of_bool
    (by decide) (by decide) (by decide) (by decide)

/-- `petersenStrategy2` is a valid `ℕ`-valued tree strategy on `petersenTree2`. -/
theorem petersenStrategy2_isNatTreeStrategy :
    petersen.IsNatTreeStrategy petersenTree2 (0, false) petersenStrategy2 :=
  isNatTreeStrategy_of_checkTreeEdges petersen_adj_of_bool
    (by decide) (by decide) (by decide) (by decide)

/-- `petersenStrategy3` is a valid `ℕ`-valued tree strategy on `petersenTree3`. -/
theorem petersenStrategy3_isNatTreeStrategy :
    petersen.IsNatTreeStrategy petersenTree3 (0, false) petersenStrategy3 :=
  isNatTreeStrategy_of_checkTreeEdges petersen_adj_of_bool
    (by decide) (by decide) (by decide) (by decide)

/-- The three Petersen strategies satisfy `κ = 4` (`min_{v ≠ r} ∑ i, ω_i(v) = 4`) and
`χ = 36` (`∑ i, ∑_{v ≠ r} ω_i(v) = 36`). -/
theorem petersen_strategy_kappa_chi :
    let hne : (Finset.univ.erase ((0, false) : Fin 5 × Bool)).Nonempty := by decide
    (Finset.univ.erase ((0, false) : Fin 5 × Bool)).inf' hne
        (fun v ↦ ∑ i : Fin 3, petersenWeightFam i v) = 4 ∧
      (∑ i : Fin 3, ∑ v ∈ Finset.univ.erase ((0, false) : Fin 5 × Bool),
        petersenWeightFam i v) = 36 := by
  decide

/-- **Petersen Graph LP Upper Bound (`Lemma 4.7`, `main.tex:1191-1305`)**:
`π(P) ≤ 10` via Hurlbert's linear optimization technique (`κ = 4`, `χ = 36`). -/
theorem petersen_pebbling_le_ten_lp : petersen.pebblingNumber ≤ 10 := by
  have hne : (Finset.univ.erase ((0, false) : Fin 5 × Bool)).Nonempty := by decide
  have hw : ∀ i : Fin 3,
      petersen.IsNatTreeStrategy (petersenTreeFam i) (0, false) (petersenWeightFam i) := by
    intro i
    fin_cases i
    · exact petersenStrategy1_isNatTreeStrategy
    · exact petersenStrategy2_isNatTreeStrategy
    · exact petersenStrategy3_isNatTreeStrategy
  obtain ⟨hκ, hχ⟩ := petersen_strategy_kappa_chi
  have hκ_pos : 0 < (Finset.univ.erase ((0, false) : Fin 5 × Bool)).inf' hne
      (fun v ↦ ∑ i : Fin 3, petersenWeightFam i v) := by
    rw [hκ]
    decide
  have hbound := linear_combination_pebbling_bound petersen_vertexTransitive hne
    petersenTreeFam petersenWeightFam hw hκ_pos
  rw [hκ, hχ] at hbound
  exact hbound

/-- **Petersen Graph Pebbling Number (`Theorem 4.6`, `main.tex:1183-1187`)**:
`π(P) = 10`, combining the LP upper bound `petersen_pebbling_le_ten_lp` with `|V(P)| ≤ π(P)`. -/
theorem petersen_pebbling_eq_ten_lp : petersen.pebblingNumber = 10 := by
  refine le_antisymm petersen_pebbling_le_ten_lp ?_
  have hcard := card_le_pebblingNumber petersen
  simpa using hcard

end PetersenApplication

/-! ## Section 3: Application to the Fourth Weak Bruhat Graph $B_4$ -/

section BruhatFourApplication

private def bruhatEdgesLocal : List (Fin 24 × Fin 24) :=
  [ (0, 1), (0, 2), (0, 4), (1, 3), (1, 7), (2, 3), (2, 20), (3, 23), (4, 5), (4, 8),
    (5, 6), (5, 9), (6, 7), (6, 10), (7, 11), (8, 9), (8, 16), (9, 12), (10, 11), (10, 13),
    (11, 19), (12, 13), (12, 14), (13, 15), (14, 15), (14, 17), (15, 18), (16, 17),
    (16, 20), (17, 21), (18, 19), (18, 22), (19, 23), (20, 21), (21, 22), (22, 23) ]

private lemma bruhatEdgesLocal_eq : bruhatEdgesLocal = weakBruhatFourEdges := by
  rw [weakBruhatFourEdges_eq]
  rfl

private def bruhatAdjBool (u v : Fin 24) : Bool :=
  (u, v) ∈ bruhatEdgesLocal || (v, u) ∈ bruhatEdgesLocal

private lemma weakBruhatFour_adj_of_bool (u v : Fin 24) (h : bruhatAdjBool u v = true) :
    weakBruhatFour.Adj u v := by
  rw [weakBruhatFour_adj, ← bruhatEdgesLocal_eq]
  simpa [bruhatAdjBool] using h

/-- Directed parent-child edge list of `B_4` strategy `S_1` (`0`-indexed `Fin 24`). -/
def bruhatS1Edges : List (Fin 24 × Fin 24) :=
  [ (0, 1), (1, 7), (7, 11), (11, 10), (11, 19), (10, 13), (19, 18), (13, 12), (13, 15) ]

/-- Directed parent-child edge list of `B_4` strategy `S_2` (`0`-indexed `Fin 24`). -/
def bruhatS2Edges : List (Fin 24 × Fin 24) :=
  [ (0, 4), (4, 8), (8, 16), (16, 17), (17, 14), (14, 15) ]

/-- Directed parent-child edge list of `B_4` strategy `S_3` (`0`-indexed `Fin 24`). -/
def bruhatS3Edges : List (Fin 24 × Fin 24) :=
  [ (0, 4), (4, 5), (5, 9), (9, 12), (12, 13), (12, 14), (14, 15) ]

/-- Directed parent-child edge list of `B_4` strategy `S_4` (`0`-indexed `Fin 24`). -/
def bruhatS4Edges : List (Fin 24 × Fin 24) :=
  [ (0, 2), (2, 20), (20, 21), (21, 17), (21, 22), (17, 14), (22, 18), (14, 12), (14, 15) ]

/-- Directed parent-child edge list of `B_4` strategy `S_5` (`0`-indexed `Fin 24`). -/
def bruhatS5Edges : List (Fin 24 × Fin 24) :=
  [ (0, 4), (4, 5), (5, 6), (6, 10), (10, 13), (13, 15) ]

/-- Directed parent-child edge list of `B_4` strategy `S_6` (`0`-indexed `Fin 24`). -/
def bruhatS6Edges : List (Fin 24 × Fin 24) :=
  [ (0, 1), (1, 3), (3, 23), (23, 22), (22, 18), (18, 15) ]

/-- Directed parent-child edge list of `B_4` strategy `S_7` (`0`-indexed `Fin 24`). -/
def bruhatS7Edges : List (Fin 24 × Fin 24) :=
  [ (0, 2), (2, 3), (3, 23), (23, 19), (19, 18), (18, 15) ]

/-- Weight function of `B_4` strategy `S_1` (sum = `70`). -/
def bruhatS1Weight (v : Fin 24) : ℕ :=
  match v.1 with
  | 1 => 32 | 7 => 16 | 11 => 8 | 10 => 4 | 19 => 4 | 13 => 2 | 18 => 2 | 12 => 1 | 15 => 1
  | _ => 0

/-- Weight function of `B_4` strategy `S_2` (sum = `63`). -/
def bruhatS2Weight (v : Fin 24) : ℕ :=
  match v.1 with
  | 4 => 32 | 8 => 16 | 16 => 8 | 17 => 4 | 14 => 2 | 15 => 1
  | _ => 0

/-- Weight function of `B_4` strategy `S_3` (sum = `65`, used with multiplicity `2`). -/
def bruhatS3Weight (v : Fin 24) : ℕ :=
  match v.1 with
  | 4 => 32 | 5 => 16 | 9 => 8 | 12 => 4 | 13 => 2 | 14 => 2 | 15 => 1
  | _ => 0

/-- Weight function of `B_4` strategy `S_4` (sum = `70`). -/
def bruhatS4Weight (v : Fin 24) : ℕ :=
  match v.1 with
  | 2 => 32 | 20 => 16 | 21 => 8 | 17 => 4 | 22 => 4 | 14 => 2 | 18 => 2 | 12 => 1 | 15 => 1
  | _ => 0

/-- Weight function of `B_4` strategy `S_5` (sum = `63`). -/
def bruhatS5Weight (v : Fin 24) : ℕ :=
  match v.1 with
  | 4 => 32 | 5 => 16 | 6 => 8 | 10 => 4 | 13 => 2 | 15 => 1
  | _ => 0

/-- Weight function of `B_4` strategy `S_6` (sum = `63`). -/
def bruhatS6Weight (v : Fin 24) : ℕ :=
  match v.1 with
  | 1 => 32 | 3 => 16 | 23 => 8 | 22 => 4 | 18 => 2 | 15 => 1
  | _ => 0

/-- Weight function of `B_4` strategy `S_7` (sum = `63`). -/
def bruhatS7Weight (v : Fin 24) : ℕ :=
  match v.1 with
  | 2 => 32 | 3 => 16 | 23 => 8 | 19 => 4 | 18 => 2 | 15 => 1
  | _ => 0

/-- The `8`-element multiset family of `B_4` subtrees (`S_1, S_2, S_3, S_3, S_4, S_5, S_6, S_7`). -/
def bruhatStrategyTree (i : Fin 8) : weakBruhatFour.Subgraph :=
  rootedEdgeSubgraph weakBruhatFour 0 <|
    match i with
    | 0 => bruhatS1Edges
    | 1 => bruhatS2Edges
    | 2 => bruhatS3Edges
    | 3 => bruhatS3Edges
    | 4 => bruhatS4Edges
    | 5 => bruhatS5Edges
    | 6 => bruhatS6Edges
    | 7 => bruhatS7Edges

/-- The `8`-element multiset family of `B_4` weight functions (`S_3` counted twice). -/
def bruhatStrategyWeight (i : Fin 8) (v : Fin 24) : ℕ :=
  match i with
  | 0 => bruhatS1Weight v
  | 1 => bruhatS2Weight v
  | 2 => bruhatS3Weight v
  | 3 => bruhatS3Weight v
  | 4 => bruhatS4Weight v
  | 5 => bruhatS5Weight v
  | 6 => bruhatS6Weight v
  | 7 => bruhatS7Weight v

/-- Definitional expansion of `bruhatStrategyWeight`. -/
theorem bruhatStrategyWeight_def :
    bruhatStrategyWeight = fun (i : Fin 8) (v : Fin 24) ↦
      match i with
      | 0 => bruhatS1Weight v
      | 1 => bruhatS2Weight v
      | 2 => bruhatS3Weight v
      | 3 => bruhatS3Weight v
      | 4 => bruhatS4Weight v
      | 5 => bruhatS5Weight v
      | 6 => bruhatS6Weight v
      | 7 => bruhatS7Weight v := by
  rfl

/-- Applied evaluation lemma for `bruhatStrategyWeight`. -/
@[simp]
theorem bruhatStrategyWeight_apply (i : Fin 8) (v : Fin 24) :
    bruhatStrategyWeight i v =
      match i with
      | 0 => bruhatS1Weight v
      | 1 => bruhatS2Weight v
      | 2 => bruhatS3Weight v
      | 3 => bruhatS3Weight v
      | 4 => bruhatS4Weight v
      | 5 => bruhatS5Weight v
      | 6 => bruhatS6Weight v
      | 7 => bruhatS7Weight v := by
  rfl

/-- Every member of the `8`-element `B_4` family is a valid `ℕ`-valued tree strategy. -/
theorem bruhatStrategy_isNatTreeStrategy (i : Fin 8) :
    weakBruhatFour.IsNatTreeStrategy (bruhatStrategyTree i) 0 (bruhatStrategyWeight i) := by
  fin_cases i <;>
    exact isNatTreeStrategy_of_checkTreeEdges weakBruhatFour_adj_of_bool
      (by decide) (by decide) (by decide) (by decide)

/-- The `8`-element `B_4` strategy family achieves minimum non-root weight `κ = 8` and total
weight `χ = 522`. -/
theorem bruhat_strategy_kappa_chi :
    let hne : (Finset.univ.erase (0 : Fin 24)).Nonempty := by decide
    (Finset.univ.erase (0 : Fin 24)).inf' hne (fun v ↦ ∑ i : Fin 8, bruhatStrategyWeight i v) = 8 ∧
      (∑ i : Fin 8, ∑ v ∈ Finset.univ.erase (0 : Fin 24), bruhatStrategyWeight i v) = 522 := by
  have hne : (Finset.univ.erase (0 : Fin 24)).Nonempty := by decide
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · have h15 : (15 : Fin 24) ∈ Finset.univ.erase (0 : Fin 24) := by decide
    exact Finset.inf'_le (fun v ↦ ∑ i : Fin 8, bruhatStrategyWeight i v) h15
  · refine Finset.le_inf' hne _ fun v hv ↦ ?_
    fin_cases v <;> simp at hv <;> decide
  · decide

/-- **Fourth Weak Bruhat Graph Theorem (`Theorem 4.8`, `main.tex:1321-1345`)**:
`π(B_4) ≤ 66` (`522 / 8 + 1 = 66`). -/
theorem bruhat4_pebbling_le_66 : weakBruhatFour.pebblingNumber ≤ 66 := by
  have hne : (Finset.univ.erase (0 : Fin 24)).Nonempty := by decide
  obtain ⟨hκ, hχ⟩ := bruhat_strategy_kappa_chi
  have hκ_pos : 0 < (Finset.univ.erase (0 : Fin 24)).inf' hne
      (fun v ↦ ∑ i : Fin 8, bruhatStrategyWeight i v) := by
    rw [hκ]
    decide
  have hbound := linear_combination_pebbling_bound weakBruhatFour_vertexTransitive hne
    bruhatStrategyTree bruhatStrategyWeight bruhatStrategy_isNatTreeStrategy hκ_pos
  rw [hκ, hχ] at hbound
  exact hbound

/-! ### Figure 21 Weight-Sum and `T_3` Edge Discrepancy -/

/-- Edge lists of the `6` strategies displayed in Figure 21 (`T_1..T_6`, with `T_3` repaired at
`(v_{19}, v_{20}) = (18, 19)` instead of `(v_{24}, v_{20}) = (23, 19)`). -/
def fig21BruhatEdges (i : Fin 6) : List (Fin 24 × Fin 24) :=
  match i with
  | 0 => bruhatS1Edges
  | 1 => [ (0, 2), (2, 20), (20, 21), (21, 17), (21, 22), (17, 14), (22, 18), (14, 12), (14, 15),
           (18, 19) ]
  | 2 => [ (0, 2), (2, 3), (3, 23), (23, 22), (22, 18), (18, 15), (18, 19) ]
  | 3 => bruhatS2Edges
  | 4 => [ (0, 1), (1, 7), (7, 6), (6, 10), (10, 13), (13, 15) ]
  | 5 => bruhatS3Edges

/-- Weight functions of the `6` Figure 21 strategies `T_1..T_6` (`main.tex:1349-1357`). -/
def fig21BruhatWeight (i : Fin 6) (v : Fin 24) : ℕ :=
  match i with
  | 0 => bruhatS1Weight v
  | 1 => match v.1 with
    | 2 => 32 | 20 => 16 | 21 => 8 | 17 => 4 | 22 => 4 | 14 => 2 | 18 => 2
    | 12 => 1 | 15 => 1 | 19 => 1 | _ => 0
  | 2 => match v.1 with
    | 2 => 32 | 3 => 16 | 23 => 8 | 22 => 4 | 18 => 2 | 15 => 1 | 19 => 1 | _ => 0
  | 3 => bruhatS2Weight v
  | 4 => match v.1 with
    | 1 => 32 | 7 => 16 | 6 => 8 | 10 => 4 | 13 => 2 | 15 => 1 | _ => 0
  | 5 => bruhatS3Weight v

/-- Definitional expansion of `fig21BruhatWeight`. -/
theorem fig21BruhatWeight_def :
    fig21BruhatWeight = fun (i : Fin 6) (v : Fin 24) ↦
      match i with
      | 0 => bruhatS1Weight v
      | 1 => match v.1 with
        | 2 => 32 | 20 => 16 | 21 => 8 | 17 => 4 | 22 => 4 | 14 => 2 | 18 => 2
        | 12 => 1 | 15 => 1 | 19 => 1 | _ => 0
      | 2 => match v.1 with
        | 2 => 32 | 3 => 16 | 23 => 8 | 22 => 4 | 18 => 2 | 15 => 1 | 19 => 1 | _ => 0
      | 3 => bruhatS2Weight v
      | 4 => match v.1 with
        | 1 => 32 | 7 => 16 | 6 => 8 | 10 => 4 | 13 => 2 | 15 => 1 | _ => 0
      | 5 => bruhatS3Weight v := by
  rfl

/-- Applied evaluation lemma for `fig21BruhatWeight`. -/
@[simp]
theorem fig21BruhatWeight_apply (i : Fin 6) (v : Fin 24) :
    fig21BruhatWeight i v =
      match i with
      | 0 => bruhatS1Weight v
      | 1 => match v.1 with
        | 2 => 32 | 20 => 16 | 21 => 8 | 17 => 4 | 22 => 4 | 14 => 2 | 18 => 2
        | 12 => 1 | 15 => 1 | 19 => 1 | _ => 0
      | 2 => match v.1 with
        | 2 => 32 | 3 => 16 | 23 => 8 | 22 => 4 | 18 => 2 | 15 => 1 | 19 => 1 | _ => 0
      | 3 => bruhatS2Weight v
      | 4 => match v.1 with
        | 1 => 32 | 7 => 16 | 6 => 8 | 10 => 4 | 13 => 2 | 15 => 1 | _ => 0
      | 5 => bruhatS3Weight v := by
  rfl

/-- Rooted subtrees for the `6` Figure 21 strategies (with `T_3` using `(v_{19}, v_{20})`). -/
def fig21BruhatTree (i : Fin 6) : weakBruhatFour.Subgraph :=
  rootedEdgeSubgraph weakBruhatFour 0 (fig21BruhatEdges i)

/-- Edge list literally drawn in Figure 21 for `T_3`, featuring edge `(23, 19)` (`(v_{24}, v_{20})`)
instead of `(18, 19)` (`(v_{19}, v_{20})`). -/
def fig21BruhatT3DrawnEdges : List (Fin 24 × Fin 24) :=
  [ (0, 2), (2, 3), (3, 23), (23, 22), (23, 19), (22, 18), (18, 15) ]

/-- Literally drawn `T_3` subtree from Figure 21. -/
def fig21BruhatT3Drawn : weakBruhatFour.Subgraph :=
  rootedEdgeSubgraph weakBruhatFour 0 fig21BruhatT3DrawnEdges

/-- **Figure 21 Discrepancy Theorem (`main.tex:1333-1357`)**:
1. The `6` Figure 21 strategies have individual sums `70, 71, 64, 63, 63, 65`, summing to `396`
   rather than `395` as stated at `main.tex:1335`, with `κ = 6` and `396 / 6 + 1 = 67`.
2. As drawn in Figure 21 (`the_Bruhat_Strategy_2.png`), `T_3` uses edge `(v_{24}, v_{20})`, where
   `w(v_{24}) = 8 ≠ 2 * 1 = 2 * w(v_{20})`, failing `IsNatTreeStrategy`, whereas replacing that
   edge by `(v_{19}, v_{20})` gives `w(v_{19}) = 2 = 2 * w(v_{20})` and validates all `6` trees. -/
theorem fig21_bruhat_weight_sum_eq_396 :
    (∑ v ∈ Finset.univ.erase (0 : Fin 24), fig21BruhatWeight 0 v) = 70 ∧
    (∑ v ∈ Finset.univ.erase (0 : Fin 24), fig21BruhatWeight 1 v) = 71 ∧
    (∑ v ∈ Finset.univ.erase (0 : Fin 24), fig21BruhatWeight 2 v) = 64 ∧
    (∑ v ∈ Finset.univ.erase (0 : Fin 24), fig21BruhatWeight 3 v) = 63 ∧
    (∑ v ∈ Finset.univ.erase (0 : Fin 24), fig21BruhatWeight 4 v) = 63 ∧
    (∑ v ∈ Finset.univ.erase (0 : Fin 24), fig21BruhatWeight 5 v) = 65 ∧
    (∑ i : Fin 6, ∑ v ∈ Finset.univ.erase (0 : Fin 24), fig21BruhatWeight i v) = 396 ∧
    (∑ i : Fin 6, ∑ v ∈ Finset.univ.erase (0 : Fin 24), fig21BruhatWeight i v) ≠ 395 ∧
    (∀ v ∈ Finset.univ.erase (0 : Fin 24), 6 ≤ ∑ i : Fin 6, fig21BruhatWeight i v) ∧
    (∑ i : Fin 6, fig21BruhatWeight i 15) = 6 ∧
    (∑ i : Fin 6, ∑ v ∈ Finset.univ.erase (0 : Fin 24), fig21BruhatWeight i v) / 6 + 1 = 67 ∧
    ¬ weakBruhatFour.IsNatTreeStrategy fig21BruhatT3Drawn 0 (fig21BruhatWeight 2) ∧
    fig21BruhatT3Drawn.Adj 23 19 ∧
    ¬ fig21BruhatT3Drawn.Adj 18 19 ∧
    (fig21BruhatTree 2).Adj 18 19 ∧
    ¬ (fig21BruhatTree 2).Adj 23 19 ∧
    fig21BruhatWeight 2 23 = 8 ∧
    fig21BruhatWeight 2 19 = 1 ∧
    fig21BruhatWeight 2 18 = 2 ∧
    weakBruhatFour.Adj 23 19 ∧
    weakBruhatFour.Adj 18 19 ∧
    (∀ i : Fin 6,
      weakBruhatFour.IsNatTreeStrategy (fig21BruhatTree i) 0 (fig21BruhatWeight i)) := by
  have hsums :
      (∑ v ∈ Finset.univ.erase (0 : Fin 24), fig21BruhatWeight 0 v) = 70 ∧
      (∑ v ∈ Finset.univ.erase (0 : Fin 24), fig21BruhatWeight 1 v) = 71 ∧
      (∑ v ∈ Finset.univ.erase (0 : Fin 24), fig21BruhatWeight 2 v) = 64 ∧
      (∑ v ∈ Finset.univ.erase (0 : Fin 24), fig21BruhatWeight 3 v) = 63 ∧
      (∑ v ∈ Finset.univ.erase (0 : Fin 24), fig21BruhatWeight 4 v) = 63 ∧
      (∑ v ∈ Finset.univ.erase (0 : Fin 24), fig21BruhatWeight 5 v) = 65 := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have htot :
      (∑ i : Fin 6, ∑ v ∈ Finset.univ.erase (0 : Fin 24), fig21BruhatWeight i v) = 396 := by
    rw [Fin.sum_univ_six]
    omega
  have hcov : ∀ v ∈ Finset.univ.erase (0 : Fin 24), 6 ≤ ∑ i : Fin 6, fig21BruhatWeight i v := by
    intro v hv
    fin_cases v <;> simp at hv <;> decide
  have hnot_drawn :
      ¬ weakBruhatFour.IsNatTreeStrategy fig21BruhatT3Drawn 0 (fig21BruhatWeight 2) := by
    intro hstrat
    dsimp only [fig21BruhatT3Drawn] at hstrat
    obtain ⟨hr, hT, _, _, hpar⟩ := isNatTreeStrategy_iff.mp hstrat
    obtain ⟨_, hparent⟩ := tree_data_of_checkTreeEdges weakBruhatFour_adj_of_bool
      (by decide : checkTreeEdges bruhatAdjBool [0] fig21BruhatT3DrawnEdges = true)
    obtain ⟨hp, hc, hpar_eq⟩ := hparent (by decide : (23, 19) ∈ fig21BruhatT3DrawnEdges) hT
    have hne19 : (19 : Fin 24) ≠ 0 := by decide
    have hne23 : (23 : Fin 24) ≠ 0 := by decide
    have hr_eq : (⟨0, hr⟩ : (rootedEdgeSubgraph weakBruhatFour 0 fig21BruhatT3DrawnEdges).verts) =
        ⟨0, List.mem_cons_self⟩ := Subtype.ext rfl
    have hrel := hpar ⟨19, hc⟩ hne19 (by rw [hr_eq, hpar_eq]; exact hne23)
    rw [hr_eq, hpar_eq] at hrel
    dsimp only at hrel
    have h8 : fig21BruhatWeight 2 23 = 8 := by decide
    have h1 : fig21BruhatWeight 2 19 = 1 := by decide
    omega
  have hadj_23_19 : weakBruhatFour.Adj 23 19 := weakBruhatFour_adj_of_bool 23 19 (by decide)
  have hadj_18_19 : weakBruhatFour.Adj 18 19 := weakBruhatFour_adj_of_bool 18 19 (by decide)
  have hdrawn_adj : fig21BruhatT3Drawn.Adj 23 19 := by
    rw [show fig21BruhatT3Drawn = rootedEdgeSubgraph weakBruhatFour 0 fig21BruhatT3DrawnEdges
      from rfl, rootedEdgeSubgraph_adj]
    exact ⟨by decide, by decide, hadj_23_19, by decide⟩
  have hdrawn_nadj : ¬ fig21BruhatT3Drawn.Adj 18 19 := by
    rw [show fig21BruhatT3Drawn = rootedEdgeSubgraph weakBruhatFour 0 fig21BruhatT3DrawnEdges
      from rfl, rootedEdgeSubgraph_adj]
    intro h
    exact absurd h.2.2.2 (by decide)
  have hrep_adj : (fig21BruhatTree 2).Adj 18 19 := by
    rw [show fig21BruhatTree 2 = rootedEdgeSubgraph weakBruhatFour 0 (fig21BruhatEdges 2)
      from rfl, rootedEdgeSubgraph_adj]
    exact ⟨by decide, by decide, hadj_18_19, by decide⟩
  have hrep_nadj : ¬ (fig21BruhatTree 2).Adj 23 19 := by
    rw [show fig21BruhatTree 2 = rootedEdgeSubgraph weakBruhatFour 0 (fig21BruhatEdges 2)
      from rfl, rootedEdgeSubgraph_adj]
    intro h
    exact absurd h.2.2.2 (by decide)
  have hrep : ∀ i : Fin 6,
      weakBruhatFour.IsNatTreeStrategy (fig21BruhatTree i) 0 (fig21BruhatWeight i) := by
    intro i
    fin_cases i <;>
      exact isNatTreeStrategy_of_checkTreeEdges weakBruhatFour_adj_of_bool
        (by decide) (by decide) (by decide) (by decide)
  exact ⟨hsums.1, hsums.2.1, hsums.2.2.1, hsums.2.2.2.1, hsums.2.2.2.2.1, hsums.2.2.2.2.2,
    htot, by omega, hcov, by decide, by omega, hnot_drawn, hdrawn_adj, hdrawn_nadj,
    hrep_adj, hrep_nadj, by decide, by decide, by decide, hadj_23_19, hadj_18_19, hrep⟩

end BruhatFourApplication

/-! ## Section 4: Rooted Tree Pebbling Theorem -/

section RootedTreeApplication

variable {V : Type*}

private lemma sum_two_pow_sub_one_eq_sum_sub {ι : Type*} [Fintype ι] (f : ι → ℕ) :
    ∑ i : ι, (2 ^ f i - 1) = (∑ i : ι, 2 ^ f i) - Fintype.card ι := by
  have hle : ∀ i : ι, 1 ≤ 2 ^ f i := fun _ ↦ Nat.one_le_two_pow
  have hadd : ∑ i : ι, (2 ^ f i - 1) + Fintype.card ι = ∑ i : ι, 2 ^ f i := by
    calc
      ∑ i : ι, (2 ^ f i - 1) + Fintype.card ι
          = ∑ i : ι, (2 ^ f i - 1) + ∑ _i : ι, 1 := by simp
      _ = ∑ i : ι, (2 ^ f i - 1 + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ i : ι, 2 ^ f i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
  omega

/-- **Rooted Tree Pebbling Theorem (`Theorem 4.9`, `main.tex:1364-1368`)**:
for any finite tree `(T, r)` and greedy rooted path partition `P`,
`π(T, r) = ∑ i, (2 ^ (P.path i).length - 1) + 1`. -/
theorem tree_root_pebbling_number [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    {P : T.RootedPathPartition r} (hP : IsGreedyRootedPathPartition P) :
    T.rootPebblingNumber r =
      ((∑ i : Fin P.numPaths, (2 ^ (P.path i).length - 1) + 1 : ℕ) : ℕ∞) :=
  rootPebblingNumber_tree_eq hT hP

/-- **Rooted Tree Pebbling Theorem (`Theorem 4.9`, `main.tex:1364-1368`, subtraction form)**:
for any finite tree `(T, r)` and greedy rooted path partition `P`,
`π(T, r) = ∑ i, 2 ^ (P.path i).length - P.numPaths + 1`. -/
theorem tree_root_pebbling_number_sub [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    {P : T.RootedPathPartition r} (hP : IsGreedyRootedPathPartition P) :
    T.rootPebblingNumber r =
      ((∑ i : Fin P.numPaths, 2 ^ (P.path i).length - P.numPaths + 1 : ℕ) : ℕ∞) := by
  rw [tree_root_pebbling_number hT hP, sum_two_pow_sub_one_eq_sum_sub, Fintype.card_fin]

/-- **Unrooted Tree Pebbling Formula (`Table 15`, `main.tex:884`)**:
for any nonempty finite tree `T`, there exist a root `r` and a greedy rooted path partition `P` at
`r` realizing `π(T) = ∑ i, 2 ^ (P.path i).length - P.numPaths + 1`. -/
theorem tree_graph_pebbling_number [Fintype V] [Nonempty V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    ∃ (r : V) (P : T.RootedPathPartition r),
      IsGreedyRootedPathPartition P ∧
      T.pebblingNumber =
        ((∑ i : Fin P.numPaths, (2 ^ (P.path i).length - 1) + 1 : ℕ) : ℕ∞) ∧
      T.pebblingNumber =
        ((∑ i : Fin P.numPaths, 2 ^ (P.path i).length - P.numPaths + 1 : ℕ) : ℕ∞) := by
  obtain ⟨r, _, hmax⟩ := Finset.univ.exists_max_image (fun v : V ↦ T.rootPebblingNumber v)
    Finset.univ_nonempty
  have hpi : T.pebblingNumber = T.rootPebblingNumber r := by
    rw [pebblingNumber_eq_iSup_rootPebblingNumber]
    exact le_antisymm (iSup_le fun v ↦ hmax v (Finset.mem_univ v))
      (le_iSup (fun v ↦ T.rootPebblingNumber v) r)
  obtain ⟨P, hP⟩ := exists_greedyRootedPathPartition hT r
  exact ⟨r, P, hP, hpi.trans (tree_root_pebbling_number hT hP),
    hpi.trans (tree_root_pebbling_number_sub hT hP)⟩

/-- **Arbitrary-Partition Counterexample (`main.tex:1364-1368`)**:
on the `5`-vertex broom tree `broomTree`, the non-greedy edge-disjoint path partition
`{(0-1-4), (1-2-3)}` yields `7 < 9 = broomTree.rootPebblingNumber 0`, whereas the greedy
partition `{(0-1-2-3), (1-4)}` achieves `9`. -/
theorem tree_pebbling_arbitrary_partition_counterexample :
    ∃ (P_nonGreedy P_greedy : broomTree.RootedPathPartition 0),
      ¬ IsGreedyRootedPathPartition P_nonGreedy ∧
      IsGreedyRootedPathPartition P_greedy ∧
      (∑ i : Fin P_nonGreedy.numPaths, (2 ^ (P_nonGreedy.path i).length - 1) + 1) = 7 ∧
      (∑ i : Fin P_nonGreedy.numPaths, 2 ^ (P_nonGreedy.path i).length -
        P_nonGreedy.numPaths + 1) = 7 ∧
      (∑ i : Fin P_greedy.numPaths, 2 ^ (P_greedy.path i).length - P_greedy.numPaths + 1) = 9 ∧
      broomTree.rootPebblingNumber 0 = 9 ∧
      ((∑ i : Fin P_nonGreedy.numPaths, 2 ^ (P_nonGreedy.path i).length -
        P_nonGreedy.numPaths + 1 : ℕ) : ℕ∞) < broomTree.rootPebblingNumber 0 := by
  obtain ⟨P_ng, P_gr, hng, hgr, hsum_ng, hsum_gr, hroot⟩ :=
    broomTree_rootPebblingNumber_witness
  have hsub_ng :
      ∑ i : Fin P_ng.numPaths, 2 ^ (P_ng.path i).length - P_ng.numPaths + 1 = 7 := by
    have h1 := sum_two_pow_sub_one_eq_sum_sub (fun i : Fin P_ng.numPaths ↦ (P_ng.path i).length)
    rw [Fintype.card_fin] at h1
    omega
  have hsub_gr :
      ∑ i : Fin P_gr.numPaths, 2 ^ (P_gr.path i).length - P_gr.numPaths + 1 = 9 := by
    have h1 := sum_two_pow_sub_one_eq_sum_sub (fun i : Fin P_gr.numPaths ↦ (P_gr.path i).length)
    rw [Fintype.card_fin] at h1
    omega
  refine ⟨P_ng, P_gr, hng, hgr, hsum_ng, hsub_ng, hsub_gr, hroot, ?_⟩
  rw [hsub_ng, hroot]
  exact ENat.natCast_lt_natCast.mpr (by decide)

end RootedTreeApplication

end Papers.arxiv_2509_11024
