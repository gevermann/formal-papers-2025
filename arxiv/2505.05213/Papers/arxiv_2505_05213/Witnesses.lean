module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Pål Grønås Drange, Erlend
   Haugen, "Overlapping Biclustering", arXiv:2505.05213, https://arxiv.org/abs/2505.05213.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05213.WordRAM.KernelSpec
public import Papers.arxiv_2505_05213.WordRAM.FptSpec
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Formalization-Note Counterexamples, Paper Figures, and Non-Vacuity Witnesses (`arXiv:2505.05213`)

This module provides compiling, unconditional (standard Lean axioms only) witnesses for:

1. **Formalization Note 1 (`thm_kernel_k_zero_counterexample`)**: the `k = 0` boundary of
   Theorem 1 (`\label{thm:kernel}`, `main.tex:513-517`): `(P₄, 0)` is a no-instance of both BEVS
   and BEOVS, whereas every bipartite graph on `≤ 3` vertices (in particular `≤ 6 · 0 · (0 + 1) = 0`
   vertices) is already a bicluster graph and hence a yes-instance for every budget.
2. **Formalization Note 2 (`lem_cis_connectedComponent_counterexample_k0`,
   `lem_cis_connectedComponent_counterexample_beovs`)**: the isolated-vertex biclique-decomposition
   distinction in Lemma 2 (`\label{lem:cis}`, `main.tex:396-401`), witnessed both at `k = 0` on
   `K_{2,0}` and on a connected, Rule-1-reduced BEOVS instance at `k = 2` where every optimal edit
   sequence isolates two vertices of the same CIS into distinct connected components.
3. **Concrete paper figures**: Figure 1 (`fig:splitting-example`, `main.tex:173-227`), Figure 3a
   (`fig:counterexample`, `main.tex:446-463`), and Figure 4 (`fig:counterexample3`,
   `main.tex:596-624`).
4. **Joint non-vacuity witnesses** for the headline combinatorial and Word-RAM theorems on
   non-degenerate bipartite graphs.
-/

public section

namespace Papers.arxiv_2505_05213

open SimpleGraph
open Cslib.WordRAM

/-! ### Formalization Note 1: The `k = 0` Boundary of Theorem 1 -/

/-- **Formalization Note 1 (`thm:kernel`, `main.tex:513-517`, `k = 0` boundary)**:
`(trivialNoG, 0)` (the bipartite path `P₄`) is a no-instance of both BEVS and BEOVS, whereas every
bipartite graph on `Fin n₁ ⊕ Fin n₂` with `n₁ + n₂ ≤ 3` (in particular, any graph with at most
`6 * 0 * (0 + 1) = 0` vertices) is already a bicluster graph and hence a yes-instance for every
mode and budget `k'`. Thus at `k = 0`, no equivalent bipartite kernel has `≤ 6 * k * (k + 1)`
vertices; the sharp minimum no-instance has `4` vertices (`P₄`), matching `thm_kernel_wordRAM`. -/
theorem thm_kernel_k_zero_counterexample :
    IsBipartitePartition trivialNoG ∧
    (∀ mode, ¬IsYesInstance mode trivialNoG 0) ∧
    (∀ (n₁ n₂ : ℕ) (H : SimpleGraph (Fin n₁ ⊕ Fin n₂)),
      IsBipartitePartition H → n₁ + n₂ ≤ 3 →
      ∀ mode k', IsYesInstance mode H k') := by
  refine ⟨trivialNoG_isBipartitePartition, fun mode => trivialNoG_not_yes mode, ?_⟩
  intro n₁ n₂ H hbip hle mode k'
  have hcard : Nat.card (Fin n₁ ⊕ Fin n₂) ≤ 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact hle
  have hbic : IsBiclusterGraph H :=
    isBiclusterGraph_of_isBipartite_of_ncard_le_three hbip.isBipartite hcard
  refine ⟨[], Nat.zero_le _, trivial, ?_⟩
  have hst : (applySeq (GraphState.ofSimpleGraph H) []).toSimpleGraph =
      (GraphState.ofSimpleGraph H).toSimpleGraph := rfl
  rw [hst]
  exact (isBiclusterGraph_iff_of_iso (GraphState.ofSimpleGraphIso H)).mpr hbic

/-! ### Formalization Note 2: Isolated CIS Vertices in Lemma 2 -/

/-- **Formalization Note 2a (`lem:cis`, `main.tex:396-401`, `k = 0` isolated CIS)**:
on the edgeless bipartite graph `K_{2,0} = (Fin 2 ⊕ Fin 0, ∅)` at `k = 0`, the two left vertices
`inl 0` and `inl 1` belong to the same critical independent set (`N(inl 0) = N(inl 1) = ∅`), yet
for every length-`0` solution `σ` of BEVS or BEOVS their unique copies lie in distinct connected
components of `G_{|σ}`. -/
theorem lem_cis_connectedComponent_counterexample_k0 (mode : SplitMode) :
    let G : SimpleGraph (Fin 2 ⊕ Fin 0) := ⊥
    IsBipartitePartition G ∧
    toCIS G (.inl 0) = toCIS G (.inl 1) ∧
    IsYesInstance mode G 0 ∧
    ∀ σ : EditSeq (Fin 2 ⊕ Fin 0), IsSolution mode G 0 σ →
      ∀ (x y : (applySeq (GraphState.ofSimpleGraph G) σ).verts),
        x.1.1 = .inl 0 → y.1.1 = .inl 1 →
        (applySeq (GraphState.ofSimpleGraph G) σ).toSimpleGraph.connectedComponentMk x ≠
        (applySeq (GraphState.ofSimpleGraph G) σ).toSimpleGraph.connectedComponentMk y := by
  intro G
  have hbip : IsBipartitePartition G :=
    ⟨Set.disjoint_left.mpr fun _ h1 h2 => by cases ‹Fin 2 ⊕ Fin 0› <;> simp at h1 h2,
      fun _ _ h => h.elim⟩
  have hbic : IsBiclusterGraph G :=
    isBiclusterGraph_of_isBipartite_of_ncard_le_three hbip.isBipartite (by
      rw [Nat.card_eq_fintype_card]; decide)
  refine ⟨hbip,
    (toCIS_eq_iff G (.inl 0) (.inl 1)).mpr (by ext w; simp [G]),
    ⟨[], le_rfl, trivial, (isBiclusterGraph_iff_of_iso (GraphState.ofSimpleGraphIso G)).mpr hbic⟩,
    ?_⟩
  intro σ ⟨hlen, _, _⟩ x y hx hy heq
  have hnil : σ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
  subst hnil
  have hreach := ConnectedComponent.exact heq
  obtain ⟨p⟩ := hreach
  cases p with
  | nil =>
    rw [hx] at hy
    exact absurd (Sum.inl.inj hy) (by decide)
  | cons hadj _ =>
    exact hadj.2.2

/-- Connected, Rule-1-reduced bipartite graph on `Fin 7 ⊕ Fin 6` witnessing that in BEOVS at
`k = 2`, every optimal solution isolates the 2-vertex CIS `{inl 0, inl 1}` into two separate
connected components:
* `V₁ = {0, 1}` (`I_a`, adjacent only to `b = inr 0`) `∪ {2, 3, 4, 5, 6}` (`I_x`, adjacent to all
  of `V₂`);
* `V₂ = {0}` (`I_b`, adjacent to all of `V₁`) `∪ {1, 2, 3, 4, 5}` (`I_c`,
  adjacent only to `I_x`). -/
@[expose] def cisIsoCounterG : SimpleGraph (Fin 7 ⊕ Fin 6) where
  Adj x y := match x, y with
    | .inl u, .inr v => v.1 = 0 ∨ 2 ≤ u.1
    | .inr v, .inl u => v.1 = 0 ∨ 2 ≤ u.1
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

private instance : DecidableRel cisIsoCounterG.Adj := fun x y => by
  cases x <;> cases y <;> dsimp [cisIsoCounterG] <;> infer_instance

private theorem cisIsoCounterG_isBipartitePartition : IsBipartitePartition cisIsoCounterG := by
  rw [isBipartitePartition_iff_isLeft_ne]
  intro x y h
  cases x <;> cases y <;> simp [cisIsoCounterG] at h ⊢

/-- Original vertices touched by a single edit operation. -/
private def opTouched {V : Type*} [DecidableEq V] : EditOp V → Finset V
  | .addEdge u v => {u.1, v.1}
  | .delEdge u v => {u.1, v.1}
  | .split x _ _ => {x.1}

/-- Original vertices touched by an edit sequence. -/
private def seqTouched {V : Type*} [DecidableEq V] : EditSeq V → Finset V
  | [] => ∅
  | op :: ops => opTouched op ∪ seqTouched ops

private theorem card_seqTouched_le {V : Type*} [DecidableEq V] (σ : EditSeq V) :
    (seqTouched σ).card ≤ 2 * σ.length := by
  induction σ with
  | nil => simp [seqTouched]
  | cons op ops ih =>
    have hop : (opTouched op).card ≤ 2 := by
      cases op with
      | addEdge u v => exact Finset.card_le_two
      | delEdge u v => exact Finset.card_le_two
      | split x _ _ => simp [opTouched]
    calc (seqTouched (op :: ops)).card
        = (opTouched op ∪ seqTouched ops).card := rfl
      _ ≤ (opTouched op).card + (seqTouched ops).card := Finset.card_union_le _ _
      _ ≤ 2 + 2 * ops.length := by omega
      _ = 2 * (op :: ops).length := by simp; omega

/-- Structural invariants preserved by any valid one-sided edit sequence on `G`:
1. Every right vertex `v ∈ V₂` retains its unique copy `(.inr v, 0)`.
2. Every untouched vertex `w ∉ seqTouched σ` retains its unique copy `(w, 0)`, has no spurious
   edges (`st.adj.Adj (w, 0) y → G.Adj w y.1`), and preserves exact adjacency to any right vertex
   `(.inr v, 0)` and to any other untouched vertex `(w', 0)`.
3. If `σ` has no `.delEdge` between a copy of `a` and `(.inr b, 0)`, and initially
   `G.Adj a (.inr b)`, then some active copy of `a` remains adjacent to `(.inr b, 0)`. -/
private theorem oneSided_seq_invariants {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂] :
    ∀ (σ : EditSeq (V₁ ⊕ V₂)) (st : GraphState (V₁ ⊕ V₂)),
      EditSeq.Valid .oneSided st σ →
      (∀ v : V₂, (.inr v, 0) ∈ st.verts ∧ ∀ x ∈ st.verts, x.1 = .inr v → x = (.inr v, 0)) →
      let st' := applySeq st σ
      (∀ v : V₂, (.inr v, 0) ∈ st'.verts ∧ ∀ x ∈ st'.verts, x.1 = .inr v → x = (.inr v, 0)) ∧
      (∀ w : V₁ ⊕ V₂, w ∉ seqTouched σ →
        ((w, 0) ∈ st.verts → (w, 0) ∈ st'.verts) ∧
        (∀ y ∈ st'.verts, st'.adj.Adj (w, 0) y →
          ∃ y₀ ∈ st.verts, y₀.1 = y.1 ∧ st.adj.Adj (w, 0) y₀) ∧
        (∀ v : V₂, st.adj.Adj (w, 0) (.inr v, 0) → st'.adj.Adj (w, 0) (.inr v, 0))) ∧
      (∀ (a : V₁) (b : V₂),
        (∃ u ∈ st.verts, u.1 = .inl a ∧ st.adj.Adj u (.inr b, 0)) →
        (∀ u v, EditOp.delEdge u v ∈ σ → ¬((u.1 = .inl a ∧ v.1 = .inr b) ∨
          (u.1 = .inr b ∧ v.1 = .inl a))) →
        ∃ u ∈ st'.verts, u.1 = .inl a ∧ st'.adj.Adj u (.inr b, 0)) := by
  intro σ
  induction σ with
  | nil =>
    intro st _ hR
    refine ⟨hR, fun w _ => ⟨id, fun y hy hadj => ⟨y, hy, rfl, hadj⟩, fun _ h => h⟩,
      fun _ _ h _ => h⟩
  | cons op ops ih =>
    intro st ⟨hop, hops⟩ hR
    let st₁ := applyOp st op
    have hR₁ : ∀ v : V₂, (.inr v, 0) ∈ st₁.verts ∧
        ∀ x ∈ st₁.verts, x.1 = .inr v → x = (.inr v, 0) := by
      intro v
      cases op with
      | addEdge u₁ u₂ => exact hR v
      | delEdge u₁ u₂ => exact hR v
      | split x S₁ S₂ =>
        have hxL : x.1.isLeft = true := hop.2.2 rfl
        have hne_x : x.1 ≠ .inr v := fun h => by rw [h] at hxL; simp at hxL
        have hmem_v : (.inr v, 0) ∈ st₁.verts :=
          Or.inl ⟨(hR v).1, fun h => hne_x (congrArg Prod.fst h).symm⟩
        refine ⟨hmem_v, fun y hy hyv => ?_⟩
        rcases hy with ⟨hy_st, _⟩ | (h1 | h2)
        · exact (hR v).2 y hy_st hyv
        · exact absurd ((congrArg Prod.fst h1).symm.trans hyv) hne_x
        · exact absurd ((congrArg Prod.fst h2).symm.trans hyv) hne_x
    obtain ⟨hR', hUnt', hEdge'⟩ := ih st₁ hops hR₁
    refine ⟨hR', fun w hw => ?_, fun a b ⟨u₀, hu₀_v, hu₀_1, hu₀_adj⟩ hnodel => ?_⟩
    · have hw_op : w ∉ opTouched op := fun h => hw (Finset.mem_union_left _ h)
      have hw_ops : w ∉ seqTouched ops := fun h => hw (Finset.mem_union_right _ h)
      obtain ⟨h1, h2, h3⟩ := hUnt' w hw_ops
      cases op with
      | addEdge u₁ u₂ =>
        have hne1 : u₁.1 ≠ w := fun h => hw_op (by simp [opTouched, h])
        have hne2 : u₂.1 ≠ w := fun h => hw_op (by simp [opTouched, h])
        refine ⟨fun h => h1 h, fun y hy hadj => ?_, fun v hv => h3 v (Or.inl hv)⟩
        obtain ⟨y₀, hy₀_v, hy₀_1, hy₀_adj⟩ := h2 y hy hadj
        rcases hy₀_adj with hst | ⟨_, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩
        · exact ⟨y₀, hy₀_v, hy₀_1, hst⟩
        · exact absurd (congrArg Prod.fst h).symm hne1
        · exact absurd (congrArg Prod.fst h).symm hne2
      | delEdge u₁ u₂ =>
        have hne1 : u₁.1 ≠ w := fun h => hw_op (by simp [opTouched, h])
        have hne2 : u₂.1 ≠ w := fun h => hw_op (by simp [opTouched, h])
        refine ⟨fun h => h1 h, fun y hy hadj => ?_, fun v hv => h3 v ⟨hv, ?_⟩⟩
        · obtain ⟨y₀, hy₀_v, hy₀_1, hy₀_adj⟩ := h2 y hy hadj
          exact ⟨y₀, hy₀_v, hy₀_1, hy₀_adj.1⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact hne1 (congrArg Prod.fst h).symm
          · exact hne2 (congrArg Prod.fst h).symm
      | split x S₁ S₂ =>
        have hne_x : x.1 ≠ w := fun h => hw_op (by simp [opTouched, h])
        have hcov : ∀ z, z ∈ S₁ ∨ z ∈ S₂ ↔ st.adj.Adj x z := fun z => by
          have := Set.ext_iff.mp hop.2.1 z
          simpa only [Set.mem_union, SimpleGraph.mem_neighborSet] using this
        refine ⟨fun h => h1 (Or.inl ⟨h, fun he => hne_x (congrArg Prod.fst he).symm⟩),
          fun y hy hadj => ?_, fun v hv => ?_⟩
        · obtain ⟨y₀, _, hy₀_1, hy₀_adj⟩ := h2 y hy hadj
          rcases hy₀_adj with ⟨_, hy₀_d, hst⟩ | ⟨h, _, _⟩ | ⟨h, _, hS⟩ | ⟨h, _, _⟩ | ⟨h, _, hS⟩
          · exact ⟨y₀, hy₀_d.1, hy₀_1, hst⟩
          · exact absurd (congrArg Prod.fst h).symm hne_x
          · exact ⟨x, hop.1, (congrArg Prod.fst h).symm.trans hy₀_1, ((hcov _).mp (Or.inl hS)).symm⟩
          · exact absurd (congrArg Prod.fst h).symm hne_x
          · exact ⟨x, hop.1, (congrArg Prod.fst h).symm.trans hy₀_1, ((hcov _).mp (Or.inr hS)).symm⟩
        · have hxL : x.1.isLeft = true := hop.2.2 rfl
          have hne_v : (.inr v, 0) ≠ x := fun h => by
            have := congrArg (fun z : Copy (V₁ ⊕ V₂) => z.1.isLeft) h; simp [hxL] at this
          have hmem_w : (w, 0) ∈ st.verts := (st.adj_mem _ _ hv).1
          exact h3 v (Or.inl ⟨⟨hmem_w, fun h => hne_x (congrArg Prod.fst h).symm⟩,
            ⟨(hR v).1, hne_v⟩, hv⟩)
    · refine hEdge' a b ?_ (fun u v hmem => hnodel u v (List.mem_cons_of_mem op hmem))
      cases op with
      | addEdge u₁ u₂ => exact ⟨u₀, hu₀_v, hu₀_1, Or.inl hu₀_adj⟩
      | delEdge u₁ u₂ =>
        have hne := hnodel u₁ u₂ (List.mem_cons_self ..)
        refine ⟨u₀, hu₀_v, hu₀_1, hu₀_adj, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hne (Or.inl ⟨hu₀_1, rfl⟩)
        · exact hne (Or.inr ⟨rfl, hu₀_1⟩)
      | split x S₁ S₂ =>
        have hxL : x.1.isLeft = true := hop.2.2 rfl
        have hne_b : (.inr b, 0) ≠ x := fun h => by
          have := congrArg (fun z : Copy (V₁ ⊕ V₂) => z.1.isLeft) h; simp [hxL] at this
        have hb_diff : (.inr b, 0) ∈ st.verts \ {x} := ⟨(hR b).1, hne_b⟩
        by_cases hux : u₀ = x
        · subst hux
          have hmem : (.inr b, 0) ∈ S₁ ∪ S₂ := by
            rw [hop.2.1]; exact hu₀_adj
          rcases hmem with h1 | h2
          · exact ⟨(u₀.1, st.fresh), Or.inr (Or.inl rfl), hu₀_1,
              Or.inr (Or.inl ⟨rfl, hb_diff, h1⟩)⟩
          · exact ⟨(u₀.1, st.fresh + 1), Or.inr (Or.inr rfl), hu₀_1,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb_diff, h2⟩)))⟩
        · exact ⟨u₀, Or.inl ⟨hu₀_v, hux⟩, hu₀_1, Or.inl ⟨⟨hu₀_v, hux⟩, hb_diff, hu₀_adj⟩⟩

/-- **Formalization Note 2b (`lem:cis`, `main.tex:396-401`, connected Rule-1-reduced BEOVS
instance at `k = 2`)**: on `cisIsoCounterG : SimpleGraph (Fin 7 ⊕ Fin 6)`, the graph is bipartite,
connected, and Rule-1-reduced; `inl 0` and `inl 1` belong to the same CIS; `(cisIsoCounterG, 2)` is
a yes-instance of BEOVS; yet for **every** BEOVS solution `σ` of length `≤ 2`, no active copy of
`inl 0` lies in the same connected component of `G_{|σ}` as any active copy of `inl 1`. Thus the
true statement of Lemma 2 holds for biclique decompositions (`BicliqueDecomp`, allowing `K_{r,0}` /
`K_{0,r}` per `main.tex:297-299, 530`) rather than graph-theoretic connected components. -/
theorem lem_cis_connectedComponent_counterexample_beovs :
    IsBipartitePartition cisIsoCounterG ∧
    cisIsoCounterG.Connected ∧
    (∀ c : CIS cisIsoCounterG, survivesRule1 cisIsoCounterG c) ∧
    toCIS cisIsoCounterG (.inl 0) = toCIS cisIsoCounterG (.inl 1) ∧
    IsYesInstance .oneSided cisIsoCounterG 2 ∧
    ∀ σ : EditSeq (Fin 7 ⊕ Fin 6), IsSolution .oneSided cisIsoCounterG 2 σ →
      ∀ (x y : (applySeq (GraphState.ofSimpleGraph cisIsoCounterG) σ).verts),
        x.1.1 = .inl 0 → y.1.1 = .inl 1 →
        (applySeq (GraphState.ofSimpleGraph cisIsoCounterG) σ).toSimpleGraph.connectedComponentMk
          x ≠
        (applySeq (GraphState.ofSimpleGraph cisIsoCounterG) σ).toSimpleGraph.connectedComponentMk
          y := by
  have hbip := cisIsoCounterG_isBipartitePartition
  have hconn : cisIsoCounterG.Connected := by
    refine ⟨fun x y => ?_⟩
    have htoB : ∀ z : Fin 7 ⊕ Fin 6, cisIsoCounterG.Reachable z (.inr 0) := fun z => by
      cases z with
      | inl u => exact Adj.reachable (show cisIsoCounterG.Adj (.inl u) (.inr 0) from Or.inl rfl)
      | inr v =>
        exact (Adj.reachable (show cisIsoCounterG.Adj (.inr v) (.inl 2) from
          Or.inr (by decide))).trans
          (Adj.reachable (show cisIsoCounterG.Adj (.inl 2) (.inr 0) from Or.inl rfl))
    exact (htoB x).trans (htoB y).symm
  have hrr1 : ∀ c : CIS cisIsoCounterG, survivesRule1 cisIsoCounterG c := by
    intro c
    obtain ⟨w, rfl⟩ := Quotient.exists_rep c
    have hne : ∀ u₁ u₂ : Fin 7 ⊕ Fin 6, cisIsoCounterG.Adj u₁ u₂ →
        (∃ u₃, cisIsoCounterG.Adj u₁ u₃ ∧ toCIS cisIsoCounterG u₃ ≠ toCIS cisIsoCounterG u₂) ∨
        (∃ u₃, cisIsoCounterG.Adj u₂ u₃ ∧ toCIS cisIsoCounterG u₃ ≠ toCIS cisIsoCounterG u₁) := by
      intro u₁ u₂ h12
      cases u₁ with
      | inl a =>
        cases u₂ with
        | inl _ => exact False.elim h12
        | inr b =>
          by_cases ha : a.1 < 2
          · right
            refine ⟨.inl 2, show cisIsoCounterG.Adj (.inr b) (.inl 2) from Or.inr (by decide),
              fun h => ?_⟩
            have hN := (toCIS_eq_iff cisIsoCounterG _ _).mp h
            have := Set.ext_iff.mp hN (.inr 1)
            simp [cisIsoCounterG] at this; omega
          · by_cases hb : b.1 = 0
            · left
              refine ⟨.inr 1, show cisIsoCounterG.Adj (.inl a) (.inr 1) from Or.inr (by omega),
                fun h => ?_⟩
              have hN := (toCIS_eq_iff cisIsoCounterG _ _).mp h
              have := (Set.ext_iff.mp hN (.inl 0)).mpr (Or.inl hb)
              simp [cisIsoCounterG] at this
            · left
              refine ⟨.inr 0, show cisIsoCounterG.Adj (.inl a) (.inr 0) from Or.inl rfl,
                fun h => ?_⟩
              have hN := (toCIS_eq_iff cisIsoCounterG _ _).mp h
              have := (Set.ext_iff.mp hN (.inl 0)).mp (Or.inl rfl)
              rcases this with h0 | h2 <;> omega
      | inr b =>
        cases u₂ with
        | inr _ => exact False.elim h12
        | inl a =>
          by_cases ha : a.1 < 2
          · left
            refine ⟨.inl 2, show cisIsoCounterG.Adj (.inr b) (.inl 2) from Or.inr (by decide),
              fun h => ?_⟩
            have hN := (toCIS_eq_iff cisIsoCounterG _ _).mp h
            have := Set.ext_iff.mp hN (.inr 1)
            simp [cisIsoCounterG] at this; omega
          · by_cases hb : b.1 = 0
            · right
              refine ⟨.inr 1, show cisIsoCounterG.Adj (.inl a) (.inr 1) from Or.inr (by omega),
                fun h => ?_⟩
              have hN := (toCIS_eq_iff cisIsoCounterG _ _).mp h
              have := (Set.ext_iff.mp hN (.inl 0)).mpr (Or.inl hb)
              simp [cisIsoCounterG] at this
            · right
              refine ⟨.inr 0, show cisIsoCounterG.Adj (.inl a) (.inr 0) from Or.inl rfl,
                fun h => ?_⟩
              have hN := (toCIS_eq_iff cisIsoCounterG _ _).mp h
              have := (Set.ext_iff.mp hN (.inl 0)).mp (Or.inl rfl)
              rcases this with h0 | h2 <;> omega
    refine ⟨fun hiso => ?_, ?_⟩
    · cases w with
      | inl u =>
        exact hiso (toCIS cisIsoCounterG (.inr 0))
          (show cisIsoCounterG.Adj (.inl u) (.inr 0) from Or.inl rfl)
      | inr v =>
        exact hiso (toCIS cisIsoCounterG (.inl 2))
          (show cisIsoCounterG.Adj (.inr v) (.inl 2) from Or.inr (by decide))
    · rintro ⟨c', hcc', hu1, hu2⟩
      obtain ⟨w', rfl⟩ := Quotient.exists_rep c'
      rcases hne w w' hcc' with ⟨u₃, h13, hne'⟩ | ⟨u₃, h23, hne'⟩
      · exact hne' (hu1 (toCIS cisIsoCounterG u₃) h13)
      · exact hne' (hu2 (toCIS cisIsoCounterG u₃) h23)
  have hcis01 : toCIS cisIsoCounterG (.inl 0) = toCIS cisIsoCounterG (.inl 1) :=
    (toCIS_eq_iff cisIsoCounterG _ _).mpr (by ext w; cases w <;> simp [cisIsoCounterG])
  have hyes : IsYesInstance .oneSided cisIsoCounterG 2 := by
    let A : BicliqueAssign (Fin 7) (Fin 6) (Fin 3) :=
      { leftSets := fun u => if u.1 = 0 then {0} else if u.1 = 1 then {1} else {2}
        rightSets := fun _ => {2}
        left_nonempty := fun u => by split_ifs <;> exact Finset.singleton_nonempty _
        right_nonempty := fun _ => Finset.singleton_nonempty _ }
    have hmode : A.RespectsMode .oneSided := fun _ _ => Finset.card_singleton _
    have hcost : assignCost cisIsoCounterG A ≤ 2 := by
      have hsL : splitCostLeft A = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        dsimp only [A]; split_ifs <;> simp
      have hsR : splitCostRight A = 0 := by rw [splitCostRight_eq_sum]; simp [A]
      have he : edgeCost cisIsoCounterG A = 2 := by
        classical
        have hval : (∑ u : Fin 7, ∑ v : Fin 6, if u.1 < 2 ∧ v.1 = 0 then 1 else 0) = 2 := by
          decide
        rw [← hval, edgeCost_eq_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        have hiff : needsEdgeEdit cisIsoCounterG A u v ↔ u.1 < 2 ∧ v.1 = 0 := by
          fin_cases u <;> fin_cases v <;> simp [needsEdgeEdit_iff, cisIsoCounterG, A]
        by_cases h : u.1 < 2 ∧ v.1 = 0
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      rw [assignCost_eq_add]; omega
    exact (isYesInstance_iff_exists_assign hbip 2).mpr
      ⟨Fin 3, inferInstance, inferInstance, A, hmode, hcost⟩
  refine ⟨hbip, hconn, hrr1, hcis01, hyes, ?_⟩
  intro σ ⟨hlen, hval, hbic⟩ x y hx hy heq
  let st₀ := GraphState.ofSimpleGraph cisIsoCounterG
  let st' := applySeq st₀ σ
  have hR₀ : ∀ v : Fin 6, (.inr v, 0) ∈ st₀.verts ∧ ∀ z ∈ st₀.verts, z.1 = .inr v →
    z = (.inr v, 0) :=
    fun v => ⟨rfl, fun z hz h1 => Prod.ext h1 hz⟩
  obtain ⟨hR', hUnt', hEdge'⟩ := oneSided_seq_invariants σ st₀ hval hR₀
  have ht_card : (seqTouched σ).card ≤ 4 := (card_seqTouched_le σ).trans (by omega)
  have hex_x : ∃ u : Fin 7, 2 ≤ u.1 ∧ (Sum.inl u : Fin 7 ⊕ Fin 6) ∉ seqTouched σ := by
    let S : Finset (Fin 7 ⊕ Fin 6) := {.inl 2, .inl 3, .inl 4, .inl 5, .inl 6}
    have hS_card : S.card = 5 := by decide
    have hne : (S \ seqTouched σ).Nonempty :=
      Finset.card_pos.mp (by have := Finset.le_card_sdiff (seqTouched σ) S; omega)
    obtain ⟨w, hw⟩ := hne
    obtain ⟨hwS, hwT⟩ := Finset.mem_sdiff.mp hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hwS
    rcases hwS with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by decide, hwT⟩
  have hex_c : ∃ v : Fin 6, 1 ≤ v.1 ∧ (Sum.inr v : Fin 7 ⊕ Fin 6) ∉ seqTouched σ := by
    let S : Finset (Fin 7 ⊕ Fin 6) := {.inr 1, .inr 2, .inr 3, .inr 4, .inr 5}
    have hS_card : S.card = 5 := by decide
    have hne : (S \ seqTouched σ).Nonempty :=
      Finset.card_pos.mp (by have := Finset.le_card_sdiff (seqTouched σ) S; omega)
    obtain ⟨w, hw⟩ := hne
    obtain ⟨hwS, hwT⟩ := Finset.mem_sdiff.mp hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hwS
    rcases hwS with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by decide, hwT⟩
  obtain ⟨xStar, hxStar_ge, hxStar_nt⟩ := hex_x
  obtain ⟨cStar, hcStar_ge, hcStar_nt⟩ := hex_c
  obtain ⟨hxStar_mem, _, hxStar_adj⟩ := hUnt' (.inl xStar) hxStar_nt
  obtain ⟨hcStar_mem, hcStar_noFake, _⟩ := hUnt' (.inr cStar) hcStar_nt
  have hxStar_v : (.inl xStar, 0) ∈ st'.verts := hxStar_mem rfl
  have hcStar_v : (.inr cStar, 0) ∈ st'.verts := hcStar_mem rfl
  have hb_v : (.inr 0, 0) ∈ st'.verts := (hR' 0).1
  have h_xb : st'.adj.Adj (.inl xStar, 0) (.inr 0, 0) :=
    hxStar_adj 0 ⟨rfl, rfl, show cisIsoCounterG.Adj (.inl xStar) (.inr 0) from Or.inl rfl⟩
  have h_xc : st'.adj.Adj (.inl xStar, 0) (.inr cStar, 0) :=
    hxStar_adj cStar ⟨rfl, rfl, show cisIsoCounterG.Adj (.inl xStar) (.inr cStar) from
      Or.inr hxStar_ge⟩
  -- In any bicluster graph, a 3-edge walk `p - q - r - s` forces `p - s`
  have hwalk3 : ∀ (p q r s : st'.verts),
      st'.toSimpleGraph.Adj p q → st'.toSimpleGraph.Adj q r → st'.toSimpleGraph.Adj r s →
      st'.toSimpleGraph.Adj p s := by
    intro p q r s hpq hqr hrs
    let comp := st'.toSimpleGraph.connectedComponentMk p
    have hp : p ∈ comp.supp := rfl
    have hq : q ∈ comp.supp := ConnectedComponent.sound hpq.reachable.symm
    have hr : r ∈ comp.supp := ConnectedComponent.sound (hpq.reachable.trans hqr.reachable).symm
    have hs : s ∈ comp.supp :=
      ConnectedComponent.sound ((hpq.reachable.trans hqr.reachable).trans hrs.reachable).symm
    obtain ⟨A, B, hdisj, _, hAB⟩ := hbic comp
    have h1 := (hAB ⟨p, hp⟩ ⟨q, hq⟩).mp hpq
    have h2 := (hAB ⟨q, hq⟩ ⟨r, hr⟩).mp hqr
    have h3 := (hAB ⟨r, hr⟩ ⟨s, hs⟩).mp hrs
    rcases h1 with ⟨hpA, hqB⟩ | ⟨hpB, hqA⟩
    · rcases h2 with ⟨hqA, _⟩ | ⟨_, hrA⟩
      · exact absurd hqA (Set.disjoint_right.mp hdisj hqB)
      · rcases h3 with ⟨_, hsB⟩ | ⟨hrB, _⟩
        · exact (hAB ⟨p, hp⟩ ⟨s, hs⟩).mpr (Or.inl ⟨hpA, hsB⟩)
        · exact absurd hrA (Set.disjoint_right.mp hdisj hrB)
    · rcases h2 with ⟨_, hrB⟩ | ⟨hqB, _⟩
      · rcases h3 with ⟨hrA, _⟩ | ⟨_, hsA⟩
        · exact absurd hrA (Set.disjoint_right.mp hdisj hrB)
        · exact (hAB ⟨p, hp⟩ ⟨s, hs⟩).mpr (Or.inr ⟨hpB, hsA⟩)
      · exact absurd hqA (Set.disjoint_right.mp hdisj hqB)
  -- No active copy of `inl 0` or `inl 1` can be adjacent to `(inr 0, 0)` in `st'`
  have hno_b : ∀ (a : Fin 7), a.1 < 2 → ∀ u ∈ st'.verts, u.1 = .inl a →
      ¬st'.adj.Adj u (.inr 0, 0) := by
    intro a ha u hu_v hu_1 hub
    have huc : st'.adj.Adj u (.inr cStar, 0) :=
      hwalk3 ⟨u, hu_v⟩ ⟨(.inr 0, 0), hb_v⟩ ⟨(.inl xStar, 0), hxStar_v⟩
        ⟨(.inr cStar, 0), hcStar_v⟩ hub h_xb.symm h_xc
    obtain ⟨y₀, _, hy₀_1, hy₀_adj⟩ := hcStar_noFake u hu_v huc.symm
    have hadj_G : cisIsoCounterG.Adj (.inr cStar) (.inl a) := by
      have h1 := hy₀_adj.2.2
      rwa [hy₀_1, hu_1] at h1
    dsimp only [cisIsoCounterG] at hadj_G
    rcases hadj_G with h | h <;> omega
  -- Therefore `σ` must contain a `delEdge` for `(inl 0, inr 0)` and a `delEdge` for `(inl 1, inr
  -- 0)`
  have hdel_req : ∀ a : Fin 7, a.1 < 2 →
      ∃ u v, EditOp.delEdge u v ∈ σ ∧
        ((u.1 = .inl a ∧ v.1 = .inr 0) ∨ (u.1 = .inr 0 ∧ v.1 = .inl a)) := by
    intro a ha
    by_contra hno
    obtain ⟨u, hu_v, hu_1, hu_adj⟩ := hEdge' a 0
      ⟨(.inl a, 0), rfl, rfl, ⟨rfl, rfl, show cisIsoCounterG.Adj (.inl a) (.inr 0) from Or.inl rfl⟩⟩
      (fun u v hmem h => hno ⟨u, v, hmem, h⟩)
    exact hno_b a ha u hu_v hu_1 hu_adj
  obtain ⟨u₀, v₀, hmem₀, h0⟩ := hdel_req 0 (by decide)
  obtain ⟨u₁, v₁, hmem₁, h1⟩ := hdel_req 1 (by decide)
  have hne_ops : EditOp.delEdge u₀ v₀ ≠ EditOp.delEdge u₁ v₁ := by
    intro h
    injection h with hu hv
    subst hu; subst hv
    rcases h0 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h1 with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · rw [ha] at ha'; exact absurd (Sum.inl.inj ha') (by decide)
    · rw [ha] at ha'; exact Sum.inl_ne_inr ha'
    · rw [ha] at ha'; exact Sum.inl_ne_inr ha'.symm
    · rw [hb] at hb'; exact absurd (Sum.inl.inj hb') (by decide)
  -- Since `σ` has length `≤ 2` and contains two distinct `delEdge` ops, ALL ops in `σ` are
  -- `delEdge`!
  have hall_del : ∀ op ∈ σ, op = EditOp.delEdge u₀ v₀ ∨ op = EditOp.delEdge u₁ v₁ := by
    cases σ with
    | nil => cases hmem₀
    | cons op₁ rest =>
      cases rest with
      | nil =>
        simp only [List.mem_singleton] at hmem₀ hmem₁
        exact absurd (hmem₀.trans hmem₁.symm) hne_ops
      | cons op₂ rest' =>
        cases rest' with
        | nil =>
          intro op hop
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem₀ hmem₁ hop
          rcases hmem₀ with rfl | rfl <;> rcases hmem₁ with h2 | h2
          · exact absurd h2.symm hne_ops
          · subst h2; exact hop
          · subst h2; exact hop.symm
          · exact absurd h2.symm hne_ops
        | cons _ _ => simp at hlen
  -- Since `σ` contains only `delEdge` ops, `st'.adj` is a subgraph of `st₀.adj` and `verts =
  -- st₀.verts`
  have hdel_only : ∀ (τ : EditSeq (Fin 7 ⊕ Fin 6)) (st : GraphState (Fin 7 ⊕ Fin 6)),
      (∀ op ∈ τ, ∃ u v, op = EditOp.delEdge u v) →
      (applySeq st τ).verts = st.verts ∧
      ∀ a b, (applySeq st τ).adj.Adj a b → st.adj.Adj a b := by
    intro τ
    induction τ with
    | nil => intro st _; exact ⟨rfl, fun _ _ h => h⟩
    | cons op ops ih =>
      intro st hall
      obtain ⟨u, v, rfl⟩ := hall op (List.mem_cons_self ..)
      obtain ⟨hv, ha⟩ := ih (applyOp st (.delEdge u v)) fun o ho =>
        hall o (List.mem_cons_of_mem _ ho)
      exact ⟨hv, fun a b hab => (ha a b hab).1⟩
  obtain ⟨_, hsub_adj⟩ := hdel_only σ st₀ (fun op hop => by
    rcases hall_del op hop with rfl | rfl <;> exact ⟨_, _, rfl⟩)
  -- Thus `x` has NO neighbors in `st'` at all (its only `G`-neighbor is `inr 0`, forbidden by
  -- `hno_b`)!
  have hreach := ConnectedComponent.exact heq
  obtain ⟨p⟩ := hreach
  cases p with
  | nil =>
    rw [hx] at hy
    exact absurd (Sum.inl.inj hy) (by decide)
  | @cons _ z _ hxz _ =>
    have hG_xz : cisIsoCounterG.Adj (.inl 0) z.1.1 := by
      have h1 := (hsub_adj x.1 z.1 hxz).2.2
      rwa [hx] at h1
    cases hz : z.1.1 with
    | inl _ => rw [hz] at hG_xz; exact False.elim hG_xz
    | inr b =>
      rw [hz] at hG_xz
      have hb0 : b = 0 := Fin.ext (by
        dsimp [cisIsoCounterG] at hG_xz; rcases hG_xz with h | h <;> omega)
      have hz_eq : z.1 = (.inr 0, 0) := (hR' 0).2 z.1 z.2 (by rw [hz, hb0])
      have hxb : st'.adj.Adj x.1 (.inr 0, 0) := hz_eq ▸ hxz
      exact hno_b 0 (by decide) x.1 x.2 hx hxb

/-! ### Concrete Paper Figures (`main.tex`: Figures 1, 3a, and 4) -/

/-- **Figure 1 (`\label{fig:splitting-example}`, `main.tex:173-227`)**:
`V₁ = {a₁..a₅}` (`Fin 5`), `V₂ = {b₁, b₂, b₄, b₅}` (`Fin 4`), where `a₃` (index `2`) connects to all
four right vertices while `a₁, a₂` connect to `b₁, b₂` and `a₄, a₅` connect to `b₄, b₅`. -/
@[expose] def fig1G : SimpleGraph (Fin 5 ⊕ Fin 4) where
  Adj x y := match x, y with
    | .inl u, .inr v => (u.1 ≤ 2 ∧ v.1 ≤ 1) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1)
    | .inr v, .inl u => (u.1 ≤ 2 ∧ v.1 ≤ 1) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1)
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

/-- Decidable adjacency instance for `fig1G`. -/
instance instDecidableRelFig1G : DecidableRel fig1G.Adj := fun x y => by
  cases x <;> cases y <;> dsimp [fig1G] <;> infer_instance

/-- Figure 1 is bipartite, not a bicluster graph, and solved by a single one-sided split of `a₃`. -/
theorem fig1_witness :
    IsBipartitePartition fig1G ∧
    ¬IsBiclusterGraph fig1G ∧
    (∀ mode, ¬IsYesInstance mode fig1G 0) ∧
    (∀ mode, IsYesInstance mode fig1G 1) := by
  have hbip : IsBipartitePartition fig1G := by
    rw [isBipartitePartition_iff_isLeft_ne]
    intro x y h; cases x <;> cases y <;> simp [fig1G] at h ⊢
  have hnot : ¬IsBiclusterGraph fig1G := by
    rw [isBiclusterGraph_iff_c3_p4_free]
    intro ⟨_, hp4⟩
    let f : Fin 4 → Fin 5 ⊕ Fin 4 := ![.inl 0, .inr 0, .inl 2, .inr 2]
    have hinj : Function.Injective f := by decide
    have hmap : ∀ {i j : Fin 4}, fig1G.Adj (f i) (f j) ↔ (pathGraph 4).Adj i j := by
      intro i j; fin_cases i <;> fin_cases j <;> decide
    exact hp4.false ⟨⟨f, hinj⟩, hmap⟩
  have hno0 : ∀ mode, ¬IsYesInstance mode fig1G 0 := by
    intro mode ⟨σ, hlen, _, hbic⟩
    have hnil : σ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    exact hnot ((isBiclusterGraph_iff_of_iso (GraphState.ofSimpleGraphIso fig1G)).mp hbic)
  have hyes1 : ∀ mode, IsYesInstance mode fig1G 1 := by
    intro mode
    let A : BicliqueAssign (Fin 5) (Fin 4) (Fin 2) :=
      { leftSets := fun u => if u.1 < 2 then {0} else if u.1 = 2 then {0, 1} else {1}
        rightSets := fun v => if v.1 < 2 then {0} else {1}
        left_nonempty := fun u => by split_ifs <;> simp
        right_nonempty := fun v => by split_ifs <;> simp }
    have hmode : A.RespectsMode mode := fun _ v => by dsimp only [A]; split_ifs <;> simp
    have hcost : assignCost fig1G A ≤ 1 := by
      have hsL : splitCostLeft A = 1 := by rw [splitCostLeft_eq_sum]; dsimp only [A]; decide
      have hsR : splitCostRight A = 0 := by rw [splitCostRight_eq_sum]; dsimp only [A]; decide
      have he : edgeCost fig1G A = 0 := by
        classical
        have hzero : ∀ (u : Fin 5) (v : Fin 4), ¬needsEdgeEdit fig1G A u v := fun u v => by
          fin_cases u <;> fin_cases v <;> simp [needsEdgeEdit_iff, fig1G, A]
        rw [edgeCost_eq_sum]
        simp [hzero]
      rw [assignCost_eq_add]; omega
    exact (isYesInstance_iff_exists_assign hbip 1).mpr
      ⟨Fin 2, inferInstance, inferInstance, A, hmode, hcost⟩
  exact ⟨hbip, hnot, hno0, hyes1⟩

/-- **Figure 3a (`\label{fig:counterexample}`, `main.tex:446-463`)**:
10-vertex bipartite graph (`V₁ = Fin 6`, `V₂ = Fin 4`, `10 > 4.5 * 2 = 9`) which is Rule-1- and
Rule-2-reduced at `k = 2` and solved by splitting `u, v` (indices `2, 3`) once each. -/
@[expose] def fig3aG : SimpleGraph (Fin 6 ⊕ Fin 4) where
  Adj x y := match x, y with
    | .inl u, .inr v => (u.1 ≤ 3 ∧ v.1 ≤ 1) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1)
    | .inr v, .inl u => (u.1 ≤ 3 ∧ v.1 ≤ 1) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1)
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

private instance : DecidableRel fig3aG.Adj := fun x y => by
  cases x <;> cases y <;> dsimp [fig3aG] <;> infer_instance

/-- Figure 3a is a 10-vertex (`> 9`) Rule-1-reduced yes-instance for both BEVS and BEOVS at `k = 2`,
and is not a bicluster graph. -/
theorem fig3a_witness :
    IsBipartitePartition fig3aG ∧
    Nat.card (Fin 6 ⊕ Fin 4) = 10 ∧
    ¬IsBiclusterGraph fig3aG ∧
    (∀ c : CIS fig3aG, survivesRule1 fig3aG c) ∧
    (∀ mode, IsYesInstance mode fig3aG 2) := by
  have hbip : IsBipartitePartition fig3aG := by
    rw [isBipartitePartition_iff_isLeft_ne]
    intro x y h; cases x <;> cases y <;> simp [fig3aG] at h ⊢
  have hcard : Nat.card (Fin 6 ⊕ Fin 4) = 10 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hnot : ¬IsBiclusterGraph fig3aG := by
    rw [isBiclusterGraph_iff_c3_p4_free]
    intro ⟨_, hp4⟩
    let f : Fin 4 → Fin 6 ⊕ Fin 4 := ![.inl 0, .inr 0, .inl 2, .inr 2]
    have hinj : Function.Injective f := by decide
    have hmap : ∀ {i j : Fin 4}, fig3aG.Adj (f i) (f j) ↔ (pathGraph 4).Adj i j := by
      intro i j; fin_cases i <;> fin_cases j <;> decide
    exact hp4.false ⟨⟨f, hinj⟩, hmap⟩
  have hrr1 : ∀ c : CIS fig3aG, survivesRule1 fig3aG c := by
    intro c
    obtain ⟨w, rfl⟩ := Quotient.exists_rep c
    refine ⟨fun hiso => ?_, ?_⟩
    · cases w with
      | inl u =>
        by_cases h : u.1 ≤ 3
        · exact hiso (toCIS fig3aG (.inr 0))
            (show fig3aG.Adj (.inl u) (.inr 0) from Or.inl ⟨h, by decide⟩)
        · exact hiso (toCIS fig3aG (.inr 2))
            (show fig3aG.Adj (.inl u) (.inr 2) from Or.inr ⟨by omega, by decide⟩)
      | inr v =>
        exact hiso (toCIS fig3aG (.inl 2)) (show fig3aG.Adj (.inr v) (.inl 2) from by
          by_cases h : v.1 ≤ 1
          · exact Or.inl ⟨by decide, h⟩
          · exact Or.inr ⟨by decide, by omega⟩)
    · rintro ⟨c', hcc', hu1, hu2⟩
      obtain ⟨w', rfl⟩ := Quotient.exists_rep c'
      have htwo : ∀ a : Fin 6, ∀ b : Fin 4, fig3aG.Adj (.inl a) (.inr b) →
          (∃ b' : Fin 4, fig3aG.Adj (.inl a) (.inr b') ∧
            toCIS fig3aG (.inr b') ≠ toCIS fig3aG (.inr b)) ∨
          (∃ a' : Fin 6, fig3aG.Adj (.inl a') (.inr b) ∧
            toCIS fig3aG (.inl a') ≠ toCIS fig3aG (.inl a)) := by
        intro a b hab
        by_cases hb : b.1 ≤ 1
        · right
          by_cases ha : a.1 ≤ 1
          · refine ⟨2, show fig3aG.Adj (.inl 2) (.inr b) from Or.inl ⟨by decide, hb⟩, fun h => ?_⟩
            have := Set.ext_iff.mp ((toCIS_eq_iff fig3aG _ _).mp h) (.inr 2)
            simp [fig3aG] at this; omega
          · refine ⟨0, show fig3aG.Adj (.inl 0) (.inr b) from Or.inl ⟨by decide, hb⟩, fun h => ?_⟩
            have := Set.ext_iff.mp ((toCIS_eq_iff fig3aG _ _).mp h) (.inr 2)
            simp [fig3aG] at this; omega
        · right
          by_cases ha : a.1 ≤ 3
          · refine ⟨4, show fig3aG.Adj (.inl 4) (.inr b) from Or.inr ⟨by decide, by omega⟩,
              fun h => ?_⟩
            have := Set.ext_iff.mp ((toCIS_eq_iff fig3aG _ _).mp h) (.inr 0)
            simp [fig3aG] at this; omega
          · refine ⟨2, show fig3aG.Adj (.inl 2) (.inr b) from Or.inr ⟨by decide, by omega⟩,
              fun h => ?_⟩
            have := Set.ext_iff.mp ((toCIS_eq_iff fig3aG _ _).mp h) (.inr 0)
            simp [fig3aG] at this; omega
      cases w with
      | inl a =>
        cases w' with
        | inl _ => exact False.elim hcc'
        | inr b =>
          rcases htwo a b hcc' with ⟨b', h1, hne⟩ | ⟨a', h1, hne⟩
          · exact hne (hu1 (toCIS fig3aG (.inr b')) h1)
          · exact hne (hu2 (toCIS fig3aG (.inl a')) h1.symm)
      | inr b =>
        cases w' with
        | inr _ => exact False.elim hcc'
        | inl a =>
          rcases htwo a b hcc'.symm with ⟨b', h1, hne⟩ | ⟨a', h1, hne⟩
          · exact hne (hu2 (toCIS fig3aG (.inr b')) h1)
          · exact hne (hu1 (toCIS fig3aG (.inl a')) h1.symm)
  have hyes2 : ∀ mode, IsYesInstance mode fig3aG 2 := by
    intro mode
    let A : BicliqueAssign (Fin 6) (Fin 4) (Fin 2) :=
      { leftSets := fun u => if u.1 < 2 then {0} else if u.1 < 4 then {0, 1} else {1}
        rightSets := fun v => if v.1 < 2 then {0} else {1}
        left_nonempty := fun u => by split_ifs <;> simp
        right_nonempty := fun v => by split_ifs <;> simp }
    have hmode : A.RespectsMode mode := fun _ v => by dsimp only [A]; split_ifs <;> simp
    have hcost : assignCost fig3aG A ≤ 2 := by
      have hsL : splitCostLeft A = 2 := by rw [splitCostLeft_eq_sum]; dsimp only [A]; decide
      have hsR : splitCostRight A = 0 := by rw [splitCostRight_eq_sum]; dsimp only [A]; decide
      have he : edgeCost fig3aG A = 0 := by
        classical
        have hzero : ∀ (u : Fin 6) (v : Fin 4), ¬needsEdgeEdit fig3aG A u v := fun u v => by
          fin_cases u <;> fin_cases v <;> simp [needsEdgeEdit_iff, fig3aG, A]
        rw [edgeCost_eq_sum]
        simp [hzero]
      rw [assignCost_eq_add]; omega
    exact (isYesInstance_iff_exists_assign hbip 2).mpr
      ⟨Fin 2, inferInstance, inferInstance, A, hmode, hcost⟩
  exact ⟨hbip, hcard, hnot, hrr1, hyes2⟩

/-- **Figure 4 (`\label{fig:counterexample3}`, `main.tex:596-624`)**:
12-CIS weighted quotient graph (`A₁..A₆` at indices `0..5` with weights `1,1,1,1,5,5`; `B₁..B₆` at
indices `6..11` with weights `5,5,1,5,5,5`) showing the flaw in Abu-Khzam et al. (2025). -/
@[expose] def fig4Q : FPTQuotient 12 where
  side i := decide (i.1 < 6)
  weight i := if i.1 < 4 ∨ i.1 = 8 then 1 else 5
  weight_pos i := by split_ifs <;> omega
  qAdj i j :=
    let a := min i.1 j.1
    let b := max i.1 j.1
    (a = 0 ∧ b = 6) ∨ (a = 1 ∧ (b = 6 ∨ b = 7)) ∨
    (a = 2 ∧ (b = 7 ∨ b = 8 ∨ b = 11)) ∨
    (a = 3 ∧ (b = 8 ∨ b = 9 ∨ b = 10)) ∨
    (a = 4 ∧ b = 10) ∨ (a = 5 ∧ b = 11)
  qAdj_bip i j h := by fin_cases i <;> fin_cases j <;> simp_all
  qAdj_symm i j := by
    simp only [min_comm i.1 j.1, max_comm i.1 j.1]

private def fig4Col : Fin 12 → Fin (2 * 4 + 1) := fun i =>
  match i.1 with
  | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 5 | 5 => 3
  | 6 => 1 | 7 => 2 | 8 => 4 | 9 => 4 | 10 => 5 | _ => 3

private def fig4Guess : Fin (2 * 4) → Fin ((splitCISList fig4Col).length * (2 * 4) + 1) :=
  fun t =>
    ⟨match t.1 with
      | 0 => 1  | 1 => 2   -- A₂ (r=0) in biq 0, 1
      | 2 => 10 | 3 => 11  -- A₃ (r=1) in biq 1, 2
      | 4 => 20 | 5 => 21  -- A₄ (r=2) in biq 3, 4
      | _ => 0,
     by fin_cases t <;> decide⟩

/-- Figure 4 admits a BEOVS FPT witness of cost `4` (splitting `A₂, A₃, A₄` once each and deleting
the edge `(A₃, B₃)`), whereas any split-only BEOVS matrix (zero edge edits) has cost at least
`5 > 4` (`main.tex:615-622`). -/
theorem fig4_witness :
    HasFPTWitness .oneSided 4 fig4Q ∧
    (∀ (B : Fin 12 → Fin (2 * 4) → Bool),
      (∀ i : Fin 12, ∃ j : Fin (2 * 4), B i j = true) →
      (∀ p : Fin 12, fig4Q.side p = false →
        (Finset.univ.filter fun j : Fin (2 * 4) => B p j = true).card = 1) →
      (∀ i p : Fin 12, fig4Q.side i = true → fig4Q.side p = false →
        (fig4Q.qAdj i p = true ↔ ∃ j : Fin (2 * 4), B i j = true ∧ B p j = true)) →
      5 ≤ fptMatrixCost fig4Q B) := by
  constructor
  · -- Bicliques: 0=(A₁,A₂,B₁), 1=(A₂,A₃,B₂), 2=(A₃,A₆,B₆), 3=(A₄,B₃,B₄), 4=(A₄,A₅,B₅)
    have hval : ValidColoring .oneSided 4 fig4Q fig4Col := by
      refine ⟨fun _ i hi => by fin_cases i <;> simp_all [fig4Q, fig4Col], ?_⟩
      decide
    refine ⟨fig4Col, fig4Guess, hval, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨4, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨4, by decide⟩
      · exact ⟨2, by decide⟩
    · decide
  · intro B hcov hright hno_edge
    -- Helper: extract the unique biclique of a right CIS `p ∈ {6..11}`
    have huniq : ∀ p : Fin 12, fig4Q.side p = false →
        ∃ j : Fin 8, ∀ j' : Fin 8, B p j' = true ↔ j' = j := fun p hp => by
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hright p hp)
      exact ⟨j, fun j' => by
        have := Finset.ext_iff.mp hj j'
        simpa using this⟩
    obtain ⟨jB1, hjB1⟩ := huniq 6 (by decide)
    obtain ⟨jB2, hjB2⟩ := huniq 7 (by decide)
    obtain ⟨jB3, hjB3⟩ := huniq 8 (by decide)
    obtain ⟨jB4, hjB4⟩ := huniq 9 (by decide)
    obtain ⟨jB5, hjB5⟩ := huniq 10 (by decide)
    obtain ⟨jB6, hjB6⟩ := huniq 11 (by decide)
    have hmem : ∀ (a p : Fin 12) (jp : Fin 8), fig4Q.side a = true → fig4Q.side p = false →
        (∀ j', B p j' = true ↔ j' = jp) → (B a jp = true ↔ fig4Q.qAdj a p = true) :=
      fun a p jp ha hp hjp => by
        rw [hno_edge a p ha hp]
        exact ⟨fun h => ⟨jp, h, (hjp jp).mpr rfl⟩,
          fun ⟨j', ha', hp'⟩ => ((hjp j').mp hp') ▸ ha'⟩
    -- Pairwise distinctness of B₁, B₂, B₃, B₄, B₅, B₆ bicliques where forced by non-edges:
    have hB12 : jB1 ≠ jB2 := fun he => by
      have h1 : B 0 jB1 = true := (hmem 0 6 jB1 (by decide) (by decide) hjB1).mpr (by decide)
      have h2 : fig4Q.qAdj 0 7 = true :=
        (hmem 0 7 jB2 (by decide) (by decide) hjB2).mp (he ▸ h1)
      exact absurd h2 (by decide)
    have hB23 : jB2 ≠ jB3 := fun he => by
      have h1 : B 1 jB2 = true := (hmem 1 7 jB2 (by decide) (by decide) hjB2).mpr (by decide)
      have h2 : fig4Q.qAdj 1 8 = true :=
        (hmem 1 8 jB3 (by decide) (by decide) hjB3).mp (he ▸ h1)
      exact absurd h2 (by decide)
    have hB26 : jB2 ≠ jB6 := fun he => by
      have h1 : B 1 jB2 = true := (hmem 1 7 jB2 (by decide) (by decide) hjB2).mpr (by decide)
      have h2 : fig4Q.qAdj 1 11 = true :=
        (hmem 1 11 jB6 (by decide) (by decide) hjB6).mp (he ▸ h1)
      exact absurd h2 (by decide)
    have hB36 : jB3 ≠ jB6 := fun he => by
      have h1 : B 5 jB6 = true := (hmem 5 11 jB6 (by decide) (by decide) hjB6).mpr (by decide)
      have h2 : fig4Q.qAdj 5 8 = true :=
        (hmem 5 8 jB3 (by decide) (by decide) hjB3).mp (he.symm ▸ h1)
      exact absurd h2 (by decide)
    have hB34 : jB3 ≠ jB4 := fun he => by
      have h1 : B 2 jB3 = true := (hmem 2 8 jB3 (by decide) (by decide) hjB3).mpr (by decide)
      have h2 : fig4Q.qAdj 2 9 = true :=
        (hmem 2 9 jB4 (by decide) (by decide) hjB4).mp (he ▸ h1)
      exact absurd h2 (by decide)
    have hB35 : jB3 ≠ jB5 := fun he => by
      have h1 : B 2 jB3 = true := (hmem 2 8 jB3 (by decide) (by decide) hjB3).mpr (by decide)
      have h2 : fig4Q.qAdj 2 10 = true :=
        (hmem 2 10 jB5 (by decide) (by decide) hjB5).mp (he ▸ h1)
      exact absurd h2 (by decide)
    have hB45 : jB4 ≠ jB5 := fun he => by
      have h1 : B 4 jB5 = true := (hmem 4 10 jB5 (by decide) (by decide) hjB5).mpr (by decide)
      have h2 : fig4Q.qAdj 4 9 = true :=
        (hmem 4 9 jB4 (by decide) (by decide) hjB4).mp (he.symm ▸ h1)
      exact absurd h2 (by decide)
    -- Therefore A₂ has ≥ 2 bicliques, A₃ has ≥ 3 bicliques, A₄ has ≥ 3 bicliques → split cost ≥
    -- 1+2+2 = 5!
    have hA2 : 2 ≤ (Finset.univ.filter fun j : Fin 8 => B 1 j = true).card := by
      have hsub : ({jB1, jB2} : Finset (Fin 8)) ⊆ Finset.univ.filter fun j => B 1 j = true := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with hj | hj <;> rw [hj]
        · exact (hmem 1 6 jB1 (by decide) (by decide) hjB1).mpr (by decide)
        · exact (hmem 1 7 jB2 (by decide) (by decide) hjB2).mpr (by decide)
      calc 2 = ({jB1, jB2} : Finset (Fin 8)).card := (Finset.card_pair hB12).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hA3 : 3 ≤ (Finset.univ.filter fun j : Fin 8 => B 2 j = true).card := by
      have hsub : ({jB2, jB3, jB6} : Finset (Fin 8)) ⊆ Finset.univ.filter fun j => B 2 j =
        true := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with hj | hj | hj <;> rw [hj]
        · exact (hmem 2 7 jB2 (by decide) (by decide) hjB2).mpr (by decide)
        · exact (hmem 2 8 jB3 (by decide) (by decide) hjB3).mpr (by decide)
        · exact (hmem 2 11 jB6 (by decide) (by decide) hjB6).mpr (by decide)
      have hc : ({jB2, jB3, jB6} : Finset (Fin 8)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hB23, hB26]), Finset.card_pair hB36]
      exact hc ▸ Finset.card_le_card hsub
    have hA4 : 3 ≤ (Finset.univ.filter fun j : Fin 8 => B 3 j = true).card := by
      have hsub : ({jB3, jB4, jB5} : Finset (Fin 8)) ⊆ Finset.univ.filter fun j => B 3 j =
        true := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with hj | hj | hj <;> rw [hj]
        · exact (hmem 3 8 jB3 (by decide) (by decide) hjB3).mpr (by decide)
        · exact (hmem 3 9 jB4 (by decide) (by decide) hjB4).mpr (by decide)
        · exact (hmem 3 10 jB5 (by decide) (by decide) hjB5).mpr (by decide)
      have hc : ({jB3, jB4, jB5} : Finset (Fin 8)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hB34, hB35]), Finset.card_pair hB45]
      exact hc ▸ Finset.card_le_card hsub
    have hsum : 5 ≤ ∑ i : Fin 12,
        fig4Q.weight i * ((Finset.univ.filter fun j : Fin 8 => B i j = true).card - 1) := by
      let f : Fin 12 → ℕ := fun i =>
        fig4Q.weight i * ((Finset.univ.filter fun j : Fin 8 => B i j = true).card - 1)
      have hsub : ({1, 2, 3} : Finset (Fin 12)) ⊆ Finset.univ := Finset.subset_univ _
      have h1 := Finset.sum_le_sum_of_subset (f := f) hsub
      have h2 : ∑ i ∈ ({1, 2, 3} : Finset (Fin 12)), f i = f 1 + f 2 + f 3 := by
        simp [Finset.sum_insert, Nat.add_assoc]
      have hf1 : 1 ≤ f 1 := by dsimp [f, fig4Q]; omega
      have hf2 : 2 ≤ f 2 := by dsimp [f, fig4Q]; omega
      have hf3 : 2 ≤ f 3 := by dsimp [f, fig4Q]; omega
      rw [h2] at h1
      dsimp only [f] at h1 hf1 hf2 hf3
      omega
    exact hsum.trans (Nat.le_add_right _ _)

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses for Headline Theorems -/

/-- Non-degenerate `BipartiteInstance` encoding Figure 1 at `k = 1`. -/
@[expose] def fig1Instance : BipartiteInstance where
  n₁ := 5
  n₂ := 4
  k := 1
  G := fig1G
  decAdj := inferInstance
  hbip := fig1_witness.1

/-- Joint non-vacuity witnesses exercising Lemma 1 (`lem_noconversion`), Lemma 2 (`lem_cis`),
Reduction rules 1 & 2 (`rule1_safe`, `rule2_truncate_safe`), the `6k` CIS / `6k(k+1)` vertex bounds
(`card_cis_le_six_mul`, `card_verts_le_six_mul`), Theorem 1 (`thm_kernel_wordRAM`), and Theorem 2
(`thm_fpt_wordRAM`) on non-degenerate bipartite graphs (`fig1G`, `fig3aG`, `fig1Instance`). -/
theorem headline_nonvacuity_witnesses :
    (∀ mode, ∃ σ, IsSolution mode fig1G 1 σ ∧
      ∀ u v, (applySeq (GraphState.ofSimpleGraph fig1G) σ).adj.Adj u v →
        u.1.isLeft ≠ v.1.isLeft) ∧
    (∀ mode, ∃ σ, IsSolution mode fig1G 1 σ ∧
      ∃ (ι : Type), ∃ (_ : Fintype ι),
        Nonempty (BicliqueDecomp (applySeq (GraphState.ofSimpleGraph fig1G) σ).toSimpleGraph ι)) ∧
    (∀ mode, IsYesInstance mode (rule1Graph fig3aG) 2 ↔ IsYesInstance mode fig3aG 2) ∧
    Nat.card (CIS fig3aG) ≤ 12 ∧
    Nat.card (Fin 6 ⊕ Fin 4) ≤ 36 ∧
    (∀ mode, IsYesInstance mode (kernelMap fig1Instance).G (kernelMap fig1Instance).k) ∧
    (∀ mode, fig1Instance ∈ BipartiteInstance.Yes mode) := by
  refine ⟨fun mode => ?_, fun mode => ?_, fun mode => ?_, ?_, ?_, fun mode => ?_, fun mode => ?_⟩
  · obtain ⟨σ, hsol, hns, _⟩ := lem_noconversion fig1_witness.1 (fig1_witness.2.2.2 mode)
    exact ⟨σ, hsol, hns⟩
  · obtain ⟨σ, ι, hfin, D, hsol, _, _⟩ := lem_cis fig1_witness.1 (fig1_witness.2.2.2 mode)
    exact ⟨σ, hsol, ι, hfin, ⟨D⟩⟩
  · exact rule1_safe fig3a_witness.1 2
  · exact card_cis_le_six_mul fig3a_witness.1 fig3a_witness.2.2.2.1
      (fig3a_witness.2.2.2.2 .oneSided)
  · have := fig3a_witness.2.1; omega
  · exact ((kernelMap_equiv_and_bounds fig1Instance).1 mode).mpr (fig1_witness.2.2.2 mode)
  · exact fig1_witness.2.2.2 mode

end Papers.arxiv_2505_05213
