module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Mikio Kano, Kenta Ozeki,
   "Spanning path-cycle systems with given end-vertices in regular graphs (full version)",
   arXiv:2508.11302 (v1), https://arxiv.org/abs/2508.11302v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11302.Defs
public import Papers.arxiv_2508_11302.FFactor

import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Spanning Path-Cycle Systems in Claw-Free $3$-Edge-Connected Cubic Graphs

This module formalizes the cubic ($3$-regular) existence theorem for spanning path-cycle systems
with given end-vertices (due to Michitaka Furuya and Mikio Kano, *Graphs and Combinatorics* **39**
(2023), #85, and cited in Section 1 of Yoshimi Egawa, Mikio Kano, and Kenta Ozeki, *Spanning
path-cycle systems with given end-vertices in regular graphs (full version)*, `arXiv:2508.11302v1`),
in Lean with standard Lean axioms.

Every finite claw-free $3$-edge-connected $3$-regular graph $G$ admits a spanning path-cycle system
with respect to every even-sized vertex subset $W \subseteq V(G)$ whose vertices have pairwise
extended distance at least $3$ in $G$. When $|V(G)| \le 4$, the graph is either empty or isomorphic
to $K_4$ with $W = \emptyset$ (covered by a Hamiltonian $4$-cycle). When $|V(G)| \ge 5$,
claw-freeness and $3$-edge-connectivity partition $V(G)$ into pairwise disjoint triangles, and an
$f$-factor analysis via Tutte's $f$-factor theorem on lexicographically minimal deficiency violators
$(S, T)$ establishes the existence of a spanning subgraph with degree $1$ on $W$ and degree $2$ on
$V(G) \setminus W$.

We also provide the $K_{1, 3}$-free formulation via `IsStarFree G 3` and instantiate a concrete
non-vacuous intended-domain witness on the $12$-vertex truncated tetrahedron with a nonempty
distance-$3$ terminal pair $W$.

## Main declarations

- `Papers.arxiv_2508_11302.hasSpanningPathCycleSystem_of_isClawFree_three_regular`: existence of a
  spanning path-cycle system in finite claw-free $3$-edge-connected $3$-regular graphs when
  `Even W.ncard` and pairwise distances in `W` are at least `3`.
- `Papers.arxiv_2508_11302.hasSpanningPathCycleSystem_of_isStarFree_three_regular`: equivalent
  formulation under `IsStarFree G 3`.
- `Papers.arxiv_2508_11302.exists_witness_theorem_four`: concrete $12$-vertex truncated
  tetrahedron witness satisfying all hypotheses with nonempty $W$.

## Source correspondence

- Section 1, Theorem 4 (`\label{thm-1}`, Furuya and Kano 2023, lines 88–92 of `arXiv:2508.11302v1`):
  `hasSpanningPathCycleSystem_of_isClawFree_three_regular`,
  `hasSpanningPathCycleSystem_of_isStarFree_three_regular`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_11302

open Function SimpleGraph
open scoped BigOperators

/-! ### 1. Finite Set Cardinality, Weight-Sum, and Degree Helpers -/

private lemma ncard_inter_add_ncard_sdiff_local {α : Type*} [Finite α] (A B : Set α) :
    (A ∩ B).ncard + (A \ B).ncard = A.ncard := by
  have hd : Disjoint (A ∩ B) (A \ B) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), Set.inter_union_sdiff]

private lemma ncard_neighborSet_eq_three {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) (v : V) : (G.neighborSet v).ncard = 3 := by
  rw [G.ncard_neighborSet, hreg v]

private lemma fSum_eq_const_mul_ncard {V : Type*} [Finite V] {g : V → ℕ} {X : Set V} {c : ℕ}
    (hc : ∀ x ∈ X, g x = c) : fSum g X = c * X.ncard :=
  le_antisymm (fSum_le_ncard_mul fun x hx ↦ (hc x hx).le)
    (ncard_mul_le_fSum fun x hx ↦ (hc x hx).ge)

private lemma even_fSum_univ_pathCycleDegree {V : Type*} [Finite V] {W : Set V}
    (hW : Even W.ncard) : Even (fSum (pathCycleDegree W) Set.univ) := by
  rw [← Set.union_compl_self W, fSum_union_disjoint _ disjoint_compl_right,
    fSum_eq_const_mul_ncard (c := 1) fun _ hx ↦ pathCycleDegree_of_mem hx,
    fSum_eq_const_mul_ncard (c := 2) fun _ hx ↦ pathCycleDegree_of_notMem hx, one_mul]
  exact hW.add (even_two_mul _)

/-! ### 2. Small Orders (`Fintype.card V ≤ 4`) -/

private def cycleFourAdj (i j : Fin 4) : Prop := j = i + 1 ∨ i = j + 1

private instance instDecidableRelCycleFourAdj : DecidableRel cycleFourAdj :=
  fun i j ↦ by unfold cycleFourAdj; infer_instance

private def cycleFourGraph : SimpleGraph (Fin 4) where
  Adj := cycleFourAdj
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp [cycleFourAdj] at h⟩

private instance instDecidableRelCycleFourGraph : DecidableRel cycleFourGraph.Adj :=
  instDecidableRelCycleFourAdj

private lemma ncard_neighborSet_cycleFourGraph (i : Fin 4) :
    (cycleFourGraph.neighborSet i).ncard = 2 := by
  rw [cycleFourGraph.ncard_neighborSet]
  revert i; decide

private lemma hasSpanningPathCycleSystem_of_card_le_four
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) {W : Set V} (hW : Even W.ncard)
    (hdist : W.Pairwise fun u v ↦ 3 ≤ G.edist u v)
    (hcard : Fintype.card V ≤ 4) :
    HasSpanningPathCycleSystem G W := by
  by_cases h0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    rw [hasSpanningPathCycleSystem_iff_exists_degree_subgraph]
    exact ⟨⊥, bot_le, fun v ↦ IsEmpty.elim ‹IsEmpty V› v⟩
  · have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero h0
    obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp hpos
    have hv₀_le : 3 ≤ ({v₀}ᶜ : Set V).ncard := by
      rw [← ncard_neighborSet_eq_three hreg v₀]
      exact Set.ncard_le_ncard (fun z hz ↦ hz.ne.symm) (Set.toFinite _)
    have huniv_card : 1 + ({v₀}ᶜ : Set V).ncard = Fintype.card V := by
      have h := ncard_inter_add_ncard_sdiff_local (Set.univ : Set V) {v₀}
      rw [Set.univ_inter, Set.ncard_singleton, Set.ncard_univ, Nat.card_eq_fintype_card,
        ← Set.compl_eq_univ_sdiff] at h
      exact h
    have hcard4 : Fintype.card V = 4 := by omega
    have htop : G = ⊤ := by
      ext u v
      simp only [top_adj]
      refine ⟨Adj.ne, fun huv ↦ ?_⟩
      have hsub : G.neighborSet u ⊆ ({u}ᶜ : Set V) := fun z hz ↦ hz.ne.symm
      have hc_compl : ({u}ᶜ : Set V).ncard = 3 := by
        have h := ncard_inter_add_ncard_sdiff_local (Set.univ : Set V) {u}
        rw [Set.univ_inter, Set.ncard_singleton, Set.ncard_univ, Nat.card_eq_fintype_card,
          ← Set.compl_eq_univ_sdiff, hcard4] at h
        omega
      have heq : G.neighborSet u = ({u}ᶜ : Set V) :=
        Set.eq_of_subset_of_ncard_le hsub
          (by rw [hc_compl, ncard_neighborSet_eq_three hreg u]) (Set.toFinite _)
      have hv_mem : v ∈ ({u}ᶜ : Set V) := huv.symm
      rwa [← heq] at hv_mem
    have hW_sub : W.Subsingleton := fun u hu v hv ↦ by
      by_contra huv
      have hadj : G.Adj u v := by rw [htop]; exact huv
      have hle : (3 : ℕ∞) ≤ 1 := (hdist hu hv huv).trans
        ((G.edist_le hadj.toWalk).trans_eq (by simp))
      exact absurd hle (by decide)
    have hW_empty : W = ∅ := by
      rcases hW_sub.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
      · rfl
      · rw [Set.ncard_singleton] at hW; obtain ⟨k, hk⟩ := hW; omega
    subst hW_empty
    rw [hasSpanningPathCycleSystem_iff_exists_degree_subgraph]
    let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq hcard4
    let F : SimpleGraph V := cycleFourGraph.comap e
    refine ⟨F, htop ▸ le_top, fun v ↦ ?_⟩
    rw [pathCycleDegree_of_notMem (Set.notMem_empty v)]
    have hnbr : F.neighborSet v = e.symm '' cycleFourGraph.neighborSet (e v) := by
      ext w; simp only [mem_neighborSet, F, comap_adj, Set.mem_image]
      exact ⟨fun h ↦ ⟨e w, h, e.symm_apply_apply w⟩, fun ⟨_, hj, hje⟩ ↦ by subst hje; simpa⟩
    rw [hnbr, Set.ncard_image_of_injective _ e.symm.injective,
      ncard_neighborSet_cycleFourGraph (e v)]

/-! ### 3. Unique Triangle Partition for Orders $\ge 5$ -/

private def IsTriangle {V : Type*} (G : SimpleGraph V) (K : Set V) : Prop :=
  K.ncard = 3 ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y

private lemma exists_triangle_mem {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hclaw : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) (v : V) :
    ∃ K : Set V, IsTriangle G K ∧ v ∈ K := by
  have hfree : IsStarFree G 3 := (isStarFree_three_iff_isClawFree G).mpr hclaw
  have hfin := Set.toFinite (G.neighborSet v)
  let s : Finset V := hfin.toFinset
  have hs_coe : (s : Set V) ⊆ G.neighborSet v := by rw [hfin.coe_toFinset]
  have hs_card : 3 ≤ s.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfin, ncard_neighborSet_eq_three hreg v]
  obtain ⟨a, ha, b, hb, hab_ne, hab_adj⟩ :=
    hfree.exists_adj_of_subset_neighborSet (by decide) hs_coe hs_card
  have hva : G.Adj v a := hs_coe ha
  have hvb : G.Adj v b := hs_coe hb
  refine ⟨{v, a, b}, ⟨?_, ?_⟩, by simp⟩
  · rw [Set.ncard_insert_of_notMem (by simp [hva.ne, hvb.ne]), Set.ncard_pair hab_ne]
  · intro x hx y hy hxy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact False.elim (hxy rfl) | exact hva | exact hvb | exact hva.symm |
        exact hvb.symm | exact hab_adj | exact hab_adj.symm

private lemma triangle_unique_at_vertex {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.IsEdgeConnected 3) (hreg : G.IsRegularOfDegree 3)
    (hcard5 : 5 ≤ Fintype.card V) {v : V} {K₁ K₂ : Set V}
    (hK₁ : IsTriangle G K₁) (hv₁ : v ∈ K₁) (hK₂ : IsTriangle G K₂) (hv₂ : v ∈ K₂) :
    K₁ = K₂ := by
  by_contra hne
  have hsub₁ : K₁ \ {v} ⊆ G.neighborSet v := fun x hx ↦ hK₁.2 v hv₁ x hx.1 (Ne.symm hx.2)
  have hsub₂ : K₂ \ {v} ⊆ G.neighborSet v := fun x hx ↦ hK₂.2 v hv₂ x hx.1 (Ne.symm hx.2)
  have hc₁ : (K₁ \ {v}).ncard = 2 := by
    have := ncard_inter_add_ncard_sdiff_local K₁ {v}
    rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hv₁),
      Set.ncard_singleton, hK₁.1] at this; omega
  have hc₂ : (K₂ \ {v}).ncard = 2 := by
    have := ncard_inter_add_ncard_sdiff_local K₂ {v}
    rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hv₂),
      Set.ncard_singleton, hK₂.1] at this; omega
  have hinter_pos : ((K₁ \ {v}) ∩ (K₂ \ {v})).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint (K₁ \ {v}) (K₂ \ {v}) := Set.disjoint_iff_inter_eq_empty.mpr hempty
    have hle := Set.ncard_le_ncard (Set.union_subset hsub₁ hsub₂) (Set.toFinite _)
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hc₁, hc₂,
      ncard_neighborSet_eq_three hreg v] at hle; omega
  obtain ⟨a, ha₁, ha₂⟩ := hinter_pos
  obtain ⟨b₁, hb₁, hab₁_eq⟩ : ∃ b₁, a ≠ b₁ ∧ K₁ \ {v} = {a, b₁} := by
    obtain ⟨x, y, hxy, heq⟩ := Set.ncard_eq_two.mp hc₁
    rw [heq] at ha₁; rcases ha₁ with rfl | rfl
    · exact ⟨y, hxy, heq⟩
    · exact ⟨x, hxy.symm, by rw [heq, Set.pair_comm]⟩
  obtain ⟨b₂, hb₂, hab₂_eq⟩ : ∃ b₂, a ≠ b₂ ∧ K₂ \ {v} = {a, b₂} := by
    obtain ⟨x, y, hxy, heq⟩ := Set.ncard_eq_two.mp hc₂
    rw [heq] at ha₂; rcases ha₂ with rfl | rfl
    · exact ⟨y, hxy, heq⟩
    · exact ⟨x, hxy.symm, by rw [heq, Set.pair_comm]⟩
  have hb_ne : b₁ ≠ b₂ := fun h ↦ hne <| by
    rw [← Set.insert_sdiff_self_of_mem hv₁, ← Set.insert_sdiff_self_of_mem hv₂, hab₁_eq, hab₂_eq, h]
  have hb₁_mem : b₁ ∈ K₁ \ {v} := by rw [hab₁_eq]; simp
  have hb₂_mem : b₂ ∈ K₂ \ {v} := by rw [hab₂_eq]; simp
  have hva : G.Adj v a := hsub₁ ha₁
  have hvb₁ : G.Adj v b₁ := hsub₁ hb₁_mem
  have hvb₂ : G.Adj v b₂ := hsub₂ hb₂_mem
  have hab₁ : G.Adj a b₁ := hK₁.2 a ha₁.1 b₁ hb₁_mem.1 hb₁
  have hab₂ : G.Adj a b₂ := hK₂.2 a ha₂.1 b₂ hb₂_mem.1 hb₂
  let Q : Set V := {v, a, b₁, b₂}
  have hQ_card : Q.ncard = 4 := by
    have h1 : ({a, b₁, b₂} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hb₁, hb₂]), Set.ncard_pair hb_ne]
    rw [show Q = insert v {a, b₁, b₂} from rfl,
      Set.ncard_insert_of_notMem (by simp [hva.ne, hvb₁.ne, hvb₂.ne]), h1]
  have hQc_nonempty : Qᶜ.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    rw [hempty, Set.ncard_univ, Nat.card_eq_fintype_card] at hQ_card; omega
  have hzero : ∀ x : V, ∀ y₁ y₂ y₃ : V, y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      G.Adj x y₁ → G.Adj x y₂ → G.Adj x y₃ →
      y₁ ∈ Q → y₂ ∈ Q → y₃ ∈ Q → (G.neighborSet x ∩ Qᶜ).ncard = 0 := by
    intro x y₁ y₂ y₃ h12 h13 h23 hx1 hx2 hx3 hy1 hy2 hy3
    have hsubQ : ({y₁, y₂, y₃} : Set V) ⊆ G.neighborSet x := by
      rintro z (rfl | rfl | rfl) <;> assumption
    have hc3 : ({y₁, y₂, y₃} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]
    have heq : G.neighborSet x = {y₁, y₂, y₃} :=
      (Set.eq_of_subset_of_ncard_le hsubQ
        (by rw [hc3, ncard_neighborSet_eq_three hreg x]) (Set.toFinite _)).symm
    suffices G.neighborSet x ∩ Qᶜ = ∅ by rw [this, Set.ncard_empty]
    ext z; simp only [heq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl | rfl) hnot <;> exact hnot ‹_›
  have hnv : (G.neighborSet v ∩ Qᶜ).ncard = 0 :=
    hzero v a b₁ b₂ hb₁ hb₂ hb_ne hva hvb₁ hvb₂ (by simp [Q]) (by simp [Q]) (by simp [Q])
  have hna : (G.neighborSet a ∩ Qᶜ).ncard = 0 :=
    hzero a v b₁ b₂ hvb₁.ne hvb₂.ne hb_ne hva.symm hab₁ hab₂
      (by simp [Q]) (by simp [Q]) (by simp [Q])
  have hle1 : ∀ b ∈ ({b₁, b₂} : Set V), G.Adj v b → G.Adj a b →
      (G.neighborSet b ∩ Qᶜ).ncard ≤ 1 := by
    intro b _ hvb hab
    have h2 : 2 ≤ (G.neighborSet b ∩ Q).ncard := by
      rw [← Set.ncard_pair hva.ne]
      exact Set.ncard_le_ncard
        (by rintro z (rfl | rfl) <;> [exact ⟨hvb.symm, by simp [Q]⟩; exact ⟨hab.symm, by simp [Q]⟩])
        (Set.toFinite _)
    have hsum := ncard_inter_add_ncard_sdiff_local (G.neighborSet b) Q
    rw [ncard_neighborSet_eq_three hreg b] at hsum
    change (G.neighborSet b ∩ Q).ncard + (G.neighborSet b ∩ Qᶜ).ncard = 3 at hsum; omega
  have hnb₁ : (G.neighborSet b₁ ∩ Qᶜ).ncard ≤ 1 := hle1 b₁ (by simp) hvb₁ hab₁
  have hnb₂ : (G.neighborSet b₂ ∩ Qᶜ).ncard ≤ 1 := hle1 b₂ (by simp) hvb₂ hab₂
  have hcut_ge : 3 ≤ edgeCountBetween G Q Qᶜ :=
    le_edgeCountBetween_compl_of_isEdgeConnected (k := 3) hconn ⟨v, by simp [Q]⟩ hQc_nonempty
  have hcut_le : edgeCountBetween G Q Qᶜ ≤ 2 := by
    have hdisj : Disjoint ({v, a} : Set V) ({b₁, b₂} : Set V) := by
      simp [Set.disjoint_left, hvb₁.ne, hvb₂.ne, hb₁, hb₂]
    have hQ_u : Q = ({v, a} : Set V) ∪ {b₁, b₂} := by
      ext z; simp only [Q, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have h1 := edgeCountBetween_union_left G hdisj (by rw [← hQ_u]; exact disjoint_compl_right)
    rw [← hQ_u] at h1
    have hva_0 : edgeCountBetween G {v, a} Qᶜ = 0 := by
      rw [edgeCountBetween_eq_sum_ncard G
        (disjoint_compl_right.mono_left (by rw [hQ_u]; exact Set.subset_union_left)), ← fSum_def]
      exact Nat.le_zero.mp <| (fSum_le_ncard_mul (c := 0) fun z hz ↦ by
        rcases hz with rfl | rfl <;> [exact hnv.le; exact hna.le]).trans_eq (Nat.zero_mul _)
    have hb_le2 : edgeCountBetween G {b₁, b₂} Qᶜ ≤ 2 := by
      rw [edgeCountBetween_eq_sum_ncard G
        (disjoint_compl_right.mono_left (by rw [hQ_u]; exact Set.subset_union_right)), ← fSum_def]
      exact (fSum_le_ncard_mul (c := 1) fun z hz ↦ by
        rcases hz with rfl | rfl <;> assumption).trans_eq (by rw [one_mul, Set.ncard_pair hb_ne])
    omega
  omega

private noncomputable def triOf {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hclaw : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) (v : V) : Set V :=
  (exists_triangle_mem hclaw hreg v).choose

private lemma isTriangle_triOf {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hclaw : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) (v : V) :
    IsTriangle G (triOf hclaw hreg v) :=
  (exists_triangle_mem hclaw hreg v).choose_spec.1

private lemma mem_triOf_self {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hclaw : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) (v : V) :
    v ∈ triOf hclaw hreg v :=
  (exists_triangle_mem hclaw hreg v).choose_spec.2

private lemma triOf_eq_of_mem {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hclaw : G.IsClawFree) (hconn : G.IsEdgeConnected 3) (hreg : G.IsRegularOfDegree 3)
    (hcard5 : 5 ≤ Fintype.card V) {u v : V} (hu : u ∈ triOf hclaw hreg v) :
    triOf hclaw hreg u = triOf hclaw hreg v :=
  triangle_unique_at_vertex hconn hreg hcard5
    (isTriangle_triOf hclaw hreg u) (mem_triOf_self hclaw hreg u)
    (isTriangle_triOf hclaw hreg v) hu

private lemma exists_other_two_of_triOf {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hclaw : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) (v : V) :
    ∃ a b : V, a ≠ b ∧ v ≠ a ∧ v ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧
      triOf hclaw hreg v = {v, a, b} := by
  have hK := isTriangle_triOf hclaw hreg v
  have hv := mem_triOf_self hclaw hreg v
  have hc2 : (triOf hclaw hreg v \ {v}).ncard = 2 := by
    have := ncard_inter_add_ncard_sdiff_local (triOf hclaw hreg v) {v}
    rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hv),
      Set.ncard_singleton, hK.1] at this; omega
  obtain ⟨a, b, hab, heq⟩ := Set.ncard_eq_two.mp hc2
  have ha : a ∈ triOf hclaw hreg v \ {v} := by rw [heq]; simp
  have hb : b ∈ triOf hclaw hreg v \ {v} := by rw [heq]; simp
  exact ⟨a, b, hab, Ne.symm ha.2, Ne.symm hb.2,
    hK.2 v hv a ha.1 (Ne.symm ha.2), hK.2 v hv b hb.1 (Ne.symm hb.2),
    hK.2 a ha.1 b hb.1 hab, by rw [← Set.insert_sdiff_self_of_mem hv, heq]⟩

/-! ### 4. Minimal Tutte Violator Analysis for Orders $\ge 5$ -/

private abbrev CompType {V : Type*} (G : SimpleGraph V) (S T : Set V) :=
  ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe.ConnectedComponent

private abbrev compSupp {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (D : CompType G S T) : Set V :=
  Subtype.val '' D.supp

private lemma delAdj_iff {V : Type*} {G : SimpleGraph V} {U : Set V}
    {a b : ((⊤ : G.Subgraph).deleteVerts U).verts} :
    ((⊤ : G.Subgraph).deleteVerts U).coe.Adj a b ↔ G.Adj a.1 b.1 := by
  change ((⊤ : G.Subgraph).deleteVerts U).Adj a.1 b.1 ↔ G.Adj a.1 b.1
  rw [Subgraph.deleteVerts_adj]
  exact ⟨fun ⟨_, _, _, _, h⟩ ↦ h, fun h ↦ ⟨Set.mem_univ _, a.2.2, Set.mem_univ _, b.2.2, h⟩⟩

private def adjOddSet {V : Type*} (G : SimpleGraph V) (f : V → ℕ) (S T : Set V) (v : V) :
    Set (CompType G S T) :=
  {D : CompType G S T | IsFOddComponent G f T D ∧
    ∃ z : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).verts, z ∈ D.supp ∧ G.Adj v z.1}

private def oddUnion {V : Type*} (G : SimpleGraph V) (f : V → ℕ) (S T : Set V) : Set V :=
  ⋃ D ∈ {D : CompType G S T | IsFOddComponent G f T D}, compSupp D

private lemma mem_oddUnion_iff {V : Type*} {G : SimpleGraph V} {f : V → ℕ} {S T : Set V} {u : V} :
    u ∈ oddUnion G f S T ↔ ∃ D : CompType G S T, IsFOddComponent G f T D ∧ u ∈ compSupp D := by
  simp [oddUnion]

private lemma disjoint_oddUnion_left {V : Type*} (G : SimpleGraph V) (f : V → ℕ) (S T : Set V) :
    Disjoint (oddUnion G f S T) (S ∪ T) := by
  rw [Set.disjoint_left]
  intro u hu hST
  obtain ⟨D, _, huD⟩ := mem_oddUnion_iff.mp hu
  exact Set.disjoint_left.mp (disjoint_image_supp D) huD hST

private lemma oddUnion_subset_compl {V : Type*} (G : SimpleGraph V) (f : V → ℕ) (S T : Set V) :
    oddUnion G f S T ⊆ (S ∪ T)ᶜ :=
  fun _ hu hST ↦ Set.disjoint_left.mp (disjoint_oddUnion_left G f S T) hu hST

private lemma same_comp_of_adj {V : Type*} {G : SimpleGraph V} {S T : Set V}
    {D : CompType G S T} {u v : V} (hu : u ∈ compSupp D)
    (hv : v ∉ S ∪ T) (hadj : G.Adj u v) : v ∈ compSupp D := by
  obtain ⟨vu, hvuD, rfl⟩ := hu
  let vv : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).verts := ⟨v, ⟨Set.mem_univ v, hv⟩⟩
  have hadj' := (delAdj_iff (a := vu) (b := vv)).mpr hadj
  exact ⟨vv, (ConnectedComponent.mem_supp_iff _ _).mpr
    ((ConnectedComponent.sound hadj'.reachable).symm.trans
      ((ConnectedComponent.mem_supp_iff _ _).mp hvuD)), rfl⟩

private lemma ncard_inter_comp_le_one_of_ncard_adjOdd_eq
    {V : Type*} [Finite V] {G : SimpleGraph V} {f : V → ℕ} {S T : Set V} {v : V}
    (heq_card : (adjOddSet G f S T v).ncard = (G.neighborSet v \ (S ∪ T)).ncard) :
    (G.neighborSet v \ (S ∪ T) ⊆ oddUnion G f S T) ∧
      ∀ D : CompType G S T, (G.neighborSet v ∩ compSupp D).ncard ≤ 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let CType := CompType G S T
  have : Finite CType := Finite.of_surjective _ Quot.mk_surjective
  have : Fintype CType := Fintype.ofFinite CType
  let N := G.neighborSet v \ (S ∪ T)
  let A := adjOddSet G f S T v
  let compOf : N → CType := fun z ↦
    ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe.connectedComponentMk ⟨z.1, ⟨Set.mem_univ _, z.2.2⟩⟩
  have hmem_supp : ∀ z : N,
      (⟨z.1, ⟨Set.mem_univ _, z.2.2⟩⟩ : ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).verts) ∈
        (compOf z).supp :=
    fun _ ↦ (ConnectedComponent.mem_supp_iff _ _).mpr rfl
  have hA_sub_range : A ⊆ Set.range compOf := by
    rintro D ⟨_, ⟨w, hwD, hadj⟩⟩
    let z : N := ⟨w.1, hadj, w.2.2⟩
    refine ⟨z, ?_⟩
    have hw_eq : (⟨z.1, ⟨Set.mem_univ _, z.2.2⟩⟩ :
        ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).verts) = w := Subtype.ext rfl
    dsimp [compOf]; rw [hw_eq]; exact (ConnectedComponent.mem_supp_iff D w).mp hwD
  have hrange_le : (Set.range compOf).ncard ≤ N.ncard := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_coe_set_eq])
  have hA_eq_range : A = Set.range compOf :=
    Set.eq_of_subset_of_ncard_le hA_sub_range (heq_card ▸ hrange_le) (Set.toFinite _)
  have hsub_odd : N ⊆ oddUnion G f S T := fun u hu ↦ by
    let z : N := ⟨u, hu⟩
    have hD_in_A : compOf z ∈ A := hA_eq_range ▸ ⟨z, rfl⟩
    exact mem_oddUnion_iff.mpr ⟨compOf z, hD_in_A.1, ⟨_, hmem_supp z, rfl⟩⟩
  have hinj : Injective compOf := by
    let g : N → A := fun z ↦ ⟨compOf z, hA_eq_range ▸ ⟨z, rfl⟩⟩
    have hg_surj : Surjective g := fun ⟨D, hDA⟩ ↦ by
      obtain ⟨z, rfl⟩ : D ∈ Set.range compOf := hA_eq_range ▸ hDA
      exact ⟨z, rfl⟩
    have hcard_eq : Fintype.card N = Fintype.card A := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        Nat.card_coe_set_eq, heq_card]
    have hg_inj : Injective g :=
      ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, hcard_eq⟩).1
    exact fun _ _ h12 ↦ hg_inj (Subtype.ext h12)
  refine ⟨hsub_odd, fun D ↦ ?_⟩
  have hsub_ss : (G.neighborSet v ∩ compSupp D).Subsingleton := fun u₁ hu₁ u₂ hu₂ ↦ by
    have hu₁_not : u₁ ∉ S ∪ T := fun h ↦ Set.disjoint_left.mp (disjoint_image_supp D) hu₁.2 h
    have hu₂_not : u₂ ∉ S ∪ T := fun h ↦ Set.disjoint_left.mp (disjoint_image_supp D) hu₂.2 h
    let z₁ : N := ⟨u₁, hu₁.1, hu₁_not⟩
    let z₂ : N := ⟨u₂, hu₂.1, hu₂_not⟩
    have hc₁ : compOf z₁ = D := by
      obtain ⟨w₁, hw₁, hwu₁⟩ := hu₁.2
      have heq : (⟨z₁.1, ⟨Set.mem_univ _, z₁.2.2⟩⟩ :
          ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).verts) = w₁ := Subtype.ext hwu₁.symm
      dsimp [compOf]; rw [heq]; exact (ConnectedComponent.mem_supp_iff D w₁).mp hw₁
    have hc₂ : compOf z₂ = D := by
      obtain ⟨w₂, hw₂, hwu₂⟩ := hu₂.2
      have heq : (⟨z₂.1, ⟨Set.mem_univ _, z₂.2.2⟩⟩ :
          ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).verts) = w₂ := Subtype.ext hwu₂.symm
      dsimp [compOf]; rw [heq]; exact (ConnectedComponent.mem_supp_iff D w₂).mp hw₂
    exact congrArg Subtype.val (hinj (hc₁.trans hc₂.symm))
  rcases hsub_ss.eq_empty_or_singleton with h0 | ⟨x, hx⟩ <;> [simp [h0]; simp [hx]]

private lemma oddFComponentsCard_empty_empty_eq_zero
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.IsEdgeConnected 3) {W : Set V} (hW : Even W.ncard)
    (hpos : 0 < Fintype.card V) :
    oddFComponentsCard G (pathCycleDegree W) ∅ ∅ = 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp hpos
  have hG_conn : G.Connected :=
    ⟨fun u v ↦ (isEdgeConnected_iff.mp hconn (s := ∅) (by simp) u v).mono (G.deleteEdges_le ∅)⟩
  rw [oddFComponentsCard_def]
  suffices hempty :
      {D : CompType G ∅ ∅ | IsFOddComponent G (pathCycleDegree W) (S := ∅) ∅ D} = ∅ by
    rw [hempty, Set.ncard_empty]
  ext D
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hodd
  rw [isFOddComponent_iff, edgeCountBetween_empty_right, add_zero] at hodd
  have hnot_mem : ∀ x : V, x ∉ (∅ ∪ ∅ : Set V) := by simp
  have hsupp_univ : Subtype.val '' D.supp = Set.univ := by
    obtain ⟨w₀, hw₀⟩ := D.nonempty_supp
    ext x; simp only [Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨p⟩ := hG_conn.preconnected w₀.1 x
    have hwalk : ∀ {a b : V}, G.Walk a b →
        ((⊤ : G.Subgraph).deleteVerts (∅ ∪ ∅ : Set V)).coe.Reachable
          ⟨a, ⟨Set.mem_univ a, hnot_mem a⟩⟩ ⟨b, ⟨Set.mem_univ b, hnot_mem b⟩⟩ := by
      intro a b q; induction q with
      | nil => exact Reachable.rfl
      | cons hadj _ ih =>
        exact ((delAdj_iff (U := ∅ ∪ ∅)).mpr hadj).reachable.trans ih
    have hw₀_eq : (⟨w₀.1, ⟨Set.mem_univ w₀.1, hnot_mem w₀.1⟩⟩ :
        ((⊤ : G.Subgraph).deleteVerts (∅ ∪ ∅ : Set V)).verts) = w₀ := Subtype.ext rfl
    have hreach := hw₀_eq ▸ hwalk p
    exact ⟨⟨x, ⟨Set.mem_univ x, hnot_mem x⟩⟩, (ConnectedComponent.mem_supp_iff _ _).mpr
      ((ConnectedComponent.sound hreach).symm.trans
        ((ConnectedComponent.mem_supp_iff D w₀).mp hw₀)), rfl⟩
  rw [hsupp_univ] at hodd
  exact Nat.not_odd_iff_even.mpr (even_fSum_univ_pathCycleDegree hW) hodd

private lemma oddFComponentsCard_le_when_one_empty
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.IsEdgeConnected 3) (hreg : G.IsRegularOfDegree 3)
    (f : V → ℕ) {S T : Set V} (hU : (S ∪ T).Nonempty) :
    3 * oddFComponentsCard G f S T ≤ 3 * (S ∪ T).ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let CType := CompType G S T
  have : Finite CType := Finite.of_surjective _ Quot.mk_surjective
  have : Fintype CType := Fintype.ofFinite CType
  let OddSet : Set CType := {D : CType | IsFOddComponent G f T D}
  have h1 : 3 * oddFComponentsCard G f S T ≤ ∑ D ∈ OddSet.toFinset,
      edgeCountBetween G (compSupp D) (S ∪ T) := by
    rw [oddFComponentsCard_def]
    change 3 * OddSet.ncard ≤ _
    rw [Set.ncard_eq_toFinset_card', mul_comm]
    exact Finset.card_nsmul_le_sum OddSet.toFinset _ 3 fun D _ ↦
      le_edgeCountBetween_image_supp_of_isEdgeConnected hconn hU D
  have h2 : ∑ D ∈ OddSet.toFinset, edgeCountBetween G (compSupp D) (S ∪ T) ≤
      ∑ D : CType, edgeCountBetween G (compSupp D) (S ∪ T) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have h3 : ∑ D : CType, edgeCountBetween G (compSupp D) (S ∪ T) =
      edgeCountBetween G (S ∪ T)ᶜ (S ∪ T) := by
    rw [← finsum_eq_sum_of_fintype,
      ← edgeCountBetween_iUnion_left G (pairwise_disjoint_image_supp G (S ∪ T))
        (fun D ↦ disjoint_image_supp D),
      iUnion_image_supp_eq_compl]
  have h4 : edgeCountBetween G (S ∪ T)ᶜ (S ∪ T) ≤ 3 * (S ∪ T).ncard := by
    rw [edgeCountBetween_comm, edgeCountBetween_eq_sum_ncard G disjoint_compl_right, ← fSum_def]
    exact fSum_le_ncard_mul fun u _ ↦
      (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans_eq
        (ncard_neighborSet_eq_three hreg u)
  omega

private lemma exists_lex_minimal_violator
    {V : Type*} [Finite V] {G : SimpleGraph V} {f : V → ℕ} (hnot : ¬ G.HasGFFactor f f) :
    ∃ S T : Set V,
      Disjoint S T ∧
      tutteDeficiency G f S T < 0 ∧
      (∀ S' T' : Set V, Disjoint S' T' → T'.ncard < T.ncard → 0 ≤ tutteDeficiency G f S' T') ∧
      (∀ S' : Set V, Disjoint S' T → S'.ncard < S.ncard → 0 ≤ tutteDeficiency G f S' T) := by
  classical
  rw [hasFFactor_iff_forall_disjoint_tutteDeficiency_nonneg] at hnot
  push Not at hnot
  obtain ⟨S₀, T₀, hST₀, hneg₀⟩ := hnot
  let P_T : ℕ → Prop := fun k ↦
    ∃ S T : Set V, Disjoint S T ∧ T.ncard = k ∧ tutteDeficiency G f S T < 0
  have hex_T : ∃ k, P_T k := ⟨T₀.ncard, S₀, T₀, hST₀, rfl, hneg₀⟩
  let kT := Nat.find hex_T
  obtain ⟨S₁, T₁, hST₁, hT₁_card, hneg₁⟩ := Nat.find_spec hex_T
  let P_S : ℕ → Prop := fun m ↦ ∃ S T : Set V,
    Disjoint S T ∧ T.ncard = kT ∧ S.ncard = m ∧ tutteDeficiency G f S T < 0
  have hex_S : ∃ m, P_S m := ⟨S₁.ncard, S₁, T₁, hST₁, hT₁_card, rfl, hneg₁⟩
  obtain ⟨S, T, hST, hT_card, _, hneg⟩ := Nat.find_spec hex_S
  refine ⟨S, T, hST, hneg, ?_, ?_⟩
  · intro S' T' hST' hlt; by_contra! hlt0
    have := Nat.find_min' hex_T ⟨S', T', hST', rfl, hlt0⟩; omega
  · intro S' hS'T hlt; by_contra! hlt0
    have := Nat.find_min' hex_S ⟨S', T, hS'T, hT_card, rfl, hlt0⟩; omega

private lemma sum_oddFComponents_eq_edgeCountBetween_oddUnion
    {V : Type*} [Finite V] (G : SimpleGraph V) (f : V → ℕ) (S T Y : Set V)
    [Fintype (CompType G S T)] [DecidablePred (IsFOddComponent G f (S := S) T)]
    (hY : Disjoint (oddUnion G f S T) Y) :
    (∑ D : CompType G S T,
        if IsFOddComponent G f T D then edgeCountBetween G (compSupp D) Y else 0) =
      edgeCountBetween G (oddUnion G f S T) Y := by
  let OddSub := {D : CompType G S T // IsFOddComponent G f T D}
  have : Fintype OddSub := Fintype.ofFinite OddSub
  have heq_union : oddUnion G f S T = ⋃ d : OddSub, compSupp d.1 := by
    ext x; simp [oddUnion, OddSub]
  have hpw : Pairwise (Disjoint on fun d : OddSub ↦ compSupp d.1) :=
    fun _ _ hne ↦ pairwise_disjoint_image_supp G (S ∪ T) (fun h ↦ hne (Subtype.ext h))
  have hdisjY : ∀ d : OddSub, Disjoint (compSupp d.1) Y := fun d ↦
    hY.mono_left (by rw [heq_union]; exact Set.subset_iUnion (fun x : OddSub ↦ compSupp x.1) d)
  rw [heq_union, edgeCountBetween_iUnion_left G hpw hdisjY, finsum_eq_sum_of_fintype,
    ← Finset.sum_filter]
  exact (Finset.sum_bij (fun (d : OddSub) _ ↦ d.1)
    (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun D hD ↦ ⟨⟨D, (Finset.mem_filter.mp hD).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma comp_card_le_two_of_deg_le_one
    {V : Type*} [Finite V] {G : SimpleGraph V} {S T : Set V}
    (D : CompType G S T)
    (hdeg_le1 : ∀ z ∈ compSupp D, (G.neighborSet z ∩ compSupp D).ncard ≤ 1) :
    (compSupp D).ncard ≤ 2 := by
  by_contra! hgt2
  obtain ⟨w₀, hw₀D⟩ := D.nonempty_supp
  let z₀ : V := w₀.1
  have hz₀X : z₀ ∈ compSupp D := ⟨w₀, hw₀D, rfl⟩
  have hex_other : (compSupp D \ {z₀}).Nonempty := by
    have := ncard_inter_add_ncard_sdiff_local (compSupp D) {z₀}
    rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hz₀X),
      Set.ncard_singleton] at this
    exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨_, ⟨w₁, hw₁D, rfl⟩, hx₁_ne⟩ := hex_other
  obtain ⟨p⟩ := ConnectedComponent.exact (((ConnectedComponent.mem_supp_iff D w₀).mp hw₀D).trans
    ((ConnectedComponent.mem_supp_iff D w₁).mp hw₁D).symm)
  have hnotnil : ¬ p.Nil := Walk.not_nil_of_ne (fun h ↦ hx₁_ne (congrArg Subtype.val h).symm)
  let w₂ := p.snd
  have hadj_02 := p.adj_snd hnotnil
  have hw₂D : w₂ ∈ D.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
    ((ConnectedComponent.sound hadj_02.reachable).symm.trans
      ((ConnectedComponent.mem_supp_iff D w₀).mp hw₀D))
  let z₂ : V := w₂.1
  have hz₂X : z₂ ∈ compSupp D := ⟨w₂, hw₂D, rfl⟩
  have hadjG_02 : G.Adj z₀ z₂ := delAdj_iff.mp hadj_02
  have hex_third : (compSupp D \ {z₀, z₂}).Nonempty := by
    have hpair_sub : ({z₀, z₂} : Set V) ⊆ compSupp D := by rintro w (rfl | rfl) <;> assumption
    have := ncard_inter_add_ncard_sdiff_local (compSupp D) {z₀, z₂}
    rw [Set.inter_eq_self_of_subset_right hpair_sub, Set.ncard_pair hadjG_02.ne] at this
    exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨_, ⟨w₃, hw₃D, rfl⟩, hz₃_not⟩ := hex_third
  obtain ⟨q⟩ := ConnectedComponent.exact (((ConnectedComponent.mem_supp_iff D w₀).mp hw₀D).trans
    ((ConnectedComponent.mem_supp_iff D w₃).mp hw₃D).symm)
  let PairSet : Set ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).verts :=
    {w | w.1 ∈ ({z₀, z₂} : Set V)}
  obtain ⟨d, _, hd1, hd2⟩ := q.exists_boundary_dart PairSet (Or.inl rfl) hz₃_not
  have hd_adjG : G.Adj d.fst.1 d.snd.1 := delAdj_iff.mp d.adj
  have hd1_X : d.fst.1 ∈ compSupp D := by rcases hd1 with h | h <;> [exact h ▸ hz₀X; exact h ▸ hz₂X]
  have hd2_X : d.snd.1 ∈ compSupp D := same_comp_of_adj hd1_X d.snd.2.2 hd_adjG
  rcases hd1 with hfst0 | hfst2
  · have hne23 : z₂ ≠ d.snd.1 := fun h ↦ hd2 (Or.inr h.symm)
    have h2_le : 2 ≤ (G.neighborSet z₀ ∩ compSupp D).ncard := by
      rw [← Set.ncard_pair hne23]
      exact Set.ncard_le_ncard
        (by rintro w (rfl | rfl) <;> [exact ⟨hadjG_02, hz₂X⟩; exact ⟨hfst0 ▸ hd_adjG, hd2_X⟩])
        (Set.toFinite _)
    have := hdeg_le1 z₀ hz₀X; omega
  · have hne03 : z₀ ≠ d.snd.1 := fun h ↦ hd2 (Or.inl h.symm)
    have h2_le : 2 ≤ (G.neighborSet z₂ ∩ compSupp D).ncard := by
      rw [← Set.ncard_pair hne03]
      exact Set.ncard_le_ncard
        (by rintro w (rfl | rfl) <;> [exact ⟨hadjG_02.symm, hz₀X⟩; exact ⟨hfst2 ▸ hd_adjG, hd2_X⟩])
        (Set.toFinite _)
    have := hdeg_le1 z₂ hz₂X; omega

private lemma hasSpanningPathCycleSystem_of_five_le_card
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hclaw : G.IsClawFree) (hconn : G.IsEdgeConnected 3) (hreg : G.IsRegularOfDegree 3)
    {W : Set V} (hW : Even W.ncard)
    (hdist : W.Pairwise fun u v ↦ 3 ≤ G.edist u v)
    (hcard5 : 5 ≤ Fintype.card V) :
    HasSpanningPathCycleSystem G W := by
  classical
  have hneib : ∀ v : V, (G.neighborSet v ∩ W).ncard ≤ 1 :=
    ncard_neighborSet_inter_le_one_of_pairwise_edist_ge_three hdist
  let f : V → ℕ := pathCycleDegree W
  suffices hG : G.HasGFFactor f f by
    obtain ⟨F, hFG, hFdeg⟩ := hG
    exact (hasSpanningPathCycleSystem_iff_exists_degree_subgraph G W).mpr
      ⟨F, hFG, fun v ↦ le_antisymm (hFdeg v).2 (hFdeg v).1⟩
  by_contra hnot
  obtain ⟨S, T, hST, hneg, hminT, hminS⟩ := exists_lex_minimal_violator hnot
  have heven_univ : Even (fSum f Set.univ) := even_fSum_univ_pathCycleDegree hW
  have hdef_le_neg2 : tutteDeficiency G f S T ≤ -2 := by
    obtain ⟨k, hk⟩ := heven_univ
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (tutteDeficiency_modEq_two G f hST)
    omega
  have hUT_nonempty : (S ∪ T).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.union_empty_iff] at hempty
    obtain ⟨rfl, rfl⟩ := hempty
    rw [tutteDeficiency_empty_empty,
      oddFComponentsCard_empty_empty_eq_zero hconn hW (by omega)] at hneg
    simp at hneg
  have hT_nonempty : T.Nonempty := by
    by_contra hT0; rw [Set.not_nonempty_iff_eq_empty] at hT0; subst hT0
    have h3q := oddFComponentsCard_le_when_one_empty hconn hreg f hUT_nonempty
    rw [Set.union_empty] at h3q
    have hfS : S.ncard ≤ fSum f S := by
      simpa using ncard_mul_le_fSum (f := f) (X := S) (c := 1) fun x _ ↦ one_le_pathCycleDegree W x
    rw [tutteDeficiency_def, degSumDelete_empty_right, fSum_empty] at hneg; omega
  have hS_nonempty : S.Nonempty := by
    by_contra hS0; rw [Set.not_nonempty_iff_eq_empty] at hS0; subst hS0
    have h3q := oddFComponentsCard_le_when_one_empty hconn hreg f hUT_nonempty
    rw [Set.empty_union] at h3q
    have hdeg0 : degSumDelete G ∅ T = 3 * T.ncard := by
      rw [degSumDelete_empty_left, ← fSum_def]
      exact fSum_eq_const_mul_ncard fun y _ ↦ ncard_neighborSet_eq_three hreg y
    have hfT : fSum f T ≤ 2 * T.ncard := fSum_le_ncard_mul fun y _ ↦ pathCycleDegree_le_two W y
    rw [tutteDeficiency_def, fSum_empty, hdeg0] at hneg; omega
  let U := oddUnion G f S T
  -- Step 3: Consequences of |T|-minimality
  have hT_props : ∀ y ∈ T,
      f y = 2 ∧ G.neighborSet y ∩ T = ∅ ∧ G.neighborSet y \ S ⊆ U ∧
        ∀ D : CompType G S T, (G.neighborSet y ∩ compSupp D).ncard ≤ 1 := by
    intro y hy
    have hcard_lt : (T \ {y}).ncard < T.ncard := by
      have := ncard_inter_add_ncard_sdiff_local T {y}
      rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hy),
        Set.ncard_singleton] at this; omega
    have h0 := hminT S (T \ {y}) (hST.mono_right Set.sdiff_subset) hcard_lt
    have hdeg_y := degSumDelete_sdiff_singleton_add G S hy
    have hf_y := fSum_sdiff_singleton_add f hy
    have hodd_y := oddFComponentsCard_le_sdiff_singleton_right_add G f hST hy
    change oddFComponentsCard G f S T ≤
      oddFComponentsCard G f S (T \ {y}) + (adjOddSet G f S T y).ncard at hodd_y
    have hadj_le := ncard_adjacent_oddFComponents_le_ncard_neighborSet_sdiff G f S T y
    change (adjOddSet G f S T y).ncard ≤ (G.neighborSet y \ (S ∪ T)).ncard at hadj_le
    have hsplit_ny : (G.neighborSet y \ S).ncard =
        (G.neighborSet y ∩ T).ncard + (G.neighborSet y \ (S ∪ T)).ncard := by
      have heq1 : (G.neighborSet y \ S) ∩ T = G.neighborSet y ∩ T := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_sdiff]
        exact ⟨fun ⟨⟨hz, _⟩, hzT⟩ ↦ ⟨hz, hzT⟩,
          fun ⟨hz, hzT⟩ ↦ ⟨⟨hz, fun hzS ↦ Set.disjoint_left.mp hST hzS hzT⟩, hzT⟩⟩
      have heq2 : (G.neighborSet y \ S) \ T = G.neighborSet y \ (S ∪ T) := by
        ext z; simp [Set.mem_sdiff, not_or, and_assoc]
      have h := (ncard_inter_add_ncard_sdiff_local (G.neighborSet y \ S) T).symm
      rwa [heq1, heq2] at h
    have hfy_le : f y ≤ 2 := pathCycleDegree_le_two W y
    have hfy_ge : 1 ≤ f y := one_le_pathCycleDegree W y
    rw [tutteDeficiency_def] at h0 hdef_le_neg2
    have hfy_eq : f y = 2 := by omega
    have hnt_empty : G.neighborSet y ∩ T = ∅ :=
      (Set.ncard_eq_zero (s := G.neighborSet y ∩ T) (Set.toFinite _)).mp (by omega)
    have hadj_eq : (adjOddSet G f S T y).ncard = (G.neighborSet y \ (S ∪ T)).ncard := by omega
    obtain ⟨hsub_U, hle1⟩ := ncard_inter_comp_le_one_of_ncard_adjOdd_eq hadj_eq
    refine ⟨hfy_eq, hnt_empty, fun z ⟨hz, hzS⟩ ↦ ?_, hle1⟩
    have hzT : z ∉ T := fun hzT ↦ by
      have : z ∈ G.neighborSet y ∩ T := ⟨hz, hzT⟩; rw [hnt_empty] at this; exact this
    exact hsub_U ⟨hz, fun hSTz ↦ hSTz.elim hzS hzT⟩
  -- Step 4: Consequences of |S|-minimality
  have hS_props : ∀ x ∈ S,
      f x = 1 ∧ x ∈ W ∧ G.neighborSet x ∩ S = ∅ ∧ G.neighborSet x \ T ⊆ U ∧
        ∀ D : CompType G S T, (G.neighborSet x ∩ compSupp D).ncard ≤ 1 := by
    intro x hx
    have hcard_lt : (S \ {x}).ncard < S.ncard := by
      have := ncard_inter_add_ncard_sdiff_local S {x}
      rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hx),
        Set.ncard_singleton] at this; omega
    have h0 := hminS (S \ {x}) (hST.mono_left Set.sdiff_subset) hcard_lt
    have hf_x := fSum_sdiff_singleton_add f hx
    have hodd_x := oddFComponentsCard_le_sdiff_singleton_left_add G f hST hx
    change oddFComponentsCard G f S T ≤
      oddFComponentsCard G f (S \ {x}) T + (adjOddSet G f S T x).ncard at hodd_x
    have hadj_le := ncard_adjacent_oddFComponents_le_ncard_neighborSet_sdiff G f S T x
    change (adjOddSet G f S T x).ncard ≤ (G.neighborSet x \ (S ∪ T)).ncard at hadj_le
    have hxT : x ∉ T := fun h ↦ Set.disjoint_left.mp hST hx h
    have hdeg_x := degSumDelete_eq_add_edgeCountBetween G (S := S \ {x}) (T := T) (U := {x})
      Set.disjoint_sdiff_left (Set.disjoint_singleton_right.mpr hxT)
    rw [Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hx), edgeCountBetween_comm,
      edgeCountBetween_singleton_left G hxT, ← degSumDelete_def] at hdeg_x
    have hpart_nx : (G.neighborSet x).ncard =
        (G.neighborSet x ∩ S).ncard + (G.neighborSet x ∩ T).ncard +
          (G.neighborSet x \ (S ∪ T)).ncard := by
      have h1 := (ncard_inter_add_ncard_sdiff_local (G.neighborSet x) (S ∪ T)).symm
      have hd : Disjoint (G.neighborSet x ∩ S) (G.neighborSet x ∩ T) :=
        hST.mono Set.inter_subset_right Set.inter_subset_right
      rw [Set.inter_union_distrib_left,
        Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)] at h1
      exact h1
    have hnx3 := ncard_neighborSet_eq_three hreg x
    have hfx_ge : 1 ≤ f x := one_le_pathCycleDegree W x
    rw [tutteDeficiency_def] at h0 hdef_le_neg2
    have hfx_eq : f x = 1 := by omega
    have hxW : x ∈ W := by
      by_contra hx_notW; have : f x = 2 := pathCycleDegree_of_notMem hx_notW; omega
    have hns_empty : G.neighborSet x ∩ S = ∅ :=
      (Set.ncard_eq_zero (s := G.neighborSet x ∩ S) (Set.toFinite _)).mp (by omega)
    have hadj_eq : (adjOddSet G f S T x).ncard = (G.neighborSet x \ (S ∪ T)).ncard := by omega
    obtain ⟨hsub_U, hle1⟩ := ncard_inter_comp_le_one_of_ncard_adjOdd_eq hadj_eq
    refine ⟨hfx_eq, hxW, hns_empty, fun z ⟨hz, hzT⟩ ↦ ?_, hle1⟩
    have hzS : z ∉ S := fun hzS ↦ by
      have : z ∈ G.neighborSet x ∩ S := ⟨hz, hzS⟩; rw [hns_empty] at this; exact this
    exact hsub_U ⟨hz, fun hSTz ↦ hSTz.elim hzS hzT⟩
  have hS_sub_W : S ⊆ W := fun x hx ↦ (hS_props x hx).2.1
  -- Step 5: Exact neighborhood of y ∈ T and edge-count formulas
  have hT_exact : ∀ y ∈ T,
      (G.neighborSet y ∩ S).ncard = 1 ∧ (G.neighborSet y \ S).ncard = 2 ∧
        (G.neighborSet y ∩ U).ncard = 2 ∧
          ∃ s ∈ S, ∃ z ∈ U, triOf hclaw hreg y = {y, s, z} := by
    intro y hy
    obtain ⟨_, _, hsub_U, hle1⟩ := hT_props y hy
    obtain ⟨a, b, hab_ne, _, _, hadj_ya, hadj_yb, hadj_ab, htri_eq⟩ :=
      exists_other_two_of_triOf hclaw hreg y
    have hnot_both_U : ¬ (a ∈ U ∧ b ∈ U) := fun ⟨haU, hbU⟩ ↦ by
      obtain ⟨D, _, haD⟩ := mem_oddUnion_iff.mp haU
      have hbD := same_comp_of_adj haD (oddUnion_subset_compl G f S T hbU) hadj_ab
      have hpair_sub : ({a, b} : Set V) ⊆ G.neighborSet y ∩ compSupp D := by
        rintro w (rfl | rfl) <;> [exact ⟨hadj_ya, haD⟩; exact ⟨hadj_yb, hbD⟩]
      have h2 := Set.ncard_le_ncard hpair_sub (Set.toFinite _)
      rw [Set.ncard_pair hab_ne] at h2; have := hle1 D; omega
    have ha_or_b_S : (a ∈ S ∧ b ∈ U) ∨ (b ∈ S ∧ a ∈ U) := by
      have ha_SU : a ∈ S ∨ a ∈ U :=
        if haS : a ∈ S then Or.inl haS else Or.inr (hsub_U ⟨hadj_ya, haS⟩)
      have hb_SU : b ∈ S ∨ b ∈ U :=
        if hbS : b ∈ S then Or.inl hbS else Or.inr (hsub_U ⟨hadj_yb, hbS⟩)
      rcases ha_SU with haS | haU <;> rcases hb_SU with hbS | hbU
      · exfalso; have : b ∈ G.neighborSet a ∩ S := ⟨hadj_ab, hbS⟩
        rw [(hS_props a haS).2.2.1] at this; exact this
      · exact Or.inl ⟨haS, hbU⟩
      · exact Or.inr ⟨hbS, haU⟩
      · exact False.elim (hnot_both_U ⟨haU, hbU⟩)
    have hny_S_le : (G.neighborSet y ∩ S).ncard ≤ 1 :=
      (Set.ncard_le_ncard (Set.inter_subset_inter_right _ hS_sub_W) (Set.toFinite _)).trans
        (hneib y)
    have hny_S_ge : 1 ≤ (G.neighborSet y ∩ S).ncard := by
      rcases ha_or_b_S with ⟨haS, _⟩ | ⟨hbS, _⟩
      · rw [← Set.ncard_singleton a]
        exact Set.ncard_le_ncard (Set.singleton_subset_iff.mpr ⟨hadj_ya, haS⟩) (Set.toFinite _)
      · rw [← Set.ncard_singleton b]
        exact Set.ncard_le_ncard (Set.singleton_subset_iff.mpr ⟨hadj_yb, hbS⟩) (Set.toFinite _)
    have hny_S_eq : (G.neighborSet y ∩ S).ncard = 1 := by omega
    have hny_sdiff_eq : (G.neighborSet y \ S).ncard = 2 := by
      have := ncard_inter_add_ncard_sdiff_local (G.neighborSet y) S
      rw [ncard_neighborSet_eq_three hreg y, hny_S_eq] at this; omega
    have hny_U_eq : G.neighborSet y ∩ U = G.neighborSet y \ S := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun ⟨hw, hwU⟩ ↦ ⟨hw, fun hwS ↦
          Set.disjoint_left.mp (disjoint_oddUnion_left G f S T) hwU (Or.inl hwS)⟩,
        fun ⟨hw, hwS⟩ ↦ ⟨hw, hsub_U ⟨hw, hwS⟩⟩⟩
    refine ⟨hny_S_eq, hny_sdiff_eq, by rw [hny_U_eq, hny_sdiff_eq], ?_⟩
    rcases ha_or_b_S with ⟨haS, hbU⟩ | ⟨hbS, haU⟩
    · exact ⟨a, haS, b, hbU, htri_eq⟩
    · refine ⟨b, hbS, a, haU, ?_⟩
      rw [htri_eq]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hS_lt_odd : S.ncard < oddFComponentsCard G f S T := by
    have hfS : fSum f S = 1 * S.ncard := fSum_eq_const_mul_ncard fun x hx ↦ (hS_props x hx).1
    have hfT : fSum f T = 2 * T.ncard := fSum_eq_const_mul_ncard fun y hy ↦ (hT_props y hy).1
    have hdegST : degSumDelete G S T = 2 * T.ncard := by
      rw [degSumDelete_def, ← fSum_def]
      exact fSum_eq_const_mul_ncard fun y hy ↦ (hT_exact y hy).2.1
    rw [tutteDeficiency_def, hfS, one_mul, hfT, hdegST] at hneg; omega
  have hedge_U_ST : edgeCountBetween G U (S ∪ T) = 3 * S.ncard + T.ncard := by
    have hdisj_U_ST := disjoint_oddUnion_left G f S T
    have he_TS : edgeCountBetween G T S = 1 * T.ncard := by
      rw [edgeCountBetween_eq_sum_ncard G hST.symm, ← fSum_def]
      exact fSum_eq_const_mul_ncard fun y hy ↦ (hT_exact y hy).1
    have he_TU : edgeCountBetween G T U = 2 * T.ncard := by
      rw [edgeCountBetween_eq_sum_ncard G (hdisj_U_ST.mono_right Set.subset_union_right).symm,
        ← fSum_def]
      exact fSum_eq_const_mul_ncard fun y hy ↦ (hT_exact y hy).2.2.1
    have he_SU_add_ST : edgeCountBetween G S U + edgeCountBetween G S T = 3 * S.ncard := by
      rw [edgeCountBetween_eq_sum_ncard G (hdisj_U_ST.mono_right Set.subset_union_left).symm,
        edgeCountBetween_eq_sum_ncard G hST, ← finsum_mem_add_distrib (Set.toFinite S), ← fSum_def]
      refine fSum_eq_const_mul_ncard fun x hxS ↦ ?_
      have hsub_U := (hS_props x hxS).2.2.2.1
      have heq_nxU : G.neighborSet x ∩ U = G.neighborSet x \ T := by
        ext w; simp only [Set.mem_inter_iff, Set.mem_sdiff]
        exact ⟨fun ⟨hw, hwU⟩ ↦ ⟨hw, fun hwT ↦
            Set.disjoint_left.mp hdisj_U_ST hwU (Or.inr hwT)⟩,
          fun ⟨hw, hwT⟩ ↦ ⟨hw, hsub_U ⟨hw, hwT⟩⟩⟩
      rw [heq_nxU, add_comm, ncard_inter_add_ncard_sdiff_local, ncard_neighborSet_eq_three hreg x]
    rw [edgeCountBetween_union_right G hST hdisj_U_ST, edgeCountBetween_comm G U S,
      edgeCountBetween_comm G U T, he_TU]
    rw [edgeCountBetween_comm G T S, one_mul] at he_TS; omega
  -- Step 6: Triangle decomposition of each f-odd component D
  let CType := CompType G S T
  have : Finite CType := Finite.of_surjective _ Quot.mk_surjective
  have : Fintype CType := Fintype.ofFinite CType
  let C1 : CType → Set V := fun D ↦
    {v ∈ compSupp D | (compSupp D ∩ triOf hclaw hreg v).ncard = 1}
  have hcomp_bound : ∀ D : CType, IsFOddComponent G f T D →
      3 + (C1 D).ncard ≤ edgeCountBetween G (compSupp D) (S ∪ T) := by
    intro D hDodd
    have hno_two : ∀ v ∈ compSupp D, (compSupp D ∩ triOf hclaw hreg v).ncard ≠ 2 := by
      intro v _ hc2
      have hK := isTriangle_triOf hclaw hreg v
      have hdiff1 : (triOf hclaw hreg v \ compSupp D).ncard = 1 := by
        have := ncard_inter_add_ncard_sdiff_local (triOf hclaw hreg v) (compSupp D)
        rw [Set.inter_comm, hc2, hK.1] at this; omega
      obtain ⟨z, hz_eq⟩ := Set.ncard_eq_one.mp hdiff1
      have hz_mem : z ∈ triOf hclaw hreg v \ compSupp D := by rw [hz_eq]; simp
      obtain ⟨u₁, u₂, hu_ne, hu_eq⟩ := Set.ncard_eq_two.mp hc2
      have hu₁ : u₁ ∈ compSupp D ∩ triOf hclaw hreg v := by rw [hu_eq]; simp
      have hu₂ : u₂ ∈ compSupp D ∩ triOf hclaw hreg v := by rw [hu_eq]; simp
      have hzu₁ : G.Adj z u₁ := hK.2 z hz_mem.1 u₁ hu₁.2 (fun h ↦ hz_mem.2 (h ▸ hu₁.1))
      have hzu₂ : G.Adj z u₂ := hK.2 z hz_mem.1 u₂ hu₂.2 (fun h ↦ hz_mem.2 (h ▸ hu₂.1))
      have hz_ST : z ∈ S ∪ T := by
        by_contra hz_notST; exact hz_mem.2 (same_comp_of_adj hu₁.1 hz_notST hzu₁.symm)
      have h2_le : 2 ≤ (G.neighborSet z ∩ compSupp D).ncard := by
        rw [← Set.ncard_pair hu_ne]
        exact Set.ncard_le_ncard
          (by rintro w (rfl | rfl) <;> [exact ⟨hzu₁, hu₁.1⟩; exact ⟨hzu₂, hu₂.1⟩]) (Set.toFinite _)
      rcases hz_ST with hzS | hzT
      · have := (hS_props z hzS).2.2.2.2 D; omega
      · have := (hT_props z hzT).2.2.2 D; omega
    let YD : Set V := {v ∈ compSupp D | triOf hclaw hreg v ⊆ compSupp D}
    have hX_part : ∀ v ∈ compSupp D, v ∈ YD ∨ v ∈ C1 D := by
      intro v hvX
      have hle3 : (compSupp D ∩ triOf hclaw hreg v).ncard ≤ 3 :=
        (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans_eq
          (isTriangle_triOf hclaw hreg v).1
      have hge1 : 1 ≤ (compSupp D ∩ triOf hclaw hreg v).ncard := by
        rw [← Set.ncard_singleton v]
        have hsub_v : ({v} : Set V) ⊆ compSupp D ∩ triOf hclaw hreg v :=
          Set.singleton_subset_iff.mpr ⟨hvX, mem_triOf_self hclaw hreg v⟩
        exact Set.ncard_le_ncard hsub_v (Set.toFinite _)
      have hne2 := hno_two v hvX
      by_cases hc3 : (compSupp D ∩ triOf hclaw hreg v).ncard = 3
      · left; refine ⟨hvX, ?_⟩
        have heq_inter : compSupp D ∩ triOf hclaw hreg v = triOf hclaw hreg v :=
          Set.eq_of_subset_of_ncard_le Set.inter_subset_right
            (by rw [hc3, (isTriangle_triOf hclaw hreg v).1]) (Set.toFinite _)
        rw [← heq_inter]; exact Set.inter_subset_left
      · exact Or.inr ⟨hvX, by omega⟩
    have hdisj_YC : Disjoint YD (C1 D) := by
      rw [Set.disjoint_left]; intro v ⟨_, hsubX⟩ ⟨_, hc1⟩
      rw [Set.inter_eq_self_of_subset_right hsubX, (isTriangle_triOf hclaw hreg v).1] at hc1; omega
    have hX_eq_union : compSupp D = YD ∪ C1 D :=
      Set.ext fun v ↦ ⟨fun hv ↦ hX_part v hv, fun h ↦ h.elim And.left And.left⟩
    have hC1_tri_eq : ∀ z ∈ C1 D, compSupp D ∩ triOf hclaw hreg z = {z} := fun z hzC ↦ by
      have hsub : ({z} : Set V) ⊆ compSupp D ∩ triOf hclaw hreg z :=
        Set.singleton_subset_iff.mpr ⟨hzC.1, mem_triOf_self hclaw hreg z⟩
      exact (Set.eq_of_subset_of_ncard_le hsub
        (by rw [hzC.2, Set.ncard_singleton]) (Set.toFinite _)).symm
    have hC1_two_Xc : ∀ z ∈ C1 D, 2 ≤ (G.neighborSet z ∩ (compSupp D)ᶜ).ncard := by
      intro z hzC
      obtain ⟨a, b, hab_ne, hza, hzb, hadj_za, hadj_zb, _, htri⟩ :=
        exists_other_two_of_triOf hclaw hreg z
      have hX_tri := hC1_tri_eq z hzC
      have haXc : a ∈ (compSupp D)ᶜ := fun haX ↦ hza <| by
        have : a ∈ compSupp D ∩ triOf hclaw hreg z := ⟨haX, by rw [htri]; simp⟩
        rw [hX_tri] at this; exact this.symm
      have hbXc : b ∈ (compSupp D)ᶜ := fun hbX ↦ hzb <| by
        have : b ∈ compSupp D ∩ triOf hclaw hreg z := ⟨hbX, by rw [htri]; simp⟩
        rw [hX_tri] at this; exact this.symm
      rw [← Set.ncard_pair hab_ne]
      exact Set.ncard_le_ncard
        (by rintro w (rfl | rfl) <;> [exact ⟨hadj_za, haXc⟩; exact ⟨hadj_zb, hbXc⟩])
        (Set.toFinite _)
    have hcut_ineq : edgeCountBetween G YD YDᶜ + (C1 D).ncard ≤
        edgeCountBetween G (compSupp D) (compSupp D)ᶜ := by
      have hYDc_eq : YDᶜ = (compSupp D)ᶜ ∪ C1 D := by
        ext w; simp only [Set.mem_compl_iff, Set.mem_union]
        refine ⟨fun hwY ↦ ?_, fun h hwY ↦ h.elim (fun hwX ↦ hwX hwY.1)
          (fun hwC ↦ Set.disjoint_left.mp hdisj_YC hwY hwC)⟩
        exact if hwX : w ∈ compSupp D then Or.inr ((hX_part w hwX).resolve_left hwY) else Or.inl hwX
      have hdisj_Xc_C1 : Disjoint (compSupp D)ᶜ (C1 D) :=
        Set.disjoint_left.mpr fun _ hwXc hwC ↦ hwXc hwC.1
      have h1 : edgeCountBetween G (compSupp D) (compSupp D)ᶜ =
          edgeCountBetween G YD (compSupp D)ᶜ + edgeCountBetween G (C1 D) (compSupp D)ᶜ := by
        have := edgeCountBetween_union_left G hdisj_YC
          (hX_eq_union ▸ disjoint_compl_right : Disjoint (YD ∪ C1 D) (compSupp D)ᶜ)
        rwa [← hX_eq_union] at this
      have h2 : edgeCountBetween G YD YDᶜ =
          edgeCountBetween G YD (compSupp D)ᶜ + edgeCountBetween G (C1 D) YD := by
        have := edgeCountBetween_union_right G hdisj_Xc_C1
          (hYDc_eq ▸ disjoint_compl_right : Disjoint YD ((compSupp D)ᶜ ∪ C1 D))
        rwa [← hYDc_eq, edgeCountBetween_comm G YD (C1 D)] at this
      have hC1_Xc : 2 * (C1 D).ncard ≤ edgeCountBetween G (C1 D) (compSupp D)ᶜ := by
        rw [edgeCountBetween_eq_sum_ncard G hdisj_Xc_C1.symm, ← fSum_def]
        exact ncard_mul_le_fSum hC1_two_Xc
      have hC1_YD : edgeCountBetween G (C1 D) YD ≤ 1 * (C1 D).ncard := by
        rw [edgeCountBetween_eq_sum_ncard G hdisj_YC.symm, ← fSum_def]
        refine fSum_le_ncard_mul fun z hzC ↦ ?_
        have h2Xc := hC1_two_Xc z hzC
        have hsum := ncard_inter_add_ncard_sdiff_local (G.neighborSet z) (compSupp D)
        rw [ncard_neighborSet_eq_three hreg z] at hsum
        change (G.neighborSet z ∩ compSupp D).ncard +
          (G.neighborSet z ∩ (compSupp D)ᶜ).ncard = 3 at hsum
        have hYD_le : (G.neighborSet z ∩ YD).ncard ≤ (G.neighborSet z ∩ compSupp D).ncard :=
          Set.ncard_le_ncard (Set.inter_subset_inter_right _ fun _ hw ↦ hw.1) (Set.toFinite _)
        omega
      omega
    have hYD_nonempty : YD.Nonempty := by
      by_contra hYD_empty
      rw [Set.not_nonempty_iff_eq_empty] at hYD_empty
      have hX_eq_C1 : compSupp D = C1 D := by rw [hX_eq_union, hYD_empty, Set.empty_union]
      have hz_tri_ST : ∀ z ∈ compSupp D, ∃ s ∈ S, ∃ y ∈ T,
          s ≠ y ∧ G.Adj z s ∧ G.Adj z y ∧ triOf hclaw hreg z = {z, s, y} := by
        intro z hzX
        have hX_tri := hC1_tri_eq z (hX_eq_C1 ▸ hzX)
        obtain ⟨a, b, hab_ne, hza, hzb, hadj_za, hadj_zb, hadj_ab, htri⟩ :=
          exists_other_two_of_triOf hclaw hreg z
        have ha_notX : a ∉ compSupp D := fun haX ↦ hza <| by
          have : a ∈ compSupp D ∩ triOf hclaw hreg z := ⟨haX, by rw [htri]; simp⟩
          rw [hX_tri] at this; exact this.symm
        have hb_notX : b ∉ compSupp D := fun hbX ↦ hzb <| by
          have : b ∈ compSupp D ∩ triOf hclaw hreg z := ⟨hbX, by rw [htri]; simp⟩
          rw [hX_tri] at this; exact this.symm
        have ha_ST : a ∈ S ∪ T := by
          by_contra ha_notST; exact ha_notX (same_comp_of_adj hzX ha_notST hadj_za)
        have hb_ST : b ∈ S ∪ T := by
          by_contra hb_notST; exact hb_notX (same_comp_of_adj hzX hb_notST hadj_zb)
        rcases ha_ST with haS | haT <;> rcases hb_ST with hbS | hbT
        · exfalso; have : b ∈ G.neighborSet a ∩ S := ⟨hadj_ab, hbS⟩
          rw [(hS_props a haS).2.2.1] at this; exact this
        · exact ⟨a, haS, b, hbT, hab_ne, hadj_za, hadj_zb, htri⟩
        · refine ⟨b, hbS, a, haT, hab_ne.symm, hadj_zb, hadj_za, ?_⟩
          rw [htri]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        · exfalso; have : b ∈ G.neighborSet a ∩ T := ⟨hadj_ab, hbT⟩
          rw [(hT_props a haT).2.1] at this; exact this
      have hfX_even : Even (fSum f (compSupp D)) := by
        rw [fSum_eq_const_mul_ncard (c := 2)]
        · exact even_two_mul _
        · intro z hzX
          obtain ⟨s, hsS, _, _, _, hadj_zs, _, _⟩ := hz_tri_ST z hzX
          refine pathCycleDegree_of_notMem fun hzW ↦ ?_
          have hle : (3 : ℕ∞) ≤ 1 := (hdist hzW (hS_sub_W hsS) hadj_zs.ne).trans
            ((G.edist_le hadj_zs.toWalk).trans_eq (by simp))
          exact absurd hle (by decide)
      have hdeg_in_X_le1 : ∀ z ∈ compSupp D, (G.neighborSet z ∩ compSupp D).ncard ≤ 1 := by
        intro z hzX
        have h2Xc := hC1_two_Xc z (hX_eq_C1 ▸ hzX)
        have hsum := ncard_inter_add_ncard_sdiff_local (G.neighborSet z) (compSupp D)
        rw [ncard_neighborSet_eq_three hreg z] at hsum
        change (G.neighborSet z ∩ compSupp D).ncard +
          (G.neighborSet z ∩ (compSupp D)ᶜ).ncard = 3 at hsum; omega
      have hX_card_le2 := comp_card_le_two_of_deg_le_one D hdeg_in_X_le1
      have hX_pos : 1 ≤ (compSupp D).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr (D.nonempty_supp.image Subtype.val)
      have he_XT_even : Even (edgeCountBetween G (compSupp D) T) := by
        have hdisj_XT : Disjoint (compSupp D) T :=
          (disjoint_image_supp D).mono_right Set.subset_union_right
        rcases (by omega : (compSupp D).ncard = 1 ∨ (compSupp D).ncard = 2) with hc1 | hc2
        · obtain ⟨z, hz_eq⟩ := Set.ncard_eq_one.mp hc1
          have hzX : z ∈ compSupp D := by rw [hz_eq]; simp
          obtain ⟨s, hsS, _, _, _, hadj_zs, _, _⟩ := hz_tri_ST z hzX
          have hnz_X : G.neighborSet z ∩ compSupp D = ∅ := by
            ext w; simp only [hz_eq, Set.mem_inter_iff, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false, not_and]
            intro hadj rfl; exact hadj.ne rfl
          have hnz_sub_ST : G.neighborSet z ⊆ S ∪ T := fun w hw ↦ by
            by_contra hw_notST
            have : w ∈ G.neighborSet z ∩ compSupp D := ⟨hw, same_comp_of_adj hzX hw_notST hw⟩
            rw [hnz_X] at this; exact this
          have hnz_S_eq1 : (G.neighborSet z ∩ S).ncard = 1 := by
            have hle1 := (Set.ncard_le_ncard (Set.inter_subset_inter_right _ hS_sub_W)
              (Set.toFinite _)).trans (hneib z)
            have hge1 : 1 ≤ (G.neighborSet z ∩ S).ncard := by
              rw [← Set.ncard_singleton s]
              exact Set.ncard_le_ncard
                (Set.singleton_subset_iff.mpr ⟨hadj_zs, hsS⟩) (Set.toFinite _)
            omega
          have hnz_T_eq2 : (G.neighborSet z ∩ T).ncard = 2 := by
            have hpart : G.neighborSet z = (G.neighborSet z ∩ S) ∪ (G.neighborSet z ∩ T) :=
              Set.ext fun w ↦ ⟨fun hw ↦ (hnz_sub_ST hw).imp (fun h ↦ ⟨hw, h⟩) (fun h ↦ ⟨hw, h⟩),
                fun h ↦ h.elim And.left And.left⟩
            have hd : Disjoint (G.neighborSet z ∩ S) (G.neighborSet z ∩ T) :=
              hST.mono Set.inter_subset_right Set.inter_subset_right
            have hc3 := ncard_neighborSet_eq_three hreg z
            rw [hpart, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), hnz_S_eq1] at hc3
            omega
          rw [hz_eq, edgeCountBetween_singleton_left G
            (fun hzT ↦ Set.disjoint_left.mp hdisj_XT hzX hzT), hnz_T_eq2]
          exact ⟨1, rfl⟩
        · obtain ⟨z₁, z₂, hz12, hz_eq⟩ := Set.ncard_eq_two.mp hc2
          have hz₁X : z₁ ∈ compSupp D := by rw [hz_eq]; simp
          have hz₂X : z₂ ∈ compSupp D := by rw [hz_eq]; simp
          have hadj12 : G.Adj z₁ z₂ := by
            obtain ⟨w₁, hw₁D, h1_eq⟩ := hz₁X
            obtain ⟨w₂, hw₂D, h2_eq⟩ := hz₂X
            subst h1_eq h2_eq
            obtain ⟨p⟩ := ConnectedComponent.exact
              (((ConnectedComponent.mem_supp_iff D w₁).mp hw₁D).trans
                ((ConnectedComponent.mem_supp_iff D w₂).mp hw₂D).symm)
            have hnotnil : ¬ p.Nil := Walk.not_nil_of_ne (fun h ↦ hz12 (congrArg Subtype.val h))
            have hadj_snd := p.adj_snd hnotnil
            have hadjG_snd : G.Adj w₁.1 p.snd.1 := delAdj_iff.mp hadj_snd
            have hsnd_X : p.snd.1 ∈ compSupp D := ⟨p.snd, (ConnectedComponent.mem_supp_iff _ _).mpr
              ((ConnectedComponent.sound hadj_snd.reachable).symm.trans
                ((ConnectedComponent.mem_supp_iff D w₁).mp hw₁D)), rfl⟩
            rw [hz_eq] at hsnd_X
            rcases hsnd_X with h1 | h2
            · exact False.elim (hadjG_snd.ne h1.symm)
            · have heq2 : p.snd.1 = w₂.1 := Set.mem_singleton_iff.mp h2
              rwa [← heq2]
          have h1T : ∀ z ∈ compSupp D, (G.neighborSet z ∩ T).ncard = 1 := by
            intro z hzX
            obtain ⟨s, hsS, y, hyT, hsy, hadj_zs, hadj_zy, _⟩ := hz_tri_ST z hzX
            have hz_other : ∃ z' ∈ compSupp D, G.Adj z z' := by
              have hz_pair : z = z₁ ∨ z = z₂ := by rwa [hz_eq] at hzX
              rcases hz_pair with rfl | rfl
              · exact ⟨z₂, hz₂X, hadj12⟩
              · exact ⟨z₁, hz₁X, hadj12.symm⟩
            obtain ⟨z', hz'X, hadj_zz'⟩ := hz_other
            have htriple : ({s, y, z'} : Set V) ⊆ G.neighborSet z := by
              rintro w (rfl | rfl | rfl) <;> assumption
            have hsz' : s ≠ z' := fun h ↦
              Set.disjoint_left.mp (disjoint_image_supp D) hz'X (Or.inl (h ▸ hsS))
            have hyz' : y ≠ z' := fun h ↦
              Set.disjoint_left.mp (disjoint_image_supp D) hz'X (Or.inr (h ▸ hyT))
            have hc3 : ({s, y, z'} : Set V).ncard = 3 := by
              rw [Set.ncard_insert_of_notMem (by simp [hsy, hsz']), Set.ncard_pair hyz']
            have hnz_eq : G.neighborSet z = {s, y, z'} :=
              (Set.eq_of_subset_of_ncard_le htriple
                (by rw [hc3, ncard_neighborSet_eq_three hreg z]) (Set.toFinite _)).symm
            have hint_eq : G.neighborSet z ∩ T = {y} := by
              rw [hnz_eq]
              ext w; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              refine ⟨?_, fun h ↦ ⟨Or.inr (Or.inl h), h ▸ hyT⟩⟩
              rintro ⟨rfl | rfl | rfl, hwT⟩
              · exact False.elim (Set.disjoint_left.mp hST hsS hwT)
              · rfl
              · exact False.elim (Set.disjoint_left.mp hdisj_XT hz'X hwT)
            rw [hint_eq, Set.ncard_singleton]
          rw [edgeCountBetween_eq_sum_ncard G hdisj_XT, ← fSum_def,
            fSum_eq_const_mul_ncard h1T, hc2]
          exact ⟨1, rfl⟩
      rw [isFOddComponent_iff] at hDodd
      exact Nat.not_odd_iff_even.mpr (hfX_even.add he_XT_even) hDodd
    have hYDc_nonempty : YDᶜ.Nonempty := by
      obtain ⟨w, hwST⟩ := hUT_nonempty
      exact ⟨w, fun hwYD ↦ Set.disjoint_left.mp (disjoint_image_supp D) hwYD.1 hwST⟩
    have h3_YD := le_edgeCountBetween_compl_of_isEdgeConnected hconn hYD_nonempty hYDc_nonempty
    rw [← edgeCountBetween_image_supp_compl_eq G (S ∪ T) D]
    exact (Nat.add_le_add_right h3_YD _).trans hcut_ineq
  -- Injection T → ⋃_{D ∈ Odd} C1 D
  have hT_le_sum_C1 : T.ncard ≤
      ∑ D : CType, if IsFOddComponent G f T D then (C1 D).ncard else 0 := by
    let BigC1 : Set V := ⋃ D ∈ {D : CType | IsFOddComponent G f T D}, C1 D
    have hT_le_BigC1 : T.ncard ≤ BigC1.ncard := by
      have hex_zy : ∀ y : T, ∃ z ∈ BigC1, ∃ s ∈ S, triOf hclaw hreg y.1 = {y.1, s, z} := by
        rintro ⟨y, hy⟩
        obtain ⟨_, _, _, s, hsS, z, hzU, htri⟩ := hT_exact y hy
        obtain ⟨D, hDodd, hzD⟩ := mem_oddUnion_iff.mp hzU
        have htri_z : triOf hclaw hreg z = triOf hclaw hreg y :=
          triOf_eq_of_mem hclaw hconn hreg hcard5 (by rw [htri]; simp)
        have hint_z : compSupp D ∩ triOf hclaw hreg z = {z} := by
          rw [htri_z, htri]
          ext w; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨fun ⟨hwD, hw_mem⟩ ↦ ?_, fun h ↦ ⟨h ▸ hzD, Or.inr (Or.inr h)⟩⟩
          rcases hw_mem with rfl | rfl | rfl
          · exact False.elim (Set.disjoint_left.mp (disjoint_image_supp D) hwD (Or.inr hy))
          · exact False.elim (Set.disjoint_left.mp (disjoint_image_supp D) hwD (Or.inl hsS))
          · rfl
        exact ⟨z, Set.mem_biUnion hDodd ⟨hzD, by rw [hint_z, Set.ncard_singleton]⟩, s, hsS, htri⟩
      choose zFn hz_mem sFn hs_mem htri_fn using hex_zy
      let φ : T → BigC1 := fun y ↦ ⟨zFn y, hz_mem y⟩
      have hφ_inj : Injective φ := by
        rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
        apply Subtype.ext
        have hz_eq : zFn ⟨y₁, hy₁⟩ = zFn ⟨y₂, hy₂⟩ := congrArg Subtype.val heq
        have htri₁ : triOf hclaw hreg y₁ = {y₁, sFn ⟨y₁, hy₁⟩, zFn ⟨y₁, hy₁⟩} := htri_fn ⟨y₁, hy₁⟩
        have htri₂ : triOf hclaw hreg y₂ = {y₂, sFn ⟨y₂, hy₂⟩, zFn ⟨y₂, hy₂⟩} := htri_fn ⟨y₂, hy₂⟩
        have hz_in₁ : zFn ⟨y₁, hy₁⟩ ∈ triOf hclaw hreg y₁ := by rw [htri₁]; simp
        have hz_in₂ : zFn ⟨y₁, hy₁⟩ ∈ triOf hclaw hreg y₂ := by rw [hz_eq, htri₂]; simp
        have htri_eq : triOf hclaw hreg y₁ = triOf hclaw hreg y₂ :=
          (triOf_eq_of_mem hclaw hconn hreg hcard5 hz_in₁).symm.trans
            (triOf_eq_of_mem hclaw hconn hreg hcard5 hz_in₂)
        have hy₁_mem : y₁ ∈ ({y₂, sFn ⟨y₂, hy₂⟩, zFn ⟨y₂, hy₂⟩} : Set V) := by
          rw [← htri₂, ← htri_eq]; exact mem_triOf_self hclaw hreg y₁
        rcases hy₁_mem with h1 | h2 | h3
        · exact h1
        · exact False.elim (Set.disjoint_left.mp hST (h2 ▸ hs_mem ⟨y₂, hy₂⟩) hy₁)
        · obtain ⟨D, _, hzC1⟩ := Set.mem_iUnion₂.mp (hz_mem ⟨y₂, hy₂⟩)
          exact False.elim (Set.disjoint_left.mp (disjoint_image_supp D) hzC1.1 (Or.inr (h3 ▸ hy₁)))
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_le_card_of_injective φ hφ_inj
    have hBigC1_eq : BigC1.ncard =
        ∑ D : CType, if IsFOddComponent G f T D then (C1 D).ncard else 0 := by
      let OddSub := {D : CType // IsFOddComponent G f T D}
      have : Fintype OddSub := Fintype.ofFinite OddSub
      have heq_u : BigC1 = ⋃ d : OddSub, C1 d.1 := by ext x; simp [BigC1, OddSub]
      have hpw : Pairwise (Disjoint on fun d : OddSub ↦ C1 d.1) := fun _ _ hne ↦
        (pairwise_disjoint_image_supp G (S ∪ T) (fun h ↦ hne (Subtype.ext h))).mono
          (fun _ h ↦ h.1) (fun _ h ↦ h.1)
      have hfin_u : (⋃ d : OddSub, C1 d.1).toFinset =
          Finset.univ.biUnion fun d : OddSub ↦ (C1 d.1).toFinset := by ext; simp
      rw [heq_u, Set.ncard_eq_toFinset_card', hfin_u, Finset.card_biUnion]
      · have hsum1 : (∑ d : OddSub, (C1 d.1).toFinset.card) = ∑ d : OddSub, (C1 d.1).ncard :=
          Finset.sum_congr rfl fun d _ ↦ (Set.ncard_eq_toFinset_card' (C1 d.1)).symm
        rw [hsum1, ← Finset.sum_filter]
        exact Finset.sum_bij (fun (d : OddSub) _ ↦ d.1)
          (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun D hD ↦ ⟨⟨D, (Finset.mem_filter.mp hD).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      · intro d₁ _ d₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        exact fun _ h1 h2 ↦ Set.disjoint_left.mp (hpw hne)
          (Set.mem_toFinset.mp h1) (Set.mem_toFinset.mp h2)
    exact hBigC1_eq ▸ hT_le_BigC1
  -- Final sum comparison over D ∈ Odd
  have hsum_comp :
      (∑ D : CType, if IsFOddComponent G f T D then 3 + (C1 D).ncard else 0) ≤
        (∑ D : CType, if IsFOddComponent G f T D then
          edgeCountBetween G (compSupp D) (S ∪ T) else 0) :=
    Finset.sum_le_sum fun D _ ↦ by split_ifs with hD <;> [exact hcomp_bound D hD; exact le_rfl]
  have hlhs_eq :
      (∑ D : CType, if IsFOddComponent G f T D then 3 + (C1 D).ncard else 0) =
        3 * oddFComponentsCard G f S T +
          ∑ D : CType, if IsFOddComponent G f T D then (C1 D).ncard else 0 := by
    have hsplit_ite : ∀ D : CType,
        (if IsFOddComponent G f T D then 3 + (C1 D).ncard else 0) =
          (if IsFOddComponent G f T D then 3 else 0) +
            (if IsFOddComponent G f T D then (C1 D).ncard else 0) :=
      fun _ ↦ by split_ifs <;> rfl
    simp_rw [hsplit_ite, Finset.sum_add_distrib]
    congr 1
    rw [oddFComponentsCard_def, Set.ncard_eq_toFinset_card']
    have hfin : {D : CType | IsFOddComponent G f T D}.toFinset =
        Finset.univ.filter (IsFOddComponent G f (S := S) T) := by ext; simp
    rw [hfin, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hlhs_eq, sum_oddFComponents_eq_edgeCountBetween_oddUnion G f S T (S ∪ T)
    (disjoint_oddUnion_left G f S T), hedge_U_ST] at hsum_comp
  omega

/-! ### 5. Main Theorems (Theorem 4 and $K_{1, 3}$-Free Formulation) -/

/-- Every finite claw-free $3$-edge-connected $3$-regular simple graph `G` admits a spanning
path-cycle system with respect to every even-sized vertex subset `W` whose vertices have pairwise
extended distance at least `3` in `G` (Furuya and Kano, 2023). -/
theorem hasSpanningPathCycleSystem_of_isClawFree_three_regular
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hclaw : G.IsClawFree) (hconn : G.IsEdgeConnected 3) (hreg : G.IsRegularOfDegree 3)
    {W : Set V} (hW : Even W.ncard)
    (hdist : W.Pairwise fun u v ↦ 3 ≤ G.edist u v) :
    HasSpanningPathCycleSystem G W := by
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hcard : Fintype.card V ≤ 4
  · exact hasSpanningPathCycleSystem_of_card_le_four hreg hW hdist hcard
  · exact hasSpanningPathCycleSystem_of_five_le_card hclaw hconn hreg hW hdist (by omega)

/-- Every finite $K_{1, 3}$-free $3$-edge-connected $3$-regular simple graph `G` admits a spanning
path-cycle system with respect to every even-sized vertex subset `W` whose vertices have pairwise
extended distance at least `3` in `G`. -/
theorem hasSpanningPathCycleSystem_of_isStarFree_three_regular
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hfree : IsStarFree G 3) (hconn : G.IsEdgeConnected 3) (hreg : G.IsRegularOfDegree 3)
    {W : Set V} (hW : Even W.ncard)
    (hdist : W.Pairwise fun u v ↦ 3 ≤ G.edist u v) :
    HasSpanningPathCycleSystem G W :=
  hasSpanningPathCycleSystem_of_isClawFree_three_regular
    ((isStarFree_three_iff_isClawFree G).mp hfree) hconn hreg hW hdist

/-! ### 6. Concrete Intended-Domain Witness: The $12$-Vertex Truncated Tetrahedron -/

private abbrev TruncTetVert : Type := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}

private def truncTetAdj (u v : TruncTetVert) : Prop :=
  (u.1.1 = v.1.1 ∧ u.1.2 ≠ v.1.2) ∨ (u.1.1 = v.1.2 ∧ u.1.2 = v.1.1)

private instance instDecidableRelTruncTetAdj : DecidableRel truncTetAdj :=
  fun u v ↦ by unfold truncTetAdj; infer_instance

private def truncTetGraph : SimpleGraph TruncTetVert where
  Adj := truncTetAdj
  symm := ⟨fun _ _ h ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)
    (fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩)⟩
  loopless := ⟨fun u h ↦ h.elim (fun ⟨_, h2⟩ ↦ h2 rfl) (fun ⟨h1, _⟩ ↦ u.2 h1)⟩

private instance instDecidableRelTruncTetGraph : DecidableRel truncTetGraph.Adj :=
  instDecidableRelTruncTetAdj

private lemma truncTet_isRegularOfDegree : truncTetGraph.IsRegularOfDegree 3 := by
  intro v; revert v; decide

private lemma truncTet_isClawFree : truncTetGraph.IsClawFree := by
  have hex : ∀ v : TruncTetVert, ∃ u₁ ∈ truncTetGraph.neighborFinset v,
      ∃ u₂ ∈ truncTetGraph.neighborFinset v, u₁ ≠ u₂ ∧ truncTetGraph.Adj u₁ u₂ := by decide
  rw [← isStarFree_three_iff_isClawFree, isStarFree_iff_forall_finset (by decide)]
  intro v s hs hcard hind
  have hsub : s ⊆ truncTetGraph.neighborFinset v := by
    rwa [← Finset.coe_subset, coe_neighborFinset]
  have hdeg : (truncTetGraph.neighborFinset v).card = 3 := by
    rw [card_neighborFinset_eq_degree, truncTet_isRegularOfDegree v]
  have heq : s = truncTetGraph.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨u₁, hu₁, u₂, hu₂, hne, hadj⟩ := hex v
  exact hind (by rw [heq]; exact hu₁) (by rw [heq]; exact hu₂) hne hadj

private def truncTetW0 : TruncTetVert := ⟨(0, 1), by decide⟩

private def truncTetW1 : TruncTetVert := ⟨(2, 3), by decide⟩

private def truncTetSwap (u : TruncTetVert) : TruncTetVert := ⟨(u.1.2, u.1.1), u.2.symm⟩

private lemma truncTet_adj_swap (u : TruncTetVert) : truncTetGraph.Adj u (truncTetSwap u) :=
  Or.inr ⟨rfl, rfl⟩

private lemma truncTetThird_nonempty (u v : TruncTetVert) :
    (Finset.univ \ ({u.1.1, u.1.2, v.1.2} : Finset (Fin 4))).Nonempty := by
  have hc : ({u.1.1, u.1.2, v.1.2} : Finset (Fin 4)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1)
  exact Finset.nonempty_of_ne_empty fun he ↦ by
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp he)
    simp at this; omega

private def truncTetThird (u v : TruncTetVert) : Fin 4 :=
  (Finset.univ \ ({u.1.1, u.1.2, v.1.2} : Finset (Fin 4))).min' (truncTetThird_nonempty u v)

private lemma truncTetThird_spec (u v : TruncTetVert) :
    truncTetThird u v ≠ u.1.1 ∧ truncTetThird u v ≠ u.1.2 ∧ truncTetThird u v ≠ v.1.2 := by
  have hm := Finset.min'_mem _ (truncTetThird_nonempty u v)
  simpa [truncTetThird, not_or] using hm

private lemma truncTet_two_tri_boundary {S₀ : Finset TruncTetVert} {u v : TruncTetVert}
    (hu : u ∈ S₀) (hv : v ∉ S₀) (h1 : u.1.1 = v.1.1) :
    ∃ e₁ e₂ : Sym2 TruncTetVert, e₁ ≠ e₂ ∧
      e₁ ∈ truncTetGraph.edgeBoundaryFinset S₀ ∧ e₂ ∈ truncTetGraph.edgeBoundaryFinset S₀ ∧
      (∀ x ∈ e₁, x.1.1 = u.1.1) ∧ (∀ x ∈ e₂, x.1.1 = u.1.1) := by
  obtain ⟨hk1, hk2, hk3⟩ := truncTetThird_spec u v
  let w : TruncTetVert := ⟨(u.1.1, truncTetThird u v), hk1.symm⟩
  have huv_adj : truncTetGraph.Adj u v := Or.inl ⟨h1, fun h ↦ hv (by
    have : u = v := Subtype.ext (Prod.ext h1 h); rwa [← this])⟩
  let e₂ : Sym2 TruncTetVert := if w ∈ S₀ then s(w, v) else s(u, w)
  refine ⟨s(u, v), e₂, ?_,
    sym2_mem_edgeBoundaryFinset_iff.mpr ⟨huv_adj, Or.inl ⟨hu, hv⟩⟩, ?_,
    by intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> [rfl; exact h1.symm], ?_⟩
  · dsimp [e₂]; split_ifs <;> intro heq <;> rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, h'⟩
    · exact hk2 (congrArg (fun z : TruncTetVert ↦ z.1.2) h).symm
    · exact hk3 (congrArg (fun z : TruncTetVert ↦ z.1.2) h').symm
    · exact hk3 (congrArg (fun z : TruncTetVert ↦ z.1.2) (Sym2.eq_iff.mp heq |>.resolve_right
        (fun h2 ↦ hk2 (congrArg (fun z : TruncTetVert ↦ z.1.2) h2.1).symm)).2).symm
    · exact hk2 (congrArg (fun z : TruncTetVert ↦ z.1.2) h).symm
  · dsimp [e₂]; split_ifs with hw
    · exact sym2_mem_edgeBoundaryFinset_iff.mpr ⟨Or.inl ⟨h1, hk3⟩, Or.inl ⟨hw, hv⟩⟩
    · exact sym2_mem_edgeBoundaryFinset_iff.mpr ⟨Or.inl ⟨rfl, hk2.symm⟩, Or.inl ⟨hu, hw⟩⟩
  · dsimp [e₂]; split_ifs <;> intro x hx <;> rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
      first | rfl | exact h1.symm

private lemma truncTet_isEdgeConnected : truncTetGraph.IsEdgeConnected 3 := by
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, isEdgeConnected_iff_forall_card_edgeBoundaryFinset]
  intro S₀ hS₀ hS₀c
  let splitTri : Fin 4 → Prop := fun i ↦ (∃ u ∈ S₀, u.1.1 = i) ∧ (∃ v ∈ S₀ᶜ, v.1.1 = i)
  by_cases h2 : ∃ i₁ i₂ : Fin 4, i₁ ≠ i₂ ∧ splitTri i₁ ∧ splitTri i₂
  · obtain ⟨i₁, i₂, hi12, ⟨⟨u₁, hu₁, rfl⟩, ⟨v₁, hv₁, hv1⟩⟩,
        ⟨⟨u₂, hu₂, hu2⟩, ⟨v₂, hv₂, hv2⟩⟩⟩ := h2
    rw [Finset.mem_compl] at hv₁ hv₂
    obtain ⟨e₁, e₂, hne12, he₁, he₂, hf₁, hf₂⟩ := truncTet_two_tri_boundary hu₁ hv₁ hv1.symm
    obtain ⟨e₃, _, _, he₃, _, hf₃, _⟩ := truncTet_two_tri_boundary hu₂ hv₂ (hu2.trans hv2.symm)
    have hdiff : ∀ e : Sym2 TruncTetVert, (∀ x ∈ e, x.1.1 = u₁.1.1) → e ≠ e₃ := by
      intro e hf heq; subst heq
      induction e using Sym2.inductionOn with
      | _ a _ => exact hi12 ((hf a (Sym2.mem_mk_left _ _)).symm.trans
          ((hf₃ a (Sym2.mem_mk_left _ _)).trans hu2))
    have hsub : ({e₁, e₂, e₃} : Finset _) ⊆ truncTetGraph.edgeBoundaryFinset S₀ := by
      intro e he; rcases Finset.mem_insert.mp he with rfl | he
      · exact he₁
      · rcases Finset.mem_insert.mp he with rfl | he
        · exact he₂
        · exact Finset.mem_singleton.mp he ▸ he₃
    have hc3 : ({e₁, e₂, e₃} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne12, hdiff e₁ hf₁]),
        Finset.card_pair (hdiff e₂ hf₂)]
    exact hc3 ▸ Finset.card_le_card hsub
  · have hpure_outside : ∃ i₀ : Fin 4, ∀ i ≠ i₀,
        (∀ u : TruncTetVert, u.1.1 = i → u ∈ S₀) ∨ (∀ u : TruncTetVert, u.1.1 = i → u ∉ S₀) := by
      have hex : ∃ i₀ : Fin 4, ∀ i ≠ i₀, ¬ splitTri i :=
        if h : ∃ i₀, splitTri i₀ then
          ⟨h.choose, fun i hi hs ↦ h2 ⟨i, h.choose, hi, hs, h.choose_spec⟩⟩
        else ⟨0, fun i _ hs ↦ h ⟨i, hs⟩⟩
      obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨i₀, fun i hi ↦ ?_⟩
      by_cases hin : ∃ u ∈ S₀, u.1.1 = i
      · exact Or.inl fun u hu ↦ by
          by_contra hnot; exact hi₀ i hi ⟨hin, ⟨u, Finset.mem_compl.mpr hnot, hu⟩⟩
      · exact Or.inr fun u hu hu_in ↦ hin ⟨u, hu_in, hu⟩
    obtain ⟨i₀, hpure⟩ := hpure_outside
    by_cases hs₀ : splitTri i₀
    · obtain ⟨⟨u₀, hu₀, hu₀_eq⟩, ⟨v₀, hv₀, hv₀_eq⟩⟩ := hs₀
      rw [Finset.mem_compl] at hv₀
      obtain ⟨e₁, e₂, hne12, he₁, he₂, hf₁, hf₂⟩ :=
        truncTet_two_tri_boundary hu₀ hv₀ (hu₀_eq.trans hv₀_eq.symm)
      have hex_m : ∃ x : TruncTetVert,
          s(x, truncTetSwap x) ∈ truncTetGraph.edgeBoundaryFinset S₀ := by
        by_cases hsu : truncTetSwap u₀ ∈ S₀
        · by_cases hsv : truncTetSwap v₀ ∈ S₀
          · exact ⟨v₀,
              sym2_mem_edgeBoundaryFinset_iff.mpr ⟨truncTet_adj_swap v₀, Or.inr ⟨hsv, hv₀⟩⟩⟩
          · have hu_in : ∀ w : TruncTetVert, w.1.1 = u₀.1.2 → w ∈ S₀ :=
              (hpure u₀.1.2 (hu₀_eq ▸ u₀.2.symm)).resolve_right fun ho ↦ ho _ rfl hsu
            have hv_out : ∀ w : TruncTetVert, w.1.1 = v₀.1.2 → w ∉ S₀ :=
              (hpure v₀.1.2 (hv₀_eq ▸ v₀.2.symm)).resolve_left fun hi ↦ hsv (hi _ rfl)
            let p : TruncTetVert := ⟨(u₀.1.2, v₀.1.2), fun h ↦ hsv (hu_in _ h.symm)⟩
            exact ⟨p, sym2_mem_edgeBoundaryFinset_iff.mpr
              ⟨truncTet_adj_swap p, Or.inl ⟨hu_in p rfl, hv_out (truncTetSwap p) rfl⟩⟩⟩
        · exact ⟨u₀,
            sym2_mem_edgeBoundaryFinset_iff.mpr ⟨truncTet_adj_swap u₀, Or.inl ⟨hu₀, hsu⟩⟩⟩
      obtain ⟨x, hxm⟩ := hex_m
      have hdiff_m : ∀ e : Sym2 TruncTetVert, (∀ z ∈ e, z.1.1 = u₀.1.1) →
          e ≠ s(x, truncTetSwap x) := fun e hf heq ↦ by
        subst heq
        exact x.2 ((hf x (Sym2.mem_mk_left _ _)).trans
          (hf (truncTetSwap x) (Sym2.mem_mk_right _ _)).symm)
      have hsub : ({e₁, e₂, s(x, truncTetSwap x)} : Finset _) ⊆
          truncTetGraph.edgeBoundaryFinset S₀ := by
        intro e he; rcases Finset.mem_insert.mp he with rfl | he
        · exact he₁
        · rcases Finset.mem_insert.mp he with rfl | he
          · exact he₂
          · exact Finset.mem_singleton.mp he ▸ hxm
      have hc3 : ({e₁, e₂, s(x, truncTetSwap x)} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne12, hdiff_m e₁ hf₁]),
          Finset.card_pair (hdiff_m e₂ hf₂)]
      exact hc3 ▸ Finset.card_le_card hsub
    · have hall_pure : ∀ i : Fin 4,
          (∀ u : TruncTetVert, u.1.1 = i → u ∈ S₀) ∨ (∀ u : TruncTetVert, u.1.1 = i → u ∉ S₀) := by
        intro i; by_cases hi : i = i₀
        · subst hi
          by_cases hin : ∃ u ∈ S₀, u.1.1 = i
          · exact Or.inl fun u hu ↦ by
              by_contra hnot; exact hs₀ ⟨hin, ⟨u, Finset.mem_compl.mpr hnot, hu⟩⟩
          · exact Or.inr fun u hu hu_in ↦ hin ⟨u, hu_in, hu⟩
        · exact hpure i hi
      obtain ⟨u_in, hu_in⟩ := hS₀; obtain ⟨v_out, hv_out⟩ := hS₀c
      rw [Finset.mem_compl] at hv_out
      let a := u_in.1.1; let b := v_out.1.1
      have ha_in := (hall_pure a).resolve_right fun ho ↦ ho u_in rfl hu_in
      have hb_out := (hall_pure b).resolve_left fun hi ↦ hv_out (hi v_out rfl)
      have hab : a ≠ b := fun h ↦ hv_out (ha_in v_out h.symm)
      have hrem_all : ∀ x y : Fin 4, x ≠ y →
          ∃ c d : Fin 4, c ≠ d ∧ c ≠ x ∧ c ≠ y ∧ d ≠ x ∧ d ≠ y := by decide
      obtain ⟨c, d, hcd, hca, hcb, hda, hdb⟩ := hrem_all a b hab
      let mkE : ∀ (i j : Fin 4), i ≠ j → Sym2 TruncTetVert :=
        fun i j hij ↦ s(⟨(i, j), hij⟩, ⟨(j, i), hij.symm⟩)
      have hmk_mem : ∀ {i j} (hij : i ≠ j),
          (∀ u, u.1.1 = i → u ∈ S₀) → (∀ u, u.1.1 = j → u ∉ S₀) →
          mkE i j hij ∈ truncTetGraph.edgeBoundaryFinset S₀ := fun hij hi hj ↦
        sym2_mem_edgeBoundaryFinset_iff.mpr ⟨truncTet_adj_swap _, Or.inl ⟨hi _ rfl, hj _ rfl⟩⟩
      have hhas : ∀ {i j k} (hij : i ≠ j),
          (∃ z ∈ mkE i j hij, z.1.1 = k) ↔ k = i ∨ k = j := by
        intro i j k hij
        refine ⟨fun ⟨z, hz, hzk⟩ ↦ ?_, fun h ↦ h.elim
          (fun hi ↦ ⟨⟨(i, j), hij⟩, Sym2.mem_mk_left _ _, hi.symm⟩)
          (fun hj ↦ ⟨⟨(j, i), hij.symm⟩, Sym2.mem_mk_right _ _, hj.symm⟩)⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact Or.inl hzk.symm
        · exact Or.inr hzk.symm
      let eab := mkE a b hab
      have heab : eab ∈ truncTetGraph.edgeBoundaryFinset S₀ := hmk_mem hab ha_in hb_out
      have hex_cd : ∀ (x : Fin 4), x ≠ a → x ≠ b → ∃ ex ∈ truncTetGraph.edgeBoundaryFinset S₀,
          (∃ z ∈ ex, z.1.1 = x) ∧ ∀ y, y ≠ a → y ≠ b → y ≠ x → ¬ ∃ z ∈ ex, z.1.1 = y := by
        intro x hxa hxb
        rcases hall_pure x with hx_in | hx_out
        · refine ⟨mkE x b hxb, hmk_mem hxb hx_in hb_out, (hhas hxb).mpr (Or.inl rfl),
              fun y _ hyb hyx h ↦ ?_⟩
          rcases (hhas hxb).mp h with rfl | rfl <;> contradiction
        · refine ⟨mkE a x hxa.symm, hmk_mem hxa.symm ha_in hx_out,
              (hhas hxa.symm).mpr (Or.inr rfl), fun y hya _ hyx h ↦ ?_⟩
          rcases (hhas hxa.symm).mp h with rfl | rfl <;> contradiction
      obtain ⟨ec, hec, hc_ec, hd_not_ec⟩ := hex_cd c hca hcb
      obtain ⟨ed, hed, hd_ed, -⟩ := hex_cd d hda hdb
      have hc_not_eab : ¬ ∃ z ∈ eab, z.1.1 = c := fun h ↦ by
        rcases (hhas hab).mp h with rfl | rfl <;> contradiction
      have hd_not_eab : ¬ ∃ z ∈ eab, z.1.1 = d := fun h ↦ by
        rcases (hhas hab).mp h with rfl | rfl <;> contradiction
      have hc3 : ({eab, ec, ed} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h ↦ hc_not_eab (h ▸ hc_ec), fun h ↦ hd_not_eab (h ▸ hd_ed)⟩),
            Finset.card_pair (fun (h : ec = ed) ↦ hd_not_ec d hda hdb hcd.symm (h ▸ hd_ed))]
      have hsub : ({eab, ec, ed} : Finset _) ⊆ truncTetGraph.edgeBoundaryFinset S₀ := by
        intro e he; rcases Finset.mem_insert.mp he with rfl | he
        · exact heab
        · rcases Finset.mem_insert.mp he with rfl | he
          · exact hec
          · exact Finset.mem_singleton.mp he ▸ hed
      exact hc3 ▸ Finset.card_le_card hsub

private lemma truncTet_edist_ge_three : 3 ≤ truncTetGraph.edist truncTetW0 truncTetW1 := by
  have h01 : truncTetW0 ≠ truncTetW1 := by decide
  have hadj01 : ¬ truncTetGraph.Adj truncTetW0 truncTetW1 := by decide
  have hno_mid : ∀ m : TruncTetVert,
      ¬ (truncTetGraph.Adj truncTetW0 m ∧ truncTetGraph.Adj m truncTetW1) := by decide
  have hno_short : ∀ (u v : TruncTetVert) (w : truncTetGraph.Walk u v),
      w.length < 3 → u = truncTetW0 → v = truncTetW1 → False := by
    intro u v w hlen hu hv
    rcases w with _ | ⟨h1, w1⟩
    · exact h01 (hu.symm.trans hv)
    · rcases w1 with _ | ⟨h2, w2⟩
      · exact hadj01 (hu ▸ hv ▸ h1)
      · rcases w2 with _ | ⟨_, _⟩
        · exact hno_mid _ ⟨hu ▸ h1, hv ▸ h2⟩
        · simp only [Walk.length_cons] at hlen; omega
  by_contra! hlt
  obtain ⟨w, hw⟩ := truncTetGraph.exists_walk_of_edist_ne_top (ne_top_of_lt hlt)
  rw [← hw] at hlt
  exact hno_short _ _ w (by exact_mod_cast hlt) rfl rfl

/-- Non-vacuity witness for the cubic spanning path-cycle existence theorem: the $12$-vertex
truncated tetrahedron is claw-free, $3$-edge-connected, and $3$-regular, and admits a nonempty
even-sized terminal set `W` of pairwise extended distance at least `3` together with a spanning
path-cycle system with respect to `W`. -/
theorem exists_witness_theorem_four :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsClawFree ∧
      G.IsEdgeConnected 3 ∧
      G.IsRegularOfDegree 3 ∧
      ∃ W : Set V,
        W.Nonempty ∧
        Even W.ncard ∧
        (W.Pairwise fun u v ↦ 3 ≤ G.edist u v) ∧
        HasSpanningPathCycleSystem G W := by
  let W : Set TruncTetVert := {truncTetW0, truncTetW1}
  have hne01 : truncTetW0 ≠ truncTetW1 := by decide
  have hW_nonempty : W.Nonempty := ⟨truncTetW0, Or.inl rfl⟩
  have hW_even : Even W.ncard := by rw [Set.ncard_pair hne01]; exact ⟨1, rfl⟩
  have hW_dist : W.Pairwise fun u v ↦ 3 ≤ truncTetGraph.edist u v := by
    rintro u (rfl | rfl) v (rfl | rfl) huv
    · exact False.elim (huv rfl)
    · exact truncTet_edist_ge_three
    · rw [edist_comm]; exact truncTet_edist_ge_three
    · exact False.elim (huv rfl)
  exact ⟨TruncTetVert, inferInstance, truncTetGraph, inferInstance,
    truncTet_isClawFree, truncTet_isEdgeConnected, truncTet_isRegularOfDegree,
    W, hW_nonempty, hW_even, hW_dist,
    hasSpanningPathCycleSystem_of_isClawFree_three_regular
      truncTet_isClawFree truncTet_isEdgeConnected truncTet_isRegularOfDegree hW_even hW_dist⟩

end Papers.arxiv_2508_11302
