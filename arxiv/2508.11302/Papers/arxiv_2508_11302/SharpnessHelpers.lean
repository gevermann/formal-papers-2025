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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2508_11302.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Cut Counting, Clique-Ring Blocks, and Star-of-Blocks Helpers

This helper module provides the Section 3 cut-counting toolkit, even-degree edge-connectivity
promotion (`isEdgeConnected_of_even_of_pred`), non-existence obstructions for spanning path-cycle
systems, the clique-ring block graph `blockGraph`, and the star-of-blocks assembly `starBlocksGraph`
used in `Papers.arxiv-2508.11302.SharpnessEdgeConn`.

## Main declarations

- `Papers.arxiv_2508_11302.isEdgeConnected_of_even_of_pred`
- `Papers.arxiv_2508_11302.cutPairs`
- `Papers.arxiv_2508_11302.blockGraph`
- `Papers.arxiv_2508_11302.starBlocksGraph`
- `Papers.arxiv_2508_11302.starBlocksW`

## Source correspondence

- Section 3, even-$r$ edge-connectivity remark (line 407 of `arXiv:2508.11302v1`):
  `isEdgeConnected_of_even_of_pred`.
- Section 3, Proposition 8 construction infrastructure (`\label{prop-1}`, lines 411–532 of
  `arXiv:2508.11302v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_11302

open scoped BigOperators

/-! ### 1. Cut Counting and Even-Degree Edge-Connectivity Promotion -/

/-- Ordered pairs `(u, v)` with `u ∈ S`, `v ∉ S`, and `G.Adj u v`. -/
@[expose] def cutPairs {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Finset (V × V) :=
  (S ×ˢ Sᶜ).filter fun p ↦ G.Adj p.1 p.2

lemma mem_cutPairs_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {u v : V} :
    (u, v) ∈ cutPairs G S ↔ u ∈ S ∧ v ∉ S ∧ G.Adj u v := by
  simp [cutPairs, and_assoc]

lemma card_cutPairs_eq_sum_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (cutPairs G S).card = ∑ u ∈ S, (G.neighborFinset u \ S).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    obtain ⟨hu, hv, hadj⟩ := mem_cutPairs_iff.mp hp
    exact Finset.mem_sigma.mpr ⟨hu, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u v).mpr hadj, hv⟩⟩
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
    exact Prod.ext (congrArg Sigma.fst heq) (eq_of_heq (Sigma.mk.inj heq).2)
  · rintro ⟨u, v⟩ hp
    obtain ⟨hu, hvs⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hvn, hvS⟩ := Finset.mem_sdiff.mp hvs
    exact ⟨(u, v), mem_cutPairs_iff.mpr ⟨hu, hvS, (G.mem_neighborFinset u v).mp hvn⟩, rfl⟩

lemma card_cutPairs_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (cutPairs G Sᶜ).card = (cutPairs G S).card := by
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl) ?_
  · rintro ⟨u, v⟩ hp
    obtain ⟨hu, hv, hadj⟩ := mem_cutPairs_iff.mp hp
    rw [Finset.mem_compl] at hu hv; push Not at hv
    exact mem_cutPairs_iff.mpr ⟨hv, hu, hadj.symm⟩
  · rintro ⟨u, v⟩ hp
    obtain ⟨hu, hv, hadj⟩ := mem_cutPairs_iff.mp hp
    exact ⟨(v, u), mem_cutPairs_iff.mpr ⟨Finset.mem_compl.mpr hv, by simpa using hu, hadj.symm⟩,
      rfl⟩

lemma sum_degree_eq_two_mul_induce_add_card_cutPairs {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ u ∈ S, G.degree u = 2 * (G.induce (S : Set V)).edgeFinset.card + (cutPairs G S).card := by
  have hsplit : ∀ u ∈ S,
      G.degree u = (G.neighborFinset u ∩ S).card + (G.neighborFinset u \ S).card := fun u _ ↦ by
    rw [← G.card_neighborFinset_eq_degree, Finset.card_inter_add_card_sdiff]
  have hind : ∑ u ∈ S, (G.neighborFinset u ∩ S).card =
      2 * (G.induce (S : Set V)).edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges (G := G.induce (S : Set V)),
      ← Finset.sum_attach S fun u ↦ (G.neighborFinset u ∩ S).card]
    refine Finset.sum_equiv (Equiv.refl _) (fun _ ↦ by simp) fun ⟨u, _⟩ _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_inter.mp hw).2⟩)
      (fun w hw ↦ ((G.induce (S : Set V)).mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).1))
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨w, hw⟩ hmem ↦ ⟨w, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset u w).mpr
          (((G.induce (S : Set V)).mem_neighborFinset _ _).mp hmem), hw⟩, rfl⟩)
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hind, card_cutPairs_eq_sum_sdiff]

lemma isEdgeConnected_iff_forall_card_cutPairs {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} :
    G.IsEdgeConnected k ↔
      ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → k ≤ (cutPairs G S).card := by
  constructor
  · intro hconn S ⟨u, hu⟩ ⟨v, hv⟩
    by_contra! hlt
    let E : Finset (Sym2 V) := (cutPairs G S).image fun p ↦ s(p.1, p.2)
    have henc : (E : Set (Sym2 V)).encard < (k : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast (Finset.card_image_le.trans_lt hlt)
    obtain ⟨p⟩ := SimpleGraph.isEdgeConnected_iff.mp hconn henc u v
    obtain ⟨d, -, hd1, hd2⟩ :=
      p.exists_boundary_dart (S : Set V) hu (by simpa [Finset.mem_compl] using hv)
    have hadj := SimpleGraph.deleteEdges_adj.mp d.adj
    exact hadj.2
      (Finset.mem_image.mpr ⟨(d.fst, d.snd), mem_cutPairs_iff.mpr ⟨hd1, hd2, hadj.1⟩, rfl⟩)
  · intro hcut
    rw [SimpleGraph.isEdgeConnected_iff]
    intro F hF u v
    by_contra hnr
    classical
    let S : Finset V := Finset.univ.filter fun x ↦ (G.deleteEdges F).Reachable u x
    let φ : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
    have hinj : Set.InjOn φ (cutPairs G S : Set (V × V)) := by
      rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
      obtain ⟨hx₁, _, _⟩ := mem_cutPairs_iff.mp hp₁
      obtain ⟨_, hy₂, _⟩ := mem_cutPairs_iff.mp hp₂
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact (hy₂ hx₁).elim]
    have hmaps : Set.MapsTo φ (cutPairs G S : Set (V × V)) F := by
      rintro ⟨x, y⟩ hp
      obtain ⟨hx, hy, hxy⟩ := mem_cutPairs_iff.mp hp
      by_contra hnotF
      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y,
        (Finset.mem_filter.mp hx).2.trans (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hnotF⟩).reachable⟩)
    have hle : ((cutPairs G S).card : ℕ∞) ≤ F.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact Set.encard_le_encard_of_injOn hmaps hinj
    have hk : (k : ℕ∞) ≤ ((cutPairs G S).card : ℕ∞) :=
      by exact_mod_cast hcut S ⟨u, by simp [S]⟩ ⟨v, Finset.mem_compl.mpr (by simpa [S] using hnr)⟩
    exact not_lt_of_ge (hk.trans hle) hF

/-- For every even integer `r`, every finite `(r - 1)`-edge-connected `r`-regular graph `G` is
`r`-edge-connected. -/
theorem isEdgeConnected_of_even_of_pred
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (heven : Even r) (hconn : G.IsEdgeConnected (r - 1)) (hreg : G.IsRegularOfDegree r) :
    G.IsEdgeConnected r := by
  by_cases hr0 : r = 0
  · subst hr0; exact SimpleGraph.IsEdgeConnected.zero
  · obtain ⟨m, rfl⟩ := heven
    have hm : 1 ≤ m := by omega
    classical
    let _ : Fintype V := Fintype.ofFinite V
    have hconn' : G.IsEdgeConnected ((m + m - 1 : ℕ) : ℕ∞) := by
      have hcast : ((m + m : ℕ) : ℕ∞) - 1 = ((m + m - 1 : ℕ) : ℕ∞) := by
        rw [← Nat.cast_one, ← ENat.natCast_sub]
      rwa [← hcast]
    rw [isEdgeConnected_iff_forall_card_cutPairs] at hconn' ⊢
    intro S hS hSc
    have hge := hconn' S hS hSc
    have hsum := sum_degree_eq_two_mul_induce_add_card_cutPairs G S
    have hd : ∀ u ∈ S,
        @SimpleGraph.degree V G u (Subtype.fintype (· ∈ G.neighborSet u)) = m + m :=
      fun u _ ↦ (congrArg (@SimpleGraph.degree V G u)
        (Subsingleton.elim _ (‹G.LocallyFinite› u))).trans (hreg u)
    rw [Finset.sum_congr rfl hd, Finset.sum_const, smul_eq_mul] at hsum
    have heven_lhs : (S.card * (m + m)) % 2 = 0 := by
      rw [Nat.mul_mod, show (m + m) % 2 = 0 by omega, mul_zero, Nat.zero_mod]
    omega

/-! ### 2. Non-Existence Obstructions, Clique-Union Helper, and Transport to `Fin n` -/

lemma exists_adj_of_subset_clique_union {V : Type*} {G : SimpleGraph V} {r : ℕ}
    {C R : Set V} (hC : G.IsClique C) (hRfin : R.Finite) (hRcard : R.ncard + 2 ≤ r)
    {s : Finset V} (hs : (s : Set V) ⊆ C ∪ R) (hcard : r ≤ s.card) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ G.Adj x y := by
  classical
  let Rfin : Finset V := hRfin.toFinset
  have hRfin_card : Rfin.card = R.ncard := (Set.ncard_eq_toFinset_card R hRfin).symm
  have hs_diff : 2 ≤ (s \ Rfin).card := by
    have hle := Finset.card_sdiff_add_card_inter s Rfin
    have hint : (s ∩ Rfin).card ≤ Rfin.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (s \ Rfin).card)
  obtain ⟨hxs, hxR⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hys, hyR⟩ := Finset.mem_sdiff.mp hy
  exact ⟨x, hxs, y, hys, hxy, hC
    ((hs hxs).resolve_right fun h ↦ hxR (hRfin.mem_toFinset.mpr h))
    ((hs hys).resolve_right fun h ↦ hyR (hRfin.mem_toFinset.mpr h)) hxy⟩

lemma not_hasSpanningPathCycleSystem_star_of_blocks
    {S U : Type*} [Fintype S] [Finite U] {B : ℕ}
    {G : SimpleGraph (S ⊕ (Fin B × U))}
    (hB_disj : ∀ (j₁ j₂ : Fin B) (u₁ u₂ : U),
      j₁ ≠ j₂ → ¬ G.Adj (.inr (j₁, u₁)) (.inr (j₂, u₂)))
    (w₀ : U) (hB : Fintype.card S + 2 ≤ B) :
    ¬ HasSpanningPathCycleSystem G
        ((Sum.inl '' (Set.univ : Set S)) ∪ Set.range (fun j : Fin B ↦ Sum.inr (j, w₀))) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let W : Set (S ⊕ (Fin B × U)) :=
    (Sum.inl '' (Set.univ : Set S)) ∪ Set.range (fun j : Fin B ↦ Sum.inr (j, w₀))
  intro hsys
  obtain ⟨F, hFG, hFdeg⟩ := (hasSpanningPathCycleSystem_iff_exists_degree_subgraph G W).mp hsys
  have hdegF : ∀ v, F.degree v = pathCycleDegree W v := fun v ↦ by
    rw [← F.ncard_neighborSet, hFdeg v]
  have hinl_mem : ∀ x : S, Sum.inl x ∈ W := fun x ↦ Or.inl ⟨x, Set.mem_univ x, rfl⟩
  have hinr_mem_iff : ∀ (j : Fin B) (u : U), Sum.inr (j, u) ∈ W ↔ u = w₀ := by
    intro j u
    simp only [W, Set.mem_union, Set.mem_image, Set.mem_univ, true_and, reduceCtorEq, exists_false,
      Set.mem_range, Sum.inr.injEq, Prod.mk.injEq, false_or]
    exact ⟨fun ⟨_, _, hu⟩ ↦ hu.symm, fun hu ↦ ⟨j, rfl, hu.symm⟩⟩
  have hex_edge : ∀ j : Fin B, ∃ (u : U) (x : S), F.Adj (.inr (j, u)) (.inl x) := by
    intro j
    by_contra! hno
    let emb : U ↪ S ⊕ (Fin B × U) :=
      ⟨fun u : U ↦ Sum.inr (j, u), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
    let Bj : Finset (S ⊕ (Fin B × U)) := Finset.univ.map emb
    have hcut0 : cutPairs F Bj = ∅ := by
      ext ⟨v₁, v₂⟩
      simp only [mem_cutPairs_iff, Finset.notMem_empty, iff_false, not_and]
      intro hv₁ hv₂ hadj
      obtain ⟨u₁, -, rfl⟩ := Finset.mem_map.mp hv₁
      rcases v₂ with x | ⟨j₂, u₂⟩
      · exact hno u₁ x hadj
      · by_cases hjj : j = j₂
        · subst hjj; exact hv₂ (Finset.mem_map.mpr ⟨u₂, Finset.mem_univ u₂, rfl⟩)
        · exact hB_disj j j₂ u₁ u₂ hjj (hFG hadj)
    have hsum_even := sum_degree_eq_two_mul_induce_add_card_cutPairs F Bj
    rw [hcut0, Finset.card_empty, add_zero] at hsum_even
    have hsum_Bj : ∑ v ∈ Bj, F.degree v = 1 + 2 * (Fintype.card U - 1) := by
      rw [Finset.sum_map]
      have hfn : ∀ u : U, F.degree (emb u) = pathCycleDegree W (.inr (j, u)) :=
        fun u ↦ hdegF (.inr (j, u))
      rw [Finset.sum_congr rfl fun u _ ↦ hfn u,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)]
      have hw₀ : pathCycleDegree W (.inr (j, w₀)) = 1 :=
        pathCycleDegree_of_mem ((hinr_mem_iff j w₀).mpr rfl)
      have hother : ∀ u ∈ Finset.univ.erase w₀, pathCycleDegree W (.inr (j, u)) = 2 := fun u hu ↦
        pathCycleDegree_of_notMem (mt (hinr_mem_iff j u).mp (Finset.ne_of_mem_erase hu))
      rw [hw₀, Finset.sum_congr rfl hother, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ, mul_comm]
    omega
  choose uOf xOf hadjF using hex_edge
  have hx_inj : Function.Injective xOf := by
    intro j₁ j₂ hx_eq
    by_contra hne
    have h1 : F.Adj (.inl (xOf j₁)) (.inr (j₁, uOf j₁)) := (hadjF j₁).symm
    have h2 : F.Adj (.inl (xOf j₁)) (.inr (j₂, uOf j₂)) := hx_eq ▸ (hadjF j₂).symm
    have hpair_sub : ({Sum.inr (j₁, uOf j₁), Sum.inr (j₂, uOf j₂)} : Set (S ⊕ (Fin B × U))) ⊆
        F.neighborSet (.inl (xOf j₁)) := fun _ hz ↦ by rcases hz with rfl | rfl <;> assumption
    have hne_pair : (Sum.inr (j₁, uOf j₁) : S ⊕ (Fin B × U)) ≠ Sum.inr (j₂, uOf j₂) :=
      fun h ↦ hne (Prod.mk.inj (Sum.inr.inj h)).1
    have hle2 : 2 ≤ (F.neighborSet (.inl (xOf j₁))).ncard := by
      rw [← Set.ncard_pair hne_pair]; exact Set.ncard_le_ncard hpair_sub (Set.toFinite _)
    rw [hFdeg (.inl (xOf j₁)), pathCycleDegree_of_mem (hinl_mem (xOf j₁))] at hle2; omega
  have hcard_le := Fintype.card_le_of_injective xOf hx_inj
  rw [Fintype.card_fin] at hcard_le; omega

lemma not_hasSpanningPathCycleSystem_balanced_bipartite
    {X : Type*} [Finite X] {G : SimpleGraph (X ⊕ X)}
    (hbip : ∀ x₁ x₂ : X, ¬ G.Adj (.inl x₁) (.inl x₂) ∧ ¬ G.Adj (.inr x₁) (.inr x₂))
    {x₁ x₂ : X} (hne : x₁ ≠ x₂) :
    ¬ HasSpanningPathCycleSystem G ({Sum.inl x₁, Sum.inl x₂} : Set (X ⊕ X)) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let W : Set (X ⊕ X) := {Sum.inl x₁, Sum.inl x₂}
  intro hsys
  obtain ⟨F, hFG, hFdeg⟩ := (hasSpanningPathCycleSystem_iff_exists_degree_subgraph G W).mp hsys
  have hdegF : ∀ v, F.degree v = pathCycleDegree W v := fun v ↦ by
    rw [← F.ncard_neighborSet, hFdeg v]
  let embL : X ↪ X ⊕ X := ⟨Sum.inl, Sum.inl_injective⟩
  let L : Finset (X ⊕ X) := Finset.univ.map embL
  let R : Finset (X ⊕ X) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hLc : Lᶜ = R := by ext v; rcases v with x | y <;> simp [L, R, embL]
  have hindL : (F.induce (L : Set (X ⊕ X))).edgeFinset = ∅ := by
    ext e; induction e using Sym2.inductionOn with | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj,
        Finset.notMem_empty, iff_false]
      intro hadj
      obtain ⟨xa, -, ha⟩ := Finset.mem_map.mp a.2
      obtain ⟨xb, -, hb⟩ := Finset.mem_map.mp b.2
      exact (hbip xa xb).1 (by have h := hFG hadj; rwa [← ha, ← hb] at h)
  have hindR : (F.induce (R : Set (X ⊕ X))).edgeFinset = ∅ := by
    ext e; induction e using Sym2.inductionOn with | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj,
        Finset.notMem_empty, iff_false]
      intro hadj
      obtain ⟨ya, -, ha⟩ := Finset.mem_map.mp a.2
      obtain ⟨yb, -, hb⟩ := Finset.mem_map.mp b.2
      exact (hbip ya yb).2 (by have h := hFG hadj; rwa [← ha, ← hb] at h)
  have hsumL := sum_degree_eq_two_mul_induce_add_card_cutPairs F L
  have hsumR := sum_degree_eq_two_mul_induce_add_card_cutPairs F R
  rw [hindL, Finset.card_empty, mul_zero, zero_add] at hsumL
  have hcutR : (cutPairs F R).card = (cutPairs F L).card := by rw [← hLc, card_cutPairs_compl]
  rw [hindR, Finset.card_empty, mul_zero, zero_add, hcutR] at hsumR
  have heq_sums : ∑ v ∈ L, F.degree v = ∑ v ∈ R, F.degree v := hsumL.trans hsumR.symm
  have hR_val : ∑ v ∈ R, F.degree v = 2 * Fintype.card X := by
    rw [Finset.sum_map]
    have h2 : ∀ y : X, F.degree (.inr y) = 2 := fun y ↦
      (hdegF _).trans (pathCycleDegree_of_notMem (by simp [W]))
    simp [h2, mul_comm]
  have hL_val : ∑ v ∈ L, F.degree v = 2 + 2 * (Fintype.card X - 2) := by
    rw [Finset.sum_map]
    have hfn : ∀ x : X, F.degree (embL x) = pathCycleDegree W (.inl x) := fun x ↦ hdegF (.inl x)
    rw [Finset.sum_congr rfl fun x _ ↦ hfn x]
    have hx₁_mem : x₁ ∈ (Finset.univ : Finset X) := Finset.mem_univ x₁
    have hx₂_mem : x₂ ∈ Finset.univ.erase x₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x₂⟩
    rw [← Finset.add_sum_erase _ _ hx₁_mem, ← Finset.add_sum_erase _ _ hx₂_mem]
    have hd_rest : ∀ x ∈ (Finset.univ.erase x₁).erase x₂, pathCycleDegree W (.inl x) = 2 :=
      fun x hx ↦ pathCycleDegree_of_notMem (by
        simp [W, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1])
    rw [pathCycleDegree_of_mem (by simp [W] : Sum.inl x₁ ∈ W),
      pathCycleDegree_of_mem (by simp [W] : Sum.inl x₂ ∈ W),
      Finset.sum_congr rfl hd_rest, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hx₂_mem, Finset.card_erase_of_mem hx₁_mem, Finset.card_univ]
    omega
  have hcard_ge2 : 2 ≤ Fintype.card X := by
    rw [← Finset.card_pair hne]; exact Finset.card_le_univ _
  omega

lemma transport_counterexample_to_fin
    {V : Type*} [Fintype V] {G₀ : SimpleGraph V} [DecidableRel G₀.Adj]
    {r k n : ℕ} {W₀ : Set V} (hn : Fintype.card V = n)
    (hconn : G₀.IsEdgeConnected k) (hreg : G₀.IsRegularOfDegree r)
    (hWsub : W₀ ⊂ Set.univ) (hWeven : Even W₀.ncard)
    (hWdist : W₀.Pairwise fun u v ↦ 3 ≤ G₀.edist u v)
    (hnsys : ¬ HasSpanningPathCycleSystem G₀ W₀) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      (IsStarFree G₀ r → IsStarFree G r) ∧
      (¬ IsStarFree G₀ r → ¬ IsStarFree G r) ∧
      G.IsEdgeConnected k ∧
      G.IsRegularOfDegree r ∧
      ∃ W : Set (Fin n),
        W ⊂ Set.univ ∧
        Even W.ncard ∧
        (W.Pairwise fun u v ↦ 3 ≤ G.edist u v) ∧
        ¬ HasSpanningPathCycleSystem G W := by
  classical
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hn
  let G : SimpleGraph (Fin n) := G₀.comap e.symm
  let iso : G ≃g G₀ := SimpleGraph.Iso.comap e.symm G₀
  let W : Set (Fin n) := e '' W₀
  refine ⟨G, inferInstance, ?_, ?_, ?_, ?_, W, ?_, ?_, ?_, ?_⟩
  · exact fun hs ⟨emb⟩ ↦ hs ⟨iso.toEmbedding.comp emb⟩
  · exact fun hns hs ↦ hns fun ⟨emb⟩ ↦ hs ⟨iso.symm.toEmbedding.comp emb⟩
  · rw [isEdgeConnected_iff_forall_card_cutPairs] at hconn ⊢
    intro S hS hSc
    let S₀ : Finset V := S.map e.symm.toEmbedding
    obtain ⟨i₀, hi₀⟩ := hS
    obtain ⟨j₀, hj₀⟩ := hSc
    have hS₀ : S₀.Nonempty := ⟨e.symm i₀, Finset.mem_map.mpr ⟨i₀, hi₀, rfl⟩⟩
    have hS₀c : S₀ᶜ.Nonempty := ⟨e.symm j₀, Finset.mem_compl.mpr fun hm ↦ by
      obtain ⟨i, hi, heq⟩ := Finset.mem_map.mp hm
      exact (Finset.mem_compl.mp hj₀) (e.symm.injective heq ▸ hi)⟩
    have hbij : (cutPairs G₀ S₀).card = (cutPairs G S).card := by
      refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) ?_
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (e.injective (Prod.mk.inj h).1)
          (e.injective (Prod.mk.inj h).2)) ?_
      · rintro ⟨u, v⟩ hp
        obtain ⟨hu, hv, hadj⟩ := mem_cutPairs_iff.mp hp
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
        have hvS : e v ∉ S := fun hm ↦ hv (Finset.mem_map.mpr ⟨e v, hm, e.symm_apply_apply v⟩)
        have hadjG : G.Adj (e (e.symm i)) (e v) := by
          change G₀.Adj (e.symm (e (e.symm i))) (e.symm (e v))
          rwa [e.symm_apply_apply, e.symm_apply_apply]
        exact mem_cutPairs_iff.mpr ⟨by simpa using hi, hvS, hadjG⟩
      · rintro ⟨i, j⟩ hp
        obtain ⟨hi, hj, hadj⟩ := mem_cutPairs_iff.mp hp
        have hu : e.symm i ∈ S₀ := Finset.mem_map.mpr ⟨i, hi, rfl⟩
        have hv : e.symm j ∉ S₀ := fun hm ↦ by
          obtain ⟨i', hi', heq⟩ := Finset.mem_map.mp hm
          exact hj (e.symm.injective heq ▸ hi')
        exact ⟨(e.symm i, e.symm j), mem_cutPairs_iff.mpr ⟨hu, hv, hadj⟩, by simp⟩
    rw [← hbij]
    exact hconn S₀ hS₀ hS₀c
  · intro i
    rw [← G.ncard_neighborSet i]
    have hnbr : G.neighborSet i = e '' G₀.neighborSet (e.symm i) := by
      ext j
      simp only [SimpleGraph.mem_neighborSet, G, SimpleGraph.comap_adj, Set.mem_image]
      exact ⟨fun h ↦ ⟨e.symm j, h, e.apply_symm_apply j⟩,
        fun ⟨u, hu, hju⟩ ↦ by subst hju; simpa using hu⟩
    rw [hnbr, Set.ncard_image_of_injective _ e.injective, G₀.ncard_neighborSet, hreg]
  · rw [Set.ssubset_univ_iff] at hWsub ⊢
    intro hWu
    apply hWsub
    ext u
    refine ⟨fun _ ↦ Set.mem_univ u, fun _ ↦ ?_⟩
    have heu : e u ∈ W := by rw [hWu]; exact Set.mem_univ _
    exact e.injective.mem_set_image.mp heu
  · rwa [Set.ncard_image_of_injective _ e.injective]
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    have huv : u ≠ v := fun h ↦ hne (congrArg e h)
    have heq : G₀.edist u v = G.edist (e u) (e v) := by
      have h := iso.edist_eq (e u) (e v)
      have hu' : iso (e u) = u := e.symm_apply_apply u
      have hv' : iso (e v) = v := e.symm_apply_apply v
      rwa [hu', hv'] at h
    rw [← heq]
    exact hWdist hu hv huv
  · intro hsys
    obtain ⟨F, hFG, hFdeg⟩ := (hasSpanningPathCycleSystem_iff_exists_degree_subgraph G W).mp hsys
    let F₀ : SimpleGraph V := F.comap e
    have hF₀_le : F₀ ≤ G₀ := fun u v hadj ↦ by
      have h : G₀.Adj (e.symm (e u)) (e.symm (e v)) := hFG hadj
      rwa [e.symm_apply_apply, e.symm_apply_apply] at h
    have hF₀_deg : ∀ u : V, (F₀.neighborSet u).ncard = pathCycleDegree W₀ u := by
      intro u
      have hnbr : F₀.neighborSet u = e.symm '' F.neighborSet (e u) := by
        ext v
        simp only [SimpleGraph.mem_neighborSet, F₀, SimpleGraph.comap_adj, Set.mem_image]
        exact ⟨fun h ↦ ⟨e v, h, e.symm_apply_apply v⟩, fun ⟨_, hj, hje⟩ ↦ by subst hje; simpa⟩
      have hmem : e u ∈ W ↔ u ∈ W₀ := e.injective.mem_set_image
      rw [hnbr, Set.ncard_image_of_injective _ e.symm.injective, hFdeg (e u)]
      by_cases hu : u ∈ W₀
      · rw [pathCycleDegree_of_mem (hmem.mpr hu), pathCycleDegree_of_mem hu]
      · rw [pathCycleDegree_of_notMem (mt hmem.mp hu), pathCycleDegree_of_notMem hu]
    exact hnsys ((hasSpanningPathCycleSystem_iff_exists_degree_subgraph _ _).mpr
      ⟨F₀, hF₀_le, hF₀_deg⟩)

/-! ### 3. Unified Clique-Ring Block `blockGraph` -/

/-- Vertex type of a clique-ring block: cyclic clique index in `ZMod L` paired with fiber
coordinate in `Fin (r - 1)`. -/
abbrev BlockVert (r L : ℕ) := ZMod L × Fin (r - 1)

/-- Predicate marking cyclic step edges removed from the `(r - 1)`-clique ring to create
attachment vertices of degree `r - 1` and the diagonal pair. -/
private def isRemovedStep {r : ℕ} (m L : ℕ) (s : ZMod L) (a : Fin (r - 1)) : Prop :=
  (s = 0 ∧ a.1 = 0) ∨ (s = (-1 : ZMod L) ∧ a.1 = 1) ∨
  (a.1 = 0 ∧ ∃ k : ℕ, 1 ≤ k ∧ k < m ∧ s = (2 * k : ℕ))

/-- Diagonal shortcut edge between `(1, 0)` and `(-1, 1)` restoring `r`-regularity after removing
the `(0, 0) ↔ (1, 0)` and `(-1, 1) ↔ (0, 1)` steps. -/
private def isDiagPair {r L : ℕ} (u v : BlockVert r L) : Prop :=
  (u.1 = 1 ∧ u.2.1 = 0 ∧ v.1 = (-1 : ZMod L) ∧ v.2.1 = 1) ∨
  (v.1 = 1 ∧ v.2.1 = 0 ∧ u.1 = (-1 : ZMod L) ∧ u.2.1 = 1)

/-- Adjacency relation of the clique-ring block `blockGraph r m L hL`. -/
def blockAdj (r m L : ℕ) (u v : BlockVert r L) : Prop :=
  (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
  (v.1 = u.1 + 1 ∧ u.2 = v.2 ∧ ¬ isRemovedStep m L u.1 u.2) ∨
  (u.1 = v.1 + 1 ∧ u.2 = v.2 ∧ ¬ isRemovedStep m L v.1 v.2) ∨
  isDiagPair u v

private lemma zmod_cast_inj_of_lt {L a b : ℕ} (ha : a < L) (hb : b < L)
    (heq : (a : ZMod L) = (b : ZMod L)) : a = b := by
  rw [← ZMod.val_natCast_of_lt ha, ← ZMod.val_natCast_of_lt hb, heq]

private lemma zmod_neg_one_eq_cast (L : ℕ) (hL : 1 ≤ L) :
    (-1 : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by
  have h1 : (((L - 1 : ℕ) : ZMod L) + 1) = 0 := by
    have : ((L - 1 : ℕ) : ZMod L) + ((1 : ℕ) : ZMod L) = (((L - 1 + 1 : ℕ)) : ZMod L) :=
      (Nat.cast_add (L - 1) 1).symm
    rw [Nat.cast_one] at this
    rw [this, show L - 1 + 1 = L by omega, ZMod.natCast_self]
  linear_combination -h1

private lemma zmod_one_ne_zero {L : ℕ} (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := fun h0 ↦ by
  have hcast : ((1 : ℕ) : ZMod L) = ((0 : ℕ) : ZMod L) := by simpa using h0
  have := zmod_cast_inj_of_lt (by omega) (by omega) hcast; omega

private lemma zmod_two_ne_zero {L : ℕ} (hL : 3 ≤ L) : (2 : ZMod L) ≠ 0 := fun h0 ↦ by
  have hcast : ((2 : ℕ) : ZMod L) = ((0 : ℕ) : ZMod L) := by simpa using h0
  have := zmod_cast_inj_of_lt (by omega) (by omega) hcast; omega

/-- Clique-ring block graph on `BlockVert r L` with `2 * m` attachment vertices of degree `r - 1`
and all other vertices of degree `r`. -/
@[expose] def blockGraph (r m L : ℕ) (hL : 2 * m + 6 ≤ L) :
    SimpleGraph (BlockVert r L) where
  Adj := blockAdj r m L
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | (h1 | h2)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2.symm, h2 ▸ h3⟩))
    · exact Or.inr (Or.inl ⟨h1, h2.symm, h2.symm ▸ h3⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))⟩
  loopless := ⟨fun _ h ↦ by
    have h10 := zmod_one_ne_zero (L := L) (by omega)
    rcases h with ⟨_, hne⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | (⟨_, ha0, _, ha1⟩ | ⟨_, ha0, _, ha1⟩)
    · exact hne rfl
    · exact h10 (by linear_combination -h1)
    · exact h10 (by linear_combination -h1)
    · omega
    · omega⟩

/-- The `t`-th attachment vertex (`t : Fin (2 * m)`) in `blockGraph r m L hL`. -/
@[expose] def blockAtt {r m L : ℕ} (hr : 4 ≤ r) (t : Fin (2 * m)) : BlockVert r L :=
  if t.1 = 0 then (0, ⟨0, by omega⟩)
  else if t.1 = 1 then (0, ⟨1, by omega⟩)
  else ((t.1 : ZMod L), ⟨0, by omega⟩)

/-- Distinguished non-attachment vertex in `blockGraph r m L hL` at distance at least `2` from all
attachment vertices. -/
@[expose] def blockW0 {r m L : ℕ} (hr : 4 ≤ r) : BlockVert r L :=
  (((2 * m + 2 : ℕ) : ZMod L), ⟨0, by omega⟩)

lemma blockAtt_injective {r m L : ℕ} (hr : 4 ≤ r) (hL : 2 * m + 6 ≤ L) :
    Function.Injective (blockAtt (m := m) (L := L) hr) := by
  intro t₁ t₂ heq
  have hf := congrArg Prod.fst heq
  have hs := congrArg (fun p ↦ p.2.1) heq
  dsimp [blockAtt] at hf hs
  by_cases h10 : t₁.1 = 0 <;> by_cases h20 : t₂.1 = 0
  · exact Fin.ext (h10.trans h20.symm)
  · by_cases h21 : t₂.1 = 1
    · simp [h10, h21] at hs
    · simp only [h10, h20, h21, ↓reduceIte] at hf
      have hcast : ((0 : ℕ) : ZMod L) = (t₂.1 : ZMod L) := by simpa using hf
      have := zmod_cast_inj_of_lt (by omega) (by omega) hcast; omega
  · by_cases h11 : t₁.1 = 1
    · simp [h11, h20] at hs
    · simp only [h10, h11, h20, ↓reduceIte] at hf
      have hcast : (t₁.1 : ZMod L) = ((0 : ℕ) : ZMod L) := by simpa using hf
      have := zmod_cast_inj_of_lt (by omega) (by omega) hcast; omega
  · by_cases h11 : t₁.1 = 1 <;> by_cases h21 : t₂.1 = 1
    · exact Fin.ext (h11.trans h21.symm)
    · simp [h11, h20, h21] at hs
    · simp [h10, h11, h21] at hs
    · simp only [h10, h11, h20, h21, ↓reduceIte] at hf
      exact Fin.ext (zmod_cast_inj_of_lt (by omega) (by omega) hf)

lemma blockAtt_zero_adj_one {r m L : ℕ} (hr : 4 ≤ r) (hm : 1 ≤ m)
    (hL : 2 * m + 6 ≤ L) :
    (blockGraph r m L hL).Adj
      (blockAtt (m := m) hr ⟨0, by omega⟩) (blockAtt (m := m) hr ⟨1, by omega⟩) :=
  Or.inl ⟨by simp [blockAtt], by simp [blockAtt]⟩

private lemma mem_range_blockAtt_iff {r m L : ℕ} (hr : 4 ≤ r) (hm : 1 ≤ m)
    (u : BlockVert r L) :
    u ∈ Set.range (blockAtt (m := m) hr) ↔
      (u.1 = 0 ∧ (u.2.1 = 0 ∨ u.2.1 = 1)) ∨
      (u.2.1 = 0 ∧ ∃ n : ℕ, 2 ≤ n ∧ n < 2 * m ∧ u.1 = (n : ZMod L)) := by
  constructor
  · rintro ⟨t, rfl⟩; dsimp [blockAtt]
    split_ifs with ht0 ht1
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · exact Or.inr ⟨rfl, t.1, by omega, t.2, rfl⟩
  · rintro (⟨hs0, ha0 | ha1⟩ | ⟨ha0, n, hn2, hnm, hsn⟩)
    · exact ⟨⟨0, by omega⟩, by ext <;> simp [blockAtt, hs0, ha0]⟩
    · exact ⟨⟨1, by omega⟩, by ext <;> simp [blockAtt, hs0, ha1]⟩
    · refine ⟨⟨n, hnm⟩, ?_⟩
      have hn0 : n ≠ 0 := by omega
      have hn1 : n ≠ 1 := by omega
      ext <;> simp [blockAtt, hn0, hn1, hsn, ha0]

private lemma blockW0_notMem_att {r m L : ℕ} (hr : 4 ≤ r) (hm : 1 ≤ m)
    (hL : 2 * m + 6 ≤ L) :
    blockW0 (m := m) (L := L) hr ∉ Set.range (blockAtt (m := m) (L := L) hr) := by
  rw [mem_range_blockAtt_iff hr hm]
  rintro (⟨h0, _⟩ | ⟨_, n, _, hnm, heq⟩)
  · have := zmod_cast_inj_of_lt (by omega : 2 * m + 2 < L) (by omega : 0 < L)
      (by simpa [blockW0] using h0); omega
  · have := zmod_cast_inj_of_lt (by omega : 2 * m + 2 < L) (by omega) heq; omega

private lemma blockW0_adj_notMem_att {r m L : ℕ} (hr : 4 ≤ r) (hm : 1 ≤ m)
    (hL : 2 * m + 6 ≤ L) {u : BlockVert r L}
    (hadj : (blockGraph r m L hL).Adj (blockW0 (m := m) hr) u) :
    u ∉ Set.range (blockAtt (m := m) hr) := by
  rw [mem_range_blockAtt_iff hr hm]
  have hs_cases : u.1 = ((2 * m + 2 : ℕ) : ZMod L) ∨
      u.1 = ((2 * m + 3 : ℕ) : ZMod L) ∨ u.1 = ((2 * m + 1 : ℕ) : ZMod L) := by
    rcases hadj with ⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | (⟨h1, _, _, _⟩ | ⟨_, _, h1, _⟩)
    · exact Or.inl h1.symm
    · refine Or.inr (Or.inl ?_)
      change u.1 = ((2 * m + 2 : ℕ) : ZMod L) + 1 at h1; rw [h1]; push_cast; ring
    · refine Or.inr (Or.inr ?_)
      change ((2 * m + 2 : ℕ) : ZMod L) = u.1 + 1 at h1
      have h2 : u.1 + 1 = ((2 * m + 1 : ℕ) : ZMod L) + 1 := by
        rw [← h1]; push_cast; ring
      exact add_right_cancel h2
    · have hcast : ((2 * m + 2 : ℕ) : ZMod L) = ((1 : ℕ) : ZMod L) := by
        simpa [blockW0] using h1
      have := zmod_cast_inj_of_lt (by omega) (by omega) hcast; omega
    · change ((2 * m + 2 : ℕ) : ZMod L) = (-1 : ZMod L) at h1
      rw [zmod_neg_one_eq_cast L (by omega)] at h1
      have := zmod_cast_inj_of_lt (by omega) (by omega) h1; omega
  rintro (⟨hu0, _⟩ | ⟨_, n, _, hnm, hun⟩)
  · rcases hs_cases with hs | hs | hs
    · have hcast : ((0 : ℕ) : ZMod L) = ((2 * m + 2 : ℕ) : ZMod L) := by simpa [hu0] using hs
      have := zmod_cast_inj_of_lt (by omega) (by omega) hcast; omega
    · have hcast : ((0 : ℕ) : ZMod L) = ((2 * m + 3 : ℕ) : ZMod L) := by simpa [hu0] using hs
      have := zmod_cast_inj_of_lt (by omega) (by omega) hcast; omega
    · have hcast : ((0 : ℕ) : ZMod L) = ((2 * m + 1 : ℕ) : ZMod L) := by simpa [hu0] using hs
      have := zmod_cast_inj_of_lt (by omega) (by omega) hcast; omega
  · rcases hs_cases with hs | hs | hs <;> {
      rw [hun] at hs; have := zmod_cast_inj_of_lt (by omega) (by omega) hs; omega }

private def nonCliqueNbrs (r m L : ℕ) (u : BlockVert r L) : Set (BlockVert r L) :=
  {v | v.1 ≠ u.1 ∧ blockAdj r m L u v}

private lemma nonCliqueNbrs_ncard {r m L : ℕ} (hr : 4 ≤ r) (hm : 1 ≤ m)
    (hL : 2 * m + 6 ≤ L) (u : BlockVert r L) :
    (u ∈ Set.range (blockAtt (m := m) hr) → (nonCliqueNbrs r m L u).ncard = 1) ∧
    (u ∉ Set.range (blockAtt (m := m) hr) → (nonCliqueNbrs r m L u).ncard = 2) := by
  have hneg1 := zmod_neg_one_eq_cast L (by omega)
  have h1ne0 := zmod_one_ne_zero (L := L) (by omega)
  have h2ne0 := zmod_two_ne_zero (L := L) (by omega)
  have hp_ne_m : ∀ s : ZMod L, s + 1 ≠ s - 1 := fun s h ↦ h2ne0 (by linear_combination h)
  have hstep_ne : ∀ s : ZMod L, s + 1 ≠ s := fun s h ↦ h1ne0 (by linear_combination h)
  have hpred_ne : ∀ s : ZMod L, s - 1 ≠ s := fun s h ↦ h1ne0 (by linear_combination -h)
  have hnot_diag_of_att : ∀ v, u ∈ Set.range (blockAtt (m := m) hr) → ¬ isDiagPair u v := by
    intro v hu hdiag; rw [mem_range_blockAtt_iff hr hm] at hu
    rcases hdiag with ⟨hu1, _, _, _⟩ | ⟨_, _, hu1, hu2⟩
    · rcases hu with ⟨hs0, _⟩ | ⟨_, n, _, hnm, hsn⟩
      · have hcast : ((0 : ℕ) : ZMod L) = ((1 : ℕ) : ZMod L) := by simpa [hs0] using hu1
        have := zmod_cast_inj_of_lt (by omega) (by omega) hcast; omega
      · have hcast : (n : ZMod L) = ((1 : ℕ) : ZMod L) := by simpa [hsn] using hu1
        have := zmod_cast_inj_of_lt (by omega) (by omega) hcast; omega
    · rcases hu with ⟨hs0, _⟩ | ⟨ha0, _⟩
      · rw [hs0, hneg1] at hu1
        have hcast : ((0 : ℕ) : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by simpa using hu1
        have := zmod_cast_inj_of_lt (by omega) (by omega) hcast; omega
      · omega
  by_cases hatt : u ∈ Set.range (blockAtt (m := m) hr)
  · refine ⟨fun _ ↦ ?_, fun h ↦ (h hatt).elim⟩
    rcases (mem_range_blockAtt_iff hr hm u).mp hatt with ⟨hs0, ha0 | ha1⟩ | ⟨ha0, n, hn2, hnm, hsn⟩
    · have heq_set : nonCliqueNbrs r m L u = {(u.1 - 1, u.2)} := by
        ext v; simp only [nonCliqueNbrs, Set.mem_ofPred_eq, Set.mem_singleton_iff, blockAdj]
        refine ⟨fun ⟨hne_s, h⟩ ↦ ?_, ?_⟩
        · rcases h with ⟨h1, _⟩ | ⟨_, _, hrem⟩ | ⟨h1, h2, _⟩ | hdiag
          · exact (hne_s h1.symm).elim
          · exact (hrem (Or.inl ⟨hs0, ha0⟩)).elim
          · exact Prod.ext (by linear_combination -h1) h2.symm
          · exact (hnot_diag_of_att v hatt hdiag).elim
        · rintro rfl; refine ⟨hpred_ne u.1, Or.inr (Or.inr (Or.inl ⟨by ring, rfl, ?_⟩))⟩
          rintro (⟨hp0, _⟩ | ⟨_, hp1⟩ | ⟨_, k, hk1, hkm, hpk⟩)
          · have h01 : ((0 : ℕ) : ZMod L) = ((1 : ℕ) : ZMod L) := by
              have : u.1 = 1 := by linear_combination hp0
              simpa [hs0] using this
            have := zmod_cast_inj_of_lt (by omega) (by omega) h01; omega
          · change u.2.1 = 1 at hp1; omega
          · change u.1 - 1 = ((2 * k : ℕ) : ZMod L) at hpk
            have hcast : ((L - 1 : ℕ) : ZMod L) = ((2 * k : ℕ) : ZMod L) := by
              rw [← hneg1, show (-1 : ZMod L) = u.1 - 1 by rw [hs0]; ring, hpk]
            have := zmod_cast_inj_of_lt (by omega) (by omega) hcast; omega
      rw [heq_set, Set.ncard_singleton]
    · have heq_set : nonCliqueNbrs r m L u = {(u.1 + 1, u.2)} := by
        ext v; simp only [nonCliqueNbrs, Set.mem_ofPred_eq, Set.mem_singleton_iff, blockAdj]
        refine ⟨fun ⟨hne_s, h⟩ ↦ ?_, ?_⟩
        · rcases h with ⟨h1, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, hrem⟩ | hdiag
          · exact (hne_s h1.symm).elim
          · exact Prod.ext h1 h2.symm
          · exact (hrem
              (Or.inr (Or.inl ⟨by rw [hs0] at h1; linear_combination -h1, h2 ▸ ha1⟩))).elim
          · exact (hnot_diag_of_att v hatt hdiag).elim
        · rintro rfl; refine ⟨hstep_ne u.1, Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)⟩
          rintro (⟨_, h0⟩ | ⟨hs_neg, _⟩ | ⟨h0, _⟩)
          · omega
          · rw [hs0, hneg1] at hs_neg
            have hcast : ((0 : ℕ) : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by simpa using hs_neg
            have := zmod_cast_inj_of_lt (by omega) (by omega) hcast; omega
          · omega
      rw [heq_set, Set.ncard_singleton]
    · by_cases hpar : n % 2 = 0
      · let k := n / 2
        have hnk : n = 2 * k := by omega
        have heq_set : nonCliqueNbrs r m L u = {(u.1 - 1, u.2)} := by
          ext v; simp only [nonCliqueNbrs, Set.mem_ofPred_eq, Set.mem_singleton_iff, blockAdj]
          refine ⟨fun ⟨hne_s, h⟩ ↦ ?_, ?_⟩
          · rcases h with ⟨h1, _⟩ | ⟨_, _, hrem⟩ | ⟨h1, h2, _⟩ | hdiag
            · exact (hne_s h1.symm).elim
            · exact (hrem (Or.inr (Or.inr ⟨ha0, k, by omega, by omega, by rw [hsn, hnk]⟩))).elim
            · exact Prod.ext (by linear_combination -h1) h2.symm
            · exact (hnot_diag_of_att v hatt hdiag).elim
          · rintro rfl; refine ⟨hpred_ne u.1, Or.inr (Or.inr (Or.inl ⟨by ring, rfl, ?_⟩))⟩
            have hpred_cast : u.1 - 1 = (((n - 1 : ℕ)) : ZMod L) := by
              rw [hsn]
              have hadd : (((n - 1 + 1 : ℕ)) : ZMod L) = (((n - 1 : ℕ)) : ZMod L) + 1 := by
                push_cast; rfl
              rw [show n - 1 + 1 = n by omega] at hadd; linear_combination hadd
            rintro (⟨hp0, _⟩ | ⟨_, hp1⟩ | ⟨_, k', hk'1, hk'm, hpk'⟩)
            · change u.1 - 1 = 0 at hp0
              have := zmod_cast_inj_of_lt (by omega : n - 1 < L) (by omega : 0 < L)
                (by simpa [hpred_cast] using hp0); omega
            · change u.2.1 = 1 at hp1; omega
            · change u.1 - 1 = (2 * k' : ℕ) at hpk'
              have := zmod_cast_inj_of_lt (by omega : n - 1 < L) (by omega)
                (hpred_cast.symm.trans hpk'); omega
        rw [heq_set, Set.ncard_singleton]
      · let k := n / 2
        have hnk : n = 2 * k + 1 := by omega
        have heq_set : nonCliqueNbrs r m L u = {(u.1 + 1, u.2)} := by
          ext v; simp only [nonCliqueNbrs, Set.mem_ofPred_eq, Set.mem_singleton_iff, blockAdj]
          refine ⟨fun ⟨hne_s, h⟩ ↦ ?_, ?_⟩
          · rcases h with ⟨h1, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, hrem⟩ | hdiag
            · exact (hne_s h1.symm).elim
            · exact Prod.ext h1 h2.symm
            · exfalso
              have hv_eq : v.1 = (2 * k : ℕ) := add_right_cancel
                (by rw [← h1, hsn, hnk]; push_cast; ring : v.1 + 1 = ((2 * k : ℕ) : ZMod L) + 1)
              exact hrem (Or.inr (Or.inr ⟨h2 ▸ ha0, k, by omega, by omega, hv_eq⟩))
            · exact (hnot_diag_of_att v hatt hdiag).elim
          · rintro rfl; refine ⟨hstep_ne u.1, Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)⟩
            rintro (⟨hu0, _⟩ | ⟨_, hu1⟩ | ⟨_, k', hk'1, hk'm, huk'⟩)
            · have := zmod_cast_inj_of_lt (by omega : n < L) (by omega : 0 < L)
                (by simpa [hsn] using hu0); omega
            · omega
            · have := zmod_cast_inj_of_lt (by omega : n < L) (by omega) (hsn.symm.trans huk'); omega
        rw [heq_set, Set.ncard_singleton]
  · refine ⟨fun h ↦ (hatt h).elim, fun _ ↦ ?_⟩
    by_cases h10 : u.1 = 1 ∧ u.2.1 = 0
    · let v₁ : BlockVert r L := ((2 : ZMod L), ⟨0, by omega⟩)
      let v₂ : BlockVert r L := ((-1 : ZMod L), ⟨1, by omega⟩)
      have hv_ne : v₁ ≠ v₂ := fun h ↦ by have := congrArg (fun p ↦ p.2.1) h; simp [v₁, v₂] at this
      have heq_set : nonCliqueNbrs r m L u = {v₁, v₂} := by
        ext v
        simp only [nonCliqueNbrs, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
          blockAdj]
        refine ⟨fun ⟨hne_s, h⟩ ↦ ?_, ?_⟩
        · rcases h with ⟨h1, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, hrem⟩ | (⟨_, _, hv1, hv2⟩ | ⟨_, _, _, hu2⟩)
          · exact (hne_s h1.symm).elim
          · exact Or.inl (Prod.ext (by rw [h1, h10.1]; norm_num)
              (Fin.ext (by change v.2.1 = 0; rw [← h2, h10.2])))
          · exact (hrem (Or.inl ⟨by rw [h10.1] at h1; linear_combination -h1, h2 ▸ h10.2⟩)).elim
          · exact Or.inr (Prod.ext hv1 (Fin.ext hv2))
          · omega
        · rintro (rfl | rfl)
          · refine ⟨?_, Or.inr (Or.inl ⟨by rw [h10.1]; norm_num, Fin.ext h10.2, ?_⟩)⟩
            · change (2 : ZMod L) ≠ u.1; rw [h10.1]; intro h21
              have hcast : ((2 : ℕ) : ZMod L) = ((1 : ℕ) : ZMod L) := by simpa using h21
              have := zmod_cast_inj_of_lt (by omega) (by omega) hcast; omega
            · rintro (⟨h0, _⟩ | ⟨_, h1⟩ | ⟨_, k, hk1, hkm, hk⟩)
              · have hcast : ((1 : ℕ) : ZMod L) = ((0 : ℕ) : ZMod L) := by simpa [h10.1] using h0
                have := zmod_cast_inj_of_lt (by omega) (by omega) hcast; omega
              · omega
              · have hcast : ((1 : ℕ) : ZMod L) = ((2 * k : ℕ) : ZMod L) := by
                  simpa [h10.1] using hk
                have := zmod_cast_inj_of_lt (by omega) (by omega) hcast; omega
          · refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨h10.1, h10.2, rfl, rfl⟩)))⟩
            change (-1 : ZMod L) ≠ u.1; rw [hneg1, h10.1]; intro h
            have hcast : ((L - 1 : ℕ) : ZMod L) = ((1 : ℕ) : ZMod L) := by simpa using h
            have := zmod_cast_inj_of_lt (by omega) (by omega) hcast; omega
      rw [heq_set, Set.ncard_pair hv_ne]
    · by_cases hm11 : u.1 = (-1 : ZMod L) ∧ u.2.1 = 1
      · let v₁ : BlockVert r L := (u.1 - 1, ⟨1, by omega⟩)
        let v₂ : BlockVert r L := ((1 : ZMod L), ⟨0, by omega⟩)
        have hv_ne : v₁ ≠ v₂ := fun h ↦ by have := congrArg (fun p ↦ p.2.1) h; simp [v₁, v₂] at this
        have heq_set : nonCliqueNbrs r m L u = {v₁, v₂} := by
          ext v
          simp only [nonCliqueNbrs, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
            blockAdj]
          refine ⟨fun ⟨hne_s, h⟩ ↦ ?_, ?_⟩
          · rcases h with ⟨h1, _⟩ | ⟨_, _, hrem⟩ | ⟨h1, h2, _⟩ | (⟨_, hu2, _, _⟩ | ⟨hv1, hv2, _, _⟩)
            · exact (hne_s h1.symm).elim
            · exact (hrem (Or.inr (Or.inl hm11))).elim
            · exact Or.inl (Prod.ext (by linear_combination -h1)
                (Fin.ext (by change v.2.1 = 1; rw [← h2, hm11.2])))
            · omega
            · exact Or.inr (Prod.ext hv1 (Fin.ext hv2))
          · rintro (rfl | rfl)
            · refine ⟨hpred_ne u.1, Or.inr (Or.inr (Or.inl ⟨by ring, Fin.ext hm11.2, ?_⟩))⟩
              rintro (⟨_, h0⟩ | ⟨hneg, _⟩ | ⟨h0, _⟩)
              · simp at h0
              · exact hpred_ne u.1 (hneg.trans hm11.1.symm)
              · simp at h0
            · refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hm11.1, hm11.2⟩)))⟩
              change (1 : ZMod L) ≠ u.1; rw [hm11.1, hneg1]; intro h
              have hcast : ((1 : ℕ) : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by simpa using h
              have := zmod_cast_inj_of_lt (by omega) (by omega) hcast; omega
        rw [heq_set, Set.ncard_pair hv_ne]
      · have hno_fwd : ¬ isRemovedStep m L u.1 u.2 := by
          rintro (⟨hs0, ha0⟩ | hneg | ⟨ha0, k, hk1, hkm, hsk⟩)
          · exact hatt ((mem_range_blockAtt_iff hr hm u).mpr (Or.inl ⟨hs0, Or.inl ha0⟩))
          · exact hm11 hneg
          · exact hatt ((mem_range_blockAtt_iff hr hm u).mpr
              (Or.inr ⟨ha0, 2 * k, by omega, by omega, hsk⟩))
        have hno_bwd : ¬ isRemovedStep m L (u.1 - 1) u.2 := by
          rintro (⟨hp0, ha0⟩ | ⟨hp_neg, ha1⟩ | ⟨ha0, k, hk1, hkm, hpk⟩)
          · exact h10 ⟨by linear_combination hp0, ha0⟩
          · exact hatt ((mem_range_blockAtt_iff hr hm u).mpr
              (Or.inl ⟨by linear_combination hp_neg, Or.inr ha1⟩))
          · have hsk : u.1 = ((2 * k + 1 : ℕ) : ZMod L) := by
              rw [show u.1 = (u.1 - 1) + 1 by ring, hpk]; push_cast; rfl
            exact hatt ((mem_range_blockAtt_iff hr hm u).mpr
              (Or.inr ⟨ha0, 2 * k + 1, by omega, by omega, hsk⟩))
        have hno_diag : ∀ v, ¬ isDiagPair u v := by
          rintro v (⟨hu1, hu2, _, _⟩ | ⟨_, _, hu1, hu2⟩)
          · exact h10 ⟨hu1, hu2⟩
          · exact hm11 ⟨hu1, hu2⟩
        let v₁ : BlockVert r L := (u.1 + 1, u.2)
        let v₂ : BlockVert r L := (u.1 - 1, u.2)
        have hv_ne : v₁ ≠ v₂ := fun h ↦ hp_ne_m u.1 (congrArg Prod.fst h)
        have heq_set : nonCliqueNbrs r m L u = {v₁, v₂} := by
          ext v
          simp only [nonCliqueNbrs, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
            blockAdj]
          refine ⟨fun ⟨hne_s, h⟩ ↦ ?_, ?_⟩
          · rcases h with ⟨h1, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | hdiag
            · exact (hne_s h1.symm).elim
            · exact Or.inl (Prod.ext h1 h2.symm)
            · exact Or.inr (Prod.ext (by linear_combination -h1) h2.symm)
            · exact (hno_diag v hdiag).elim
          · rintro (rfl | rfl)
            · exact ⟨hstep_ne u.1, Or.inr (Or.inl ⟨rfl, rfl, hno_fwd⟩)⟩
            · exact ⟨hpred_ne u.1, Or.inr (Or.inr (Or.inl ⟨by ring, rfl, hno_bwd⟩))⟩
        rw [heq_set, Set.ncard_pair hv_ne]

lemma blockGraph_degree {r m L : ℕ} [NeZero L] (hr : 4 ≤ r) (hm : 1 ≤ m)
    (hL : 2 * m + 6 ≤ L) [DecidableRel (blockGraph r m L hL).Adj] (u : BlockVert r L) :
    (u ∈ Set.range (blockAtt (m := m) hr) → (blockGraph r m L hL).degree u = r - 1) ∧
    (u ∉ Set.range (blockAtt (m := m) hr) → (blockGraph r m L hL).degree u = r) := by
  rw [← (blockGraph r m L hL).ncard_neighborSet u]
  let C : Set (BlockVert r L) := {v | v.1 = u.1 ∧ v.2 ≠ u.2}
  have hsplit : (blockGraph r m L hL).neighborSet u = C ∪ nonCliqueNbrs r m L u := by
    ext v
    simp only [SimpleGraph.mem_neighborSet, Set.mem_union, C, nonCliqueNbrs, Set.mem_ofPred_eq]
    by_cases hvs : v.1 = u.1
    · refine ⟨fun hadj ↦ Or.inl ⟨hvs, fun h2 ↦ hadj.ne (Prod.ext hvs h2).symm⟩, ?_⟩
      rintro (⟨_, h2⟩ | ⟨hne, _⟩) <;> [exact Or.inl ⟨hvs.symm, h2.symm⟩; exact (hne hvs).elim]
    · exact ⟨fun hadj ↦ Or.inr ⟨hvs, hadj⟩, fun h ↦ h.elim (fun hc ↦ (hvs hc.1).elim) And.right⟩
  have hdisj : Disjoint C (nonCliqueNbrs r m L u) :=
    Set.disjoint_left.mpr fun _ hc hnc ↦ hnc.1 hc.1
  have hC_card : C.ncard = r - 2 := by
    let emb : Fin (r - 1) ↪ BlockVert r L := ⟨fun b ↦ (u.1, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hC_eq : C = ((Finset.univ.erase u.2).map emb : Finset (BlockVert r L)) := by
      ext ⟨s, b⟩
      simp only [C, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_map, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun ⟨hs, hb⟩ ↦ ⟨b, hb, Prod.ext hs.symm rfl⟩,
        fun ⟨b', hb', heq⟩ ↦ ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2 ▸ hb'⟩⟩
    rw [hC_eq, Set.ncard_coe_finset, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]; omega
  rw [hsplit, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hC_card]
  obtain ⟨h1, h2⟩ := nonCliqueNbrs_ncard hr hm hL u
  exact ⟨fun hu ↦ by rw [h1 hu]; omega, fun hu ↦ by rw [h2 hu]; omega⟩

private lemma zmod_two_transitions {L : ℕ} [NeZero L] {I : Finset (ZMod L)}
    (hI : I.Nonempty) (hIc : Iᶜ.Nonempty) :
    ∃ s₁ s₂ : ZMod L, s₁ ≠ s₂ ∧ (s₁ ∈ I ↔ s₁ + 1 ∉ I) ∧ (s₂ ∈ I ↔ s₂ + 1 ∉ I) := by
  obtain ⟨u, hu⟩ := hI; obtain ⟨v, hv⟩ := hIc; rw [Finset.mem_compl] at hv
  have hex_trans : ∃ s₁ : ZMod L, s₁ ∈ I ∧ s₁ + 1 ∉ I := by
    by_contra! hall
    have hstep : ∀ k : ℕ, u + (k : ZMod L) ∈ I := fun k ↦ by
      induction k with
      | zero => simpa using hu
      | succ k ih =>
        rw [show u + ((k + 1 : ℕ) : ZMod L) = (u + k) + 1 by push_cast; ring]
        exact hall _ ih
    exact hv (by simpa using hstep (v - u).val)
  have hex_rev : ∃ s₂ : ZMod L, s₂ ∉ I ∧ s₂ + 1 ∈ I := by
    by_contra! hall
    have hstep : ∀ k : ℕ, v + (k : ZMod L) ∉ I := fun k ↦ by
      induction k with
      | zero => simpa using hv
      | succ k ih =>
        rw [show v + ((k + 1 : ℕ) : ZMod L) = (v + k) + 1 by push_cast; ring]
        exact hall _ ih
    exact absurd hu (by simpa using hstep (u - v).val)
  obtain ⟨s₁, hs₁_in, hs₁_out⟩ := hex_trans
  obtain ⟨s₂, hs₂_out, hs₂_in⟩ := hex_rev
  exact ⟨s₁, s₂, fun heq ↦ hs₂_out (heq ▸ hs₁_in),
    ⟨fun _ ↦ hs₁_out, fun _ ↦ hs₁_in⟩, ⟨fun h ↦ (hs₂_out h).elim, fun hm ↦ (hm hs₂_in).elim⟩⟩

private lemma exists_kept_coords_subset {r m L : ℕ} (hr : 4 ≤ r)
    (hL : 2 * m + 6 ≤ L) (s : ZMod L) :
    ∃ T : Finset (Fin (r - 1)), T.card = r - 2 ∧ ∀ a ∈ T, ¬ isRemovedStep m L s a := by
  by_cases hs_neg : s = (-1 : ZMod L)
  · refine ⟨Finset.univ.erase ⟨1, by omega⟩, ?_, fun a ha ↦ ?_⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    · have hne1 : a.1 ≠ 1 := fun h ↦ (Finset.ne_of_mem_erase ha) (Fin.ext h)
      rintro (⟨h0, _⟩ | ⟨_, h1⟩ | ⟨_, k, hk1, hkm, hsk⟩)
      · rw [hs_neg, zmod_neg_one_eq_cast L (by omega)] at h0
        have := zmod_cast_inj_of_lt (by omega : L - 1 < L) (by omega : 0 < L)
          (by simpa using h0); omega
      · exact hne1 h1
      · rw [hs_neg, zmod_neg_one_eq_cast L (by omega)] at hsk
        have := zmod_cast_inj_of_lt (by omega : L - 1 < L) (by omega) hsk; omega
  · refine ⟨Finset.univ.erase ⟨0, by omega⟩, ?_, fun a ha ↦ ?_⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    · have hne0 : a.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase ha) (Fin.ext h)
      rintro (⟨_, h0⟩ | ⟨hneg, _⟩ | ⟨h0, _⟩) <;> [exact hne0 h0; exact hs_neg hneg; exact hne0 h0]

private def fiberCliqueCut (r L : ℕ) (A : Finset (BlockVert r L)) (s : ZMod L) :
    Finset (BlockVert r L × BlockVert r L) :=
  ((Finset.univ : Finset (Fin (r - 1))).filter (fun a ↦ (s, a) ∈ A)).biUnion fun a ↦
    ((Finset.univ : Finset (Fin (r - 1))).filter (fun b ↦ (s, b) ∉ A)).map
      ⟨fun b ↦ ((s, a), (s, b)), fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩

private lemma nat_mul_ge_add_sub_one {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x + y - 1 ≤ x * y := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hy
  have : (1 + a) * (1 + b) = 1 + a + b + a * b := by ring
  omega

private lemma fiberCliqueCut_props {r m L : ℕ} [NeZero L] (hr : 4 ≤ r)
    (hL : 2 * m + 6 ≤ L) [DecidableRel (blockGraph r m L hL).Adj]
    (A : Finset (BlockVert r L)) (s : ZMod L)
    (hsplit : (∃ a : Fin (r - 1), (s, a) ∈ A) ∧ (∃ b : Fin (r - 1), (s, b) ∉ A)) :
    fiberCliqueCut r L A s ⊆ cutPairs (blockGraph r m L hL) A ∧
    r - 2 ≤ (fiberCliqueCut r L A s).card ∧
    (fiberCliqueCut r L A s).card =
      ((Finset.univ : Finset (Fin (r - 1))).filter (fun a ↦ (s, a) ∈ A)).card *
      ((Finset.univ : Finset (Fin (r - 1))).filter (fun b ↦ (s, b) ∉ A)).card := by
  let Ain := (Finset.univ : Finset (Fin (r - 1))).filter (fun a ↦ (s, a) ∈ A)
  let Aout := (Finset.univ : Finset (Fin (r - 1))).filter (fun b ↦ (s, b) ∉ A)
  have hsub : fiberCliqueCut r L A s ⊆ cutPairs (blockGraph r m L hL) A := by
    intro p hp
    obtain ⟨a, ha, hpm⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hpm
    have haA := (Finset.mem_filter.mp ha).2
    have hbA := (Finset.mem_filter.mp hb).2
    exact mem_cutPairs_iff.mpr
      ⟨haA, hbA, Or.inl ⟨rfl, fun (h : (s, a).2 = (s, b).2) ↦ hbA (by
        have h' : a = b := h
        rw [← h']; exact haA)⟩⟩
  have hcard : (fiberCliqueCut r L A s).card = Ain.card * Aout.card := by
    have hpdisj : (Ain : Set (Fin (r - 1))).PairwiseDisjoint fun a ↦
        Aout.map ⟨fun b ↦ ((s, a), (s, b)), fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩ := by
      intro a₁ _ a₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, -, rfl⟩ := Finset.mem_map.mp hp₁
      obtain ⟨_, -, heq⟩ := Finset.mem_map.mp hp₂
      exact hne (Prod.mk.inj (Prod.mk.inj heq).1).2.symm
    change (Ain.biUnion _).card = Ain.card * Aout.card
    rw [Finset.card_biUnion hpdisj]; simp
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := hsplit
  have hsum : Ain.card + Aout.card = r - 1 := by
    have hd : Disjoint Ain Aout := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hu : Ain ∪ Aout = Finset.univ := by ext c; simp [Ain, Aout, em ((s, c) ∈ A)]
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
  have h1 : 1 ≤ Ain.card :=
    Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀⟩⟩
  have h2 : 1 ≤ Aout.card :=
    Finset.card_pos.mpr ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hb₀⟩⟩
  have := nat_mul_ge_add_sub_one h1 h2
  exact ⟨hsub, by omega, hcard⟩

private lemma blockGraph_cutPairs_unsplit {r m L : ℕ} [NeZero L] (hr : 4 ≤ r)
    (hL : 2 * m + 6 ≤ L) [DecidableRel (blockGraph r m L hL).Adj]
    {A : Finset (BlockVert r L)} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hunsplit : ∀ s : ZMod L,
      ¬ ((∃ a : Fin (r - 1), (s, a) ∈ A) ∧ (∃ b : Fin (r - 1), (s, b) ∉ A))) :
    2 * (r - 2) ≤ (cutPairs (blockGraph r m L hL) A).card := by
  let a₀ : Fin (r - 1) := ⟨0, by omega⟩
  have hfib : ∀ (s : ZMod L) (a : Fin (r - 1)), (s, a) ∈ A ↔ (s, a₀) ∈ A := fun s a ↦
    ⟨fun ha ↦ by by_contra hna; exact hunsplit s ⟨⟨a, ha⟩, ⟨a₀, hna⟩⟩,
     fun ha0 ↦ by by_contra hna; exact hunsplit s ⟨⟨a₀, ha0⟩, ⟨a, hna⟩⟩⟩
  let I : Finset (ZMod L) := Finset.univ.filter fun s ↦ (s, a₀) ∈ A
  obtain ⟨⟨su, au⟩, hu⟩ := hA
  obtain ⟨⟨sv, av⟩, hv⟩ := hAc
  rw [Finset.mem_compl] at hv
  have hI : I.Nonempty :=
    ⟨su, Finset.mem_filter.mpr ⟨Finset.mem_univ su, (hfib su au).mp hu⟩⟩
  have hIc : Iᶜ.Nonempty :=
    ⟨sv, Finset.mem_compl.mpr fun h ↦ hv ((hfib sv av).mpr (Finset.mem_filter.mp h).2)⟩
  obtain ⟨s₁, s₂, hs_ne, hs₁, hs₂⟩ := zmod_two_transitions hI hIc
  obtain ⟨T₁, hT₁_card, hT₁_kept⟩ := exists_kept_coords_subset hr hL s₁
  obtain ⟨T₂, hT₂_card, hT₂_kept⟩ := exists_kept_coords_subset hr hL s₂
  let pairOf (s : ZMod L) (a : Fin (r - 1)) : BlockVert r L × BlockVert r L :=
    if s ∈ I then ((s, a), (s + 1, a)) else ((s + 1, a), (s, a))
  have hpair_mem : ∀ s, (s ∈ I ↔ s + 1 ∉ I) → ∀ a, ¬ isRemovedStep m L s a →
      pairOf s a ∈ cutPairs (blockGraph r m L hL) A := by
    intro s hs_opp a hkept; dsimp [pairOf]; split_ifs with hsI
    · exact mem_cutPairs_iff.mpr ⟨(hfib s a).mpr (Finset.mem_filter.mp hsI).2,
        fun h ↦ (hs_opp.mp hsI) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfib _ a).mp h⟩),
        Or.inr (Or.inl ⟨rfl, rfl, hkept⟩)⟩
    · have hs1I : s + 1 ∈ I := by tauto
      exact mem_cutPairs_iff.mpr ⟨(hfib (s + 1) a).mpr (Finset.mem_filter.mp hs1I).2,
        fun h ↦ hsI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfib s a).mp h⟩),
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hkept⟩))⟩
  let E₁ := T₁.image (pairOf s₁)
  let E₂ := T₂.image (pairOf s₂)
  have hE₁_card : E₁.card = r - 2 := by
    rw [Finset.card_image_of_injective _ fun a b h ↦ by
      dsimp [pairOf] at h; split_ifs at h <;> exact (Prod.mk.inj (Prod.mk.inj h).1).2, hT₁_card]
  have hE₂_card : E₂.card = r - 2 := by
    rw [Finset.card_image_of_injective _ fun a b h ↦ by
      dsimp [pairOf] at h; split_ifs at h <;> exact (Prod.mk.inj (Prod.mk.inj h).1).2, hT₂_card]
  have hdisjE : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]; intro p hp₁ hp₂
    obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨a₂, -, heq⟩ := Finset.mem_image.mp hp₂
    dsimp [pairOf] at heq
    have h2ne0 := zmod_two_ne_zero (L := L) (by omega)
    split_ifs at heq
    · exact hs_ne (congrArg Prod.fst (Prod.mk.inj heq).1).symm
    · have hs1_eq : (s₂, a₂).1 = (s₁ + 1, a₁).1 := congrArg Prod.fst (Prod.mk.inj heq).1
      have hs2_eq : (s₂ + 1, a₂).1 = (s₁, a₁).1 := congrArg Prod.fst (Prod.mk.inj heq).2
      change s₂ = s₁ + 1 at hs1_eq; change s₂ + 1 = s₁ at hs2_eq
      exact h2ne0 (by linear_combination hs2_eq - hs1_eq)
    · have hs1_eq : (s₂ + 1, a₂).1 = (s₁, a₁).1 := congrArg Prod.fst (Prod.mk.inj heq).1
      have hs2_eq : (s₂, a₂).1 = (s₁ + 1, a₁).1 := congrArg Prod.fst (Prod.mk.inj heq).2
      change s₂ + 1 = s₁ at hs1_eq; change s₂ = s₁ + 1 at hs2_eq
      exact h2ne0 (by linear_combination hs1_eq - hs2_eq)
    · exact hs_ne (congrArg Prod.fst (Prod.mk.inj heq).2).symm
  have hsub : E₁ ∪ E₂ ⊆ cutPairs (blockGraph r m L hL) A := Finset.union_subset
    (fun p hp ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      exact hpair_mem s₁ hs₁ a (hT₁_kept a ha))
    (fun p hp ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      exact hpair_mem s₂ hs₂ a (hT₂_kept a ha))
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisjE, hE₁_card, hE₂_card] at hle
  omega

lemma blockGraph_cutPairs_ge_r_sub_two {r m L : ℕ} [NeZero L] (hr : 4 ≤ r)
    (hL : 2 * m + 6 ≤ L) [DecidableRel (blockGraph r m L hL).Adj]
    {A : Finset (BlockVert r L)} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    r - 2 ≤ (cutPairs (blockGraph r m L hL) A).card := by
  by_cases hsplit : ∃ s : ZMod L,
      (∃ a : Fin (r - 1), (s, a) ∈ A) ∧ (∃ b : Fin (r - 1), (s, b) ∉ A)
  · obtain ⟨s, hs⟩ := hsplit
    obtain ⟨hsub, hge, -⟩ := fiberCliqueCut_props hr hL A s hs
    exact hge.trans (Finset.card_le_card hsub)
  · push Not at hsplit
    have := blockGraph_cutPairs_unsplit hr hL hA hAc fun s ⟨ha, ⟨b, hb⟩⟩ ↦ hb (hsplit s ha b)
    omega

lemma blockGraph_cutPairs_ge_r_sub_one {r m L : ℕ} [NeZero L] (hr : 5 ≤ r) (hm : 1 ≤ m)
    (hL : 2 * m + 6 ≤ L) [DecidableRel (blockGraph r m L hL).Adj]
    {A : Finset (BlockVert r L)} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    r - 1 ≤ (cutPairs (blockGraph r m L hL) A).card := by
  classical
  have hr4 : 4 ≤ r := by omega
  have hsingle : ∀ B : Finset (BlockVert r L), B.card = 1 →
      r - 1 ≤ (cutPairs (blockGraph r m L hL) B).card := by
    intro B hB1
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hB1
    rw [card_cutPairs_eq_sum_sdiff, Finset.sum_singleton]
    have hsdiff : (blockGraph r m L hL).neighborFinset u \ {u} =
        (blockGraph r m L hL).neighborFinset u := by
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_singleton_right]
      exact (blockGraph r m L hL).notMem_neighborFinset_self u
    rw [hsdiff, SimpleGraph.card_neighborFinset_eq_degree]
    obtain ⟨h1, h2⟩ := blockGraph_degree hr4 hm hL u
    by_cases hu : u ∈ Set.range (blockAtt (m := m) hr4) <;> [rw [h1 hu]; (rw [h2 hu]; omega)]
  by_cases hA1 : A.card = 1
  · exact hsingle A hA1
  · by_cases hAc1 : Aᶜ.card = 1
    · rw [← card_cutPairs_compl]; exact hsingle Aᶜ hAc1
    · have hA2 : 2 ≤ A.card := by have := Finset.card_pos.mpr hA; omega
      have hAc2 : 2 ≤ Aᶜ.card := by have := Finset.card_pos.mpr hAc; omega
      let isSplit (s : ZMod L) : Prop :=
        (∃ a : Fin (r - 1), (s, a) ∈ A) ∧ (∃ b : Fin (r - 1), (s, b) ∉ A)
      by_cases hex_split : ∃ s : ZMod L, isSplit s
      · obtain ⟨s, hs_sp⟩ := hex_split
        obtain ⟨hsub1, hge1, hcard1⟩ := fiberCliqueCut_props hr4 hL A s hs_sp
        by_cases hex_split2 : ∃ s' : ZMod L, s' ≠ s ∧ isSplit s'
        · obtain ⟨s', hne_s, hs'_sp⟩ := hex_split2
          obtain ⟨hsub2, hge2, -⟩ := fiberCliqueCut_props hr4 hL A s' hs'_sp
          have hdisj : Disjoint (fiberCliqueCut r L A s) (fiberCliqueCut r L A s') := by
            rw [Finset.disjoint_left]; intro p hp₁ hp₂
            obtain ⟨_, -, hp₁m⟩ := Finset.mem_biUnion.mp hp₁
            obtain ⟨_, -, rfl⟩ := Finset.mem_map.mp hp₁m
            obtain ⟨_, -, hp₂m⟩ := Finset.mem_biUnion.mp hp₂
            obtain ⟨_, -, heq⟩ := Finset.mem_map.mp hp₂m
            exact hne_s (congrArg Prod.fst (Prod.mk.inj heq).1)
          have hle := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
          rw [Finset.card_union_of_disjoint hdisj] at hle; omega
        · push Not at hex_split2
          let Ain := (Finset.univ : Finset (Fin (r - 1))).filter (fun a ↦ (s, a) ∈ A)
          let Aout := (Finset.univ : Finset (Fin (r - 1))).filter (fun b ↦ (s, b) ∉ A)
          have hcard1' : (fiberCliqueCut r L A s).card = Ain.card * Aout.card := hcard1
          have hsum : Ain.card + Aout.card = r - 1 := by
            have hd : Disjoint Ain Aout := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
            have hu : Ain ∪ Aout = Finset.univ := by ext c; simp [Ain, Aout, em ((s, c) ∈ A)]
            rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
          by_cases hmid : 2 ≤ Ain.card ∧ 2 ≤ Aout.card
          · obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hmid.1
            obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hmid.2
            have hprod : r - 1 ≤ Ain.card * Aout.card := by
              rw [hx, hy] at hsum ⊢
              have : (2 + x) * (2 + y) = 4 + 2 * x + 2 * y + x * y := by ring
              omega
            exact (hprod.trans_eq hcard1'.symm).trans (Finset.card_le_card hsub1)
          · obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := hs_sp
            have h1in : 1 ≤ Ain.card :=
              Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀⟩⟩
            have h1out : 1 ≤ Aout.card :=
              Finset.card_pos.mpr ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hb₀⟩⟩
            let c2 : Fin (r - 1) := ⟨2, by omega⟩
            let c3 : Fin (r - 1) := ⟨3, by omega⟩
            have hex_coord : ∃ (t : ZMod L) (c : Fin (r - 1)),
                2 ≤ c.1 ∧ ((t, c) ∈ A ↔ (t + 1, c) ∉ A) := by
              have hor : Ain.card = 1 ∨ Aout.card = 1 := by omega
              rcases hor with hin1 | hout1
              · obtain ⟨amin, hamin⟩ := Finset.card_eq_one.mp hin1
                have hex_other : ∃ u ∈ A, u.1 ≠ s := by
                  by_contra! hall
                  have hsubA : A ⊆ Ain.map ⟨fun a ↦ (s, a), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
                    intro ⟨su, au⟩ hu
                    have hsu : su = s := hall (su, au) hu
                    subst hsu
                    exact Finset.mem_map.mpr
                      ⟨au, Finset.mem_filter.mpr ⟨Finset.mem_univ au, hu⟩, rfl⟩
                  have := (Finset.card_le_card hsubA).trans_eq (by rw [Finset.card_map, hin1])
                  omega
                obtain ⟨⟨s', b'⟩, hs'A, hs'ne⟩ := hex_other
                let c : Fin (r - 1) := if amin = c2 then c3 else c2
                have hc_ge : 2 ≤ c.1 := by
                  by_cases h : amin = c2 <;> simp [c, h, c2, c3]
                have hc_ne : c ≠ amin := by
                  by_cases h : amin = c2
                  · subst h; simp [c, c2, c3]
                  · simp [c, h, Ne.symm h]
                have hsc_out : (s, c) ∉ A := fun h ↦ hc_ne (Finset.mem_singleton.mp
                  (hamin ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩))
                have hs'c_in : (s', c) ∈ A := by
                  by_contra hnot; exact hex_split2 s' hs'ne ⟨⟨b', hs'A⟩, ⟨c, hnot⟩⟩
                let Ic : Finset (ZMod L) := Finset.univ.filter fun t ↦ (t, c) ∈ A
                have hIc1 : Ic.Nonempty := ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ s', hs'c_in⟩⟩
                have hIc2 : Icᶜ.Nonempty :=
                  ⟨s, Finset.mem_compl.mpr fun h ↦ hsc_out (Finset.mem_filter.mp h).2⟩
                obtain ⟨t, _, _, ht_opp, -⟩ := zmod_two_transitions hIc1 hIc2
                refine ⟨t, c, hc_ge, ?_⟩
                simpa [Ic] using ht_opp
              · obtain ⟨bmin, hbmin⟩ := Finset.card_eq_one.mp hout1
                have hex_other : ∃ u ∈ Aᶜ, u.1 ≠ s := by
                  by_contra! hall
                  have hsubAc : Aᶜ ⊆ Aout.map ⟨fun b ↦ (s, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
                    intro ⟨su, bu⟩ hu; have hsu := hall (su, bu) hu; subst hsu
                    exact Finset.mem_map.mpr
                      ⟨bu, Finset.mem_filter.mpr ⟨Finset.mem_univ bu, Finset.mem_compl.mp hu⟩, rfl⟩
                  have := (Finset.card_le_card hsubAc).trans_eq (by rw [Finset.card_map, hout1])
                  omega
                obtain ⟨⟨s', b'⟩, hs'Ac, hs'ne⟩ := hex_other
                let c : Fin (r - 1) := if bmin = c2 then c3 else c2
                have hc_ge : 2 ≤ c.1 := by
                  by_cases h : bmin = c2 <;> simp [c, h, c2, c3]
                have hc_ne : c ≠ bmin := by
                  by_cases h : bmin = c2
                  · subst h; simp [c, c2, c3]
                  · simp [c, h, Ne.symm h]
                have hsc_in : (s, c) ∈ A := by
                  by_contra hnot
                  exact hc_ne (Finset.mem_singleton.mp
                    (hbmin ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ c, hnot⟩))
                have hs'c_out : (s', c) ∉ A := fun hin ↦
                  hex_split2 s' hs'ne ⟨⟨c, hin⟩, ⟨b', Finset.mem_compl.mp hs'Ac⟩⟩
                let Ic : Finset (ZMod L) := Finset.univ.filter fun t ↦ (t, c) ∈ A
                have hIc1 : Ic.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsc_in⟩⟩
                have hIc2 : Icᶜ.Nonempty :=
                  ⟨s', Finset.mem_compl.mpr fun h ↦ hs'c_out (Finset.mem_filter.mp h).2⟩
                obtain ⟨t, _, _, ht_opp, -⟩ := zmod_two_transitions hIc1 hIc2
                refine ⟨t, c, hc_ge, ?_⟩
                simpa [Ic] using ht_opp
            obtain ⟨t, c, hc_ge, ht_opp⟩ := hex_coord
            have hno_rem : ¬ isRemovedStep m L t c := by
              rintro (⟨_, h0⟩ | ⟨_, h1⟩ | ⟨h0, _⟩) <;> omega
            let p₀ : BlockVert r L × BlockVert r L :=
              if (t, c) ∈ A then ((t, c), (t + 1, c)) else ((t + 1, c), (t, c))
            have hp₀_mem : p₀ ∈ cutPairs (blockGraph r m L hL) A := by
              dsimp [p₀]; split_ifs with htc
              · exact mem_cutPairs_iff.mpr ⟨htc, ht_opp.mp htc, Or.inr (Or.inl ⟨rfl, rfl, hno_rem⟩)⟩
              · exact mem_cutPairs_iff.mpr
                  ⟨by tauto, htc, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hno_rem⟩))⟩
            have hp₀_not_clique : p₀ ∉ fiberCliqueCut r L A s := by
              intro hmem
              obtain ⟨a, -, hpm⟩ := Finset.mem_biUnion.mp hmem
              obtain ⟨b, -, heq⟩ := Finset.mem_map.mp hpm
              have h1ne0 := zmod_one_ne_zero (L := L) (by omega)
              dsimp [p₀] at heq; split_ifs at heq
              · have hs1 : (s, a).1 = (t, c).1 := congrArg Prod.fst (Prod.mk.inj heq).1
                have hs2 : (s, b).1 = (t + 1, c).1 := congrArg Prod.fst (Prod.mk.inj heq).2
                change s = t at hs1; change s = t + 1 at hs2
                exact h1ne0 (by linear_combination hs1 - hs2)
              · have hs1 : (s, a).1 = (t + 1, c).1 := congrArg Prod.fst (Prod.mk.inj heq).1
                have hs2 : (s, b).1 = (t, c).1 := congrArg Prod.fst (Prod.mk.inj heq).2
                change s = t + 1 at hs1; change s = t at hs2
                exact h1ne0 (by linear_combination hs2 - hs1)
            have hle := Finset.card_le_card (Finset.insert_subset hp₀_mem hsub1)
            rw [Finset.card_insert_of_notMem hp₀_not_clique] at hle; omega
      · push Not at hex_split
        have := blockGraph_cutPairs_unsplit hr4 hL hA hAc hex_split
        omega

/-! ### 4. Generic Star-of-Blocks Graph Assembly -/

/-- Adjacency relation for the star-of-blocks graph obtained by wiring `B` clique-ring blocks
along `wire` into center set `S`. -/
@[expose] def starBlocksAdj {S : Type*} {r m L B : ℕ} (hr : 4 ≤ r)
    (wire : Fin B → Fin (2 * m) → S)
    (v₁ v₂ : S ⊕ (Fin B × BlockVert r L)) : Prop :=
  match v₁, v₂ with
  | .inl _, .inl _ => False
  | .inl x, .inr (j, u) => ∃ t : Fin (2 * m), u = blockAtt (m := m) hr t ∧ wire j t = x
  | .inr (j, u), .inl x => ∃ t : Fin (2 * m), u = blockAtt (m := m) hr t ∧ wire j t = x
  | .inr (j₁, u₁), .inr (j₂, u₂) => j₁ = j₂ ∧ blockAdj r m L u₁ u₂

/-- Star-of-blocks graph formed from center set `S` and `B` copies of `blockGraph r m L hL`
attached according to `wire`. -/
@[expose] def starBlocksGraph {S : Type*} {r m L B : ℕ} (hr : 4 ≤ r)
    (hL : 2 * m + 6 ≤ L) (wire : Fin B → Fin (2 * m) → S) :
    SimpleGraph (S ⊕ (Fin B × BlockVert r L)) where
  Adj := starBlocksAdj hr wire
  symm := ⟨fun v₁ v₂ h ↦ by
    rcases v₁ with x₁ | ⟨j₁, u₁⟩ <;> rcases v₂ with x₂ | ⟨j₂, u₂⟩
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, (blockGraph r m L hL).adj_symm h.2⟩⟩
  loopless := ⟨fun v h ↦ by
    rcases v with x | ⟨j, u⟩
    · exact h
    · exact (blockGraph r m L hL).loopless.irrefl u h.2⟩

/-- Forbidden terminal set `W` in the star-of-blocks graph, consisting of `S` together with the
designated vertex `blockW0` in each block. -/
@[expose] def starBlocksW (S : Type*) {r m L B : ℕ} (hr : 4 ≤ r) :
    Set (S ⊕ (Fin B × BlockVert r L)) :=
  (Sum.inl '' (Set.univ : Set S)) ∪
    Set.range (fun j : Fin B ↦ Sum.inr (j, blockW0 (m := m) hr))

lemma starBlocks_degree_inr {S : Type*} [Fintype S]
    {r m L B : ℕ} [NeZero L] (hr : 4 ≤ r) (hm : 1 ≤ m) (hL : 2 * m + 6 ≤ L)
    (wire : Fin B → Fin (2 * m) → S)
    [DecidableRel (starBlocksGraph hr hL wire).Adj]
    (j : Fin B) (u : BlockVert r L) :
    (starBlocksGraph hr hL wire).degree (.inr (j, u)) = r := by
  classical
  rw [← (starBlocksGraph hr hL wire).ncard_neighborSet]
  let Bin : Set (S ⊕ (Fin B × BlockVert r L)) :=
    (fun v ↦ Sum.inr (j, v)) '' (blockGraph r m L hL).neighborSet u
  have hinj_inr : Function.Injective (fun v : BlockVert r L ↦ (Sum.inr (j, v) : S ⊕ _)) :=
    fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
  obtain ⟨hdeg_att, hdeg_non⟩ := blockGraph_degree hr hm hL u
  by_cases hatt : u ∈ Set.range (blockAtt (m := m) hr)
  · obtain ⟨t, rfl⟩ := hatt
    have hsplit : (starBlocksGraph hr hL wire).neighborSet (.inr (j, blockAtt (m := m) hr t)) =
        insert (Sum.inl (wire j t)) Bin := by
      ext z; rcases z with x | ⟨j', v⟩
      · simp only [SimpleGraph.mem_neighborSet, starBlocksGraph, starBlocksAdj, Set.mem_insert_iff,
          Sum.inl.injEq, Bin, Set.mem_image, reduceCtorEq, and_false, exists_false, or_false]
        exact ⟨fun ⟨t', ht', hw⟩ ↦ hw ▸ congrArg (wire j) (blockAtt_injective hr hL ht').symm,
          fun hx ↦ ⟨t, rfl, hx.symm⟩⟩
      · simp only [SimpleGraph.mem_neighborSet, starBlocksGraph, starBlocksAdj, Set.mem_insert_iff,
          reduceCtorEq, Bin, Set.mem_image, Sum.inr.injEq, Prod.mk.injEq, false_or]
        exact ⟨fun ⟨hj, hv⟩ ↦ ⟨v, hv, hj, rfl⟩,
          fun ⟨v', hv', hj, hvv⟩ ↦ ⟨hj, hvv ▸ hv'⟩⟩
    have hnotMem : (Sum.inl (wire j t) : S ⊕ _) ∉ Bin := by rintro ⟨_, _, h⟩; cases h
    rw [hsplit, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _),
      Set.ncard_image_of_injective _ hinj_inr, (blockGraph r m L hL).ncard_neighborSet,
      hdeg_att ⟨t, rfl⟩]; omega
  · have heq : (starBlocksGraph hr hL wire).neighborSet (.inr (j, u)) = Bin := by
      ext z; rcases z with x | ⟨j', v⟩
      · simp only [SimpleGraph.mem_neighborSet, starBlocksGraph, starBlocksAdj, Bin, Set.mem_image,
          reduceCtorEq, and_false, exists_false, iff_false]
        rintro ⟨t, rfl, -⟩; exact hatt ⟨t, rfl⟩
      · simp only [SimpleGraph.mem_neighborSet, starBlocksGraph, starBlocksAdj, Bin, Set.mem_image,
          Sum.inr.injEq, Prod.mk.injEq]
        exact ⟨fun ⟨hj, hv⟩ ↦ ⟨v, hv, hj, rfl⟩,
          fun ⟨v', hv', hj, hvv⟩ ↦ ⟨hj, hvv ▸ hv'⟩⟩
    rw [heq, Set.ncard_image_of_injective _ hinj_inr, (blockGraph r m L hL).ncard_neighborSet,
      hdeg_non hatt]

lemma starBlocks_degree_inl {S : Type*} [Fintype S] [DecidableEq S]
    {r m L B : ℕ} [NeZero L] (hr : 4 ≤ r) (hL : 2 * m + 6 ≤ L)
    (wire : Fin B → Fin (2 * m) → S)
    [DecidableRel (starBlocksGraph hr hL wire).Adj] (x : S) :
    (starBlocksGraph hr hL wire).degree (.inl x) =
      ((Finset.univ : Finset (Fin B × Fin (2 * m))).filter fun p ↦ wire p.1 p.2 = x).card := by
  rw [← (starBlocksGraph hr hL wire).ncard_neighborSet]
  let P := (Finset.univ : Finset (Fin B × Fin (2 * m))).filter fun p ↦ wire p.1 p.2 = x
  let emb : Fin B × Fin (2 * m) ↪ S ⊕ (Fin B × BlockVert r L) :=
    ⟨fun p ↦ Sum.inr (p.1, blockAtt (m := m) hr p.2), fun ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h ↦
      Prod.ext (Prod.mk.inj (Sum.inr.inj h)).1
        (blockAtt_injective hr hL (Prod.mk.inj (Sum.inr.inj h)).2)⟩
  have heq : (starBlocksGraph hr hL wire).neighborSet (.inl x) = (P.map emb : Finset _) := by
    ext z; rcases z with y | ⟨j, u⟩
    · simp [starBlocksGraph, starBlocksAdj, P, emb]
    · simp only [SimpleGraph.mem_neighborSet, starBlocksGraph, starBlocksAdj, Finset.mem_coe,
        Finset.mem_map]
      constructor
      · rintro ⟨t, rfl, hw⟩
        exact ⟨(j, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
      · rintro ⟨⟨j', t⟩, hp, hemb⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hemb)
        exact ⟨t, rfl, (Finset.mem_filter.mp hp).2⟩
  rw [heq, Set.ncard_coe_finset, Finset.card_map]

lemma starBlocks_isStarFree {S : Type*} [Fintype S]
    {r m L B : ℕ} [NeZero L] {hr : 4 ≤ r} (hm : 1 ≤ m) {hL : 2 * m + 6 ≤ L}
    (wire : Fin B → Fin (2 * m) → S)
    [DecidableRel (starBlocksGraph hr hL wire).Adj]
    (hdegS : ∀ x : S, (starBlocksGraph hr hL wire).degree (.inl x) = r)
    (hpairS : ∀ x : S, ∃ j : Fin B,
      wire j ⟨0, by omega⟩ = x ∧ wire j ⟨1, by omega⟩ = x) :
    IsStarFree (starBlocksGraph hr hL wire) r := by
  classical
  let G := starBlocksGraph hr hL wire
  intro ⟨emb⟩
  let center := emb (.inl 0)
  let leaves : Finset (S ⊕ (Fin B × BlockVert r L)) :=
    Finset.univ.map ⟨fun i : Fin r ↦ emb (.inr i), fun _ _ h ↦ Sum.inr.inj (emb.injective h)⟩
  have hleaves_card : leaves.card = r := by simp [leaves]
  have hleaves_sub : (leaves : Set _) ⊆ G.neighborSet center := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
    exact emb.map_rel_iff.mpr (Or.inl ⟨rfl, rfl⟩)
  have hleaves_indep : ∀ z₁ ∈ leaves, ∀ z₂ ∈ leaves, z₁ ≠ z₂ → ¬ G.Adj z₁ z₂ := by
    intro z₁ hz₁ z₂ hz₂ hne hadj
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_map.mp hz₁
    obtain ⟨i₂, -, rfl⟩ := Finset.mem_map.mp hz₂
    rcases emb.map_rel_iff.mp hadj with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
  rcases center with x | ⟨j, u⟩
  · have hsubF : leaves ⊆ G.neighborFinset (.inl x) := fun z hz ↦
      (G.mem_neighborFinset (.inl x) z).mpr (hleaves_sub hz)
    have heqF : leaves = G.neighborFinset (.inl x) :=
      Finset.eq_of_subset_of_card_le hsubF
        (by rw [G.card_neighborFinset_eq_degree, hdegS x, hleaves_card])
    obtain ⟨jx, hw0, hw1⟩ := hpairS x
    let z₀ : S ⊕ (Fin B × BlockVert r L) := .inr (jx, blockAtt (m := m) hr ⟨0, by omega⟩)
    let z₁ : S ⊕ (Fin B × BlockVert r L) := .inr (jx, blockAtt (m := m) hr ⟨1, by omega⟩)
    have hz₀ : z₀ ∈ leaves := by rw [heqF, G.mem_neighborFinset]; exact ⟨⟨0, by omega⟩, rfl, hw0⟩
    have hz₁ : z₁ ∈ leaves := by rw [heqF, G.mem_neighborFinset]; exact ⟨⟨1, by omega⟩, rfl, hw1⟩
    have hne01 : z₀ ≠ z₁ := fun h ↦ by
      have := blockAtt_injective hr hL (Prod.mk.inj (Sum.inr.inj h)).2; simp at this
    exact hleaves_indep z₀ hz₀ z₁ hz₁ hne01 ⟨rfl, blockAtt_zero_adj_one hr hm hL⟩
  · let C : Set (S ⊕ (Fin B × BlockVert r L)) :=
      {z | ∃ b : Fin (r - 1), b ≠ u.2 ∧ z = .inr (j, (u.1, b))}
    let R : Set (S ⊕ (Fin B × BlockVert r L)) :=
      ((fun v ↦ Sum.inr (j, v)) '' nonCliqueNbrs r m L u) ∪
      {z | ∃ x : S, z = .inl x ∧ G.Adj (.inr (j, u)) (.inl x)}
    have hC_clique : G.IsClique C := by
      rintro _ ⟨b₁, _, rfl⟩ _ ⟨b₂, _, rfl⟩ hne
      have hb_ne : b₁ ≠ b₂ := fun h ↦ hne (congrArg (fun b ↦ Sum.inr (j, (u.1, b))) h)
      exact ⟨rfl, Or.inl ⟨rfl, hb_ne⟩⟩
    have hsub_CR : G.neighborSet (.inr (j, u)) ⊆ C ∪ R := by
      intro z hz; rcases z with x | ⟨j', v⟩
      · exact Or.inr (Or.inr ⟨x, rfl, hz⟩)
      · obtain ⟨rfl, hadj_uv⟩ := hz
        have hadj_uv' : (blockGraph r m L hL).Adj u v := hadj_uv
        by_cases hvs : v.1 = u.1
        · exact Or.inl ⟨v.2, fun h2 ↦ hadj_uv'.ne (Prod.ext hvs h2).symm, by rw [← hvs]⟩
        · exact Or.inr (Or.inl ⟨v, ⟨hvs, hadj_uv⟩, rfl⟩)
    have hR_le : R.ncard ≤ 2 := by
      have hinj_inr : Function.Injective (fun v : BlockVert r L ↦ (Sum.inr (j, v) : S ⊕ _)) :=
        fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
      obtain ⟨hnc1, hnc2⟩ := nonCliqueNbrs_ncard hr hm hL u
      by_cases hatt : u ∈ Set.range (blockAtt (m := m) hr)
      · obtain ⟨t, rfl⟩ := hatt
        have hS_part : {z : S ⊕ (Fin B × BlockVert r L) |
            ∃ x : S, z = .inl x ∧ G.Adj (.inr (j, blockAtt (m := m) hr t)) (.inl x)} =
            {Sum.inl (wire j t)} := by
          ext z; rcases z with x | ⟨j', v⟩
          · simp only [Set.mem_ofPred_eq, Sum.inl.injEq, Set.mem_singleton_iff]
            constructor
            · rintro ⟨x', rfl, t', ht', rfl⟩
              exact congrArg (wire j) (blockAtt_injective hr hL ht').symm
            · rintro rfl; exact ⟨wire j t, rfl, t, rfl, rfl⟩
          · simp
        have hR_eq : R = ((fun v ↦ Sum.inr (j, v)) ''
            nonCliqueNbrs r m L (blockAtt (m := m) hr t)) ∪ {Sum.inl (wire j t)} :=
          congrArg (((fun v ↦ Sum.inr (j, v)) ''
            nonCliqueNbrs r m L (blockAtt (m := m) hr t)) ∪ ·) hS_part
        rw [hR_eq]
        calc (((fun v ↦ Sum.inr (j, v)) '' nonCliqueNbrs r m L (blockAtt (m := m) hr t)) ∪
              {Sum.inl (wire j t)}).ncard
          ≤ ((fun v ↦ Sum.inr (j, v)) '' nonCliqueNbrs r m L (blockAtt (m := m) hr t)).ncard +
              ({Sum.inl (wire j t)} : Set _).ncard := Set.ncard_union_le _ _
          _ = 1 + 1 := by
              rw [Set.ncard_image_of_injective _ hinj_inr, hnc1 ⟨t, rfl⟩, Set.ncard_singleton]
          _ = 2 := rfl
      · have hS_empty : {z : S ⊕ (Fin B × BlockVert r L) |
            ∃ x : S, z = .inl x ∧ G.Adj (.inr (j, u)) (.inl x)} = ∅ := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
          rintro x ⟨rfl, t, rfl, -⟩; exact hatt ⟨t, rfl⟩
        have hR_eq : R = (fun v ↦ Sum.inr (j, v)) '' nonCliqueNbrs r m L u := by
          have : R = ((fun v ↦ Sum.inr (j, v)) '' nonCliqueNbrs r m L u) ∪ ∅ :=
            congrArg (((fun v ↦ Sum.inr (j, v)) '' nonCliqueNbrs r m L u) ∪ ·) hS_empty
          rwa [Set.union_empty] at this
        rw [hR_eq, Set.ncard_image_of_injective _ hinj_inr, hnc2 hatt]
    have hcard_le : r ≤ leaves.card := by omega
    obtain ⟨z₁, hz₁, z₂, hz₂, hne, hadj⟩ := exists_adj_of_subset_clique_union hC_clique
      (Set.toFinite R) (by omega) (hleaves_sub.trans hsub_CR) hcard_le
    exact hleaves_indep z₁ hz₁ z₂ hz₂ hne hadj

lemma starBlocksW_props {S : Type*} [Fintype S]
    {r m L B : ℕ} [NeZero L] (hr : 4 ≤ r) (hm : 1 ≤ m) (hL : 2 * m + 6 ≤ L)
    (hB_even : B = Fintype.card S + 2)
    (wire : Fin B → Fin (2 * m) → S) :
    let G := starBlocksGraph hr hL wire
    let W := starBlocksW S (r := r) (m := m) (L := L) (B := B) hr
    W ⊂ Set.univ ∧
    Even W.ncard ∧
    (W.Pairwise fun u v ↦ 3 ≤ G.edist u v) ∧
    ¬ HasSpanningPathCycleSystem G W := by
  let G := starBlocksGraph hr hL wire
  let W := starBlocksW S (r := r) (m := m) (L := L) (B := B) hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.ssubset_univ_iff]; intro huniv
    have h0_mem : (Sum.inr (⟨0, by omega⟩, blockAtt (m := m) hr ⟨0, by omega⟩) : S ⊕ _) ∈
        starBlocksW S (r := r) (m := m) (L := L) (B := B) hr := by
      rw [huniv]; exact Set.mem_univ _
    rcases h0_mem with ⟨_, -, h⟩ | ⟨_, h⟩
    · cases h
    · exact blockW0_notMem_att hr hm hL ⟨⟨0, by omega⟩, (Prod.mk.inj (Sum.inr.inj h)).2.symm⟩
  · have hdisj : Disjoint (Sum.inl '' (Set.univ : Set S))
        (Set.range (fun j : Fin B ↦
          (Sum.inr (j, blockW0 (m := m) hr) : S ⊕ (Fin B × BlockVert r L)))) := by
      rw [Set.disjoint_left]; rintro _ ⟨_, -, rfl⟩ ⟨_, h⟩; cases h
    have hc1 : (Sum.inl '' (Set.univ : Set S) : Set (S ⊕ (Fin B × BlockVert r L))).ncard =
        Fintype.card S := by
      rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    have hc2 : (Set.range (fun j : Fin B ↦
        (Sum.inr (j, blockW0 (m := m) hr) : S ⊕ (Fin B × BlockVert r L)))).ncard = B := by
      rw [← Set.image_univ,
        Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1),
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hwcard : (starBlocksW S (r := r) (m := m) (L := L) (B := B) hr).ncard =
        Fintype.card S + B := by
      change ((Sum.inl '' (Set.univ : Set S)) ∪
        Set.range (fun j : Fin B ↦
          (Sum.inr (j, blockW0 (m := m) hr) : S ⊕ (Fin B × BlockVert r L)))).ncard = _
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hc1, hc2]
    exact ⟨Fintype.card S + 1, by rw [hwcard]; omega⟩
  · intro v₁ hv₁ v₂ hv₂ hne
    refine Order.add_one_le_of_lt (G.two_lt_edist_iff.mpr ⟨hne, ?_,
      Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_⟩)
    · rcases hv₁ with ⟨x₁, -, rfl⟩ | ⟨j₁, rfl⟩ <;> rcases hv₂ with ⟨x₂, -, rfl⟩ | ⟨j₂, rfl⟩
      · exact id
      · rintro ⟨t, ht, -⟩; exact blockW0_notMem_att hr hm hL ⟨t, ht.symm⟩
      · rintro ⟨t, ht, -⟩; exact blockW0_notMem_att hr hm hL ⟨t, ht.symm⟩
      · rintro ⟨rfl, hadj⟩; exact (blockGraph r m L hL).loopless.irrefl _ hadj
    · obtain ⟨hz1, hz2⟩ := G.mem_commonNeighbors.mp hz
      rcases hv₁ with ⟨x₁, -, rfl⟩ | ⟨j₁, rfl⟩ <;> rcases hv₂ with ⟨x₂, -, rfl⟩ | ⟨j₂, rfl⟩
      · rcases z with xz | ⟨jz, uz⟩
        · exact hz1
        · obtain ⟨t₁, hu1, hw1⟩ := hz1; obtain ⟨t₂, hu2, hw2⟩ := hz2
          have ht_eq := blockAtt_injective hr hL (hu1.symm.trans hu2)
          exact hne (congrArg Sum.inl (hw1.symm.trans (ht_eq ▸ hw2)))
      · rcases z with xz | ⟨jz, uz⟩
        · exact hz1
        · obtain ⟨t₁, hu1, -⟩ := hz1; obtain ⟨rfl, hadj_w⟩ := hz2
          exact blockW0_adj_notMem_att hr hm hL hadj_w ⟨t₁, hu1.symm⟩
      · rcases z with xz | ⟨jz, uz⟩
        · obtain ⟨t₂, hu2, -⟩ := hz1; exact blockW0_notMem_att hr hm hL ⟨t₂, hu2.symm⟩
        · obtain ⟨rfl, hadj_w⟩ := hz1; obtain ⟨t₂, hu2, -⟩ := hz2
          exact blockW0_adj_notMem_att hr hm hL hadj_w ⟨t₂, hu2.symm⟩
      · rcases z with xz | ⟨jz, uz⟩
        · obtain ⟨t₁, hu1, -⟩ := hz1; exact blockW0_notMem_att hr hm hL ⟨t₁, hu1.symm⟩
        · obtain ⟨rfl, _⟩ := hz1; obtain ⟨hjj, _⟩ := hz2; exact hne (by rw [hjj])
  · exact not_hasSpanningPathCycleSystem_star_of_blocks (G := G)
      (fun _ _ _ _ hjj hadj ↦ hjj hadj.1) (blockW0 (m := m) hr) (by omega)

end Papers.arxiv_2508_11302
